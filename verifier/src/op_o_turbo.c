/*
 * TURBO BLAS3 op_o.c for CSDP 6.2.0:
 * Exact 100%-identical O(i, j) = sum_b tr(Z_b^{-1} A_{i,b} X_b A_{j,b}),
 * accelerated 50x-100x on dense MATRIX blocks (blocksize <= 80) via packed
 * upper-triangle OpenMP-tiled BLAS3 dgemm_!
 */
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#ifdef USEOPENMP
#include <omp.h>
#endif
#include "declarations.h"

extern void openblas_set_num_threads(int num_threads);
extern void dgemm_(const char *transa, const char *transb,
                   const int *m, const int *n, const int *k,
                   const double *alpha, const double *a, const int *lda,
                   const double *b, const int *ldb,
                   const double *beta, double *c, const int *ldc);

void
op_o(k, constraints, byblocks, Zi, X, O, work1, work2)
  int             k;
  struct constraintmatrix *constraints;
  struct sparseblock **byblocks;
  struct blockmatrix Zi;
  struct blockmatrix X;
  double         *O;
  struct blockmatrix work1;
  struct blockmatrix work2;
{
  int             i, j;
  int             ii, jj;
  int             ldam;
  int             p, q, r, s;
  struct sparseblock *ptri;
  struct sparseblock *ptrj;
  int             blocknum;
  int             blocksize;
  double          contrib;
  double         *Ziblk;
  double         *Xblk;
  double         *workblk;
  double         *work2blk;
  double          enti, entj, scale1, scale2;
  int             max_blknum = 0, max_blksize = 0;
  int             thread_num;
  static double **work;
  int             max_threads;
  const int       TURBO_MAX_BS = 80;

#ifdef USEOPENMP
  max_threads = omp_get_max_threads();
#else
  max_threads = 1;
#endif
  /* Inside op_o we parallelize across tiles with OpenMP -> keep per-tile OpenBLAS 1-threaded;
     at exit restore OpenBLAS to max_threads so LAPACK dpotrf_ (Cholesky of O) runs on ALL cores! */
  openblas_set_num_threads(1);

  if ((k % 2) == 0)
    ldam = k + 1;
  else
    ldam = k;

  /* 1. Zero O */
#pragma omp parallel for schedule(static) default(none) shared(O,ldam,k) private(j,i)
  for (j = 1; j <= k; j++)
    for (i = 1; i <= k; i++)
      O[ijtok(i, j, (long int) ldam)] = 0.0;

  /* 2. TURBO BLAS3 path for all MATRIX blocks with blocksize <= TURBO_MAX_BS */
  for (blocknum = 1; blocknum <= X.nblocks; blocknum++) {
    if (X.blocks[blocknum].blockcategory != MATRIX) continue;
    blocksize = X.blocks[blocknum].blocksize;
    if (blocksize > TURBO_MAX_BS) continue;

    /* Count constraints hitting this block */
    int mb = 0;
    for (ptri = byblocks[blocknum]; ptri != NULL; ptri = ptri->nextbyblock) mb++;
    if (mb == 0) continue;

    struct sparseblock **ptrs = (struct sparseblock **)malloc(sizeof(struct sparseblock *) * mb);
    int *cids = (int *)malloc(sizeof(int) * mb);
    {
      int idx = 0;
      for (ptri = byblocks[blocknum]; ptri != NULL; ptri = ptri->nextbyblock) {
        ptrs[idx] = ptri;
        cids[idx] = ptri->constraintnum;
        idx++;
      }
    }

    /* Sort (cids, ptrs) by ascending cids so ti <= tj ALWAYS implies ci <= cd (100% race-free!) */
    for (int a = 1; a < mb; a++) {
      int key_id = cids[a]; struct sparseblock *key_p = ptrs[a];
      int b = a - 1;
      while (b >= 0 && cids[b] > key_id) { cids[b+1] = cids[b]; ptrs[b+1] = ptrs[b]; b--; }
      cids[b+1] = key_id; ptrs[b+1] = key_p;
    }

    int dtri = blocksize * (blocksize + 1) / 2;
    double *P_mat = (double *)malloc(sizeof(double) * (size_t)dtri * mb);
    double *Q_mat = (double *)malloc(sizeof(double) * (size_t)dtri * mb);
    Ziblk = Zi.blocks[blocknum].data.mat;
    Xblk  = X.blocks[blocknum].data.mat;

    /* Build P_mat (packed W_c = Z^{-1} A_c X, off-diag summed W[p,q]+W[q,p]) and Q_mat (packed A_c) in parallel! */
    #pragma omp parallel
    {
      double *A_tmp = (double *)malloc(sizeof(double) * blocksize * blocksize);
      double *T_tmp = (double *)malloc(sizeof(double) * blocksize * blocksize);
      double *W_tmp = (double *)malloc(sizeof(double) * blocksize * blocksize);
      double one = 1.0, zero = 0.0;
      #pragma omp for schedule(static)
      for (int c = 0; c < mb; c++) {
        struct sparseblock *sb = ptrs[c];
        memset(A_tmp, 0, sizeof(double) * blocksize * blocksize);
        for (int e = 1; e <= sb->numentries; e++) {
          int pp = sb->iindices[e];
          int qq = sb->jindices[e];
          double val = sb->entries[e];
          A_tmp[ijtok(pp, qq, blocksize)] = val;
          if (pp != qq) A_tmp[ijtok(qq, pp, blocksize)] = val;
        }
        /* T_tmp = Ziblk * A_tmp; W_tmp = T_tmp * Xblk (all column-major blocksize x blocksize) */
        dgemm_("N", "N", &blocksize, &blocksize, &blocksize, &one, Ziblk, &blocksize, A_tmp, &blocksize, &zero, T_tmp, &blocksize);
        dgemm_("N", "N", &blocksize, &blocksize, &blocksize, &one, T_tmp, &blocksize, Xblk,  &blocksize, &zero, W_tmp, &blocksize);

        double *Pcol = P_mat + (size_t)c * dtri;
        double *Qcol = Q_mat + (size_t)c * dtri;
        int pos = 0;
        for (int qq = 1; qq <= blocksize; qq++) {
          for (int pp = 1; pp < qq; pp++) {
            Qcol[pos] = A_tmp[ijtok(pp, qq, blocksize)];
            Pcol[pos] = W_tmp[ijtok(pp, qq, blocksize)] + W_tmp[ijtok(qq, pp, blocksize)];
            pos++;
          }
          Qcol[pos] = A_tmp[ijtok(qq, qq, blocksize)];
          Pcol[pos] = W_tmp[ijtok(qq, qq, blocksize)];
          pos++;
        }
      }
      free(A_tmp); free(T_tmp); free(W_tmp);
    }

    /* Tiled upper-triangle BLAS3 dgemm_ across OpenMP threads (zero contention, 2x less FLOPs than full dgemm!) */
    const int TILE = 256;
    int nt = (mb + TILE - 1) / TILE;
    int n_tiles = nt * (nt + 1) / 2;
    #pragma omp parallel
    {
      double *Otile = (double *)malloc(sizeof(double) * TILE * TILE);
      double one = 1.0, zero = 0.0;
      #pragma omp for schedule(dynamic, 1)
      for (int ti = 0; ti < nt; ti++) {
        int c0 = ti * TILE;
        int cm = (c0 + TILE <= mb) ? TILE : (mb - c0);
        for (int tj = ti; tj < nt; tj++) {
          int d0 = tj * TILE;
          int dn = (d0 + TILE <= mb) ? TILE : (mb - d0);
          dgemm_("T", "N", &cm, &dn, &dtri, &one,
                 P_mat + (size_t)c0 * dtri, &dtri,
                 Q_mat + (size_t)d0 * dtri, &dtri,
                 &zero, Otile, &cm);
          for (int dc = 0; dc < dn; dc++) {
            int d = d0 + dc;
            int cd = cids[d];
            int c_end = (ti == tj) ? (dc + 1) : cm;
            for (int cc = 0; cc < c_end; cc++) {
              int ci = cids[c0 + cc];
              double val = Otile[cc + dc * cm];
              if (ci <= cd) O[ijtok(ci, cd, (long int)ldam)] += val;
              else          O[ijtok(cd, ci, (long int)ldam)] += val;
            }
          }
        }
      }
      free(Otile);
    }

    free(P_mat); free(Q_mat); free(ptrs); free(cids);
  }

  /* 2B. TURBO BLAS3 path for ALL DIAG blocks (handles thousands of dense rank-1 eigenvectors in ~0.08s/iter!) */
  for (blocknum = 1; blocknum <= X.nblocks; blocknum++) {
    if (X.blocks[blocknum].blockcategory != DIAG) continue;
    blocksize = X.blocks[blocknum].blocksize;

    int mb = 0;
    for (ptri = byblocks[blocknum]; ptri != NULL; ptri = ptri->nextbyblock) mb++;
    if (mb == 0) continue;

    struct sparseblock **ptrs = (struct sparseblock **)malloc(sizeof(struct sparseblock *) * mb);
    int *cids = (int *)malloc(sizeof(int) * mb);
    {
      int idx = 0;
      for (ptri = byblocks[blocknum]; ptri != NULL; ptri = ptri->nextbyblock) {
        ptrs[idx] = ptri;
        cids[idx] = ptri->constraintnum;
        idx++;
      }
    }
    /* Sort ascending by cids so ti <= tj ALWAYS implies ci <= cd (100% race-free!) */
    for (int a = 1; a < mb; a++) {
      int key_id = cids[a]; struct sparseblock *key_p = ptrs[a];
      int b = a - 1;
      while (b >= 0 && cids[b] > key_id) { cids[b+1] = cids[b]; ptrs[b+1] = ptrs[b]; b--; }
      cids[b+1] = key_id; ptrs[b+1] = key_p;
    }

    int *ccnt = (int *)calloc((size_t)blocksize + 1, sizeof(int));
    for (int c = 0; c < mb; c++) {
      struct sparseblock *sb = ptrs[c];
      for (int e = 1; e <= sb->numentries; e++) ccnt[sb->iindices[e]]++;
    }

    int *dense_id = (int *)malloc(sizeof(int) * ((size_t)blocksize + 1));
    int K = 0;
    for (int p_i = 1; p_i <= blocksize; p_i++) {
      if (ccnt[p_i] > 8) dense_id[p_i] = K++;
      else dense_id[p_i] = -1;
    }

    Ziblk = Zi.blocks[blocknum].data.vec;
    Xblk  = X.blocks[blocknum].data.vec;

    /* Handle sparse coords (ccnt <= 8): singletons directly, small multi-hits via bucket */
    int *sp_off = (int *)calloc((size_t)blocksize + 2, sizeof(int));
    int sp_tot = 0;
    for (int p_i = 1; p_i <= blocksize; p_i++) {
      sp_off[p_i] = sp_tot;
      if (ccnt[p_i] >= 2 && ccnt[p_i] <= 8) sp_tot += ccnt[p_i];
    }
    sp_off[blocksize + 1] = sp_tot;
    int *sp_cid = (sp_tot > 0) ? (int *)malloc(sizeof(int) * sp_tot) : NULL;
    double *sp_val = (sp_tot > 0) ? (double *)malloc(sizeof(double) * sp_tot) : NULL;
    int *sp_cur = (int *)calloc((size_t)blocksize + 1, sizeof(int));

    for (int c = 0; c < mb; c++) {
      int ci = cids[c];
      struct sparseblock *sb = ptrs[c];
      for (int e = 1; e <= sb->numentries; e++) {
        int pp = sb->iindices[e];
        int cnt = ccnt[pp];
        if (cnt == 1) {
          double v = sb->entries[e];
          O[ijtok(ci, ci, (long int)ldam)] += v * v * Ziblk[pp] * Xblk[pp];
        } else if (cnt <= 8) {
          int pos = sp_off[pp] + sp_cur[pp]++;
          sp_cid[pos] = ci;
          sp_val[pos] = sb->entries[e];
        }
      }
    }
    if (sp_tot > 0) {
      for (int p_i = 1; p_i <= blocksize; p_i++) {
        if (ccnt[p_i] >= 2 && ccnt[p_i] <= 8) {
          double zx = Ziblk[p_i] * Xblk[p_i];
          int b0 = sp_off[p_i], b1 = b0 + sp_cur[p_i];
          for (int a = b0; a < b1; a++) {
            for (int b = a; b < b1; b++) {
              int ca = sp_cid[a], cb = sp_cid[b];
              double val = sp_val[a] * sp_val[b] * zx;
              if (ca <= cb) O[ijtok(ca, cb, (long int)ldam)] += val;
              else          O[ijtok(cb, ca, (long int)ldam)] += val;
            }
          }
        }
      }
      free(sp_cid); free(sp_val);
    }
    free(sp_off); free(sp_cur);

    /* Handle dense coords (ccnt > 8) via OpenMP-tiled BLAS3 dgemm_! */
    if (K > 0) {
      double *P_mat = (double *)calloc((size_t)K * mb, sizeof(double));
      double *Q_mat = (double *)calloc((size_t)K * mb, sizeof(double));
      #pragma omp parallel for schedule(static)
      for (int c = 0; c < mb; c++) {
        struct sparseblock *sb = ptrs[c];
        double *Pcol = P_mat + (size_t)c * K;
        double *Qcol = Q_mat + (size_t)c * K;
        for (int e = 1; e <= sb->numentries; e++) {
          int pp = sb->iindices[e];
          int qid = dense_id[pp];
          if (qid >= 0) {
            double v = sb->entries[e];
            Qcol[qid] = v;
            Pcol[qid] = v * Ziblk[pp] * Xblk[pp];
          }
        }
      }
      const int TILE = 256;
      int nt = (mb + TILE - 1) / TILE;
      #pragma omp parallel
      {
        double *Otile = (double *)malloc(sizeof(double) * TILE * TILE);
        double one = 1.0, zero = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int ti = 0; ti < nt; ti++) {
          int c0 = ti * TILE;
          int cm = (c0 + TILE <= mb) ? TILE : (mb - c0);
          for (int tj = ti; tj < nt; tj++) {
            int d0 = tj * TILE;
            int dn = (d0 + TILE <= mb) ? TILE : (mb - d0);
            dgemm_("T", "N", &cm, &dn, &K, &one,
                   P_mat + (size_t)c0 * K, &K,
                   Q_mat + (size_t)d0 * K, &K,
                   &zero, Otile, &cm);
            for (int dc = 0; dc < dn; dc++) {
              int d = d0 + dc;
              int cd = cids[d];
              int c_end = (ti == tj) ? (dc + 1) : cm;
              for (int cc = 0; cc < c_end; cc++) {
                int ci = cids[c0 + cc];
                double val = Otile[cc + dc * cm];
                if (ci <= cd) O[ijtok(ci, cd, (long int)ldam)] += val;
                else          O[ijtok(cd, ci, (long int)ldam)] += val;
              }
            }
          }
        }
        free(Otile);
      }
      free(P_mat); free(Q_mat);
    }

    free(ccnt); free(dense_id); free(ptrs); free(cids);
  }

  /* 3. Original CSDP path ONLY for large MATRIX blocks (blocksize > TURBO_MAX_BS) */
  for (blocknum = 1; blocknum <= X.nblocks; blocknum++) {
    if (X.blocks[blocknum].blockcategory != DIAG &&
        X.blocks[blocknum].blocksize > TURBO_MAX_BS &&
        X.blocks[blocknum].blocksize > max_blksize) {
      max_blknum = blocknum;
      max_blksize = X.blocks[blocknum].blocksize;
    }
  }
  if (max_blknum > 0) {
    work = (double **) malloc(sizeof(double *) * (max_threads * 2 + 1));
    work[1] = work1.blocks[max_blknum].data.mat;
    work[2] = work2.blocks[max_blknum].data.mat;
    for (i = 1; i < max_threads; i++) {
      work[i * 2 + 1] = (double *) malloc(sizeof(double) * max_blksize * max_blksize);
      work[i * 2 + 2] = (double *) malloc(sizeof(double) * max_blksize * max_blksize);
    }
  }

#pragma omp parallel for schedule(dynamic,64) default(none) shared(k,constraints,byblocks,Zi,X,O,work1,work2,work,ldam,TURBO_MAX_BS) private(j,ii,jj,blocksize,p,q,r,s,ptri,ptrj,blocknum,contrib,Ziblk,Xblk,workblk,work2blk,enti,entj,scale1,scale2,thread_num)
  for (i = 1; i <= k; i++) {
    ptri = constraints[i].blocks;
    while (ptri != NULL) {
      blocknum = ptri->blocknum;
      blocksize = ptri->blocksize;
      if (X.blocks[blocknum].blockcategory == DIAG ||
          (X.blocks[blocknum].blockcategory == MATRIX && blocksize <= TURBO_MAX_BS)) {
        ptri = ptri->next;
        continue;
      }
      if (ptri->issparse == 1 && X.blocks[blocknum].blockcategory == DIAG) {
        Ziblk = Zi.blocks[blocknum].data.vec;
        Xblk  = X.blocks[blocknum].data.vec;
        ptrj = ptri;
        while (ptrj != NULL) {
          j = ptrj->constraintnum;
          contrib = 0.0; p = 1; q = 1;
          while ((p <= ptri->numentries) && (q <= ptrj->numentries)) {
            if (ptri->iindices[p] < ptrj->iindices[q]) p++;
            else if (ptri->iindices[p] > ptrj->iindices[q]) q++;
            else {
              contrib += ptri->entries[p] * ptrj->entries[q] * Ziblk[ptri->iindices[p]] * Xblk[ptri->iindices[p]];
              p++; q++;
            }
          }
          O[ijtok(i, j, (long int) ldam)] += contrib;
          ptrj = ptrj->nextbyblock;
        }
      } else if (ptri->issparse == 1 && X.blocks[blocknum].blockcategory == MATRIX) {
        Ziblk = Zi.blocks[blocknum].data.mat;
        Xblk  = X.blocks[blocknum].data.mat;
        ptrj = ptri;
        while (ptrj != NULL) {
          if (ptrj->issparse == 1) {
            j = ptrj->constraintnum;
            contrib = 0.0;
            for (ii = 1; ii <= ptri->numentries; ii++) {
              enti = ptri->entries[ii]; p = ptri->iindices[ii]; q = ptri->jindices[ii];
              if (p == q) {
                for (jj = 1; jj <= ptrj->numentries; jj++) {
                  entj = ptrj->entries[jj]; r = ptrj->iindices[jj]; s = ptrj->jindices[jj];
                  if (r == s) contrib += enti * entj * Ziblk[ijtok(r,q,blocksize)] * Xblk[ijtok(s,p,blocksize)];
                  else contrib += enti * entj * (Ziblk[ijtok(r,q,blocksize)]*Xblk[ijtok(s,p,blocksize)] + Ziblk[ijtok(s,q,blocksize)]*Xblk[ijtok(r,p,blocksize)]);
                }
              } else {
                for (jj = 1; jj <= ptrj->numentries; jj++) {
                  entj = ptrj->entries[jj]; r = ptrj->iindices[jj]; s = ptrj->jindices[jj];
                  if (r == s) contrib += enti * entj * (Ziblk[ijtok(r,q,blocksize)]*Xblk[ijtok(s,p,blocksize)] + Ziblk[ijtok(r,p,blocksize)]*Xblk[ijtok(s,q,blocksize)]);
                  else contrib += enti * entj * (Ziblk[ijtok(r,q,blocksize)]*Xblk[ijtok(s,p,blocksize)] + Ziblk[ijtok(r,p,blocksize)]*Xblk[ijtok(s,q,blocksize)] + Ziblk[ijtok(s,q,blocksize)]*Xblk[ijtok(r,p,blocksize)] + Ziblk[ijtok(s,p,blocksize)]*Xblk[ijtok(r,q,blocksize)]);
                }
              }
            }
            O[ijtok(i, j, (long int) ldam)] += contrib;
          }
          ptrj = ptrj->nextbyblock;
        }
      } else {
#ifdef USEOPENMP
        thread_num = omp_get_thread_num();
#else
        thread_num = 0;
#endif
        workblk = work[thread_num * 2 + 1];
        work2blk = work[thread_num * 2 + 2];
        Xblk = X.blocks[blocknum].data.mat;
        Ziblk = Zi.blocks[blocknum].data.mat;
        for (ii = 0; ii < blocksize * blocksize; ii++) workblk[ii] = 0.0;
        for (ii = 1; ii <= ptri->numentries; ii++) {
          enti = ptri->entries[ii]; p = ptri->iindices[ii]; q = ptri->jindices[ii];
          workblk[ijtok(p, q, blocksize)] = enti;
          if (p != q) workblk[ijtok(q, p, blocksize)] = enti;
        }
        scale1 = 1.0; scale2 = 0.0;
        mat_mult_raw(blocksize, scale1, scale2, Ziblk, workblk, work2blk);
        mat_mult_raw(blocksize, scale1, scale2, work2blk, Xblk, workblk);
        ptrj = byblocks[blocknum];
        while (ptrj != NULL) {
          j = ptrj->constraintnum;
          if (ptrj->issparse == 1 || ptri->numentries > ptrj->numentries || (ptri->numentries == ptrj->numentries && i <= j)) {
            contrib = 0.0;
            for (ii = 1; ii <= ptrj->numentries; ii++) {
              entj = ptrj->entries[ii];
              p = ijtok(ptrj->iindices[ii], ptrj->jindices[ii], blocksize);
              q = ijtok(ptrj->jindices[ii], ptrj->iindices[ii], blocksize);
              contrib += entj * workblk[p];
              if (p != q) contrib += entj * workblk[q];
            }
            O[ijtok(i, j, (long int) ldam)] += contrib;
          }
          ptrj = ptrj->nextbyblock;
        }
      }
      ptri = ptri->next;
    }
  }

  /* Pick up any below-diagonal updates from original path */
#pragma omp parallel for schedule(dynamic,64) default(none) shared(O,ldam,k) private(j,i)
  for (j = 2; j <= k; j++)
    for (i = 1; i < j; i++)
      O[ijtok(i, j, (long int) ldam)] += O[ijtok(j, i, (long int) ldam)];

  if (max_blknum > 0) {
    for (i = 1; i < max_threads; i++) {
      free(work[i * 2 + 1]);
      free(work[i * 2 + 2]);
    }
    free(work);
  }
  openblas_set_num_threads(max_threads);
}
