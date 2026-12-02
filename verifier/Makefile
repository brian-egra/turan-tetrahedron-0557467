CXX ?= g++
CXXFLAGS ?= -O3 -std=c++20 -fopenmp -Wall -Wextra -Wno-unused-result -Wno-unused-variable
BUILD_DIR ?= build

BINARIES := \
	$(BUILD_DIR)/lab_n6 \
	$(BUILD_DIR)/build_n7_catalog \
	$(BUILD_DIR)/audit_n7_litmus \
	$(BUILD_DIR)/certify_k4_n7_exact \
	$(BUILD_DIR)/hostile_audit_n7 \
	$(BUILD_DIR)/write_subspace_sdp \
	$(BUILD_DIR)/probe_primal_weapons

LIBS := $(BUILD_DIR)/libk4n7.so

.PHONY: all verifiers clean

all: $(BINARIES) $(LIBS)

verifiers: \
	$(BUILD_DIR)/lab_n6 \
	$(BUILD_DIR)/build_n7_catalog \
	$(BUILD_DIR)/audit_n7_litmus \
	$(BUILD_DIR)/certify_k4_n7_exact \
	$(BUILD_DIR)/hostile_audit_n7

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(BUILD_DIR)/lab_n6: src/lab_n6.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BUILD_DIR)/build_n7_catalog: src/build_n7_catalog.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BUILD_DIR)/audit_n7_litmus: src/audit_n7_litmus.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BUILD_DIR)/certify_k4_n7_exact: src/certify_k4_n7_exact.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BUILD_DIR)/hostile_audit_n7: src/hostile_audit_n7.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BUILD_DIR)/write_subspace_sdp: src/write_subspace_sdp.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BUILD_DIR)/probe_primal_weapons: src/probe_primal_weapons.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $<

$(BUILD_DIR)/libk4n7.so: src/libk4n7.cpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -shared -fPIC -o $@ $<

clean:
	rm -rf $(BUILD_DIR)
