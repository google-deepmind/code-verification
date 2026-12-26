# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Builds and caches the `shina-lab/sail-x86` C++23 simulator + Sail 0.20.3 C runtime
# (`SAIL_CACHE_LIB`) and compiles `sail_x86_ffi.cpp` into `$(OUT_DIR)/libsail_x86_ffi.a`.

CC ?= gcc
CXX ?= g++
AR ?= ar

SAIL_SRC_DIR ?=
SAIL_TOOLCHAIN_DIR ?=
SAIL_GEN_DIR ?=
SAIL_CACHE_LIB ?=
OUT_DIR ?= build
EXTRA_INC ?=

SAIL_BIN := $(SAIL_TOOLCHAIN_DIR)/bin/sail
SAIL_LIB_DIR := $(SAIL_TOOLCHAIN_DIR)/share/sail/lib
EMU_SHARED_DIR := $(SAIL_SRC_DIR)/emu-shared

GEN_CPP := $(SAIL_GEN_DIR)/sail_x86_model.cpp
GEN_H := $(SAIL_GEN_DIR)/sail_x86_model.h
SMT_CACHE := $(SAIL_GEN_DIR)/sail_smt_cache

COMMON_INCS := -I. -I$(EMU_SHARED_DIR) -I$(SAIL_GEN_DIR) -I$(SAIL_LIB_DIR) $(EXTRA_INC)
CFLAGS := -O2 -fPIC -Wno-unused -Wno-extra $(COMMON_INCS)
CXXFLAGS := -std=c++23 -O2 -fPIC -Wno-unused -Wno-extra -Wno-uninitialized -Wno-sign-compare $(COMMON_INCS)
# Target ISA extensions used by `emu-shared/x86-externals-common.cpp` on x86_64 hosts.
HOST_ARCH := $(shell uname -m)
ifeq ($(HOST_ARCH),x86_64)
  EXT_CXXFLAGS := -maes -mpclmul -msha -mgfni -msse4.2 -mrdrnd -mrdseed
else
  EXT_CXXFLAGS :=
endif

RTS_SRCS := sail.c rts.c elf.c sail_failure.c cJSON.c sail_config.c
SEED_SMT_CACHE := $(CURDIR)/sail_smt_cache

.PHONY: all clean

all: $(OUT_DIR)/libsail_x86_ffi.a

$(GEN_CPP) $(GEN_H): $(SAIL_SRC_DIR)/model/x86.sail_project
	@mkdir -p $(SAIL_GEN_DIR)
	@if [ ! -f "$(SMT_CACHE)" ] && [ -f "$(SEED_SMT_CACHE)" ]; then \
	  cp -f "$(SEED_SMT_CACHE)" "$(SMT_CACHE)"; \
	fi
	@echo "[sail-x86] Generating C++ model from x86.sail_project..."
	@PATH="$(SAIL_TOOLCHAIN_DIR)/bin:$$PATH" bash -c ' \
	  set -euo pipefail; \
	  cd "$(SAIL_SRC_DIR)/model"; \
	  "$(SAIL_BIN)" \
	    --require-version 0.20 \
	    --memo-z3-path "$(SMT_CACHE)" \
	    -o "$(SAIL_GEN_DIR)/sail_x86_model" \
	    -O --Oconstant-fold \
	    --memo-z3 \
	    --cpp \
	    --cpp-namespace x86 \
	    --cpp-derive-from "public X86PlatformBase" \
	    --c-no-main \
	    --c-header-include x86-platform-base.h \
	    --c-include x86-platform-impl.h \
	    --c-preserve step \
	    --c-preserve run \
	    --c-preserve enable_features_v1 \
	    --c-preserve enable_features_v2 \
	    --c-preserve enable_features_v3 \
	    --c-preserve enable_features_v4 \
	    --c-preserve enable_features_all \
	    --all-modules \
	    x86.sail_project \
	'

# Cached across worktrees at `$(SAIL_CACHE_LIB)` (depends only on source/generated files, never
# on transient `$(OUT_DIR)/*.o` files, so cache hits skip C++ compilation in `< 1s`).
$(SAIL_CACHE_LIB): $(GEN_CPP) $(GEN_H) x86-platform-base.h $(EMU_SHARED_DIR)/x86-externals-common.cpp
	@mkdir -p "$(dir $(SAIL_CACHE_LIB))" "$(OUT_DIR)/sail-objs"
	@for f in $(RTS_SRCS); do \
	  $(CC) $(CFLAGS) -c "$(SAIL_LIB_DIR)/$$f" -o "$(OUT_DIR)/sail-objs/rts_$${f%.c}.o" || exit 1; \
	done
	$(CXX) $(CXXFLAGS) -c "$(GEN_CPP)" -o "$(OUT_DIR)/sail-objs/sail_x86_model.o"
	$(CXX) $(CXXFLAGS) $(EXT_CXXFLAGS) -c "$(EMU_SHARED_DIR)/x86-externals-common.cpp" -o "$(OUT_DIR)/sail-objs/x86_externals_common.o"
	rm -f "$(SAIL_CACHE_LIB).tmp"
	$(AR) rcs "$(SAIL_CACHE_LIB).tmp" "$(OUT_DIR)/sail-objs"/*.o
	mv -f "$(SAIL_CACHE_LIB).tmp" "$(SAIL_CACHE_LIB)"

$(OUT_DIR)/sail_x86_ffi.o: sail_x86_ffi.cpp x86-platform-base.h $(GEN_H)
	@mkdir -p $(OUT_DIR)
	$(CXX) $(CXXFLAGS) -c sail_x86_ffi.cpp -o $@

# Partially link the Sail 0.20.3 runtime + generated C++ model + FFI bridge into a single
# relocatable object and localize all non-API symbols so `sail-x86` (Sail 0.20.3) and
# `sail-aarch64` (Sail 0.17.1) coexist in the same binary with zero symbol collisions.
EXPORT_SYMS := \
  -G sail_x86_new \
  -G sail_x86_free \
  -G sail_x86_clear_mem \
  -G sail_x86_map_region \
  -G sail_x86_finalize_page_tables \
  -G sail_x86_write_mem \
  -G sail_x86_read_mem \
  -G sail_x86_reset_state \
  -G sail_x86_read_state \
  -G sail_x86_step \
  -G sail_x86_trace_counts \
  -G sail_x86_trace_read \
  -G sail_x86_trace_write

$(OUT_DIR)/libsail_x86_ffi.a: $(SAIL_CACHE_LIB) $(OUT_DIR)/sail_x86_ffi.o Makefile
	@mkdir -p $(OUT_DIR)
	rm -f $@ $(OUT_DIR)/sail_x86_combined.o
	ld -r -o $(OUT_DIR)/sail_x86_combined.o $(OUT_DIR)/sail_x86_ffi.o --whole-archive $(SAIL_CACHE_LIB) --no-whole-archive
	objcopy $(EXPORT_SYMS) $(OUT_DIR)/sail_x86_combined.o
	$(AR) rcs $@ $(OUT_DIR)/sail_x86_combined.o

clean:
	rm -rf $(OUT_DIR)
