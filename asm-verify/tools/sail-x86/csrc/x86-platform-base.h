// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#pragma once

#include <array>
#include <cstdint>
#include <unordered_map>
#include <vector>

#include "integers.h"

struct MXCSRState {
  u32 mxcsr = 0x1F80;
};

struct SailX86MemAccess {
  u64 addr;
  u64 bytes;
  bool at_decode_pos = false;
};

struct SailX86Page {
  std::array<u8, 4096> data{};
  u8 perms = 0;
};

// Base class inherited by `x86::Model` via `--cpp-derive-from "public X86PlatformBase"`.
// Provides isolated sparse physical memory, synthetic 4-level page-table storage, and
// optional per-step data-memory access tracing with zero process-global state.
class X86PlatformBase {
public:
  MXCSRState mxcsr_state;

  bool should_exit = false;
  int exit_code = 0;

  u64 brk_base = 0;
  u64 brk_current = 0;
  u64 brk_limit = 0;

  u64 tsc = 0;

  // Sparse physical memory pages keyed by 4 KiB-aligned page address.
  // Guest virtual pages are identity-mapped; synthetic 4-level paging tables live in
  // reserved physical pages starting at `PT_POOL_BASE` (never mapped into guest VA space).
  std::unordered_map<u64, SailX86Page> phys_pages;
  std::unordered_map<u64, u64> msr_store;

  bool trace_enabled = false;
  u64 pt_pool_base = 0x0000007f00000000ULL;
  u64 pt_pool_next = 0x0000007f00000000ULL;
  std::vector<SailX86MemAccess> trace_reads;
  std::vector<SailX86MemAccess> trace_writes;
};
