// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

// C/C++ FFI bridge between Rust (`tools/sail-x86`) and the generated `shina-lab/sail-x86`
// `x86::Model` C++ simulator (`[TEST ONLY]`).

#include "sail_x86_model.h"
#include "x86-helpers.h"

#include <cstdint>
#include <cstdio>
#include <cstring>

namespace {

constexpr u8 PERM_READ = 1 << 0;
constexpr u8 PERM_WRITE = 1 << 1;
constexpr u8 PERM_EXEC = 1 << 2;

constexpr u64 PAGE_SIZE = 4096ULL;
constexpr u64 PAGE_MASK = ~(PAGE_SIZE - 1);

// 4-level paging PTE bits (SDM Vol. 3A §4.5):
// Pre-setting A (bit 5) and D (bit 6) prevents the page walker from mutating page-table
// entries during instruction steps.
constexpr u64 PTE_P = 1ULL << 0;
constexpr u64 PTE_W = 1ULL << 1;
constexpr u64 PTE_U = 1ULL << 2;
constexpr u64 PTE_A = 1ULL << 5;
constexpr u64 PTE_D = 1ULL << 6;
constexpr u64 PTE_NX = 1ULL << 63;

constexpr int STEP_OK = 0;
constexpr int STEP_FAULT = 1;
constexpr int STEP_SYSCALL = 2;
constexpr int STEP_HALTED = 3;

u64 alloc_pt_page(x86::Model &m) {
  u64 phys = m.pt_pool_next;
  m.pt_pool_next += PAGE_SIZE;
  auto &pg = m.phys_pages[phys];
  pg.data.fill(0);
  pg.perms = PERM_READ | PERM_WRITE;
  return phys;
}

u64 read_u64_le(const x86::Model &m, u64 phys_addr) {
  u64 page = phys_addr & PAGE_MASK;
  u64 off = phys_addr & (PAGE_SIZE - 1);
  auto it = m.phys_pages.find(page);
  if (it == m.phys_pages.end())
    return 0;
  u64 v = 0;
  memcpy(&v, it->second.data.data() + off, sizeof(u64));
  return v;
}

void write_u64_le(x86::Model &m, u64 phys_addr, u64 val) {
  u64 page = phys_addr & PAGE_MASK;
  u64 off = phys_addr & (PAGE_SIZE - 1);
  auto &pg = m.phys_pages[page];
  memcpy(pg.data.data() + off, &val, sizeof(u64));
}

void phys_read_bytes(const x86::Model &m, u64 addr, u8 *buf, i64 nbytes) {
  for (i64 i = 0; i < nbytes; i++) {
    u64 a = addr + (u64)i;
    u64 page = a & PAGE_MASK;
    u64 off = a & (PAGE_SIZE - 1);
    auto it = m.phys_pages.find(page);
    buf[i] = (it != m.phys_pages.end()) ? it->second.data[off] : 0;
  }
}

void phys_write_bytes(x86::Model &m, u64 addr, const u8 *buf, i64 nbytes) {
  for (i64 i = 0; i < nbytes; i++) {
    u64 a = addr + (u64)i;
    u64 page = a & PAGE_MASK;
    u64 off = a & (PAGE_SIZE - 1);
    auto it = m.phys_pages.find(page);
    if (it != m.phys_pages.end()) {
      it->second.data[off] = buf[i];
    }
  }
}

// Configure a flat 64-bit CPL=3 long-mode environment matching Linux x86-64 user space
// with SSE/SSE2, POPCNT, BMI1 (TZCNT), LZCNT, FSGSBASE, and 4-level paging + NXE enabled.
void configure_long_mode_user(x86::Model &m) {
  m.zinitializze_registers(UNIT);
  m.zx87_init(UNIT);
  x86::enable_all_features(m);

  m.zvendor = x86::zVendor_Intel;
  m.zcur_mode = x86::zLongMode;
  m.zcur_cpl = 3;
  m.zsystem_mode = false;
  m.zsystem_state = x86::zSysRunning;
  m.zfault_pending = false;
  m.zfault_vector = 0;
  m.zfault_error_code = 0;

  for (int i = 0; i < 6; i++) {
    m.zSegCache.data[i].zseg_base = 0;
    m.zSegCache.data[i].zseg_limit = 0xFFFFFFFF;
    m.zSegCache.data[i].zseg_present = 1;
    m.zSegCache.data[i].zseg_s = 1;
    m.zSegCache.data[i].zseg_g = 1;
    m.zSegCache.data[i].zseg_db = 1;
    m.zSegCache.data[i].zseg_l = 0;
    m.zSegReg.data[i] = 0x2B;
  }
  m.zSegCache.data[x86::SEG_CS].zseg_db = 0;
  m.zSegCache.data[x86::SEG_CS].zseg_l = 1;
  m.zSegReg.data[x86::SEG_CS] = 0x33;

  // CR0: PG (31) | ET (4) | MP (1) | PE (0); EM=0, TS=0 so SSE executes cleanly.
  m.zCR0 = 0x80000013ULL;
  // CR4: PAE (5) | OSFXSR (9) | OSXMMEXCPT (10) | FSGSBASE (16).
  m.zCR4 = (1ULL << 5) | (1ULL << 9) | (1ULL << 10) | (1ULL << 16);
  // EFER: SCE (0) | LME (8) | LMA (10) | NXE (11).
  m.zEFER = 0x0000000000000D01ULL;
  // CR3 points to the root PML4 allocated by `sail_x86_finalize_page_tables`.
  m.zCR3 = m.pt_pool_base;
}

} // namespace

// =========================================================================
// External `x86::Model` platform methods (virtual sparse memory & stubs)
// =========================================================================

namespace x86 {

void Model::z__read_mem(lbits *rop, u64 addr, sail_int n) {
  i64 nbits = mpz_get_si(n);
  i64 nbytes = nbits / 8;
  u8 buf[128];
  if (nbytes > 128) {
    fprintf(stderr, "sail-x86 z__read_mem: nbytes=%ld > 128\n", (long)nbytes);
    abort();
  }
  phys_read_bytes(*this, addr, buf, nbytes);
  if (trace_enabled && addr < pt_pool_base) {
    trace_reads.push_back(SailX86MemAccess{addr, (u64)nbytes, addr == zdecode_pos});
  }
  bytes_to_bits(rop, buf, nbytes, nbits);
}

unit Model::z__write_mem(u64 addr, sail_int n, lbits data) {
  i64 nbits = mpz_get_si(n);
  i64 nbytes = nbits / 8;
  u8 buf[128];
  if (nbytes > 128) {
    fprintf(stderr, "sail-x86 z__write_mem: nbytes=%ld > 128\n", (long)nbytes);
    abort();
  }
  bits_to_bytes(data, buf, nbytes);
  phys_write_bytes(*this, addr, buf, nbytes);
  if (trace_enabled && addr < pt_pool_base) {
    trace_writes.push_back(SailX86MemAccess{addr, (u64)nbytes});
  }
  return UNIT;
}

void Model::z__mem_read_crossing(lbits *rop, u64 addr, sail_int n, enum zPTAccess access) {
  i64 nbits = mpz_get_si(n);
  i64 nbytes = nbits / 8;
  u8 buf[128];
  if (nbytes > 128) {
    fprintf(stderr, "sail-x86 z__mem_read_crossing: nbytes=%ld > 128\n", (long)nbytes);
    abort();
  }
  for (i64 i = 0; i < nbytes; i++) {
    u64 paddr = ztranslate_addr(addr + (u64)i, access);
    if (have_exception) {
      bytes_to_bits(rop, buf, nbytes, nbits);
      return;
    }
    phys_read_bytes(*this, paddr, &buf[i], 1);
  }
  if (trace_enabled && access == zPT_Read) {
    trace_reads.push_back(SailX86MemAccess{addr, (u64)nbytes});
  }
  bytes_to_bits(rop, buf, nbytes, nbits);
}

unit Model::z__mem_write_crossing(u64 addr, sail_int n, lbits data) {
  i64 nbits = mpz_get_si(n);
  i64 nbytes = nbits / 8;
  u8 buf[128];
  if (nbytes > 128) {
    fprintf(stderr, "sail-x86 z__mem_write_crossing: nbytes=%ld > 128\n", (long)nbytes);
    abort();
  }
  bits_to_bytes(data, buf, nbytes);
  for (i64 i = 0; i < nbytes; i++) {
    u64 paddr = ztranslate_addr(addr + (u64)i, zPT_Write);
    if (have_exception)
      return UNIT;
    phys_write_bytes(*this, paddr, &buf[i], 1);
  }
  if (trace_enabled) {
    trace_writes.push_back(SailX86MemAccess{addr, (u64)nbytes});
  }
  return UNIT;
}

// Disable software TLB so every translation consults our current per-test page tables.
void Model::z__tlb_lookup(struct zoptionzIbzK *rop, u64, bool) {
  rop->kind = Kind_zNonezIbzK;
}
unit Model::z__tlb_insert(u64, u64, bool) { return UNIT; }
unit Model::z__tlb_flush(unit) { return UNIT; }

u64 Model::z__read_cr8(unit) { return zCR8; }
unit Model::z__write_cr8(u64) { return UNIT; }

u64 Model::z__rdmsr(u64 msr) {
  auto it = msr_store.find(msr);
  return it == msr_store.end() ? 0 : it->second;
}
unit Model::z__wrmsr(u64 msr, u64 value) {
  msr_store[msr] = value;
  return UNIT;
}
bool Model::z__check_pending_smi(unit) { return false; }

u64 Model::z__port_in8(u64) { return 0; }
u64 Model::z__port_in16(u64) { return 0; }
u64 Model::z__port_in32(u64) { return 0; }
unit Model::z__port_out8(u64, u64) { return UNIT; }
unit Model::z__port_out16(u64, u64) { return UNIT; }
unit Model::z__port_out32(u64, u64) { return UNIT; }

void Model::z__check_pending_irq(sail_int *rop, unit) { mpz_set_si(*rop, -1); }

} // namespace x86

// =========================================================================
// C ABI exported to Rust (`tools/sail-x86/src/lib.rs`)
// =========================================================================

extern "C" {

void *sail_x86_new() {
  auto *m = new x86::Model();
  m->model_init();
  configure_long_mode_user(*m);
  return static_cast<void *>(m);
}

void sail_x86_free(void *handle) {
  if (!handle)
    return;
  auto *m = static_cast<x86::Model *>(handle);
  m->model_fini();
  delete m;
}

void sail_x86_clear_mem(void *handle) {
  auto *m = static_cast<x86::Model *>(handle);
  m->phys_pages.clear();
  m->msr_store.clear();
  m->pt_pool_next = m->pt_pool_base;
  m->trace_reads.clear();
  m->trace_writes.clear();
}

int32_t sail_x86_map_region(void *handle, uint64_t base, uint64_t size, uint8_t perms) {
  auto *m = static_cast<x86::Model *>(handle);
  if ((base & (PAGE_SIZE - 1)) != 0 || (size & (PAGE_SIZE - 1)) != 0)
    return -1;
  for (uint64_t off = 0; off < size; off += PAGE_SIZE) {
    uint64_t va = base + off;
    if (va >= m->pt_pool_base)
      return -2;
    auto &pg = m->phys_pages[va];
    pg.data.fill(0);
    pg.perms = perms;
  }
  return 0;
}

int32_t sail_x86_finalize_page_tables(void *handle) {
  auto *m = static_cast<x86::Model *>(handle);
  // Collect all guest pages before allocating page-table pages into `phys_pages`.
  std::vector<std::pair<u64, u8>> guest_pages;
  guest_pages.reserve(m->phys_pages.size());
  for (const auto &kv : m->phys_pages) {
    if (kv.first < m->pt_pool_base) {
      guest_pages.emplace_back(kv.first, kv.second.perms);
    }
  }

  m->pt_pool_next = m->pt_pool_base;
  u64 pml4_phys = alloc_pt_page(*m);

  for (const auto &[va, perms] : guest_pages) {
    if ((perms & (PERM_READ | PERM_WRITE | PERM_EXEC)) == 0)
      continue;
    u64 idx4 = (va >> 39) & 0x1FFULL;
    u64 idx3 = (va >> 30) & 0x1FFULL;
    u64 idx2 = (va >> 21) & 0x1FFULL;
    u64 idx1 = (va >> 12) & 0x1FFULL;

    u64 pml4e_addr = pml4_phys + idx4 * 8;
    u64 pml4e = read_u64_le(*m, pml4e_addr);
    u64 pdpt_phys = 0;
    if ((pml4e & PTE_P) == 0) {
      pdpt_phys = alloc_pt_page(*m);
      write_u64_le(*m, pml4e_addr, pdpt_phys | PTE_P | PTE_W | PTE_U | PTE_A);
    } else {
      pdpt_phys = pml4e & 0x000FFFFFFFFFF000ULL;
    }

    u64 pdpte_addr = pdpt_phys + idx3 * 8;
    u64 pdpte = read_u64_le(*m, pdpte_addr);
    u64 pd_phys = 0;
    if ((pdpte & PTE_P) == 0) {
      pd_phys = alloc_pt_page(*m);
      write_u64_le(*m, pdpte_addr, pd_phys | PTE_P | PTE_W | PTE_U | PTE_A);
    } else {
      pd_phys = pdpte & 0x000FFFFFFFFFF000ULL;
    }

    u64 pde_addr = pd_phys + idx2 * 8;
    u64 pde = read_u64_le(*m, pde_addr);
    u64 pt_phys = 0;
    if ((pde & PTE_P) == 0) {
      pt_phys = alloc_pt_page(*m);
      write_u64_le(*m, pde_addr, pt_phys | PTE_P | PTE_W | PTE_U | PTE_A);
    } else {
      pt_phys = pde & 0x000FFFFFFFFFF000ULL;
    }

    u64 pte_flags = PTE_P | PTE_U | PTE_A | PTE_D;
    if ((perms & PERM_WRITE) != 0)
      pte_flags |= PTE_W;
    if ((perms & PERM_EXEC) == 0)
      pte_flags |= PTE_NX;
    write_u64_le(*m, pt_phys + idx1 * 8, (va & 0x000FFFFFFFFFF000ULL) | pte_flags);
  }

  m->zCR3 = pml4_phys;
  return 0;
}

int32_t sail_x86_write_mem(void *handle, uint64_t addr, const uint8_t *buf, size_t len) {
  auto *m = static_cast<x86::Model *>(handle);
  for (size_t i = 0; i < len; i++) {
    u64 a = addr + (u64)i;
    u64 page = a & PAGE_MASK;
    u64 off = a & (PAGE_SIZE - 1);
    auto it = m->phys_pages.find(page);
    if (it == m->phys_pages.end() || page >= m->pt_pool_base)
      return -1;
    it->second.data[off] = buf[i];
  }
  return 0;
}

int32_t sail_x86_read_mem(void *handle, uint64_t addr, uint8_t *buf, size_t len) {
  auto *m = static_cast<x86::Model *>(handle);
  for (size_t i = 0; i < len; i++) {
    u64 a = addr + (u64)i;
    u64 page = a & PAGE_MASK;
    u64 off = a & (PAGE_SIZE - 1);
    auto it = m->phys_pages.find(page);
    if (it == m->phys_pages.end() || page >= m->pt_pool_base)
      return -1;
    buf[i] = it->second.data[off];
  }
  return 0;
}

void sail_x86_reset_state(
    void *handle,
    const uint64_t *gpr,
    uint64_t rip,
    uint64_t rflags,
    uint64_t fs_base,
    const uint64_t *xmm_lo,
    const uint64_t *xmm_hi,
    uint32_t mxcsr) {
  auto *m = static_cast<x86::Model *>(handle);
  configure_long_mode_user(*m);

  for (int i = 0; i < 16; i++)
    m->zGPR.data[i] = gpr[i];
  m->zRIP = rip;
  m->zwrite_rflags(rflags);
  m->zRF = (rflags >> 16) & 1;
  m->zSegCache.data[x86::SEG_FS].zseg_base = fs_base;
  m->zSegCache.data[x86::SEG_GS].zseg_base = 0;

  for (int i = 0; i < 16; i++) {
    u8 bytes[64] = {0};
    memcpy(bytes, &xmm_lo[i], 8);
    memcpy(bytes + 8, &xmm_hi[i], 8);
    x86::bytes_to_bits(&m->zZMM.data[i], bytes, 64, 512);
  }
  m->mxcsr_state.mxcsr = mxcsr;
}

void sail_x86_read_state(
    void *handle,
    uint64_t *gpr,
    uint64_t *rip,
    uint64_t *rflags,
    uint64_t *fs_base,
    uint64_t *xmm_lo,
    uint64_t *xmm_hi,
    uint32_t *mxcsr) {
  auto *m = static_cast<x86::Model *>(handle);
  for (int i = 0; i < 16; i++)
    gpr[i] = m->zGPR.data[i];
  *rip = m->zRIP;

  u64 rf = 0x2ULL;
  rf |= (u64)m->zCF << 0;
  rf |= (u64)m->zPF << 2;
  rf |= (u64)m->zAF << 4;
  rf |= (u64)m->zZF << 6;
  rf |= (u64)m->zSF << 7;
  rf |= (u64)m->zTF << 8;
  rf |= (u64)m->zIF_flag << 9;
  rf |= (u64)m->zDF << 10;
  rf |= (u64)m->zOF << 11;
  *rflags = rf;

  *fs_base = m->zSegCache.data[x86::SEG_FS].zseg_base;
  for (int i = 0; i < 16; i++) {
    u8 bytes[64] = {0};
    x86::bits_to_bytes(m->zZMM.data[i], bytes, 64);
    memcpy(&xmm_lo[i], bytes, 8);
    memcpy(&xmm_hi[i], bytes + 8, 8);
  }
  *mxcsr = m->mxcsr_state.mxcsr;
}

int32_t sail_x86_step(void *handle, int32_t *out_fault_vec, int32_t trace_enabled) {
  auto *m = static_cast<x86::Model *>(handle);
  m->trace_reads.clear();
  m->trace_writes.clear();
  m->trace_enabled = (trace_enabled != 0);
  m->zfault_pending = false;
  m->zsystem_state = x86::zSysRunning;

  u64 rip_before = m->zRIP;
  m->zstep(UNIT);
  m->trace_enabled = false;

  // Strip instruction-fetch reads while preserving all data reads (including `[rip + 0]` at
  // `zdecode_pos` and any `[rip - k]` self-reads inside `[rip_before, zdecode_pos)`):
  // `sail-x86`'s `fetch_bytes(n)` always reads at `addr == zdecode_pos` before advancing
  // `zdecode_pos += n` (possibly peeking/ungetting within `[rip_before, final_zdecode_pos)`),
  // so a read is an instruction fetch iff `at_decode_pos && addr + bytes <= final_zdecode_pos`.
  if (trace_enabled != 0) {
    u64 fetch_end = m->zdecode_pos;
    if (fetch_end > rip_before) {
      std::vector<SailX86MemAccess> data_reads;
      data_reads.reserve(m->trace_reads.size());
      for (const auto &acc : m->trace_reads) {
        bool is_fetch = acc.at_decode_pos && acc.addr >= rip_before &&
                        acc.addr + acc.bytes <= fetch_end;
        if (!is_fetch) {
          data_reads.push_back(acc);
        }
      }
      m->trace_reads = std::move(data_reads);
    }
  }

  if (m->zfault_pending) {
    *out_fault_vec = static_cast<int32_t>(m->zfault_vector);
    return STEP_FAULT;
  }
  if (m->zsystem_state == x86::zSysSyscall) {
    *out_fault_vec = -1;
    return STEP_SYSCALL;
  }
  if (m->zsystem_state == x86::zSysHalted) {
    *out_fault_vec = -1;
    return STEP_HALTED;
  }
  *out_fault_vec = -1;
  return STEP_OK;
}

void sail_x86_trace_counts(void *handle, size_t *n_reads, size_t *n_writes) {
  auto *m = static_cast<x86::Model *>(handle);
  *n_reads = m->trace_reads.size();
  *n_writes = m->trace_writes.size();
}

void sail_x86_trace_read(void *handle, size_t idx, uint64_t *addr, uint64_t *bytes) {
  auto *m = static_cast<x86::Model *>(handle);
  if (idx < m->trace_reads.size()) {
    *addr = m->trace_reads[idx].addr;
    *bytes = m->trace_reads[idx].bytes;
  } else {
    *addr = 0;
    *bytes = 0;
  }
}

void sail_x86_trace_write(void *handle, size_t idx, uint64_t *addr, uint64_t *bytes) {
  auto *m = static_cast<x86::Model *>(handle);
  if (idx < m->trace_writes.size()) {
    *addr = m->trace_writes[idx].addr;
    *bytes = m->trace_writes[idx].bytes;
  } else {
    *addr = 0;
    *bytes = 0;
  }
}

} // extern "C"
