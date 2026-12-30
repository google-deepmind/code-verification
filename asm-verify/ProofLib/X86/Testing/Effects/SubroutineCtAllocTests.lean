/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import SpecsX86.Ct
import ProofLib.X86.Effects.SubroutineCtAlloc
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.LinuxMemHelpers

/-!
# End-to-End x86-64 `EnvModel.linuxAlloc` Constant-Time Bridge Tests (`ProofLib.X86.Testing.Effects.SubroutineCtAllocTests`)

Verifies the 0-TCB x86-64 oracle-coupled `EnvModel.linuxAlloc` constant-time adequacy bridge
(`ProofLib.X86.Effects.SubroutineCtAlloc` and `X86.ReachesEffHistInv`) end-to-end with **zero**
`sorry`, standard axioms only, and exclusive `(cenv.rsp ↦₆₄ cenv.retAddr)` return-slot framing:
1. **Positive Test 1 — Non-fixed `SYS_mmap` (`9`) + moving `SYS_mremap` (`25`, `MREMAP_MAYMOVE`) +
   `SYS_munmap` (`11`) + `ret`:** proves full `SpecsX86.ComputesCT .classicCt .linuxAlloc` (with
   `TotalOnSecrets`) for a 128-byte x86-64 subroutine handling BOTH move-success (reading moved
   secret at `[newBase + 0]` and grown zero page at `[newBase + 4096]`, unmapping `8192`) and
   refusal fallback (`-ENOMEM` / `EFAULT_RET`, reading `[base + 0]`, unmapping `4096`), plus an
   explicit non-vacuity moving-oracle witness constructing a valid `AllocOracle` that genuinely
   relocates `0x400000#64` to `0x500000#64 ≠ 0x400000#64`.
2. **Positive Test 2 — `EnvModel.linuxAlloc` + strictly demonic `SYS_getrandom` (`318`):** proves
   full `SpecsX86.ComputesCT .classicCt .linuxAlloc` for an allocating subroutine that fills 8 bytes
   via strictly demonic `SYS_getrandom`, masks `(s ^^^ rand) ^^^ rand = s`, and unmaps cleanly.
3. **Positive Test 3 — Direct `X86.ReachesEffHistInv` allocating proof:** proves full
   `SpecsX86.ComputesCT .classicCt .linuxAlloc` directly via `X86.ReachesEffHistInv.{step_pure_det_ct,
   step_sys_mmap_anon_rw_zero_at, step_sys_munmap, step_mem_read_ct}`,
   `X86.GroundHoldsAt.fsBase_gsBase_physMem_vaSlotsAt_holdsAt`, and
   `computesCt_linuxAlloc_of_reachesEffHistInv`.
4. **Positive Test 4 — Allocating `ComputesCTDeclass .classicCt .linuxAlloc`:** proves full
   `SpecsX86.ComputesCTDeclass` for a non-fixed `SYS_mmap` + `.branch` cut + `SYS_munmap`
   subroutine via `computesCtDeclass_linuxAlloc_of_single_branch_alloc`.
5. **Negative Test 1 — Secret-dependent `SYS_mmap` size:** proves `HasTraceDivergence` and
   `¬ ComputesCT` under `.classicCt` + `.linuxAlloc`.
6. **Negative Test 2 — Branching on `SYS_getrandom` output:** proves `HasTraceDivergence`,
   `¬ subroutine_ct_with`, and `¬ ComputesCT` under `.classicCt` + `.linuxAlloc` from a **single
   entry state** and **single valid `AllocOracle`**, proving `SYS_getrandom` remains strictly
   demonic.
-/

set_option autoImplicit false

namespace ProofLib.X86.Testing.Effects.SubroutineCtAllocTests

open AsmCore _root_.X86 _root_.X86.Effects SpecsX86
open scoped SpecsX86

/-! ## 1. Shared Constants, x86-64 Instruction Encodings, & Decode Lemmas -/

def testCodeBase : BitVec 64 := 0x100000#64
private def testRsp       : BitVec 64 := 0x200008#64
private def testRetAddr   : BitVec 64 := 0x00000000DEADBEEF#64

-- Instruction byte sequences (verified by `X86.decode` below).
private def bXorRdiRsi      : List (BitVec 8) := [0x48#8, 0x31#8, 0xF7#8]
private def bAddRdiRsi      : List (BitVec 8) := [0x48#8, 0x01#8, 0xF7#8]
private def bMovR8Rdi       : List (BitVec 8) := [0x49#8, 0x89#8, 0xF8#8]
private def bMovR8Rsi       : List (BitVec 8) := [0x49#8, 0x89#8, 0xF0#8]
private def bMovR9Rax       : List (BitVec 8) := [0x49#8, 0x89#8, 0xC1#8]
private def bMovRdiRax      : List (BitVec 8) := [0x48#8, 0x89#8, 0xC7#8]
private def bMovRdiR9       : List (BitVec 8) := [0x4C#8, 0x89#8, 0xCF#8]
private def bMovRaxR8       : List (BitVec 8) := [0x4C#8, 0x89#8, 0xC0#8]
private def bXorEdiEdi      : List (BitVec 8) := [0x31#8, 0xFF#8]
private def bXorEdxEdx      : List (BitVec 8) := [0x31#8, 0xD2#8]
private def bXorEaxEax      : List (BitVec 8) := [0x31#8, 0xC0#8]
private def bXorR9dR9d      : List (BitVec 8) := [0x45#8, 0x31#8, 0xC9#8]
private def bMovEdi0        : List (BitVec 8) := [0xBF#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovR9d0        : List (BitVec 8) := [0x41#8, 0xB9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEsi8        : List (BitVec 8) := [0xBE#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEsi4096     : List (BitVec 8) := [0xBE#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8]
private def bMovEsi8192     : List (BitVec 8) := [0xBE#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8]
private def bMovEdx3        : List (BitVec 8) := [0xBA#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEdx8192     : List (BitVec 8) := [0xBA#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8]
private def bMovR10d22      : List (BitVec 8) := [0x41#8, 0xBA#8, 0x22#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovR10d1       : List (BitVec 8) := [0x41#8, 0xBA#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEax1        : List (BitVec 8) := [0xB8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEax9        : List (BitVec 8) := [0xB8#8, 0x09#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEax11       : List (BitVec 8) := [0xB8#8, 0x0B#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEax25       : List (BitVec 8) := [0xB8#8, 0x19#8, 0x00#8, 0x00#8, 0x00#8]
private def bMovEax318      : List (BitVec 8) := [0xB8#8, 0x3E#8, 0x01#8, 0x00#8, 0x00#8]
private def bSyscall        : List (BitVec 8) := X86.Reaches.syscallBytes
private def bRet            : List (BitVec 8) := [0xC3#8]
private def bStoreRaxR8     : List (BitVec 8) := [0x4C#8, 0x89#8, 0x00#8]
private def bLoadR8R9       : List (BitVec 8) := [0x4D#8, 0x8B#8, 0x01#8]
private def bLoadRaxR9      : List (BitVec 8) := [0x49#8, 0x8B#8, 0x01#8]
private def bLoadRdxR9      : List (BitVec 8) := [0x49#8, 0x8B#8, 0x11#8]
private def bLoadRdxR9_4096 : List (BitVec 8) := [0x49#8, 0x8B#8, 0x91#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8]
private def bXorR8Rdx       : List (BitVec 8) := [0x49#8, 0x31#8, 0xD0#8]
private def bTestRaxRax     : List (BitVec 8) := [0x48#8, 0x85#8, 0xC0#8]
private def bTestR8R8       : List (BitVec 8) := [0x4D#8, 0x85#8, 0xC0#8]
private def bJs35           : List (BitVec 8) := [0x78#8, 0x23#8]
private def bJz19           : List (BitVec 8) := [0x74#8, 0x13#8]
private def bJz6            : List (BitVec 8) := [0x74#8, 0x06#8]
private def bIncRsi         : List (BitVec 8) := [0x48#8, 0xFF#8, 0xC6#8]
private def bShlRsi12       : List (BitVec 8) := [0x48#8, 0xC1#8, 0xE6#8, 0x0C#8]

private theorem dec_xorRdiRsi :
    X86.decode bXorRdiRsi = some (.alu .xor .Q64 (.reg .rdi) (.reg .rsi), 3) := by decide +kernel
private theorem dec_addRdiRsi :
    X86.decode bAddRdiRsi = some (.alu .add .Q64 (.reg .rdi) (.reg .rsi), 3) := by decide +kernel
private theorem dec_movR8Rdi :
    X86.decode bMovR8Rdi = some (.mov .Q64 (.reg .r8) (.reg .rdi), 3) := by decide +kernel
private theorem dec_movR8Rsi :
    X86.decode bMovR8Rsi = some (.mov .Q64 (.reg .r8) (.reg .rsi), 3) := by decide +kernel
private theorem dec_movR9Rax :
    X86.decode bMovR9Rax = some (.mov .Q64 (.reg .r9) (.reg .rax), 3) := by decide +kernel
private theorem dec_movRdiRax :
    X86.decode bMovRdiRax = some (.mov .Q64 (.reg .rdi) (.reg .rax), 3) := by decide +kernel
private theorem dec_movRdiR9 :
    X86.decode bMovRdiR9 = some (.mov .Q64 (.reg .rdi) (.reg .r9), 3) := by decide +kernel
private theorem dec_movRaxR8 :
    X86.decode bMovRaxR8 = some (.mov .Q64 (.reg .rax) (.reg .r8), 3) := by decide +kernel
private theorem dec_xorEdiEdi :
    X86.decode bXorEdiEdi = some (.alu .xor .D32 (.reg .rdi) (.reg .rdi), 2) := by decide +kernel
private theorem dec_xorEdxEdx :
    X86.decode bXorEdxEdx = some (.alu .xor .D32 (.reg .rdx) (.reg .rdx), 2) := by decide +kernel
private theorem dec_xorEaxEax :
    X86.decode bXorEaxEax = some (.alu .xor .D32 (.reg .rax) (.reg .rax), 2) := by decide +kernel
private theorem dec_xorR9dR9d :
    X86.decode bXorR9dR9d = some (.alu .xor .D32 (.reg .r9) (.reg .r9), 3) := by decide +kernel
private theorem dec_movEdi0 :
    X86.decode bMovEdi0 = some (.mov .D32 (.reg .rdi) (.imm 0#64), 5) := by decide +kernel
private theorem dec_movR9d0 :
    X86.decode bMovR9d0 = some (.mov .D32 (.reg .r9) (.imm 0#64), 6) := by decide +kernel
private theorem dec_movEsi8 :
    X86.decode bMovEsi8 = some (.mov .D32 (.reg .rsi) (.imm 8#64), 5) := by decide +kernel
private theorem dec_movEsi4096 :
    X86.decode bMovEsi4096 = some (.mov .D32 (.reg .rsi) (.imm 4096#64), 5) := by decide +kernel
private theorem dec_movEsi8192 :
    X86.decode bMovEsi8192 = some (.mov .D32 (.reg .rsi) (.imm 8192#64), 5) := by decide +kernel
private theorem dec_movEdx3 :
    X86.decode bMovEdx3 = some (.mov .D32 (.reg .rdx) (.imm 3#64), 5) := by decide +kernel
private theorem dec_movEdx8192 :
    X86.decode bMovEdx8192 = some (.mov .D32 (.reg .rdx) (.imm 8192#64), 5) := by decide +kernel
private theorem dec_movR10d22 :
    X86.decode bMovR10d22 = some (.mov .D32 (.reg .r10) (.imm 0x22#64), 6) := by decide +kernel
private theorem dec_movR10d1 :
    X86.decode bMovR10d1 = some (.mov .D32 (.reg .r10) (.imm 1#64), 6) := by decide +kernel
private theorem dec_movEax1 :
    X86.decode bMovEax1 = some (.mov .D32 (.reg .rax) (.imm 1#64), 5) := by decide +kernel
private theorem dec_movEax9 :
    X86.decode bMovEax9 = some (.mov .D32 (.reg .rax) (.imm 9#64), 5) := by decide +kernel
private theorem dec_movEax11 :
    X86.decode bMovEax11 = some (.mov .D32 (.reg .rax) (.imm 11#64), 5) := by decide +kernel
private theorem dec_movEax25 :
    X86.decode bMovEax25 = some (.mov .D32 (.reg .rax) (.imm 25#64), 5) := by decide +kernel
private theorem dec_movEax318 :
    X86.decode bMovEax318 = some (.mov .D32 (.reg .rax) (.imm 318#64), 5) := by decide +kernel
private theorem dec_ret :
    X86.decode bRet = some (.ret 0#16, 1) := by decide +kernel
private theorem dec_storeRaxR8 :
    X86.decode bStoreRaxR8 =
      some (.mov .Q64 (.mem { base := some .rax }) (.reg .r8), 3) := by decide +kernel
private theorem dec_loadR8R9 :
    X86.decode bLoadR8R9 =
      some (.mov .Q64 (.reg .r8) (.mem { base := some .r9 }), 3) := by decide +kernel
private theorem dec_loadRaxR9 :
    X86.decode bLoadRaxR9 =
      some (.mov .Q64 (.reg .rax) (.mem { base := some .r9 }), 3) := by decide +kernel
private theorem dec_loadRdxR9 :
    X86.decode bLoadRdxR9 =
      some (.mov .Q64 (.reg .rdx) (.mem { base := some .r9 }), 3) := by decide +kernel
private theorem dec_loadRdxR9_4096 :
    X86.decode bLoadRdxR9_4096 =
      some (.mov .Q64 (.reg .rdx) (.mem { base := some .r9, disp := 4096#64 }), 7) := by decide +kernel
private theorem dec_xorR8Rdx :
    X86.decode bXorR8Rdx = some (.alu .xor .Q64 (.reg .r8) (.reg .rdx), 3) := by decide +kernel
private theorem dec_testRaxRax :
    X86.decode bTestRaxRax = some (.test .Q64 (.reg .rax) (.reg .rax), 3) := by decide +kernel
private theorem dec_testR8R8 :
    X86.decode bTestR8R8 = some (.test .Q64 (.reg .r8) (.reg .r8), 3) := by decide +kernel
private theorem dec_js35 :
    X86.decode bJs35 = some (.jccRel .s 35#64, 2) := by decide +kernel
private theorem dec_jz19 :
    X86.decode bJz19 = some (.jccRel .e 19#64, 2) := by decide +kernel
private theorem dec_jz6 :
    X86.decode bJz6 = some (.jccRel .e 6#64, 2) := by decide +kernel
private theorem dec_incRsi :
    X86.decode bIncRsi = some (.unary .inc .Q64 (.reg .rsi), 3) := by decide +kernel
private theorem dec_shlRsi12 :
    X86.decode bShlRsi12 = some (.shift .shl .Q64 (.reg .rsi) (.imm 12#8), 4) := by decide +kernel

private theorem pageAlignUp_4096 : AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
private theorem pageAlignUp_8192 : AsmCore.pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide

/-! ### Shared Memory, `FnEncoding`, & `TotalOnSecrets` Helpers -/

/-- Register-pair `FnEncoding`: public `rdi`, secret `rsi`, return value in `rax`, with `rsp`
    anywhere in user VA space disjoint from the 4 KiB test code page `[testCodeBase, +4096)`. -/
def regPairEnc :
    SpecsX86.FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout rsp _ _ :=
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - testCodeBase).toNat < 4096)
  pre _ p s st := ⌜st.readReg64 .rdi = p ∧ st.readReg64 .rsi = s⌝
  post _ _ _ out _ sf := ⌜sf.readReg64 .rax = out⌝

/-- Standard allocating entry invariant: `WellFormedEntry` + ≥ 16 KiB physical RAM + a valid
    4 KiB `mmap` hole. -/
def allocEntryInv (s : X86.State) : Prop :=
  SpecsX86.WellFormedEntry s ∧
  s.os.physMemAvail ≥ 16384 ∧
  ∃ b : BitVec 64, X86.ValidMmapAddr s.mem b 4096

/-- History-indexed allocating entry invariant adding `2 ≤ countFreeVaSlotsAt .gib64 s.mem`. -/
def histEntryInv (s : X86.State) : Prop :=
  allocEntryInv s ∧ 2 ≤ X86.countFreeVaSlotsAt .gib64 s.mem

private theorem allocEntryInv_wf {s : X86.State} (h : allocEntryInv s) :
    SpecsX86.WellFormedEntry s := h.1

private theorem histEntryInv_wf {s : X86.State} (h : histEntryInv s) :
    SpecsX86.WellFormedEntry s := h.1.1

private theorem allocEntryInv_perm_os (s1 s2 : X86.State)
    (hp : s2.mem.perm = s1.mem.perm) (ho : s2.os = s1.os) (h : allocEntryInv s1) :
    allocEntryInv s2 := by
  obtain ⟨⟨hva, hsig, hrl⟩, hphys, ⟨b, hb⟩⟩ := h
  refine ⟨⟨fun a hm => hva a (by rw [← congrFun hp a]; exact hm),
    by simpa only [SpecsX86.SigStateInv, CpuState.sigPending, CpuState.sigMask, ho] using hsig,
    by rw [ho]; exact hrl⟩,
    by rw [ho]; exact hphys,
    ⟨b, (validMmapAddr_congr_perm (fun a => congrFun hp a)).mpr hb⟩⟩

private theorem histEntryInv_perm_os (s1 s2 : X86.State)
    (hp : s2.mem.perm = s1.mem.perm) (ho : s2.os = s1.os) (h : histEntryInv s1) :
    histEntryInv s2 :=
  ⟨allocEntryInv_perm_os s1 s2 hp ho h.1, by rw [X86.countFreeVaSlotsAt_of_perm_eq .gib64 hp]; exact h.2⟩

/-- Concrete RX code + RW return-slot memory for `TotalOnSecrets` and negative witnesses. -/
private def mkRxRspMem (code : List (BitVec 8)) (rsp : BitVec 64) : X86.Memory :=
  ⟨fun a =>
    if h : (a - testCodeBase).toNat < code.length then
      some (some (Perm.rx, {}), code[(a - testCodeBase).toNat]'h)
    else if (a - rsp).toNat < 8 then
      some (some (Perm.rw, {}), 0#8)
    else none⟩

private theorem mkRxRspMem_codeLoaded (code : List (BitVec 8)) (rsp : BitVec 64)
    (hbound : code.length ≤ 4096) :
    SpecsX86.CodeBytesLoaded testCodeBase code (mkRxRspMem code rsp) := by
  intro i hi
  have hsub : ((testCodeBase + BitVec.ofNat 64 i) - testCodeBase).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have : (2 ^ 64 : Nat) > 4096 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : ((testCodeBase + BitVec.ofNat 64 i) - testCodeBase).toNat < code.length := by omega
  have hc : (mkRxRspMem code rsp).cells (testCodeBase + BitVec.ofNat 64 i) =
      some (some (Perm.rx, {}), code[i]'hi) := by
    simp only [mkRxRspMem, hlt, ↓reduceDIte]
    congr 2; simp only [hsub]
  exact ⟨by simp [AsmCore.Mem.perm, hc], by simp [AsmCore.Mem.isLazyFree, hc],
    by simp [AsmCore.Mem.read8, hc]⟩

private theorem mkRxRspMem_userVa (code : List (BitVec 8)) (rsp : BitVec 64)
    (hbound : code.length ≤ 4096) (hrsp : rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat) :
    SpecsX86.UserVaMapped (mkRxRspMem code rsp) := by
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  have hcb : testCodeBase.toNat = 0x100000 := rfl
  intro a hmap
  by_cases hc : (a - testCodeBase).toNat < code.length
  · have ha := a.isLt; rw [BitVec.toNat_sub] at hc; omega
  · by_cases hr : (a - rsp).toNat < 8
    · have ha := a.isLt; have hrb := rsp.isLt; rw [BitVec.toNat_sub] at hr; omega
    · simp only [AsmCore.Mem.perm, mkRxRspMem, hc, hr, ↓reduceDIte, ↓reduceIte] at hmap
      cases hmap

private theorem mkRxRspMem_rsp_rw (code : List (BitVec 8)) (rsp : BitVec 64)
    (hdisj : ∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - testCodeBase).toNat < code.length) :
    ∀ i, i < 8 →
      (mkRxRspMem code rsp).perm (rsp + BitVec.ofNat 64 i) = some Perm.rw ∧
      (mkRxRspMem code rsp).isLazyFree (rsp + BitVec.ofNat 64 i) = false := by
  intro i hi
  have hsub : ((rsp + BitVec.ofNat 64 i) - rsp).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hr : ((rsp + BitVec.ofNat 64 i) - rsp).toNat < 8 := by omega
  have hc : (mkRxRspMem code rsp).cells (rsp + BitVec.ofNat 64 i) =
      some (some (Perm.rw, {}), 0#8) := by
    simp only [mkRxRspMem, hdisj i hi, hr, ↓reduceDIte, ↓reduceIte]
  exact ⟨by simp [AsmCore.Mem.perm, hc], by simp [AsmCore.Mem.isLazyFree, hc]⟩

private theorem mkRxRspMem_validMmapAddr_at (code : List (BitVec 8)) (rsp target : BitVec 64)
    (size : Nat)
    (htarg_min : MMAP_MIN_ADDR ≤ target.toNat) (htarg_pg : target.toNat % PAGE_SIZE = 0)
    (hsize_pos : 0 < size) (hsize_pg : size % PAGE_SIZE = 0)
    (hlim : target.toNat + size ≤ X86_USER_VA_LIMIT.toNat)
    (hdisjCode : ∀ a : BitVec 64, (a - target).toNat < size → ¬ (a - testCodeBase).toNat < code.length)
    (hdisjRsp : ∀ a : BitVec 64, (a - target).toNat < size → ¬ (a - rsp).toNat < 8) :
    X86.ValidMmapAddr (mkRxRspMem code rsp) target size := by
  refine ⟨hsize_pos, hsize_pg, htarg_min, htarg_pg, hlim, ?_⟩
  have haux : ∀ (off rem : Nat), off + rem = size →
      (mkRxRspMem code rsp).canMap (target + BitVec.ofNat 64 off) rem = true := by
    intro off rem; induction rem generalizing off with
    | zero => intro _; rfl
    | succ k ih =>
      intro hsum
      simp only [AsmCore.Mem.canMap, AsmCore.Mem.allPerm, Bool.and_eq_true]
      have hsub : ((target + BitVec.ofNat 64 off) - target).toNat < size := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have hlt64 : size < 2 ^ 64 := by
          have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
          omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hp : (mkRxRspMem code rsp).perm (target + BitVec.ofNat 64 off) = none := by
        simp only [AsmCore.Mem.perm, mkRxRspMem, hdisjCode _ hsub, hdisjRsp _ hsub,
          ↓reduceDIte, ↓reduceIte]
      have hadd : (target + BitVec.ofNat 64 off) + 1#64 = target + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨by rw [hp]; rfl, by rw [hadd]; exact ih (off + 1) (by omega)⟩
  simpa using haux 0 size (Nat.zero_add size)

private theorem mkRxRspMem_validMmapAddr_400000 (code : List (BitVec 8)) (rsp : BitVec 64)
    (hbound : code.length ≤ 4096) (hrsp_hi : rsp.toNat + 8 ≤ 0x300000) :
    X86.ValidMmapAddr (mkRxRspMem code rsp) 0x400000#64 4096 :=
  mkRxRspMem_validMmapAddr_at code rsp 0x400000#64 4096
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun a ha => by
      have ha_lt := a.isLt
      have hcb : testCodeBase.toNat = 0x100000 := rfl
      have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
      rw [BitVec.toNat_sub] at ha ⊢; omega)
    (fun a ha => by
      have ha_lt := a.isLt
      have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
      rw [BitVec.toNat_sub] at ha ⊢; omega)

private theorem mkRxRspMem_validMmapAddr_500000 (code : List (BitVec 8)) (rsp : BitVec 64)
    (hbound : code.length ≤ 4096) (hrsp_hi : rsp.toNat + 8 ≤ 0x300000) :
    X86.ValidMmapAddr (mkRxRspMem code rsp) 0x500000#64 8192 :=
  mkRxRspMem_validMmapAddr_at code rsp 0x500000#64 8192
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun a ha => by
      have ha_lt := a.isLt
      have hcb : testCodeBase.toNat = 0x100000 := rfl
      have ht : (0x500000#64 : BitVec 64).toNat = 0x500000 := rfl
      rw [BitVec.toNat_sub] at ha ⊢; omega)
    (fun a ha => by
      have ha_lt := a.isLt
      have ht : (0x500000#64 : BitVec 64).toNat = 0x500000 := rfl
      rw [BitVec.toNat_sub] at ha ⊢; omega)

private theorem pointsTo64_holds_rwGroundHeap (addr v : BitVec 64) :
    (addr ↦₆₄ v).holds (ofGroundHeap (rwGroundHeap addr (AsmCore.leBytes64 v))) := by
  have h0 := pointsToBytes_holds_of_rw_map addr (AsmCore.leBytes64 v) (by simp [AsmCore.leBytes64])
  have hemp_disj : ∀ h : SpecsX86.Heap, h.Disjoint SpecsX86.Heap.empty := fun _ =>
    ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
     fun _ _ _ _ hh => by rcases hh with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0⟩
  have hemp_union : ∀ h : SpecsX86.Heap, h.union SpecsX86.Heap.empty = h := fun h => by
    cases h with
    | mk p a f =>
      simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
      congr 1
      · funext x; cases p x <;> rfl
      · funext γ; cases a γ <;> rfl
      · funext γ k; cases f γ k <;> rfl
  have hemp : ∀ P : SpecsX86.SepProp, (P ∗ SpecsX86.emp) = P := fun P => by
    apply SpecsX86.SepProp.ext; funext hx; apply propext
    constructor
    · rintro ⟨h1, h2, _, rfl, hp, rfl⟩; rwa [hemp_union]
    · intro hp; exact ⟨hx, SpecsX86.Heap.empty, hemp_disj hx, (hemp_union hx).symm, hp, rfl⟩
  have ha0 : addr + 0#64 = addr := BitVec.add_zero addr
  have ha2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : addr + 3#64 + 1#64 = addr + 4#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : addr + 4#64 + 1#64 = addr + 5#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : addr + 5#64 + 1#64 = addr + 6#64 := by rw [BitVec.add_assoc]; rfl
  have ha7 : addr + 6#64 + 1#64 = addr + 7#64 := by rw [BitVec.add_assoc]; rfl
  have heq : (addr ↦₆₄ v) = (addr ↦ₛ AsmCore.leBytes64 v) := by
    simp only [SpecsX86.pointsTo64, SpecsX86.pointsToBytes, AsmCore.leBytes64,
      ha0, ha2, ha3, ha4, ha5, ha6, ha7, hemp]
  rw [heq]; exact h0

private theorem groundHeap_union_assoc (h1 h2 h3 : AtomSep.GroundHeap) :
    (h1.union h2).union h3 = h1.union (h2.union h3) := by
  apply AtomSep.GroundHeap.ext
  · funext a; simp only [AtomSep.GroundHeap.union]; cases h1.phys a <;> rfl
  · funext γ; simp only [AtomSep.GroundHeap.union]; cases h1.auth γ <;> rfl
  · funext γ k; simp only [AtomSep.GroundHeap.union]; cases h1.frag γ k <;> rfl

private theorem pointsTo64_holds_eq_rwGroundHeap {addr v : BitVec 64} {h : SpecsX86.Heap}
    (hh : (addr ↦₆₄ v).holds h) :
    toGroundHeap h = rwGroundHeap addr (AsmCore.leBytes64 v) := by
  have h1 : ∀ (a : BitVec 64) (bs : List (BitVec 8)) (hx : SpecsX86.Heap),
      bs.length ≤ 2 ^ 64 → (a ↦ₛ bs).holds hx → toGroundHeap hx = rwGroundHeap a bs := by
    intro a bs; induction bs generalizing a with
    | nil =>
      intro hx _ hhx; subst hhx
      apply AtomSep.GroundHeap.ext
      · funext x; simp [toGroundHeap, SpecsX86.Heap.empty, rwGroundHeap]
      · rfl
      · rfl
    | cons b rest ih =>
      intro hx hlen hhx
      rcases hhx with ⟨h1, h2, _, rfl, rfl, h2s⟩
      have hlen' : rest.length ≤ 2 ^ 64 := by simp at hlen; omega
      have h2eq := ih (a + 1#64) h2 hlen' h2s
      rw [toGroundHeap_union, h2eq]
      apply AtomSep.GroundHeap.ext
      · funext x
        simp only [AtomSep.GroundHeap.union, toGroundHeap, SpecsX86.Heap.singleton, rwGroundHeap]
        by_cases hxEq : x = a
        · subst hxEq
          have hlt0 : (x - x).toNat < (b :: rest).length := by simp
          have hz : (x - x).toNat = 0 := by simp
          simp only [beq_self_eq_true, ↓reduceIte, hlt0, ↓reduceDIte, Option.map_some, toGroundCell]
          simp only [hz, List.getElem_cons_zero]
        · have hbeq : (x == a) = false := beq_false_of_ne hxEq
          have hnz : (x - a).toNat ≠ 0 := fun hz => by
            have h0 : x - a = 0#64 := BitVec.eq_of_toNat_eq hz
            apply hxEq
            calc x = (x - a) + a := (BitVec.sub_add_cancel x a).symm
              _ = 0#64 + a := by rw [h0]
              _ = a := BitVec.zero_add a
          have hstep : (x - (a + 1#64)).toNat = (x - a).toNat - 1 := by
            have hsub : x - (a + 1#64) = (x - a) - 1#64 := by bv_omega
            rw [hsub, BitVec.toNat_sub]
            have hpos : 0 < (x - a).toNat := Nat.pos_of_ne_zero hnz
            have hlt2 := (x - a).isLt
            have : (1#64 : BitVec 64).toNat = 1 := rfl
            omega
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_none, List.length_cons]
          by_cases hlt : (x - (a + 1#64)).toNat < rest.length
          · have hlt' : (x - a).toNat < rest.length + 1 := by omega
            simp only [hlt, hlt', ↓reduceDIte]
            have hidx : (x - a).toNat = (x - (a + 1#64)).toNat + 1 := by omega
            simp only [hidx, List.getElem_cons_succ]
          · have hlt' : ¬ (x - a).toNat < rest.length + 1 := by omega
            simp only [hlt, hlt', ↓reduceDIte]
      · funext γ; rfl
      · funext γ k; rfl
  have hemp_disj : ∀ hx : SpecsX86.Heap, hx.Disjoint SpecsX86.Heap.empty := fun _ =>
    ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
     fun _ _ _ _ hhx => by rcases hhx with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0⟩
  have hemp_union : ∀ hx : SpecsX86.Heap, hx.union SpecsX86.Heap.empty = hx := fun hx => by
    cases hx with
    | mk p a f =>
      simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
      congr 1
      · funext x; cases p x <;> rfl
      · funext γ; cases a γ <;> rfl
      · funext γ k; cases f γ k <;> rfl
  have hemp : ∀ P : SpecsX86.SepProp, (P ∗ SpecsX86.emp) = P := fun P => by
    apply SpecsX86.SepProp.ext; funext hx; apply propext
    constructor
    · rintro ⟨h1, h2, _, rfl, hp, rfl⟩; rwa [hemp_union]
    · intro hp; exact ⟨hx, SpecsX86.Heap.empty, hemp_disj hx, (hemp_union hx).symm, hp, rfl⟩
  have ha0 : addr + 0#64 = addr := BitVec.add_zero addr
  have ha2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : addr + 3#64 + 1#64 = addr + 4#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : addr + 4#64 + 1#64 = addr + 5#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : addr + 5#64 + 1#64 = addr + 6#64 := by rw [BitVec.add_assoc]; rfl
  have ha7 : addr + 6#64 + 1#64 = addr + 7#64 := by rw [BitVec.add_assoc]; rfl
  have heq : (addr ↦₆₄ v) = (addr ↦ₛ AsmCore.leBytes64 v) := by
    simp only [SpecsX86.pointsTo64, SpecsX86.pointsToBytes, AsmCore.leBytes64,
      ha0, ha2, ha3, ha4, ha5, ha6, ha7, hemp]
  rw [heq] at hh
  exact h1 addr (AsmCore.leBytes64 v) h (by simp [AsmCore.leBytes64]) hh

private theorem sat_ret_pure_emp {m : X86.Memory} {rsp retAddr : BitVec 64} {P : Prop}
    (hp : P)
    (hmatch : (rwGroundHeap rsp (AsmCore.leBytes64 retAddr)).Matches m) :
    m ⊨ (rsp ↦₆₄ retAddr) ∗ ⌜P⌝ ∗ SpecsX86.emp := by
  have hemp_disj : ∀ hx : SpecsX86.Heap, hx.Disjoint SpecsX86.Heap.empty := fun _ =>
    ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
     fun _ _ _ _ hhx => by rcases hhx with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0⟩
  have hemp_union : ∀ hx : SpecsX86.Heap, hx.union SpecsX86.Heap.empty = hx := fun hx => by
    cases hx with
    | mk p a f =>
      simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
      congr 1
      · funext x; cases p x <;> rfl
      · funext γ; cases a γ <;> rfl
      · funext γ k; cases f γ k <;> rfl
  refine ⟨ofGroundHeap (rwGroundHeap rsp (AsmCore.leBytes64 retAddr)), ?_,
    ofGroundHeap_matches hmatch⟩
  refine ⟨ofGroundHeap (rwGroundHeap rsp (AsmCore.leBytes64 retAddr)), SpecsX86.Heap.empty,
    hemp_disj _, (hemp_union _).symm, pointsTo64_holds_rwGroundHeap rsp retAddr, ?_⟩
  exact ⟨SpecsX86.Heap.empty, SpecsX86.Heap.empty, hemp_disj _, rfl, ⟨rfl, hp⟩, rfl⟩

private theorem mkRxRspMem_hasMmap4096 (code : List (BitVec 8)) (rsp : BitVec 64)
    (hbound : code.length ≤ 4096) (hrsp : rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat) :
    ∃ b : BitVec 64, X86.ValidMmapAddr (mkRxRspMem code rsp) b 4096 := by
  by_cases h1 : rsp.toNat + 8 ≤ 0x400000 ∨ 0x401000 ≤ rsp.toNat
  · refine ⟨0x400000#64, mkRxRspMem_validMmapAddr_at code rsp 0x400000#64 4096
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a ha => by
        have ha_lt := a.isLt; have hcb : testCodeBase.toNat = 0x100000 := rfl
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [BitVec.toNat_sub] at ha ⊢; omega)
      (fun a ha => by
        have ha_lt := a.isLt; have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [BitVec.toNat_sub] at ha ⊢; omega)⟩
  · refine ⟨0x500000#64, mkRxRspMem_validMmapAddr_at code rsp 0x500000#64 4096
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a ha => by
        have ha_lt := a.isLt; have hcb : testCodeBase.toNat = 0x100000 := rfl
        have ht : (0x500000#64 : BitVec 64).toNat = 0x500000 := rfl
        rw [BitVec.toNat_sub] at ha ⊢; omega)
      (fun a ha => by
        have ha_lt := a.isLt; have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
        have ht : (0x500000#64 : BitVec 64).toNat = 0x500000 := rfl
        rw [BitVec.toNat_sub] at ha ⊢; omega)⟩

private theorem mkRxRspMem_vaSlots_anyRsp (code : List (BitVec 8)) (rsp : BitVec 64)
    (hbound : code.length ≤ 4096) (hrsp : rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat) :
    2 ≤ X86.countFreeVaSlotsAt .gib64 (mkRxRspMem code rsp) := by
  have hge := X86.countFreeVaSlotsAt_ge_initSupply_of_window2 .gib64 (m := mkRxRspMem code rsp)
    (stackBaseNat := rsp.toNat) (stackSize := 8) (by decide) (fun a ha hwin => by
      have ha_lt := a.isLt
      have hcb : testCodeBase.toNat = 0x100000 := rfl
      have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
      have hnc : ¬ (a - testCodeBase).toNat < code.length := by rw [BitVec.toNat_sub]; omega
      have hnr : ¬ (a - rsp).toNat < 8 := by rw [BitVec.toNat_sub]; omega
      simp only [AsmCore.Mem.perm, mkRxRspMem, hnc, hnr, ↓reduceDIte, ↓reduceIte])
  have hsup : 2 ≤ X86.x86VaInitSupply .gib64 := by decide
  omega

private theorem regPairEnc_total_inv (code : List (BitVec 8)) (hbound : code.length ≤ 4096)
    {entryInv : X86.State → Prop}
    (hInv_perm_os : ∀ s1 s2 : X86.State,
      s2.mem.perm = s1.mem.perm → s2.os = s1.os → entryInv s1 → entryInv s2)
    (hbase_inv : ∀ rsp : BitVec 64,
      rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat →
      entryInv { mem := mkRxRspMem code rsp, os := { physMemAvail := 65536 } }) :
    regPairEnc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc
      (SpecsX86.CodeBytesLoaded testCodeBase code) testCodeBase entryInv := by
  refine totalOnSecrets_linuxAlloc_of_patchRw_inv hInv_perm_os
    (fun _ _ hc => X86.Effects.patchRwBytesOnlyList_codeBytesLoaded hc)
    (fun _ => (testRsp, ()))
    (fun _ => ⟨by decide, by decide, fun i hi => by
      have hcb : testCodeBase.toNat = 0x100000 := rfl
      have hr : testRsp.toNat = 0x200008 := rfl
      have hadd : (testRsp + BitVec.ofNat 64 i).toNat = 0x200008 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [BitVec.toNat_sub, hadd, hcb]; omega⟩)
    (fun rsp _ _ => mkRxRspMem code rsp)
    (fun _ _ _ => { physMemAvail := 65536 })
    (fun _ _ _ => 0#64) (fun _ _ _ => 0#64)
    (fun cenv _ p s => (((RegFile.empty.set .rsp cenv.rsp).set .rdi p).set .rsi s))
    (fun _ _ _ _ => XmmRegFile.empty)
    (fun _ _ _ => [])
    (fun rsp _ _ _ ⟨hrspVa, hdisj⟩ =>
      ⟨hbase_inv rsp hrspVa,
       mkRxRspMem_codeLoaded code rsp hbound,
       mkRxRspMem_rsp_rw code rsp (fun i hi hlt => hdisj i hi (by omega))⟩)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ hm => by cases hm)
    (fun rsp _ p retAddr mxcsrCtrl s _ ⟨hrspVa, hdisj⟩ _ => by
      refine ⟨SpecsX86.emp, sat_ret_pure_emp
        (by simp [CpuState.readReg64, RegFile.get, RegFile.set]) ?_⟩
      have hrw := mkRxRspMem_rsp_rw code rsp (fun i hi hlt => hdisj i hi (by omega))
      refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
      dsimp only [rwGroundHeap] at hc
      split at hc
      · next hlt =>
        cases hc
        have hi : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
        have ha_eq : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
        have hrw_a := hrw (a - rsp).toNat hi
        rw [ha_eq] at hrw_a
        have hread : (patchRwBytesOnlyList (mkRxRspMem code rsp) [(rsp, AsmCore.leBytes64 retAddr)]).read8 a =
            (AsmCore.leBytes64 retAddr)[(a - rsp).toNat]'hlt := by
          simp only [patchRwBytesOnlyList, List.foldl]
          unfold patchRwBytesOnly AsmCore.Mem.read8
          simp only [hlt, ↓reduceDIte]
          cases hcell : (mkRxRspMem code rsp).cells a with
          | none => simp [AsmCore.Mem.perm, hcell] at hrw_a
          | some cell =>
            rcases cell with ⟨op, b⟩
            cases op with
            | none => simp [AsmCore.Mem.perm, hcell] at hrw_a
            | some pv =>
              rcases pv with ⟨pm, vm⟩
              have hpm : pm = Perm.rw := by
                simp only [AsmCore.Mem.perm, hcell, Option.some.injEq] at hrw_a; exact hrw_a.1
              have hvm : vm.lazyFree = false := by
                simpa only [AsmCore.Mem.isLazyFree, hcell] using hrw_a.2
              subst hpm; simp [hvm]
        exact ⟨hread,
          by simp only [patchRwBytesOnlyList, List.foldl, patchRwBytesOnly_perm]; exact hrw_a.1,
          by simp only [patchRwBytesOnlyList, List.foldl, patchRwBytesOnly_isLazyFree]; exact hrw_a.2⟩
      · cases hc)
    (fun cenv _ p s₁ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨h, ⟨h_ret, h_rest, hd1, rfl, hret_h, ⟨h_pre, h_fr, hd2, rfl, ⟨rfl, _⟩, hfr_h⟩⟩, hm⟩
      refine ⟨R₁, ⟨h_ret.union (SpecsX86.Heap.empty.union h_fr),
        ⟨h_ret, SpecsX86.Heap.empty.union h_fr, hd1, rfl, hret_h,
          ⟨SpecsX86.Heap.empty, h_fr, hd2, rfl,
            ⟨rfl, by simp [CpuState.readReg64, RegFile.get, RegFile.set]⟩, hfr_h⟩⟩, hm⟩⟩)

private theorem regPairEnc_total_alloc (code : List (BitVec 8)) (hbound : code.length ≤ 4096) :
    regPairEnc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc
      (SpecsX86.CodeBytesLoaded testCodeBase code) testCodeBase allocEntryInv :=
  regPairEnc_total_inv code hbound allocEntryInv_perm_os fun rsp hrspVa =>
    ⟨⟨mkRxRspMem_userVa code rsp hbound hrspVa,
      ⟨(by decide : (0#64 &&& ~~~0#64) = 0#64), (by decide : (0#64 &&& ~~~SIGABRT_MASK) = 0#64)⟩,
      ⟨rfl, rfl, rfl⟩⟩,
     by dsimp; omega,
     mkRxRspMem_hasMmap4096 code rsp hbound hrspVa⟩

private theorem regPairEnc_total_hist (code : List (BitVec 8)) (hbound : code.length ≤ 4096) :
    regPairEnc.TotalOnSecrets .classicCt SpecsX86.EnvModel.linuxAlloc
      (SpecsX86.CodeBytesLoaded testCodeBase code) testCodeBase histEntryInv :=
  regPairEnc_total_inv code hbound histEntryInv_perm_os fun rsp hrspVa =>
    ⟨⟨⟨mkRxRspMem_userVa code rsp hbound hrspVa,
       ⟨(by decide : (0#64 &&& ~~~0#64) = 0#64), (by decide : (0#64 &&& ~~~SIGABRT_MASK) = 0#64)⟩,
       ⟨rfl, rfl, rfl⟩⟩,
      by dsimp; omega,
      mkRxRspMem_hasMmap4096 code rsp hbound hrspVa⟩,
     mkRxRspMem_vaSlots_anyRsp code rsp hbound hrspVa⟩

/-! ## 2. Reusable x86-64 `AllocCtExec` Single-Step Combinators & Valid `AllocOracle`s -/

private theorem fetchMem_pureMem_of_slice {base : BitVec 64} {code bs : List (BitVec 8)}
    {m : X86.Memory} {off : Nat} {inst : Instr}
    (hcode : SpecsX86.CodeBytesLoaded base code m)
    (hle : off + bs.length ≤ code.length)
    (hslice : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) :
    X86.Program.pureMem.fetchMem m (base + BitVec.ofNat 64 off) = some (inst, bs.length) := by
  unfold X86.CpuProgram.fetchMem
  dsimp only [X86.Program.pureMem, X86.Program.pureWithSvc, X86.CpuProgram.ofSvc,
    X86.CpuProgram.externAt?, X86.CpuProgram.hookAtOff?]
  have hsl := codeBytesLoaded_slice off bs.length hle hcode
  rw [hslice] at hsl
  exact X86.fetchInst_of_rx_bytes hpos hle15 hdec hsl

private theorem codeBytesLoaded_slice_eq {base : BitVec 64} {code bs : List (BitVec 8)}
    {m : X86.Memory} {off : Nat}
    (hcode : SpecsX86.CodeBytesLoaded base code m)
    (hle : off + bs.length ≤ code.length)
    (hslice : (code.drop off).take bs.length = bs) :
    SpecsX86.CodeBytesLoaded (base + BitVec.ofNat 64 off) bs m := by
  have hsl := codeBytesLoaded_slice off bs.length hle hcode
  rwa [hslice] at hsl

private theorem evalResult_agrees_self (r : EvalResult LinuxOsState LinuxVmMeta) :
    r.Agrees r.state := by
  simp [EvalResult.Agrees, RegFile.agreeExceptMask_refl, RFlags.agreeExcept]

private theorem evalResult_agrees_pure_eq {s s' : X86.State} (h : (EvalResult.pure s).Agrees s') :
    s' = s := by
  simp only [EvalResult.Agrees, EvalResult.pure] at h
  have hr : s'.regs = s.regs := by
    have he : ∀ r : Reg64, s'.regs.get r = s.regs.get r := fun r =>
      (RegFile.agreeExcept_of_agreeExceptMask_zero h.1 r (by cases r <;> decide)).symm
    have hrax := he .rax; have hrcx := he .rcx; have hrdx := he .rdx; have hrbx := he .rbx
    have hrsp := he .rsp; have hrbp := he .rbp; have hrsi := he .rsi; have hrdi := he .rdi
    have hr8  := he .r8;  have hr9  := he .r9;  have hr10 := he .r10; have hr11 := he .r11
    have hr12 := he .r12; have hr13 := he .r13; have hr14 := he .r14; have hr15 := he .r15
    cases hsr : s.regs; cases hs'r : s'.regs
    simp only [hsr, hs'r, RegFile.get] at hrax hrcx hrdx hrbx hrsp hrbp hrsi hrdi hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15
    subst hrax; subst hrcx; subst hrdx; subst hrbx; subst hrsp; subst hrbp; subst hrsi; subst hrdi
    subst hr8; subst hr9; subst hr10; subst hr11; subst hr12; subst hr13; subst hr14; subst hr15
    rfl
  have hf : s'.rflags = s.rflags := by
    have h0 := h.2.2.2.2.2.1
    cases hsf : s.rflags; cases hs'f : s'.rflags
    simp only [RFlags.agreeExcept, RFlagsMask.none, hsf, hs'f] at h0
    rcases h0 with ⟨hcf, hpf, haf, hzf, hsf', hof⟩
    simp_all
  cases s; cases s'
  simp_all

private theorem ctTrace?_append_some_t {t1 t2 c1 c2 : List X86.Effect}
    (h1 : AsmCore.ctTrace? t1 = some c1) (h2 : AsmCore.ctTrace? t2 = some c2) :
    AsmCore.ctTrace? (t1 ++ t2) = some (c1 ++ c2) := by
  induction t1 generalizing c1 with
  | nil => simp [AsmCore.ctTrace?] at h1; cases h1; simpa using h2
  | cons e rest ih =>
    simp only [AsmCore.ctTrace?, List.mapM_cons] at h1 ⊢
    cases he : AsmCore.ctEffect? e with
    | none => simp [he] at h1
    | some ce =>
      simp only [he, bind, Option.bind] at h1 ⊢
      cases hrest : List.mapM AsmCore.ctEffect? rest with
      | none => simp [hrest] at h1
      | some cr =>
        simp only [hrest] at h1
        cases h1
        have hrec := ih (c1 := cr) (by simpa [AsmCore.ctTrace?] using hrest)
        simp only [AsmCore.ctTrace?] at hrec
        rw [List.cons_append, List.mapM_cons, he]
        simp [bind, Option.bind, hrec]

private theorem gh_disjoint_union_left {a b c : AtomSep.GroundHeap}
    (hac : a.Disjoint c) (hbc : b.Disjoint c) : (a.union b).Disjoint c := by
  refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · simp only [AtomSep.GroundHeap.union]
    cases ha : a.phys x with
    | some ca =>
      rcases hac.1 x with h1 | h2 | ⟨b0, hro1, hro2⟩
      · rw [ha] at h1; cases h1
      · exact Or.inr (Or.inl h2)
      · rw [ha] at hro1; exact Or.inr (Or.inr ⟨b0, hro1, hro2⟩)
    | none => exact hbc.1 x
  · simp only [AtomSep.GroundHeap.union]
    cases ha : a.auth γ with
    | some _ =>
      rcases hac.2.1 γ with h1 | h2
      · rw [ha] at h1; cases h1
      · exact Or.inr h2
    | none => exact hbc.2.1 γ
  · simp only [AtomSep.GroundHeap.union]
    cases ha : a.frag γ k with
    | some _ =>
      rcases hac.2.2.1 γ k with h1 | h2
      · rw [ha] at h1; cases h1
      · exact Or.inr h2
    | none => exact hbc.2.2.1 γ k
  · simp only [AtomSep.GroundHeap.union] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases ha : a.auth γ with
      | some ma =>
        rw [ha] at h1; cases h1
        exact hac.2.2.2 γ m k v (Or.inl ⟨ha, h2⟩)
      | none =>
        rw [ha] at h1
        exact hbc.2.2.2 γ m k v (Or.inl ⟨h1, h2⟩)
    · cases ha : a.frag γ k with
      | some va =>
        rw [ha] at h2; cases h2
        exact hac.2.2.2 γ m k v (Or.inr ⟨h1, ha⟩)
      | none =>
        rw [ha] at h2
        exact hbc.2.2.2 γ m k v (Or.inr ⟨h1, h2⟩)

private theorem gh_disjoint_union_right_fst {a b c : AtomSep.GroundHeap}
    (h : a.Disjoint (b.union c)) : a.Disjoint b := by
  refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hh => ?_⟩
  · rcases h.1 x with h1 | h2 | ⟨b0, hro1, hro2⟩
    · exact Or.inl h1
    · simp only [AtomSep.GroundHeap.union] at h2
      cases hb : b.phys x with
      | none => exact Or.inr (Or.inl rfl)
      | some _ => rw [hb] at h2; cases h2
    · simp only [AtomSep.GroundHeap.union] at hro2
      cases hb : b.phys x with
      | none => exact Or.inr (Or.inl rfl)
      | some cb => rw [hb] at hro2; exact Or.inr (Or.inr ⟨b0, hro1, hro2⟩)
  · rcases h.2.1 γ with h1 | h2
    · exact Or.inl h1
    · simp only [AtomSep.GroundHeap.union] at h2
      cases hb : b.auth γ with
      | none => exact Or.inr rfl
      | some _ => rw [hb] at h2; cases h2
  · rcases h.2.2.1 γ k with h1 | h2
    · exact Or.inl h1
    · simp only [AtomSep.GroundHeap.union] at h2
      cases hb : b.frag γ k with
      | none => exact Or.inr rfl
      | some _ => rw [hb] at h2; cases h2
  · rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.2.2.2 γ m k v (Or.inl ⟨h1, by simp [AtomSep.GroundHeap.union, h2]⟩)
    · exact h.2.2.2 γ m k v (Or.inr ⟨by simp [AtomSep.GroundHeap.union, h1], h2⟩)

private theorem gh_disjoint_union_right_snd {a b c : AtomSep.GroundHeap}
    (hbc : b.Disjoint c) (h : a.Disjoint (b.union c)) : a.Disjoint c := by
  refine ⟨fun x => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hh => ?_⟩
  · rcases h.1 x with h1 | h2 | ⟨b0, hro1, hro2⟩
    · exact Or.inl h1
    · simp only [AtomSep.GroundHeap.union] at h2
      cases hb : b.phys x with
      | none => rw [hb] at h2; exact Or.inr (Or.inl h2)
      | some _ => rw [hb] at h2; cases h2
    · simp only [AtomSep.GroundHeap.union] at hro2
      cases hb : b.phys x with
      | none => rw [hb] at hro2; exact Or.inr (Or.inr ⟨b0, hro1, hro2⟩)
      | some cb =>
        rw [hb] at hro2; cases hro2
        rcases hbc.1 x with hb0 | hc0 | ⟨b1, hb1, hc1⟩
        · rw [hb] at hb0; cases hb0
        · exact Or.inr (Or.inl hc0)
        · rw [hb] at hb1; cases hb1; exact Or.inr (Or.inr ⟨b0, hro1, hc1⟩)
  · rcases h.2.1 γ with h1 | h2
    · exact Or.inl h1
    · simp only [AtomSep.GroundHeap.union] at h2
      cases hb : b.auth γ with
      | none => rw [hb] at h2; exact Or.inr h2
      | some _ => rw [hb] at h2; cases h2
  · rcases h.2.2.1 γ k with h1 | h2
    · exact Or.inl h1
    · simp only [AtomSep.GroundHeap.union] at h2
      cases hb : b.frag γ k with
      | none => rw [hb] at h2; exact Or.inr h2
      | some _ => rw [hb] at h2; cases h2
  · rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases hb : b.frag γ k with
      | none => exact h.2.2.2 γ m k v (Or.inl ⟨h1, by simp [AtomSep.GroundHeap.union, hb, h2]⟩)
      | some _ =>
        rcases hbc.2.2.1 γ k with hbn | hcn
        · rw [hb] at hbn; cases hbn
        · rw [hcn] at h2; cases h2
    · cases hb : b.auth γ with
      | none => exact h.2.2.2 γ m k v (Or.inr ⟨by simp [AtomSep.GroundHeap.union, hb, h1], h2⟩)
      | some _ =>
        rcases hbc.2.1 γ with hbn | hcn
        · rw [hb] at hbn; cases hbn
        · rw [hcn] at h1; cases h1

/-- Single-step non-`SYSCALL` instruction in `AllocCtExec` (pure register/ALU/flag/branch ops that
    do not write memory and have `undefGpr = 0#16`, keeping `h_own` and `vm` completely unchanged). -/
private theorem allocStep_pure {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc nextPc : BitVec 64} {vm : AllocVmPub} {ct ctD : List X86.Effect}
    {bs : List (BitVec 8)} {inst : Instr}
    {P Q : X86.State → AtomSep.GroundHeap → Prop}
    (hnsvc : inst ≠ .syscall)
    (hcode_bs : SpecsX86.CodeBytesLoaded pc bs s0.mem)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s h_own, P s h_own → s.status = .Running → s.rip = pc →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = nextPc ∧
      res.state.mem = s.mem ∧
      res.state.os = s.os ∧
      res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧
      (∀ s', res.Agrees s' →
        Q s' h_own ∧
        AsmCore.ctTrace? (.pc pc :: X86.instEffects s s' inst bs.length) = some ctD))
    (hdet : inst.isNondetHw = false := by rfl) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post => pc' = nextPc ∧ vm' = vm ∧ ct' = ct ++ ctD ∧ Q sf h_post) := by
  intro s tr h_own hinv hP
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hinv.rip_eq]
    unfold X86.CpuProgram.fetchMem
    dsimp only [X86.Program.pureMem, X86.Program.pureWithSvc, X86.CpuProgram.ofSvc,
      X86.CpuProgram.externAt?, X86.CpuProgram.hookAtOff?]
    exact X86.fetchInst_of_rx_bytes hpos hle15 hdec (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode_bs)
  have hfetch_a : X86.Program.alloc.fetchMem s.mem s.rip = some (inst, bs.length) := hfetch_s
  have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
    unfold SpecsX86.isAllocSvc; rw [hfetch_a]
    cases inst with
    | syscall => exact absurd rfl hnsvc
    | _ => rfl
  obtain ⟨hrun', hrip', hmem', hos', hfs', hgs', hpost⟩ := heval s h_own hP hinv.running hinv.rip_eq
  have hstep0 : X86.Step X86.Program.alloc s (X86.execInstPure inst bs.length s).state :=
    X86.Step.exec hinv.running hfetch_a hnsvc (Or.inl hdet) (evalResult_agrees_self _)
  refine .step hinv.running ⟨_, hstep0, fun h => by rw [hnotAlloc] at h; cases h⟩ fun s' ⟨hs', _⟩ => ?_
  cases hs' with
  | exec _ hfetch' _ _ hag =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi hl
    subst hi; subst hl
    obtain ⟨hQ, hct_inst⟩ := hpost s' hag
    have hct_step : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctD := by
      unfold X86.stepEffects
      rw [hfetch_s, hinv.rip_eq]
      exact hct_inst
    rcases hag with ⟨_, _, _, _, hagRip, _, _, hagFs, hagGs, hagMem, hagSt, _, hagOs⟩
    have hmem_s' : s'.mem = s.mem := hagMem.trans hmem'
    have hos_s' : s'.os = s.os := hagOs.trans hos'
    have hrun_s' : s'.status = .Running := hagSt.trans hrun'
    have hrip_s' : s'.rip = nextPc := hagRip.trans hrip'
    have hfs_s' : s'.fsBase = s.fsBase := hagFs.trans hfs'
    have hgs_s' : s'.gsBase = s.gsBase := hagGs.trans hgs'
    have hvm_s' : AllocVmPub.ofState s' = vm := by
      unfold AllocVmPub.ofState; rw [hmem_s', hos_s']; exact hinv.vm_eq
    refine .here ⟨nextPc, vm, ct ++ ctD, h_own,
      { running := hrun_s'
        rip_eq := hrip_s'
        vm_eq := hvm_s'
        ct_eq := by
          change AsmCore.ctTrace? (tr ++ X86.stepEffects X86.Program.pureMem s s') = some (ct ++ ctD)
          exact ctTrace?_append_some_t hinv.ct_eq hct_step
        keepsFrozen := hmem_s' ▸ hinv.keepsFrozen
        userVa := hmem_s' ▸ hinv.userVa
        sigInv := hos_s' ▸ hinv.sigInv
        fsBase_eq := hfs_s'.trans hinv.fsBase_eq
        gsBase_eq := hgs_s'.trans hinv.gsBase_eq
        disjoint_fr := hinv.disjoint_fr
        matches_mem := hmem_s' ▸ hinv.matches_mem },
      rfl, rfl, rfl, hQ⟩
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi
    rw [hdet] at hnondet; cases hnondet
  | exec_svc _ hfetch' _ =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; exact absurd hi hnsvc
  | halt_unmapped _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext

private theorem read64_of_leBytes64_slice {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (hb : ∀ (i : Nat) (hi : i < 8),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'(by simpa [AsmCore.leBytes64] using hi)) :
    m.read64 addr = v := by
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [AsmCore.Mem.read64]
  change m.read8 (addr + BitVec.ofNat 64 7) ++ m.read8 (addr + BitVec.ofNat 64 6) ++
    m.read8 (addr + BitVec.ofNat 64 5) ++ m.read8 (addr + BitVec.ofNat 64 4) ++
    m.read8 (addr + BitVec.ofNat 64 3) ++ m.read8 (addr + BitVec.ofNat 64 2) ++
    m.read8 (addr + BitVec.ofNat 64 1) ++ m.read8 (addr + BitVec.ofNat 64 0) = v
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  repeat (first | (congr 1; omega) | split)

private def bv64OfBytes8 : List (BitVec 8) → BitVec 64
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
  | _ => 0#64

private theorem leBytes64_bv64OfBytes8 (bs : List (BitVec 8)) (hlen : bs.length = 8) :
    ∀ (i : Nat) (hi : i < 8),
      bs[i]'(by omega) = (AsmCore.leBytes64 (bv64OfBytes8 bs))[i]'(by simpa [AsmCore.leBytes64] using hi) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  intro i hi
  match i with
  | 0 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | 1 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | 2 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | 3 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | 4 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | 5 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | 6 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | 7 => exact (by simp only [bv64OfBytes8, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]; ext k hk; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 from hk, decide_true, Bool.true_and]; repeat (first | (congr 1; omega) | split))
  | n + 8 => omega

private theorem rwGroundHeap_canRead_read8 {m : X86.Memory} {base : BitVec 64}
    {bs : List (BitVec 8)} {off len : Nat} {h_rest : AtomSep.GroundHeap}
    (hd : (rwGroundHeap base bs).Disjoint h_rest)
    (hm : ((rwGroundHeap base bs).union h_rest).Matches m)
    (hle : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    m.canRead (base + BitVec.ofNat 64 off) len = true ∧
    (∀ (i : Nat) (hi : i < len),
      m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) = bs[off + i]'(by omega)) := by
  have hm_rw : (rwGroundHeap base bs).Matches m := AtomSep.GroundHeap.matches_union_left hd hm
  have hbyte : ∀ j (hj : j < bs.length),
      m.read8 (base + BitVec.ofNat 64 j) = bs[j]'hj ∧
      m.perm (base + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (base + BitVec.ofNat 64 j) = false := by
    intro j hj
    have hsub : ((base + BitVec.ofNat 64 j) - base).toNat = j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : ((base + BitVec.ofNat 64 j) - base).toNat < bs.length := by omega
    have hcell : (rwGroundHeap base bs).phys (base + BitVec.ofNat 64 j) = some (.rw (bs[j]'hj)) := by
      dsimp only [rwGroundHeap]; simp only [hlt, ↓reduceDIte]; congr 2; simp only [hsub]
    exact hm_rw.1 _ _ hcell
  refine ⟨?_, fun i hi => by
    have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]; exact (hbyte (off + i) (by omega)).1⟩
  have haux : ∀ (k r : Nat), k + r ≤ bs.length → m.canRead (base + BitVec.ofNat 64 k) r = true := by
    intro k r; induction r generalizing k with
    | zero => intro _; rfl
    | succ r' ih =>
      intro hkr
      have ⟨_, hp, hlf⟩ := hbyte k (by omega)
      have hmr : m.metaReadable (base + BitVec.ofNat 64 k) = true := by
        unfold AsmCore.Mem.metaReadable
        cases hc : m.cells (base + BitVec.ofNat 64 k) with
        | none => rfl
        | some cell =>
          rcases cell with ⟨op, b⟩
          cases op with
          | none => rfl
          | some pv =>
            rcases pv with ⟨pm, vm⟩
            simp only [AsmCore.Mem.isLazyFree, hc] at hlf
            change !vm.lazyFree = true; simp [hlf]
      have hadd1 : (base + BitVec.ofNat 64 k) + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold AsmCore.Mem.canRead
      simp only [AsmCore.Mem.allPerm, AsmCore.Mem.allMetaReadable, Bool.and_eq_true]
      have hrec := ih (k + 1) (by omega)
      unfold AsmCore.Mem.canRead at hrec
      simp only [Bool.and_eq_true] at hrec
      exact ⟨⟨by rw [hp]; rfl, by rw [hadd1]; exact hrec.1⟩, ⟨hmr, by rw [hadd1]; exact hrec.2⟩⟩
  exact haux off len hle

private theorem rwGroundHeap_canWrite {m : X86.Memory} {base : BitVec 64}
    {bs : List (BitVec 8)} {off len : Nat} {h_rest : AtomSep.GroundHeap}
    (hd : (rwGroundHeap base bs).Disjoint h_rest)
    (hm : ((rwGroundHeap base bs).union h_rest).Matches m)
    (hle : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    m.canWrite (base + BitVec.ofNat 64 off) len = true := by
  have hm_rw : (rwGroundHeap base bs).Matches m := AtomSep.GroundHeap.matches_union_left hd hm
  have haux : ∀ (k r : Nat), k + r ≤ bs.length → m.canWrite (base + BitVec.ofNat 64 k) r = true := by
    intro k r; induction r generalizing k with
    | zero => intro _; rfl
    | succ r' ih =>
      intro hkr
      have hsub : ((base + BitVec.ofNat 64 k) - base).toNat = k := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hlt : ((base + BitVec.ofNat 64 k) - base).toNat < bs.length := by omega
      have hcell : (rwGroundHeap base bs).phys (base + BitVec.ofNat 64 k) =
          some (.rw (bs[k]'(by omega))) := by
        dsimp only [rwGroundHeap]; simp only [hlt, ↓reduceDIte]; congr 2; simp only [hsub]
      have hp := (hm_rw.1 _ _ hcell).2.1
      have hadd1 : (base + BitVec.ofNat 64 k) + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [AsmCore.Mem.canWrite, AsmCore.Mem.allPerm, Bool.and_eq_true]
      exact ⟨by rw [hp]; exact ⟨rfl, rfl⟩, by rw [hadd1]; exact ih (k + 1) (by omega)⟩
  exact haux off len hle

/-- Single-step `ret` (`0xC3`, 1B) in `AllocCtExec` reading `retAddr` from the exclusive
    `rwGroundHeap rsp (leBytes64 retAddr)` return slot. -/
private theorem allocStep_ret {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc rsp retAddr : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P : X86.State → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bRet s0.mem) :
    AllocCtExec oracle s0 h_fr pc vm ct
      (fun s h_own =>
        s.readReg64 .rsp = rsp ∧
        h_own = rwGroundHeap rsp (AsmCore.leBytes64 retAddr) ∧
        P s)
      (fun pc' vm' ct' sf h_post =>
        pc' = retAddr ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc, .memRead rsp 8] ∧
        h_post = rwGroundHeap rsp (AsmCore.leBytes64 retAddr) ∧
        ∃ sPrev, P sPrev ∧
          sf = ((sPrev.writeReg64 .rsp (rsp + 8#64)).setRip retAddr)) := by
  intro s tr h_own hinv ⟨hrsp, hown_eq, hP⟩
  subst hown_eq
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip = some (.ret 0#16, 1) := by
    rw [hinv.rip_eq]
    unfold X86.CpuProgram.fetchMem
    dsimp only [X86.Program.pureMem, X86.Program.pureWithSvc, X86.CpuProgram.ofSvc,
      X86.CpuProgram.externAt?, X86.CpuProgram.hookAtOff?]
    exact X86.fetchInst_of_rx_bytes (by decide) (by decide) dec_ret
      (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hfetch_a : X86.Program.alloc.fetchMem s.mem s.rip = some (.ret 0#16, 1) := hfetch_s
  have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
    simp [SpecsX86.isAllocSvc, hfetch_a]
  have ⟨hcan8, hbytes⟩ := rwGroundHeap_canRead_read8 hinv.disjoint_fr hinv.matches_mem
    (off := 0) (len := 8) (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64])
  have hcan8' : s.mem.canRead rsp 8 = true := by simpa using hcan8
  have hread64 : s.mem.read64 rsp = retAddr :=
    read64_of_leBytes64_slice fun i hi => by simpa using hbytes i hi
  have hrop : X86.readOpSize s.mem .Q64 rsp = some retAddr := by
    simp [X86.readOpSize, hcan8', hread64]
  have hexec : X86.execInstPure (.ret 0#16) 1 s =
      EvalResult.pure ((s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr) := by
    have hzero : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
    have hadd0 : rsp + 8#64 + 0#64 = rsp + 8#64 := BitVec.add_zero _
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [hrsp, hrop, hzero, hadd0]
  have hstep0 : X86.Step X86.Program.alloc s ((s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr) :=
    X86.Step.exec hinv.running hfetch_a (by decide) (Or.inl rfl) (by rw [hexec]; exact evalResult_agrees_self _)
  refine .step hinv.running ⟨_, hstep0, fun h => by rw [hnotAlloc] at h; cases h⟩ fun s' ⟨hs', _⟩ => ?_
  cases hs' with
  | exec _ hfetch' _ _ hag =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi hl
    subst hi; subst hl
    rw [hexec] at hag
    have hs'_eq : s' = (s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr :=
      evalResult_agrees_pure_eq hag
    subst hs'_eq
    have hfetch_pc : X86.Program.pureMem.fetchMem s.mem pc = some (.ret 0#16, 1) := by
      rwa [← hinv.rip_eq]
    have hct_step : AsmCore.ctTrace?
        (X86.stepEffects X86.Program.pureMem s ((s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr)) =
        some [.pc pc, .memRead rsp 8] := by
      unfold X86.stepEffects; rw [hinv.rip_eq, hfetch_pc]
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.memReadEff, hrsp, hcan8', AsmCore.ctTrace?, AsmCore.ctEffect?]
    refine .here ⟨retAddr, vm, ct ++ [.pc pc, .memRead rsp 8],
      rwGroundHeap rsp (AsmCore.leBytes64 retAddr),
      { running := hinv.running
        rip_eq := rfl
        vm_eq := hinv.vm_eq
        ct_eq := by
          change AsmCore.ctTrace? (tr ++ X86.stepEffects X86.Program.pureMem s _) =
            some (ct ++ [.pc pc, .memRead rsp 8])
          exact ctTrace?_append_some_t hinv.ct_eq hct_step
        keepsFrozen := hinv.keepsFrozen
        userVa := hinv.userVa
        sigInv := hinv.sigInv
        fsBase_eq := hinv.fsBase_eq
        gsBase_eq := hinv.gsBase_eq
        disjoint_fr := hinv.disjoint_fr
        matches_mem := hinv.matches_mem },
      rfl, rfl, rfl, rfl, s, hP, rfl⟩
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
  | exec_svc _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | halt_unmapped _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext

/-- Single-step `mov [rax], r8` (`4C 89 00`, 3B) in `AllocCtExec`, updating the first 8 bytes of an
    owned `rwGroundHeap base oldBs` (`oldBs.length ≥ 8`). -/
private theorem allocStep_store64_rax_r8 {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc base : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {oldBs : List (BitVec 8)} {h_rest : AtomSep.GroundHeap} {val : BitVec 64}
    {P : X86.State → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bStoreRaxR8 s0.mem)
    (hlen : 8 ≤ oldBs.length) (h64 : oldBs.length ≤ 2 ^ 64) :
    let newBs := AsmCore.leBytes64 val ++ oldBs.drop 8
    AllocCtExec oracle s0 h_fr pc vm ct
      (fun s h_own =>
        s.readReg64 .rax = base ∧
        s.readReg64 .r8 = val ∧
        (rwGroundHeap base oldBs).Disjoint h_rest ∧
        h_own = (rwGroundHeap base oldBs).union h_rest ∧
        P s)
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + 3#64 ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc, .memWrite base 8] ∧
        (rwGroundHeap base newBs).Disjoint h_rest ∧
        h_post = (rwGroundHeap base newBs).union h_rest ∧
        ∃ sPrev, P sPrev ∧
          X86Regs.ofState sf = X86Regs.ofState sPrev) := by
  intro newBs s tr h_own hinv ⟨hrax, hr8, hd_rest, hown_eq, hP⟩
  subst hown_eq
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip =
      some (.mov .Q64 (.mem { base := some .rax }) (.reg .r8), 3) := by
    rw [hinv.rip_eq]
    unfold X86.CpuProgram.fetchMem
    dsimp only [X86.Program.pureMem, X86.Program.pureWithSvc, X86.CpuProgram.ofSvc,
      X86.CpuProgram.externAt?, X86.CpuProgram.hookAtOff?]
    exact X86.fetchInst_of_rx_bytes (by decide) (by decide) dec_storeRaxR8
      (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hfetch_a : X86.Program.alloc.fetchMem s.mem s.rip =
      some (.mov .Q64 (.mem { base := some .rax }) (.reg .r8), 3) := hfetch_s
  have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
    simp [SpecsX86.isAllocSvc, hfetch_a]
  have hd_old_fr : (rwGroundHeap base oldBs).Disjoint h_fr :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_right_fst (AtomSep.GroundHeap.disjoint_symm hinv.disjoint_fr))
  have hd_rest_fr : h_rest.Disjoint h_fr :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_right_snd hd_rest (AtomSep.GroundHeap.disjoint_symm hinv.disjoint_fr))
  have hd_all : (rwGroundHeap base oldBs).Disjoint (h_rest.union h_fr) :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_left (AtomSep.GroundHeap.disjoint_symm hd_rest)
        (AtomSep.GroundHeap.disjoint_symm hd_old_fr))
  have hm_all : ((rwGroundHeap base oldBs).union (h_rest.union h_fr)).Matches s.mem := by
    rw [← groundHeap_union_assoc]; exact hinv.matches_mem
  have hcw8 : s.mem.canWrite base 8 = true := by
    simpa using rwGroundHeap_canWrite hd_all hm_all (off := 0) (len := 8) (by omega) h64
  have hwop : X86.writeOpSize s.mem .Q64 base val = some (s.mem.write64 base val) := by
    simp [X86.writeOpSize, hcw8]
  have hevalAddr : X86.evalAddr s { base := some .rax } 3 = base := by
    simp [X86.evalAddr, X86.evalEffectiveOffset, hrax]
  have hexec : X86.execInstPure (.mov .Q64 (.mem { base := some .rax }) (.reg .r8)) 3 s =
      EvalResult.pure ((s.setMem (s.mem.write64 base val)).setRip (s.rip + 3#64)) := by
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.readOperand, X86.writeRmOperand,
      X86.CpuState.readRegSize, hr8, hevalAddr, hwop]
  have hw64_eq : s.mem.write64 base val = s.mem.writeBytes base (AsmCore.leBytes64 val) := by
    simp only [AsmCore.Mem.write64, AsmCore.Mem.writeBytes, AsmCore.leBytes64]
    have ha0 : base + 0#64 = base := BitVec.add_zero _
    have ha2 : base + 1#64 + 1#64 = base + 2#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : base + 2#64 + 1#64 = base + 3#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : base + 3#64 + 1#64 = base + 4#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : base + 4#64 + 1#64 = base + 5#64 := by rw [BitVec.add_assoc]; rfl
    have ha6 : base + 5#64 + 1#64 = base + 6#64 := by rw [BitVec.add_assoc]; rfl
    have ha7 : base + 6#64 + 1#64 = base + 7#64 := by rw [BitVec.add_assoc]; rfl
    simp only [ha0, ha2, ha3, ha4, ha5, ha6, ha7]
  have hstep0 : X86.Step X86.Program.alloc s ((s.setMem (s.mem.write64 base val)).setRip (s.rip + 3#64)) :=
    X86.Step.exec hinv.running hfetch_a (by decide) (Or.inl rfl) (by rw [hexec]; exact evalResult_agrees_self _)
  refine .step hinv.running ⟨_, hstep0, fun h => by rw [hnotAlloc] at h; cases h⟩ fun s' ⟨hs', _⟩ => ?_
  cases hs' with
  | exec _ hfetch' _ _ hag =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi hl
    subst hi; subst hl
    rw [hexec] at hag
    have hs'_eq : s' = (s.setMem (s.mem.write64 base val)).setRip (s.rip + 3#64) :=
      evalResult_agrees_pure_eq hag
    subst hs'_eq
    have hsplit : oldBs = oldBs.take 8 ++ oldBs.drop 8 := (List.take_append_drop 8 oldBs).symm
    have hlen_split : (oldBs.take 8).length + (oldBs.drop 8).length ≤ 2 ^ 64 := by
      rw [← List.length_append, ← hsplit]; exact h64
    have ⟨hd_8_drop, hunion_8_drop⟩ := rwGroundHeap_append base (oldBs.take 8) (oldBs.drop 8) hlen_split
    rw [← hsplit] at hunion_8_drop
    have hlen_new_split : (AsmCore.leBytes64 val).length + (oldBs.drop 8).length ≤ 2 ^ 64 := by
      have h8 : (AsmCore.leBytes64 val).length = 8 := rfl
      have ht8 : (oldBs.take 8).length = 8 := List.length_take_of_le hlen
      omega
    have ⟨hd_new_drop, hunion_new_drop⟩ := rwGroundHeap_append base (AsmCore.leBytes64 val) (oldBs.drop 8) hlen_new_split
    have htake_len : (oldBs.take 8).length = 8 := List.length_take_of_le hlen
    have hle_len : (AsmCore.leBytes64 val).length = 8 := rfl
    rw [htake_len] at hd_8_drop hunion_8_drop
    rw [hle_len] at hd_new_drop hunion_new_drop
    have hd_all_split : ((rwGroundHeap base (oldBs.take 8)).union
        (rwGroundHeap (base + 8#64) (oldBs.drop 8))).Disjoint (h_rest.union h_fr) := by
      rw [hunion_8_drop]; exact hd_all
    have hd_8_all : (rwGroundHeap base (oldBs.take 8)).Disjoint (h_rest.union h_fr) :=
      AtomSep.GroundHeap.disjoint_symm
        (gh_disjoint_union_right_fst (AtomSep.GroundHeap.disjoint_symm hd_all_split))
    have hd_drop_all : (rwGroundHeap (base + 8#64) (oldBs.drop 8)).Disjoint (h_rest.union h_fr) :=
      AtomSep.GroundHeap.disjoint_symm
        (gh_disjoint_union_right_snd hd_8_drop (AtomSep.GroundHeap.disjoint_symm hd_all_split))
    have hdrop_all_disj : (rwGroundHeap base (oldBs.take 8)).Disjoint
        ((rwGroundHeap (base + 8#64) (oldBs.drop 8)).union (h_rest.union h_fr)) :=
      AtomSep.GroundHeap.disjoint_symm
        (gh_disjoint_union_left (AtomSep.GroundHeap.disjoint_symm hd_8_drop)
          (AtomSep.GroundHeap.disjoint_symm hd_8_all))
    have hdrop_all_match : ((rwGroundHeap base (oldBs.take 8)).union
        ((rwGroundHeap (base + 8#64) (oldBs.drop 8)).union (h_rest.union h_fr))).Matches s.mem := by
      rw [← groundHeap_union_assoc, hunion_8_drop]; exact hm_all
    have ⟨hd_wb, hm_wb⟩ := rwGroundHeap_writeBytes_matches (newBs := AsmCore.leBytes64 val)
      (by rw [hle_len, htake_len]) (by simp [AsmCore.leBytes64]) hdrop_all_disj hdrop_all_match
    have hd_le_all : (rwGroundHeap base (AsmCore.leBytes64 val)).Disjoint (h_rest.union h_fr) :=
      gh_disjoint_union_right_snd hd_drop_all hd_wb
    have hd_new_all : (rwGroundHeap base newBs).Disjoint (h_rest.union h_fr) := by
      dsimp only [newBs]; rw [← hunion_new_drop]
      exact gh_disjoint_union_left hd_le_all hd_drop_all
    have hd_new_rest : (rwGroundHeap base newBs).Disjoint h_rest :=
      gh_disjoint_union_right_fst hd_new_all
    have hd_new_fr_one : (rwGroundHeap base newBs).Disjoint h_fr :=
      gh_disjoint_union_right_snd hd_rest_fr hd_new_all
    have hd_new_fr : ((rwGroundHeap base newBs).union h_rest).Disjoint h_fr :=
      gh_disjoint_union_left hd_new_fr_one hd_rest_fr
    have hm_post : (((rwGroundHeap base newBs).union h_rest).union h_fr).Matches (s.mem.write64 base val) := by
      rw [hw64_eq]
      have hassoc : ((rwGroundHeap base newBs).union h_rest).union h_fr =
          (rwGroundHeap base (AsmCore.leBytes64 val)).union
            ((rwGroundHeap (base + 8#64) (oldBs.drop 8)).union (h_rest.union h_fr)) := by
        dsimp only [newBs]; rw [← hunion_new_drop, groundHeap_union_assoc, groundHeap_union_assoc]
      rw [hassoc]; exact hm_wb
    have hpres := evalResult_agrees_presVm (inst := .mov .Q64 (.mem { base := some .rax }) (.reg .r8))
      (len := 3) (by rw [hexec]; exact evalResult_agrees_self _)
    have hfetch_pc : X86.Program.pureMem.fetchMem s.mem pc =
        some (.mov .Q64 (.mem { base := some .rax }) (.reg .r8), 3) := by
      rwa [← hinv.rip_eq]
    have hct_step : AsmCore.ctTrace?
        (X86.stepEffects X86.Program.pureMem s ((s.setMem (s.mem.write64 base val)).setRip (s.rip + 3#64))) =
        some [.pc pc, .memWrite base 8] := by
      unfold X86.stepEffects; rw [hinv.rip_eq, hfetch_pc]
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.rmWriteEff, X86.memWriteEff, hevalAddr, hcw8, AsmCore.ctTrace?, AsmCore.ctEffect?]
    refine .here ⟨pc + 3#64, vm, ct ++ [.pc pc, .memWrite base 8],
      (rwGroundHeap base newBs).union h_rest,
      { running := hinv.running
        rip_eq := by change s.rip + 3#64 = pc + 3#64; rw [hinv.rip_eq]
        vm_eq := hpres.1.trans hinv.vm_eq
        ct_eq := by
          change AsmCore.ctTrace? (tr ++ X86.stepEffects X86.Program.pureMem s _) =
            some (ct ++ [.pc pc, .memWrite base 8])
          exact ctTrace?_append_some_t hinv.ct_eq hct_step
        keepsFrozen := fun a hf => by
          obtain ⟨hr1, hp1, hv1⟩ := hinv.keepsFrozen a hf
          have hf2 : (s.mem.perm a).frozen = true := by rw [hp1]; exact hf
          obtain ⟨hr2, hp2, hv2⟩ := hpres.2.1 a hf2
          exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩
        userVa := fun a hm => by
          have hp : ((s.setMem (s.mem.write64 base val)).setRip (s.rip + 3#64)).mem.perm a = s.mem.perm a :=
            congrFun (congrArg AllocVmPub.perm hpres.1) a
          rw [hp] at hm; exact hinv.userVa a hm
        sigInv := hinv.sigInv
        fsBase_eq := hinv.fsBase_eq
        gsBase_eq := hinv.gsBase_eq
        disjoint_fr := hd_new_fr
        matches_mem := hm_post },
      rfl, rfl, rfl, hd_new_rest, rfl, s, hP, rfl⟩
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
  | exec_svc _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | halt_unmapped _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext

/-- Single-step 64-bit load `mov dst, [r9 + disp]` (`4D 8B 01` / `49 8B 11` / `49 8B 91 00 10 00 00`)
    in `AllocCtExec` from an owned `rwGroundHeap base bs` slice (`disp + 8 ≤ bs.length`). -/
private theorem allocStep_load64_r9 {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc base : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {bs : List (BitVec 8)} {h_rest : AtomSep.GroundHeap}
    {bsCode : List (BitVec 8)} {dst : Reg64} {disp : Nat} {val : BitVec 64}
    {P : X86.State → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bsCode s0.mem)
    (hpos : 1 ≤ bsCode.length) (hle15 : bsCode.length ≤ 15)
    (hdec : X86.decode bsCode =
      some (.mov .Q64 (.reg dst) (.mem { base := some .r9, disp := BitVec.ofNat 64 disp }), bsCode.length))
    (hle : disp + 8 ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (hval : ∀ (i : Nat) (hi : i < 8),
      bs[disp + i]'(by omega) = (AsmCore.leBytes64 val)[i]'(by simpa [AsmCore.leBytes64] using hi)) :
    AllocCtExec oracle s0 h_fr pc vm ct
      (fun s h_own =>
        s.readReg64 .r9 = base ∧
        (rwGroundHeap base bs).Disjoint h_rest ∧
        h_own = (rwGroundHeap base bs).union h_rest ∧
        P s)
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + BitVec.ofNat 64 bsCode.length ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc, .memRead (base + BitVec.ofNat 64 disp) 8] ∧
        h_post = (rwGroundHeap base bs).union h_rest ∧
        ∃ sPrev, P sPrev ∧
          sf = ((sPrev.writeReg64 dst val).setRip (pc + BitVec.ofNat 64 bsCode.length))) := by
  intro s tr h_own hinv ⟨hr9, hd_rest, hown_eq, hP⟩
  subst hown_eq
  have hfetch_s : X86.Program.pureMem.fetchMem s.mem s.rip =
      some (.mov .Q64 (.reg dst) (.mem { base := some .r9, disp := BitVec.ofNat 64 disp }), bsCode.length) := by
    rw [hinv.rip_eq]
    unfold X86.CpuProgram.fetchMem
    dsimp only [X86.Program.pureMem, X86.Program.pureWithSvc, X86.CpuProgram.ofSvc,
      X86.CpuProgram.externAt?, X86.CpuProgram.hookAtOff?]
    exact X86.fetchInst_of_rx_bytes hpos hle15 hdec
      (codeBytesLoaded_of_keepsFrozen hinv.keepsFrozen hcode)
  have hfetch_a : X86.Program.alloc.fetchMem s.mem s.rip =
      some (.mov .Q64 (.reg dst) (.mem { base := some .r9, disp := BitVec.ofNat 64 disp }), bsCode.length) := hfetch_s
  have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
    simp [SpecsX86.isAllocSvc, hfetch_a]
  have hd_old_fr : (rwGroundHeap base bs).Disjoint h_fr :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_right_fst (AtomSep.GroundHeap.disjoint_symm hinv.disjoint_fr))
  have hd_all : (rwGroundHeap base bs).Disjoint (h_rest.union h_fr) :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_left (AtomSep.GroundHeap.disjoint_symm hd_rest)
        (AtomSep.GroundHeap.disjoint_symm hd_old_fr))
  have hm_all : ((rwGroundHeap base bs).union (h_rest.union h_fr)).Matches s.mem := by
    rw [← groundHeap_union_assoc]; exact hinv.matches_mem
  have ⟨hcan8, hbytes⟩ := rwGroundHeap_canRead_read8 hd_all hm_all hle h64
  have hread64 : s.mem.read64 (base + BitVec.ofNat 64 disp) = val :=
    read64_of_leBytes64_slice fun i hi => (hbytes i hi).trans (hval i hi)
  have hevalAddr : X86.evalAddr s { base := some .r9, disp := BitVec.ofNat 64 disp } bsCode.length =
      base + BitVec.ofNat 64 disp := by
    simp [X86.evalAddr, X86.evalEffectiveOffset, hr9]
  have hrop : X86.readOpSize s.mem .Q64 (base + BitVec.ofNat 64 disp) = some val := by
    simp [X86.readOpSize, hcan8, hread64]
  have hexec : X86.execInstPure
      (.mov .Q64 (.reg dst) (.mem { base := some .r9, disp := BitVec.ofNat 64 disp })) bsCode.length s =
      EvalResult.pure ((s.writeReg64 dst val).setRip (s.rip + BitVec.ofNat 64 bsCode.length)) := by
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.readOperand, X86.writeRmOperand,
      X86.CpuState.writeRegSize, hevalAddr, hrop]
  have hstep0 : X86.Step X86.Program.alloc s
      ((s.writeReg64 dst val).setRip (s.rip + BitVec.ofNat 64 bsCode.length)) :=
    X86.Step.exec hinv.running hfetch_a (by intro h; cases h) (Or.inl rfl) (by rw [hexec]; exact evalResult_agrees_self _)
  refine .step hinv.running ⟨_, hstep0, fun h => by rw [hnotAlloc] at h; cases h⟩ fun s' ⟨hs', _⟩ => ?_
  cases hs' with
  | exec _ hfetch' _ _ hag =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi hl
    subst hi; subst hl
    rw [hexec] at hag
    have hs'_eq : s' = (s.writeReg64 dst val).setRip (s.rip + BitVec.ofNat 64 bsCode.length) :=
      evalResult_agrees_pure_eq hag
    subst hs'_eq
    have hfetch_pc : X86.Program.pureMem.fetchMem s.mem pc =
        some (.mov .Q64 (.reg dst) (.mem { base := some .r9, disp := BitVec.ofNat 64 disp }), bsCode.length) := by
      rwa [← hinv.rip_eq]
    have hct_step : AsmCore.ctTrace?
        (X86.stepEffects X86.Program.pureMem s
          ((s.writeReg64 dst val).setRip (s.rip + BitVec.ofNat 64 bsCode.length))) =
        some [.pc pc, .memRead (base + BitVec.ofNat 64 disp) 8] := by
      unfold X86.stepEffects; rw [hinv.rip_eq, hfetch_pc]
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.rmWriteEff, hevalAddr, hcan8, AsmCore.ctTrace?, AsmCore.ctEffect?]
    refine .here ⟨pc + BitVec.ofNat 64 bsCode.length, vm,
      ct ++ [.pc pc, .memRead (base + BitVec.ofNat 64 disp) 8],
      (rwGroundHeap base bs).union h_rest,
      { running := hinv.running
        rip_eq := by change s.rip + BitVec.ofNat 64 bsCode.length = _; rw [hinv.rip_eq]
        vm_eq := hinv.vm_eq
        ct_eq := by
          change AsmCore.ctTrace? (tr ++ X86.stepEffects X86.Program.pureMem s _) =
            some (ct ++ [.pc pc, .memRead (base + BitVec.ofNat 64 disp) 8])
          exact ctTrace?_append_some_t hinv.ct_eq hct_step
        keepsFrozen := hinv.keepsFrozen
        userVa := hinv.userVa
        sigInv := hinv.sigInv
        fsBase_eq := hinv.fsBase_eq
        gsBase_eq := hinv.gsBase_eq
        disjoint_fr := hinv.disjoint_fr
        matches_mem := hinv.matches_mem },
      rfl, rfl, rfl, rfl, s, hP, by rw [hinv.rip_eq]⟩
  | exec_nondet _ hfetch' hnondet _ =>
    rw [hfetch_a] at hfetch'; injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
  | exec_svc _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | halt_unmapped _ hfetch' _ => rw [hfetch_a] at hfetch'; cases hfetch'
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext

/-! ### Reusable Valid `AllocOracle` & Moving-`mremap` Oracle Builder -/

private def queryMemOf (q : SpecsX86.AllocQuery) : X86.Memory :=
  ⟨fun a =>
    match q.perm a with
    | some p => some (some (p, { anon := q.isAnon a, lazyFree := false }), 0#8)
    | none => none⟩

private theorem queryMemOf_perm (q : SpecsX86.AllocQuery) (a : BitVec 64) :
    (queryMemOf q).perm a = q.perm a := by
  simp only [queryMemOf, AsmCore.Mem.perm]; cases q.perm a <;> rfl

private theorem queryMemOf_isAnon (q : SpecsX86.AllocQuery) (a : BitVec 64) :
    (queryMemOf q).isAnon a = (if (q.perm a).isSome then q.isAnon a else false) := by
  simp only [queryMemOf, AsmCore.Mem.isAnon]; cases q.perm a <;> rfl

private def queryOsOf (q : SpecsX86.AllocQuery) : LinuxOsState :=
  { physMemAvail := q.physMemAvail
    rlimits := q.rlimits
    totalVm := q.totalVm
    dataVm := q.dataVm
    isStackByte := q.isStackByte }

private def wrapSvcPostTest (sPre sRaw : X86.State) : X86.State :=
  ((X86.wrapSvcState sPre sRaw).writeReg64 .rcx 0#64).writeReg64 .r11 0#64

private def pickMmapAtOutcomeTest (os : LinuxOsState) (base : BitVec 64) (size : Nat)
    (prot : BitVec 64) (reclaimed : Nat := 0) (oldMapped : Nat := 0) (_oldData : Nat := 0) :
    SpecsX86.AllocOutcome :=
  if prot == AsmCore.MMAP_PROT_NONE then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if prot == AsmCore.MMAP_PROT_READ then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
      os.rlimitDataExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
  else if !decide (size ≤ os.physMemAvail + reclaimed) then .oom
  else .ret base

private theorem matches_wrap_ret (sPre : X86.State) (m : X86.Memory) (os : LinuxOsState)
    (v : BitVec 64) :
    (SpecsX86.AllocOutcome.ret v).Matches
      (wrapSvcPostTest sPre (X86.applySyscallResult sPre (SyscallResult.retVal m os v))) := by
  simp [SpecsX86.AllocOutcome.Matches, wrapSvcPostTest, X86.wrapSvcState, X86.applySyscallResult,
    SyscallResult.retVal, CpuState.writeReg64, CpuState.readReg64, CpuState.setRip,
    RegFile.get, RegFile.set]

private theorem matches_wrap_oom (sPre : X86.State) (m : X86.Memory) (os : LinuxOsState) :
    SpecsX86.AllocOutcome.oom.Matches
      (wrapSvcPostTest sPre (X86.applySyscallResult sPre (SyscallResult.oom m os))) := rfl

private theorem matches_wrap_trap (sPre : X86.State) (m : X86.Memory) (os : LinuxOsState)
    (msg : String) :
    SpecsX86.AllocOutcome.trap.Matches
      (wrapSvcPostTest sPre (X86.applySyscallResult sPre (SyscallResult.trap m os msg))) :=
  ⟨msg, rfl⟩

private theorem matches_execMmapAt_test (sPre : X86.State) (m : X86.Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : X86.Memory) (reclaimed oldMapped oldData : Nat) :
    (pickMmapAtOutcomeTest os base size prot reclaimed oldMapped oldData).Matches
      (wrapSvcPostTest sPre (X86.applySyscallResult sPre
        (AsmCore.execMmapAt m os base size prot baseMem reclaimed oldMapped oldData))) := by
  dsimp only [pickMmapAtOutcomeTest, AsmCore.execMmapAt]
  split
  · split
    · exact matches_wrap_ret ..
    · exact matches_wrap_ret ..
  · split
    · split
      · exact matches_wrap_ret ..
      · exact matches_wrap_ret ..
    · split
      · exact matches_wrap_ret ..
      · split
        · exact matches_wrap_oom ..
        · exact matches_wrap_ret ..

private theorem allPerm_of_perm_eq_t {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m₁.allPerm p a n = m₂.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.allPerm, hp a, ih (a + 1#64)]

private theorem countPerm_of_perm_eq_t {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m₁.countPerm p a n = m₂.countPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.countPerm, hp a, ih (a + 1#64)]

private theorem countDataRw_of_perm_eq_t {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (isStk : BitVec 64 → Bool) (a : BitVec 64) (n : Nat) :
    m₁.countDataRw isStk a n = m₂.countDataRw isStk a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.countDataRw, hp a, ih (a + 1#64)]

private theorem validMmapAddr_iff_perm_eq_t {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (base : BitVec 64) (size : Nat) :
    X86.ValidMmapAddr m₁ base size ↔ X86.ValidMmapAddr m₂ base size := by
  unfold X86.ValidMmapAddr AsmCore.ValidMmapAddr AsmCore.Mem.canMap
  rw [allPerm_of_perm_eq_t hp]

/-- Base valid `SpecsX86.AllocOracle` (using `Classical.choose` for non-fixed `mmap`, `-ENOMEM`
    for `mremap`) adapted cleanly from `SpecsX86Tests.linuxAlloc_valid_nonempty`. -/
private noncomputable def baseAllocOracle : SpecsX86.AllocOracle := fun q =>
  if q.nr == __NR_mmap then
    let m := queryMemOf q
    let len := q.a1.toNat
    let prot := q.a2
    let flags := q.a3
    let vaLim := X86_USER_VA_LIMIT.toNat
    if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ) ||
        !AsmCore.mmapFlagsSupported flags ||
        q.a5 != 0#64 then .trap
    else if len == 0 then .ret (-EINVAL)
    else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) then .ret (-ENOMEM)
    else if (flags &&& MAP_FIXED_NOREPLACE) != 0#64 then
      let addr := q.a0
      let size := AsmCore.pageAlignUp len
      if !decide (addr.toNat + size ≤ vaLim) then .ret (-ENOMEM)
      else if addr.toNat % PAGE_SIZE != 0 then .ret (-EINVAL)
      else if addr.toNat < MMAP_MIN_ADDR then
        if !m.canMap addr size then .ret (-EPERM)
        else .trap
      else if !m.canMap addr size then .ret (-EEXIST)
      else pickMmapAtOutcomeTest (queryOsOf q) addr size prot
    else if (flags &&& MAP_FIXED) != 0#64 then
      let addr := q.a0
      let size := AsmCore.pageAlignUp len
      if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
          !decide (addr.toNat + size ≤ vaLim) then .trap
      else if !m.allPerm (fun p => !p.frozen) addr size then .trap
      else
        let oldMapped := m.countPerm (·.mapped) addr size
        let oldData := m.countDataRw q.isStackByte addr size
        let reclaimed := m.countRw addr size
        pickMmapAtOutcomeTest (queryOsOf q) addr size prot reclaimed oldMapped oldData
    else
      let size := AsmCore.pageAlignUp len
      @dite _ (∃ base, X86.ValidMmapAddr m base size) (Classical.propDecidable _)
        (fun h => pickMmapAtOutcomeTest (queryOsOf q) (Classical.choose h) size prot)
        (fun _ => .oom)
  else
    let oldAddr := q.a0
    let oldLen := q.a1.toNat
    let newLen := q.a2.toNat
    let flags := q.a3
    let vaLim := X86_USER_VA_LIMIT.toNat
    if flags != 0#64 && flags != MREMAP_MAYMOVE then .trap
    else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 ||
        !decide (newLen ≤ vaLim) then .ret (-EINVAL)
    else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then .trap
    else .ret (-ENOMEM)

private theorem baseAllocOracle_valid : baseAllocOracle.Valid := by
  intro tr s hrun halloc
  unfold SpecsX86.isAllocSvc at halloc
  cases hf : X86.Program.alloc.fetchMem s.mem s.rip with
  | none => rw [hf] at halloc; cases halloc
  | some p =>
    rcases p with ⟨inst, len⟩
    rw [hf] at halloc
    cases inst with
    | syscall =>
      simp only [Bool.or_eq_true, beq_iff_eq] at halloc
      let sPre := X86.syscallPreState len s
      have hPreMem : sPre.mem = s.mem := rfl
      have hPreOs : sPre.os = s.os := rfl
      have hPreArgs : X86.x86Args sPre = X86.x86Args s := by
        simp [sPre, X86.syscallPreState, X86.x86Args, CpuState.readReg64, CpuState.writeReg64,
          RegFile.get, RegFile.set]
      have hPreRax : sPre.readReg64 .rax = s.readReg64 .rax := rfl
      rcases halloc with hnr | hnr
      · have hdisp : X86.Syscall.alloc sPre = X86.execMmapRel sPre := by
          funext s'; simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hPreRax, hnr]; rfl
        suffices ∃ r, AsmCore.execMmapRel X86.x86Abi (X86.x86Args s) s.mem s.os
              (fun x => X86.applySyscallResult sPre r = X86.applySyscallResult sPre x) ∧
            (baseAllocOracle (SpecsX86.AllocQuery.ofState tr s)).Matches
              (wrapSvcPostTest sPre (X86.applySyscallResult sPre r)) by
          rcases this with ⟨r, hr, hm⟩
          refine ⟨wrapSvcPostTest sPre (X86.applySyscallResult sPre r),
            .exec_svc hrun hf ⟨X86.applySyscallResult sPre r, 0#64, 0#64, ?_, rfl⟩, hm⟩
          change X86.Syscall.alloc sPre _
          rw [hdisp]; simpa only [X86.execMmapRel, X86.liftRel, hPreArgs, hPreMem, hPreOs] using hr
        generalize hq : SpecsX86.AllocQuery.ofState tr s = q
        have hq_nr : q.nr = __NR_mmap := by rw [← hq]; exact hnr
        have hq_a0 : q.a0 = s.readReg64 .rdi := by rw [← hq]; rfl
        have hq_a1 : q.a1 = s.readReg64 .rsi := by rw [← hq]; rfl
        have hq_a2 : q.a2 = s.readReg64 .rdx := by rw [← hq]; rfl
        have hq_a3 : q.a3 = s.readReg64 .r10 := by rw [← hq]; rfl
        have hq_a5 : q.a5 = s.readReg64 .r9 := by
          rw [← hq]; simp only [SpecsX86.AllocQuery.ofState, hnr, beq_self_eq_true, ↓reduceIte]
        have hq_stk : q.isStackByte = s.os.isStackByte := by rw [← hq]; rfl
        have hperm' : ∀ a, (queryMemOf q).perm a = s.mem.perm a := fun a => by
          rw [queryMemOf_perm, ← hq]; rfl
        have hpick_os : ∀ b sz prot rec om od,
            pickMmapAtOutcomeTest (queryOsOf q) b sz prot rec om od =
            pickMmapAtOutcomeTest s.os b sz prot rec om od := fun _ _ _ _ _ _ => by rw [← hq]; rfl
        dsimp only [baseAllocOracle, AsmCore.execMmapRel, X86.x86Args, X86.x86Abi, id]
        rw [ite_eq_left (by simp [hq_nr]), ← hq_a0, ← hq_a1, ← hq_a2, ← hq_a3, ← hq_a5, ← hq_stk]
        by_cases h1 : ((q.a2 != MMAP_PROT_RW && q.a2 != MMAP_PROT_NONE && q.a2 != MMAP_PROT_READ) ||
            !AsmCore.mmapFlagsSupported q.a3 || q.a5 != 0#64) = true
        · simp only [h1, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_trap ..⟩
        · have h1f := Bool.eq_false_iff.mpr h1; simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (q.a1.toNat == 0) = true
          · simp only [h2, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_ret ..⟩
          · have h2f := Bool.eq_false_iff.mpr h2; simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            by_cases h2b : (!decide (q.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
            · simp only [h2b, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_ret ..⟩
            · have h2bf := Bool.eq_false_iff.mpr h2b; simp only [h2bf, Bool.false_eq_true, ↓reduceIte]
              by_cases h3n : ((q.a3 &&& MAP_FIXED_NOREPLACE) != 0#64) = true
              · simp only [h3n, ↓reduceIte]
                by_cases hn2 : (!decide (q.a0.toNat + AsmCore.pageAlignUp q.a1.toNat ≤ X86_USER_VA_LIMIT.toNat)) = true
                · simp only [hn2, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_ret ..⟩
                · have hn2f := Bool.eq_false_iff.mpr hn2; simp only [hn2f, Bool.false_eq_true, ↓reduceIte]
                  by_cases hn1 : (q.a0.toNat % PAGE_SIZE != 0) = true
                  · simp only [hn1, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_ret ..⟩
                  · have hn1f := Bool.eq_false_iff.mpr hn1; simp only [hn1f, Bool.false_eq_true, ↓reduceIte]
                    have hcm : (queryMemOf q).canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat) =
                        s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat) := by
                      simp only [AsmCore.Mem.canMap, allPerm_of_perm_eq_t hperm']
                    rw [hcm]
                    by_cases hn3 : q.a0.toNat < MMAP_MIN_ADDR
                    · simp only [hn3, ↓reduceIte]
                      by_cases hn3b : (!s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat)) = true
                      · simp only [hn3b, ↓reduceIte]; exact ⟨_, Or.inl rfl, matches_wrap_ret ..⟩
                      · have hn3bf := Bool.eq_false_iff.mpr hn3b
                        simp only [hn3bf, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_trap ..⟩
                    · simp only [hn3, ↓reduceIte]
                      by_cases hn4 : (!s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat)) = true
                      · simp only [hn4, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_ret ..⟩
                      · have hn4f := Bool.eq_false_iff.mpr hn4
                        simp only [hn4f, Bool.false_eq_true, ↓reduceIte, hpick_os]
                        exact ⟨_, rfl, matches_execMmapAt_test sPre s.mem s.os _ _ _ _ _ _ _⟩
              · have h3nf := Bool.eq_false_iff.mpr h3n; simp only [h3nf, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : ((q.a3 &&& MAP_FIXED) != 0#64) = true
                · simp only [h3, ↓reduceIte]
                  by_cases h4 : (q.a0.toNat % PAGE_SIZE != 0 || decide (q.a0.toNat < MMAP_MIN_ADDR) ||
                      !decide (q.a0.toNat + AsmCore.pageAlignUp q.a1.toNat ≤ X86_USER_VA_LIMIT.toNat)) = true
                  · simp only [h4, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_trap ..⟩
                  · have h4f := Bool.eq_false_iff.mpr h4; simp only [h4f, Bool.false_eq_true, ↓reduceIte]
                    have hcnt : (queryMemOf q).countRw q.a0 (AsmCore.pageAlignUp q.a1.toNat) =
                        s.mem.countRw q.a0 (AsmCore.pageAlignUp q.a1.toNat) :=
                      countPerm_of_perm_eq_t hperm' _ _ _
                    rw [allPerm_of_perm_eq_t hperm', hcnt, countPerm_of_perm_eq_t hperm',
                        countDataRw_of_perm_eq_t hperm']
                    by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) q.a0
                        (AsmCore.pageAlignUp q.a1.toNat)) = true
                    · simp only [h5, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_trap ..⟩
                    · have h5f := Bool.eq_false_iff.mpr h5
                      simp only [h5f, Bool.false_eq_true, ↓reduceIte, hpick_os]
                      exact ⟨_, rfl, matches_execMmapAt_test sPre s.mem s.os _ _ _ _ _ _ _⟩
                · have h3f := Bool.eq_false_iff.mpr h3; simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                  by_cases hex : ∃ base, X86.ValidMmapAddr (queryMemOf q) base (AsmCore.pageAlignUp q.a1.toNat)
                  · simp only [hex, ↓reduceDIte, hpick_os]
                    have hv := (validMmapAddr_iff_perm_eq_t hperm' _ _).mp (Classical.choose_spec hex)
                    exact ⟨_, Or.inl ⟨Classical.choose hex, hv, rfl⟩,
                      matches_execMmapAt_test sPre s.mem s.os _ _ _ s.mem 0 0 0⟩
                  · simp only [hex, ↓reduceDIte]
                    have hno : ¬ ∃ base, X86.ValidMmapAddr s.mem base (AsmCore.pageAlignUp q.a1.toNat) :=
                      fun ⟨b, hb⟩ => hex ⟨b, (validMmapAddr_iff_perm_eq_t hperm' _ _).mpr hb⟩
                    exact ⟨_, Or.inr ⟨hno, rfl⟩, matches_wrap_oom ..⟩
      · have hdisp : X86.Syscall.alloc sPre = X86.execMremapRel sPre := by
          funext s'; simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hPreRax, hnr]; rfl
        suffices ∃ r, AsmCore.execMremapRel X86.x86Abi (X86.x86Args s) s.mem s.os
              (fun x => X86.applySyscallResult sPre r = X86.applySyscallResult sPre x) ∧
            (baseAllocOracle (SpecsX86.AllocQuery.ofState tr s)).Matches
              (wrapSvcPostTest sPre (X86.applySyscallResult sPre r)) by
          rcases this with ⟨r, hr, hm⟩
          refine ⟨wrapSvcPostTest sPre (X86.applySyscallResult sPre r),
            .exec_svc hrun hf ⟨X86.applySyscallResult sPre r, 0#64, 0#64, ?_, rfl⟩, hm⟩
          change X86.Syscall.alloc sPre _
          rw [hdisp]; simpa only [X86.execMremapRel, X86.liftRel, hPreArgs, hPreMem, hPreOs] using hr
        dsimp only [baseAllocOracle, AsmCore.execMremapRel, X86.x86Args, X86.x86Abi, id,
          SpecsX86.AllocQuery.ofState]
        simp only [hnr, show (__NR_mremap == __NR_mmap) = false by decide, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (s.readReg64 .r10 != 0#64 && s.readReg64 .r10 != MREMAP_MAYMOVE) = true
        · simp only [h1, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_trap ..⟩
        · have h1f := Bool.eq_false_iff.mpr h1; simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : ((s.readReg64 .rdi).toNat % PAGE_SIZE != 0 || (s.readReg64 .rdx).toNat == 0 ||
              !decide ((s.readReg64 .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat)) = true
          · simp only [h2, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_ret ..⟩
          · have h2f := Bool.eq_false_iff.mpr h2; simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : ((s.readReg64 .rsi).toNat == 0 ||
                !decide ((s.readReg64 .rsi).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
            · simp only [h3, ↓reduceIte]; exact ⟨_, rfl, matches_wrap_trap ..⟩
            · have h3f := Bool.eq_false_iff.mpr h3; simp only [h3f, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, Or.inl rfl, matches_wrap_ret ..⟩
    | _ => cases halloc

/-! ### Compact `AllocCtExec` Pure-Instruction Combinators & Calling-Convention Preservation -/

/-- Caller-owned state invariants preserved by caller-saved-only leaf code before `ret`. -/
private def CallerMetaPreserved (s0 s : X86.State) : Prop :=
  s.readReg64 .rsp = s0.readReg64 .rsp ∧
  SpecsX86.CalleeSavedPreserved s0 s ∧
  s.fsBase = s0.fsBase ∧
  s.gsBase = s0.gsBase ∧
  s.rflags.df = s0.rflags.df ∧
  s.mxcsr = s0.mxcsr

private theorem CallerMetaPreserved.refl (s0 : X86.State) : CallerMetaPreserved s0 s0 :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private def isCallerSaved (r : Reg64) : Bool :=
  match r with
  | .rsp | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => false
  | _ => true

private theorem callerMeta_of_writeCallerReg {s0 s : X86.State} {r : Reg64} {v : BitVec 64}
    {newRip : BitVec 64} (hc : CallerMetaPreserved s0 s)
    (hcs : isCallerSaved r = true) :
    CallerMetaPreserved s0 ((s.writeReg64 r v).setRip newRip) := by
  have hkeep : ∀ cr : Reg64, isCallerSaved cr = false →
      ((s.writeReg64 r v).setRip newRip).readReg64 cr = s.readReg64 cr := fun cr hcr => by
    cases r <;> cases cr <;> simp [isCallerSaved] at hcs hcr <;> rfl
  exact ⟨(hkeep .rsp rfl).trans hc.1,
    ⟨(hkeep .rbx rfl).trans hc.2.1.1,
     (hkeep .rbp rfl).trans hc.2.1.2.1,
     (hkeep .r12 rfl).trans hc.2.1.2.2.1,
     (hkeep .r13 rfl).trans hc.2.1.2.2.2.1,
     (hkeep .r14 rfl).trans hc.2.1.2.2.2.2.1,
     (hkeep .r15 rfl).trans hc.2.1.2.2.2.2.2⟩,
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

private theorem callerMeta_of_setCallerReg {s0 s s' : X86.State} {r : Reg64} {v : BitVec 64}
    (hc : CallerMetaPreserved s0 s) (hcs : isCallerSaved r = true)
    (hregs : s'.regs = s.regs.set r v)
    (hfs : s'.fsBase = s.fsBase) (hgs : s'.gsBase = s.gsBase)
    (hdf : s'.rflags.df = s.rflags.df) (hmx : s'.mxcsr = s.mxcsr) :
    CallerMetaPreserved s0 s' := by
  have hkeep : ∀ cr : Reg64, isCallerSaved cr = false → s'.readReg64 cr = s.readReg64 cr := fun cr hcr => by
    simp only [CpuState.readReg64, hregs]
    cases r <;> cases cr <;> simp [isCallerSaved] at hcs hcr <;> rfl
  exact ⟨(hkeep .rsp rfl).trans hc.1,
    ⟨(hkeep .rbx rfl).trans hc.2.1.1,
     (hkeep .rbp rfl).trans hc.2.1.2.1,
     (hkeep .r12 rfl).trans hc.2.1.2.2.1,
     (hkeep .r13 rfl).trans hc.2.1.2.2.2.1,
     (hkeep .r14 rfl).trans hc.2.1.2.2.2.2.1,
     (hkeep .r15 rfl).trans hc.2.1.2.2.2.2.2⟩,
    hfs.trans hc.2.2.1, hgs.trans hc.2.2.2.1, hdf.trans hc.2.2.2.2.1, hmx.trans hc.2.2.2.2.2⟩

private theorem callerMeta_of_sameRegs {s0 s s' : X86.State}
    (hc : CallerMetaPreserved s0 s) (hregs : s'.regs = s.regs)
    (hfs : s'.fsBase = s.fsBase) (hgs : s'.gsBase = s.gsBase)
    (hdf : s'.rflags.df = s.rflags.df) (hmx : s'.mxcsr = s.mxcsr) :
    CallerMetaPreserved s0 s' := by
  have hr : ∀ cr, s'.readReg64 cr = s.readReg64 cr := fun cr => by simp [CpuState.readReg64, hregs]
  exact ⟨(hr .rsp).trans hc.1,
    ⟨(hr .rbx).trans hc.2.1.1, (hr .rbp).trans hc.2.1.2.1, (hr .r12).trans hc.2.1.2.2.1,
     (hr .r13).trans hc.2.1.2.2.2.1, (hr .r14).trans hc.2.1.2.2.2.2.1, (hr .r15).trans hc.2.1.2.2.2.2.2⟩,
    hfs.trans hc.2.2.1, hgs.trans hc.2.2.2.1, hdf.trans hc.2.2.2.2.1, hmx.trans hc.2.2.2.2.2⟩

private theorem callerMeta_of_afterSyscall {s0 s s' : X86.State} {rcx' r11' ret : BitVec 64}
    (hc : CallerMetaPreserved s0 s)
    (hregs : X86Regs.ofState s' = X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' ret)
    (hfs : s'.fsBase = s0.fsBase) (hgs : s'.gsBase = s0.gsBase) :
    CallerMetaPreserved s0 s' := by
  have hr : ∀ r : Reg64, s'.readReg64 r =
      (X86.Reaches.afterSyscallRegs (X86Regs.ofState s) rcx' r11' ret).readReg64 r :=
    fun r => congrArg (fun x : X86Regs => x.regs.get r) hregs
  have hrf : s'.rflags = s.rflags := congrArg X86Regs.rflags hregs
  have hmx : s'.mxcsr = s.mxcsr := congrArg X86Regs.mxcsr hregs
  exact ⟨(hr .rsp).trans hc.1,
    ⟨(hr .rbx).trans hc.2.1.1, (hr .rbp).trans hc.2.1.2.1, (hr .r12).trans hc.2.1.2.2.1,
     (hr .r13).trans hc.2.1.2.2.2.1, (hr .r14).trans hc.2.1.2.2.2.2.1, (hr .r15).trans hc.2.1.2.2.2.2.2⟩,
    hfs, hgs, by rw [hrf]; exact hc.2.2.2.2.1, hmx.trans hc.2.2.2.2.2⟩

private theorem callingConventionPreserved_of_ret {cenv : SpecsX86.CallEnv}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64} {entryInv : X86.State → Prop}
    {s0 sPrev : X86.State}
    (hentry : SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0)
    (hc : CallerMetaPreserved s0 sPrev) :
    SpecsX86.CallingConventionPreserved s0
      ((sPrev.writeReg64 .rsp (cenv.rsp + 8#64)).setRip cenv.retAddr) := by
  have hrsp0 : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
  have hdf0 : s0.rflags.df = false := hentry.1.2.2.2.1
  have hmx0 : (s0.mxcsr &&& mxcsrReservedMask) = 0#32 := hentry.1.2.2.2.2
  refine ⟨?_, ⟨hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2.1, hc.2.1.2.2.2.1, hc.2.1.2.2.2.2.1, hc.2.1.2.2.2.2.2⟩,
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1.trans hdf0, ?_, ?_⟩
  · simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, RegFile.get, RegFile.set]
    exact hrsp0.symm
  · change (sPrev.mxcsr &&& mxcsrCtrlMask) = (s0.mxcsr &&& mxcsrCtrlMask)
    rw [hc.2.2.2.2.2]
  · change (sPrev.mxcsr &&& mxcsrReservedMask) = 0#32
    rw [hc.2.2.2.2.2]; exact hmx0

private theorem regFile_get_set_eq_t (rf : RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by
  cases r <;> rfl

private theorem regFile_get_set_ne_t (rf : RegFile) {r1 r2 : Reg64} (v : BitVec 64) (hne : r1 ≠ r2) :
    (rf.set r1 v).get r2 = rf.get r2 := by
  cases r1 <;> cases r2 <;> simp [RegFile.get, RegFile.set] at hne ⊢

/-- Step `mov dst, src` (64-bit reg-to-reg) in `AllocCtExec`. -/
private theorem allocStep_mov64_reg {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {bs : List (BitVec 8)} {dst src : Reg64}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bs s0.mem)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + BitVec.ofNat 64 bs.length ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc] ∧
        ∃ sPrev, P sPrev h_post ∧
          sf = (sPrev.writeReg64 dst (sPrev.readReg64 src)).setRip (pc + BitVec.ofNat 64 bs.length)) :=
  allocStep_pure (by intro h; cases h) hcode hpos hle15 hdec fun s h_own hP hrun hrip => by
    have hexec : X86.execInstPure (.mov .Q64 (.reg dst) (.reg src)) bs.length s =
        EvalResult.pure ((s.writeReg64 dst (s.readReg64 src)).setRip (pc + BitVec.ofNat 64 bs.length)) := by
      dsimp only [X86.execInstPure, X86.execInstWithSvc]
      simp [X86.readOperand, X86.writeRmOperand,
        X86.CpuState.readRegSize, X86.CpuState.writeRegSize, hrip]
    rw [hexec]
    refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, fun s' hag => ?_⟩
    have hs'_eq := evalResult_agrees_pure_eq hag
    subst hs'_eq
    exact ⟨⟨s, hP, rfl⟩, by
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.rmWriteEff, AsmCore.ctTrace?, AsmCore.ctEffect?]⟩

/-- Step `mov dst32, imm` (32-bit zero-extending immediate load) in `AllocCtExec`. -/
private theorem allocStep_mov32_imm {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 64}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bs s0.mem)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length))
    (himm32 : (imm.setWidth 32).setWidth 64 &&& 0xFFFFFFFF#64 = imm) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + BitVec.ofNat 64 bs.length ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc] ∧
        ∃ sPrev, P sPrev h_post ∧
          sf = (sPrev.writeReg64 dst imm).setRip (pc + BitVec.ofNat 64 bs.length)) :=
  allocStep_pure (by intro h; cases h) hcode hpos hle15 hdec fun s h_own hP hrun hrip => by
    have hexec : X86.execInstPure (.mov .D32 (.reg dst) (.imm imm)) bs.length s =
        EvalResult.pure ((s.writeReg64 dst imm).setRip (pc + BitVec.ofNat 64 bs.length)) := by
      dsimp only [X86.execInstPure, X86.execInstWithSvc]
      simp [X86.readOperand, X86.writeRmOperand,
        X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64,
        X86.CpuState.setRip, X86.opSizeMask, hrip, himm32]
    rw [hexec]
    refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, fun s' hag => ?_⟩
    have hs'_eq := evalResult_agrees_pure_eq hag
    subst hs'_eq
    exact ⟨⟨s, hP, rfl⟩, by
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.rmWriteEff, AsmCore.ctTrace?, AsmCore.ctEffect?]⟩

private theorem regs_eq_of_agrees_undef0 {res : EvalResult LinuxOsState LinuxVmMeta}
    {s' : X86.State} (hu : res.undefGpr = 0#16) (hag : res.Agrees s')
    (hhi : res.undefGprHi32 = 0#16 := by rfl) :
    s'.regs = res.state.regs := by
  have hreg := RegFile.agreeExcept_of_agreeExceptMask_zero (hhi ▸ hag.1)
  have he : ∀ r : Reg64, s'.regs.get r = res.state.regs.get r := fun r =>
    (hreg r (by rw [hu]; cases r <;> decide)).symm
  have hrax := he .rax; have hrcx := he .rcx; have hrdx := he .rdx; have hrbx := he .rbx
  have hrsp := he .rsp; have hrbp := he .rbp; have hrsi := he .rsi; have hrdi := he .rdi
  have hr8  := he .r8;  have hr9  := he .r9;  have hr10 := he .r10; have hr11 := he .r11
  have hr12 := he .r12; have hr13 := he .r13; have hr14 := he .r14; have hr15 := he .r15
  cases hsr : res.state.regs; cases hs'r : s'.regs
  simp only [hsr, hs'r, RegFile.get] at hrax hrcx hrdx hrbx hrsp hrbp hrsi hrdi hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15
  subst hrax; subst hrcx; subst hrdx; subst hrbx; subst hrsp; subst hrbp; subst hrsi; subst hrdi
  subst hr8; subst hr9; subst hr10; subst hr11; subst hr12; subst hr13; subst hr14; subst hr15
  rfl

/-- Step `xor dst, src` (64-bit reg-to-reg, leaving `af` undef while preserving all GPRs, `df`, `mxcsr`, `fsBase`, `gsBase`). -/
private theorem allocStep_xor64_reg {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {bs : List (BitVec 8)} {dst src : Reg64}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bs s0.mem)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .Q64 (.reg dst) (.reg src), bs.length)) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + BitVec.ofNat 64 bs.length ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc] ∧
        ∃ sPrev, P sPrev h_post ∧
          sf.regs = (sPrev.regs.set dst (sPrev.readReg64 dst ^^^ sPrev.readReg64 src)) ∧
          sf.rflags.df = sPrev.rflags.df ∧
          sf.mxcsr = sPrev.mxcsr ∧
          sf.fsBase = sPrev.fsBase ∧
          sf.gsBase = sPrev.gsBase) :=
  allocStep_pure (by intro h; cases h) hcode hpos hle15 hdec fun s h_own hP hrun hrip => by
    have hmask : ∀ x : BitVec 64, x &&& X86.opSizeMask .Q64 = x := fun x => by
      simpa [X86.opSizeMask] using (BitVec.and_allOnes (x := x))
    have hres_eq : X86.execInstPure (.alu .xor .Q64 (.reg dst) (.reg src)) bs.length s =
        { state := (((s.writeReg64 dst (s.readReg64 dst ^^^ s.readReg64 src)).setRFlags
            (X86.computeLogicFlags .Q64 (s.readReg64 dst ^^^ s.readReg64 src) s.rflags.df).1).setRip
            (pc + BitVec.ofNat 64 bs.length)),
          undefFlags := (X86.computeLogicFlags .Q64 (s.readReg64 dst ^^^ s.readReg64 src) s.rflags.df).2 } := by
      dsimp only [X86.execInstPure, X86.execInstWithSvc]
      simp [X86.evalAlu, X86.readRmOperand, X86.readOperand,
        X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, hmask, hrip,
        X86.computeLogicFlags]
    rw [hres_eq]
    refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, fun s' hag => ?_⟩
    have hregs := regs_eq_of_agrees_undef0 rfl hag
    rcases hag with ⟨_, _, _, _, _, hagFlg, hagMx, hagFs, hagGs, _, _, _, _⟩
    have hdf : s'.rflags.df = s.rflags.df := by
      have h0 := hagFlg.2.2.2.2.2.2
      simpa [X86.computeLogicFlags, CpuState.setRFlags, CpuState.setRip] using h0.symm
    exact ⟨⟨s, hP, hregs, hdf, hagMx, hagFs, hagGs⟩, by
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?]⟩

/-- Step `xor dst32, dst32` (32-bit self-XOR zeroing `dst` to `0#64`). -/
private theorem allocStep_xor32_self {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {bs : List (BitVec 8)} {dst : Reg64}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bs s0.mem)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg dst) (.reg dst), bs.length)) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + BitVec.ofNat 64 bs.length ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc] ∧
        ∃ sPrev, P sPrev h_post ∧
          sf.regs = sPrev.regs.set dst 0#64 ∧
          sf.rflags.df = sPrev.rflags.df ∧
          sf.mxcsr = sPrev.mxcsr ∧
          sf.fsBase = sPrev.fsBase ∧
          sf.gsBase = sPrev.gsBase) :=
  allocStep_pure (by intro h; cases h) hcode hpos hle15 hdec fun s h_own hP hrun hrip => by
    have hres_eq : X86.execInstPure (.alu .xor .D32 (.reg dst) (.reg dst)) bs.length s =
        { state := (((s.writeReg64 dst 0#64).setRFlags
            (X86.computeLogicFlags .D32 0#64 s.rflags.df).1).setRip
            (pc + BitVec.ofNat 64 bs.length)),
          undefFlags := (X86.computeLogicFlags .D32 0#64 s.rflags.df).2 } := by
      dsimp only [X86.execInstPure, X86.execInstWithSvc]
      simp [X86.evalAlu, X86.readRmOperand, X86.readOperand,
        X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
        X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86.CpuState.setRip, hrip,
        X86.computeLogicFlags]
    rw [hres_eq]
    refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, fun s' hag => ?_⟩
    have hregs := regs_eq_of_agrees_undef0 rfl hag
    rcases hag with ⟨_, _, _, _, _, hagFlg, hagMx, hagFs, hagGs, _, _, _, _⟩
    have hdf : s'.rflags.df = s.rflags.df := by
      have h0 := hagFlg.2.2.2.2.2.2
      simpa [X86.computeLogicFlags, CpuState.setRFlags, CpuState.setRip] using h0.symm
    exact ⟨⟨s, hP, hregs, hdf, hagMx, hagFs, hagGs⟩, by
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?]⟩

/-- Step `test r, r` (64-bit self-TEST setting `zf = (val == 0#64)` and `sf = val.msb`). -/
private theorem allocStep_test64_self {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {bs : List (BitVec 8)} {r : Reg64}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bs s0.mem)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length)) :
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        pc' = pc + BitVec.ofNat 64 bs.length ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc] ∧
        ∃ sPrev, P sPrev h_post ∧
          sf.regs = sPrev.regs ∧
          sf.rflags.zf = (sPrev.readReg64 r == 0#64) ∧
          sf.rflags.sf = (sPrev.readReg64 r).msb ∧
          sf.rflags.df = sPrev.rflags.df ∧
          sf.mxcsr = sPrev.mxcsr ∧
          sf.fsBase = sPrev.fsBase ∧
          sf.gsBase = sPrev.gsBase) :=
  allocStep_pure (by intro h; cases h) hcode hpos hle15 hdec fun s h_own hP hrun hrip => by
    have hmask : ∀ x : BitVec 64, x &&& X86.opSizeMask .Q64 = x := fun x => by
      simpa [X86.opSizeMask] using (BitVec.and_allOnes (x := x))
    have hres_eq : X86.execInstPure (.test .Q64 (.reg r) (.reg r)) bs.length s =
        { state := ((s.setRFlags
            (X86.computeLogicFlags .Q64 (s.readReg64 r) s.rflags.df).1).setRip
            (pc + BitVec.ofNat 64 bs.length)),
          undefFlags := (X86.computeLogicFlags .Q64 (s.readReg64 r) s.rflags.df).2 } := by
      dsimp only [X86.execInstPure, X86.execInstWithSvc]
      simp [X86.evalTest, X86.readRmOperand, X86.readOperand,
        X86.CpuState.readRegSize, hmask, hrip]
    rw [hres_eq]
    refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, fun s' hag => ?_⟩
    have hregs := regs_eq_of_agrees_undef0 rfl hag
    rcases hag with ⟨_, _, _, _, _, hagFlg, hagMx, hagFs, hagGs, _, _, _, _⟩
    have hzf : s'.rflags.zf = (s.readReg64 r == 0#64) := by
      have h0 := hagFlg.2.2.2.1 (by simp [X86.computeLogicFlags])
      simpa [X86.computeLogicFlags, CpuState.setRFlags, CpuState.setRip, hmask] using h0.symm
    have hsf : s'.rflags.sf = (s.readReg64 r).msb := by
      have h0 := hagFlg.2.2.2.2.1 (by simp [X86.computeLogicFlags])
      simp only [X86.computeLogicFlags, CpuState.setRFlags, CpuState.setRip, hmask, OpSize.bits] at h0
      exact h0.symm.trans (BitVec.msb_eq_getLsbD_last (s.readReg64 r)).symm
    have hdf : s'.rflags.df = s.rflags.df := by
      have h0 := hagFlg.2.2.2.2.2.2
      simpa [X86.computeLogicFlags, CpuState.setRFlags, CpuState.setRip] using h0.symm
    exact ⟨⟨s, hP, hregs, hzf, hsf, hdf, hagMx, hagFs, hagGs⟩, by
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?]⟩

/-- Step `jccRel cc disp` with known public outcome `taken` in `AllocCtExec`. -/
private theorem allocStep_jcc_rel {oracle : SpecsX86.AllocOracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc disp : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {bs : List (BitVec 8)} {cc : X86.CondCode} {taken : Bool}
    {P : X86.State → AtomSep.GroundHeap → Prop}
    (hcode : SpecsX86.CodeBytesLoaded pc bs s0.mem)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length))
    (htaken : ∀ s h_own, P s h_own → X86.evalCond cc s.rflags = taken) :
    let target := if taken then pc + BitVec.ofNat 64 bs.length + disp else pc + BitVec.ofNat 64 bs.length
    AllocCtExec oracle s0 h_fr pc vm ct P
      (fun pc' vm' ct' sf h_post =>
        pc' = target ∧
        vm' = vm ∧
        ct' = ct ++ [.pc pc, .branch taken] ∧
        ∃ sPrev, P sPrev h_post ∧ sf = sPrev.setRip target) :=
  allocStep_pure (by intro h; cases h) hcode hpos hle15 hdec fun s h_own hP hrun hrip => by
    have hc := htaken s h_own hP
    have hexec : X86.execInstPure (.jccRel cc disp) bs.length s =
        EvalResult.pure (s.setRip (if taken then pc + BitVec.ofNat 64 bs.length + disp else pc + BitVec.ofNat 64 bs.length)) := by
      dsimp only [X86.execInstPure, X86.execInstWithSvc]
      simp [hc, hrip]
    rw [hexec]
    refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, fun s' hag => ?_⟩
    have hs'_eq := evalResult_agrees_pure_eq hag
    subst hs'_eq
    exact ⟨⟨s, hP, rfl⟩, by
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
      simp [hc, AsmCore.ctTrace?, AsmCore.ctEffect?]⟩

private theorem mmapAnonReady_of_allocEntryInv {s0 : X86.State} {envPub : SpecsX86.LinuxVmPub}
    (hinv : allocEntryInv s0) (hpub : SpecsX86.LinuxVmPub.ofState s0 = envPub) :
    MmapAnonReady (AllocVmPub.ofLinuxVmPub envPub) 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON := by
  have hvm : AllocVmPub.ofState s0 = AllocVmPub.ofLinuxVmPub envPub := by
    rw [← hpub]; rfl
  have hrlAs : (AllocVmPub.ofLinuxVmPub envPub).rlimits.rlimAs = none := by
    rw [← hvm]; exact hinv.1.2.2.as_unbounded
  have hrlData : (AllocVmPub.ofLinuxVmPub envPub).rlimits.rlimData = none := by
    rw [← hvm]; exact hinv.1.2.2.data_unbounded
  have hphys : (AllocVmPub.ofLinuxVmPub envPub).physMemAvail ≥ 16384 := by
    rw [← hvm]; exact hinv.2.1
  refine ⟨by decide, Or.inl rfl, Or.inl rfl, ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
  · simp [AllocVmPub.rlimitAsExceeded, AllocVmPub.toOs, AsmCore.LinuxOsState.rlimitAsExceeded, hrlAs]
  · simp [AllocVmPub.rlimitDataExceeded, AllocVmPub.toOs, AsmCore.LinuxOsState.rlimitDataExceeded, hrlData]
  · rw [pageAlignUp_4096]; omega
  · obtain ⟨b, hb⟩ := hinv.2.2
    refine ⟨b, ?_⟩
    rw [pageAlignUp_4096]
    exact (validMmapAddr_toMem_iff hvm).mpr hb

private theorem afterMmapAnon_rw_eq {vm0 : AllocVmPub} {base : BitVec 64} {len : Nat}
    (_hlen_pos : 0 < len) (hrlAs : vm0.rlimits.rlimAs = none) (hrlData : vm0.rlimits.rlimData = none)
    (hphys : len ≤ vm0.physMemAvail) :
    vm0.afterMmapAnon base len MMAP_PROT_RW =
      AllocVmPub.ofMemOs (vm0.toMem.mapZero base len)
        (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - len)).setVmAccounting
          (vm0.totalVm + len) (vm0.dataVm + len)).clearStackRange base len) := by
  have has : vm0.toOs.rlimitAsExceeded len = false := by
    simp [AllocVmPub.toOs, AsmCore.LinuxOsState.rlimitAsExceeded, hrlAs]
  have hdata : vm0.toOs.rlimitDataExceeded len = false := by
    simp [AllocVmPub.toOs, AsmCore.LinuxOsState.rlimitDataExceeded, hrlData]
  have hp_ne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hp_ne_r : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
  have hph : (!decide (len ≤ vm0.toOs.physMemAvail + 0)) = false := by
    have : len ≤ vm0.toOs.physMemAvail + 0 := by change len ≤ vm0.physMemAvail + 0; omega
    simp only [this, decide_true, Bool.not_true]
  unfold AllocVmPub.afterMmapAnon AsmCore.execMmapAt
  simp only [hp_ne, hp_ne_r, has, hdata, hph, Nat.sub_zero, Bool.and_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, SyscallResult.retVal]
  rfl

private theorem ofMemOs_toMem_perm (m : X86.Memory) (os : LinuxOsState) (a : BitVec 64) :
    (AllocVmPub.ofMemOs m os).toMem.perm a = m.perm a := by
  simp only [AllocVmPub.toMem, AllocVmPub.ofMemOs, AsmCore.Mem.perm]
  cases m.cells a with
  | none => rfl
  | some c => rcases c with ⟨⟨p, pm⟩ | _, b⟩ <;> rfl

private theorem mkQuery_perm (hist : List X86.Effect) (vm : AllocVmPub)
    (nr a0 a1 a2 a3 a4 a5 a : BitVec 64) :
    (vm.mkQuery hist nr a0 a1 a2 a3 a4 a5).perm a = vm.perm a := rfl

private theorem ofLinuxVmPub_ofState_perm (s : X86.State) (a : BitVec 64) :
    (AllocVmPub.ofLinuxVmPub (SpecsX86.LinuxVmPub.ofState s)).perm a = s.mem.perm a := rfl

private theorem ofLinuxVmPub_ofState_toMem_perm (s : X86.State) (a : BitVec 64) :
    (AllocVmPub.ofLinuxVmPub (SpecsX86.LinuxVmPub.ofState s)).toMem.perm a = s.mem.perm a :=
  ofMemOs_toMem_perm s.mem s.os a

private theorem ofMemOs_toMem_isAnon (m : X86.Memory) (os : LinuxOsState) (a : BitVec 64)
    (hp : (m.perm a).isSome = true) :
    (AllocVmPub.ofMemOs m os).toMem.isAnon a = m.isAnon a := by
  simp only [AllocVmPub.toMem, AllocVmPub.ofMemOs, AsmCore.Mem.isAnon]
  cases h : m.perm a with
  | none => rw [h] at hp; cases hp
  | some p => rfl

private theorem allPerm_notFrozen_of_rw {m : X86.Memory} {base : BitVec 64} {len : Nat}
    (h : m.allPerm (· == some Perm.rw) base len = true) :
    m.allPerm (fun p => !p.frozen) base len = true := by
  induction len generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨by rw [h.1]; decide, ih h.2⟩

private theorem afterMmapAnon_allPerm_rw {vm0 : AllocVmPub} {base : BitVec 64} {len : Nat}
    (hlen_pos : 0 < len) (hlen64 : len ≤ 2 ^ 64)
    (hrlAs : vm0.rlimits.rlimAs = none) (hrlData : vm0.rlimits.rlimData = none)
    (hphys : len ≤ vm0.physMemAvail) (hcm : vm0.toMem.canMap base len = true) :
    (vm0.afterMmapAnon base len MMAP_PROT_RW).toMem.allPerm (· == some Perm.rw) base len = true := by
  rw [afterMmapAnon_rw_eq hlen_pos hrlAs hrlData hphys]
  have haux : ∀ off rem, off + rem = len →
      vm0.toMem.allPerm (·.isNone) (base + BitVec.ofNat 64 off) rem = true →
      (AllocVmPub.ofMemOs (vm0.toMem.mapZero base len)
        (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - len)).setVmAccounting
          (vm0.totalVm + len) (vm0.dataVm + len)).clearStackRange base len)).toMem.allPerm
        (· == some Perm.rw) (base + BitVec.ofNat 64 off) rem = true := by
    intro off rem; induction rem generalizing off with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hsum hall
      simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, Option.isNone_iff_eq_none] at hall
      have hsub : ((base + BitVec.ofNat 64 off) - base).toNat < len := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hcond : (decide (((base + BitVec.ofNat 64 off) - base).toNat < len) &&
          !(vm0.toMem.perm (base + BitVec.ofNat 64 off)).mapped) = true := by
        simp only [hsub, decide_true, hall.1, Option.mapped]; rfl
      have hp_mz : (vm0.toMem.mapZero base len).perm (base + BitVec.ofNat 64 off) = some Perm.rw := by
        unfold AsmCore.Mem.perm AsmCore.Mem.mapZero; dsimp only []; rw [hcond]; rfl
      have hp : (AllocVmPub.ofMemOs (vm0.toMem.mapZero base len)
          (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - len)).setVmAccounting
            (vm0.totalVm + len) (vm0.dataVm + len)).clearStackRange base len)).toMem.perm
          (base + BitVec.ofNat 64 off) = some Perm.rw := by
        rw [ofMemOs_toMem_perm]; exact hp_mz
      have hadd1 : (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [AsmCore.Mem.allPerm, hp, beq_self_eq_true, Bool.true_and, hadd1]
      exact ih (off + 1) (by omega) (by simpa [hadd1] using hall.2)
  simpa using haux 0 len (Nat.zero_add len) (by simpa [AsmCore.Mem.canMap] using hcm)

private theorem afterMmapAnon_allAnon {vm0 : AllocVmPub} {base : BitVec 64} {len : Nat}
    (hlen_pos : 0 < len) (hlen64 : len ≤ 2 ^ 64)
    (hrlAs : vm0.rlimits.rlimAs = none) (hrlData : vm0.rlimits.rlimData = none)
    (hphys : len ≤ vm0.physMemAvail) (hcm : vm0.toMem.canMap base len = true) :
    (vm0.afterMmapAnon base len MMAP_PROT_RW).toMem.allAnon base len = true := by
  rw [afterMmapAnon_rw_eq hlen_pos hrlAs hrlData hphys]
  have haux : ∀ off rem, off + rem = len →
      vm0.toMem.allPerm (·.isNone) (base + BitVec.ofNat 64 off) rem = true →
      (AllocVmPub.ofMemOs (vm0.toMem.mapZero base len)
        (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - len)).setVmAccounting
          (vm0.totalVm + len) (vm0.dataVm + len)).clearStackRange base len)).toMem.allAnon
        (base + BitVec.ofNat 64 off) rem = true := by
    intro off rem; induction rem generalizing off with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hsum hall
      simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, Option.isNone_iff_eq_none] at hall
      have hsub : ((base + BitVec.ofNat 64 off) - base).toNat < len := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hcond : (decide (((base + BitVec.ofNat 64 off) - base).toNat < len) &&
          !(vm0.toMem.perm (base + BitVec.ofNat 64 off)).mapped) = true := by
        simp only [hsub, decide_true, hall.1, Option.mapped]; rfl
      have hp_mz : (vm0.toMem.mapZero base len).perm (base + BitVec.ofNat 64 off) = some Perm.rw := by
        unfold AsmCore.Mem.perm AsmCore.Mem.mapZero; dsimp only []; rw [hcond]; rfl
      have ha_mz : (vm0.toMem.mapZero base len).isAnon (base + BitVec.ofNat 64 off) = true := by
        unfold AsmCore.Mem.isAnon AsmCore.Mem.mapZero; dsimp only []; rw [hcond]; rfl
      have ha : (AllocVmPub.ofMemOs (vm0.toMem.mapZero base len)
          (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - len)).setVmAccounting
            (vm0.totalVm + len) (vm0.dataVm + len)).clearStackRange base len)).toMem.isAnon
          (base + BitVec.ofNat 64 off) = true := by
        rw [ofMemOs_toMem_isAnon _ _ _ (by rw [hp_mz]; rfl)]; exact ha_mz
      have hadd1 : (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [AsmCore.Mem.allAnon, ha, Bool.true_and, hadd1]
      exact ih (off + 1) (by omega) (by simpa [hadd1] using hall.2)
  simpa using haux 0 len (Nat.zero_add len) (by simpa [AsmCore.Mem.canMap] using hcm)

private theorem mremapMaymoveReady_after_mmap {vm0 : AllocVmPub} {base : BitVec 64}
    (hrlAs : vm0.rlimits.rlimAs = none) (hrlData : vm0.rlimits.rlimData = none)
    (hphys : vm0.physMemAvail ≥ 16384)
    (hvalid : X86.ValidMmapAddr vm0.toMem base 4096) :
    MremapMaymoveReady (vm0.afterMmapAnon base 4096 MMAP_PROT_RW) base 4096#64 8192#64 := by
  have heq := afterMmapAnon_rw_eq (vm0 := vm0) (base := base) (len := 4096)
    (by decide) hrlAs hrlData (by omega)
  have hphys1 : (vm0.afterMmapAnon base 4096 MMAP_PROT_RW).physMemAvail = vm0.physMemAvail - 4096 := by
    rw [heq]; rfl
  have hrlAs1 : (vm0.afterMmapAnon base 4096 MMAP_PROT_RW).rlimits.rlimAs = none := by
    rw [heq]; exact hrlAs
  have hrlData1 : (vm0.afterMmapAnon base 4096 MMAP_PROT_RW).rlimits.rlimData = none := by
    rw [heq]; exact hrlData
  refine ⟨hvalid.2.2.2.1, by decide, by decide, by decide, by decide, ?_, ?_, ?_, fun _ => ⟨?_, fun _ => ?_⟩, ?_⟩
  · rw [pageAlignUp_4096]; exact hvalid.2.2.2.2.1
  · rw [pageAlignUp_4096]
    exact afterMmapAnon_allPerm_rw (by decide) (by decide) hrlAs hrlData (by omega) hvalid.2.2.2.2.2
  · rw [pageAlignUp_4096]
    exact afterMmapAnon_allAnon (by decide) (by decide) hrlAs hrlData (by omega) hvalid.2.2.2.2.2
  · simp [AllocVmPub.rlimitAsExceeded, AllocVmPub.toOs, AsmCore.LinuxOsState.rlimitAsExceeded, hrlAs1]
  · simp [AllocVmPub.rlimitDataExceeded, AllocVmPub.toOs, AsmCore.LinuxOsState.rlimitDataExceeded, hrlData1]
  · rw [pageAlignUp_4096, pageAlignUp_8192, hphys1]; omega

private theorem afterMmap_allNotFrozen {vm0 : AllocVmPub} {base : BitVec 64} {len : Nat}
    (hlen_pos : 0 < len) (hlen64 : len ≤ 2 ^ 64)
    (hrlAs : vm0.rlimits.rlimAs = none) (hrlData : vm0.rlimits.rlimData = none)
    (hphys : len ≤ vm0.physMemAvail) (hcm : vm0.toMem.canMap base len = true) :
    (vm0.afterMmapAnon base len MMAP_PROT_RW).toMem.allPerm (fun p => !p.frozen) base len = true :=
  allPerm_notFrozen_of_rw (afterMmapAnon_allPerm_rw hlen_pos hlen64 hrlAs hrlData hphys hcm)

private theorem afterMremapMove_allNotFrozen {vm : AllocVmPub} {oldBase newBase : BitVec 64}
    {oldLen newLen : Nat} (hlen64 : newLen ≤ 2 ^ 64)
    (hcm : (vm.toMem.unmapNonFrozen oldBase oldLen).canMap newBase newLen = true) :
    (vm.afterMremapMove oldBase oldLen newBase newLen).toMem.allPerm (fun p => !p.frozen) newBase newLen = true := by
  have haux : ∀ off rem, off + rem = newLen →
      (vm.toMem.unmapNonFrozen oldBase oldLen).allPerm (·.isNone) (newBase + BitVec.ofNat 64 off) rem = true →
      (vm.afterMremapMove oldBase oldLen newBase newLen).toMem.allPerm
        (fun p => !p.frozen) (newBase + BitVec.ofNat 64 off) rem = true := by
    intro off rem; induction rem generalizing off with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hsum hall
      simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, Option.isNone_iff_eq_none] at hall
      have hsub : ((newBase + BitVec.ofNat 64 off) - newBase).toNat < newLen := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hnf : (vm.toMem.perm (newBase + BitVec.ofNat 64 off)).frozen = false := by
        have hun := hall.1
        cases hf : (vm.toMem.perm (newBase + BitVec.ofNat 64 off)).frozen with
        | false => rfl
        | true =>
          have hkeep : (vm.toMem.unmapNonFrozen oldBase oldLen).perm (newBase + BitVec.ofNat 64 off) =
              vm.toMem.perm (newBase + BitVec.ofNat 64 off) := by
            unfold AsmCore.Mem.perm AsmCore.Mem.unmapNonFrozen
            dsimp only []
            simp only [hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hkeep] at hun; rw [hun] at hf; cases hf
      have hp_rr : (vm.toMem.remapRw oldBase oldLen newBase newLen).perm (newBase + BitVec.ofNat 64 off) =
          some Perm.rw := by
        unfold AsmCore.Mem.perm AsmCore.Mem.remapRw
        dsimp only []
        simp only [hnf, Bool.false_eq_true, ↓reduceIte, hsub]
      have hp : (vm.afterMremapMove oldBase oldLen newBase newLen).toMem.perm
          (newBase + BitVec.ofNat 64 off) = some Perm.rw := by
        unfold AllocVmPub.afterMremapMove
        rw [ofMemOs_toMem_perm]; exact hp_rr
      have hadd1 : (newBase + BitVec.ofNat 64 off) + 1#64 = newBase + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [AsmCore.Mem.allPerm, hp, Bool.and_eq_true, hadd1]
      exact ⟨by decide, ih (off + 1) (by omega) (by simpa [hadd1] using hall.2)⟩
  simpa using haux 0 newLen (Nat.zero_add newLen) (by simpa [AsmCore.Mem.canMap] using hcm)

private theorem rwGroundHeap_cover {base : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hlen : bs.length = len) :
    ∀ a, (a - base).toNat < len →
      (rwGroundHeap base bs).phys a ≠ none ∧ ∀ b, (rwGroundHeap base bs).phys a ≠ some (.ro b) := by
  intro a ha
  have hlt : (a - base).toNat < bs.length := by omega
  simp only [rwGroundHeap, hlt, ↓reduceDIte]
  exact ⟨Option.some_ne_none _, fun _ h => by injection h with h'; cases h'⟩

private theorem validMmapAddr_msb_false {m : X86.Memory} {base : BitVec 64} {size : Nat}
    (hv : X86.ValidMmapAddr m base size) : base.msb = false := by
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  have hlt : base.toNat < 2 ^ 63 := by have := hv.2.2.2.2.1; omega
  rw [BitVec.msb_eq_decide]
  exact decide_eq_false (by omega)

private theorem gh_disjoint_empty_right (h : AtomSep.GroundHeap) : h.Disjoint AtomSep.GroundHeap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hv => by rcases hv with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'⟩

private theorem gh_union_empty_right (h : AtomSep.GroundHeap) : h.union AtomSep.GroundHeap.empty = h := by
  cases h with
  | mk phys auth frag =>
    simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]
    congr 1
    · funext a; cases phys a <;> rfl
    · funext γ; cases auth γ <;> rfl
    · funext γ k; cases frag γ k <;> rfl

private theorem allocConseq {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P P' : X86.State → AtomSep.GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc vm ct P Q)
    (hpre : ∀ s h, P' s h → P s h)
    (hpost : ∀ pc' vm' ct' sf h, Q pc' vm' ct' sf h → Q' pc' vm' ct' sf h) :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P' Q' :=
  h1.conseq (fun s _ h _ hp => hpre s h hp) (fun pc' vm' ct' sf _ h _ hq => hpost pc' vm' ct' sf h hq)

private theorem allocConseqInv {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List X86.Effect}
    {P P' : X86.State → AtomSep.GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc vm ct P Q)
    (hpre : ∀ s h, P' s h → P s h)
    (hpost : ∀ pc' vm' ct' sf tr' h,
      AllocVmFrameInv s0 h_fr pc' vm' ct' sf tr' h → Q pc' vm' ct' sf h → Q' pc' vm' ct' sf h) :
    AllocCtExecFor envM oracle s0 h_fr pc vm ct P' Q' :=
  h1.conseq (fun s _ h _ hp => hpre s h hp) hpost

private theorem allocBind {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc1 pc2 : BitVec 64} {vm1 vm2 : AllocVmPub} {ct1 ct2 : List X86.Effect}
    {P1 P2 : X86.State → AtomSep.GroundHeap → Prop}
    {Q1 Q2 : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc1 vm1 ct1 P1 Q1)
    (h2 : AllocCtExecFor envM oracle s0 h_fr pc2 vm2 ct2 P2 Q2)
    (hmid : ∀ pc' vm' ct' sf h_post,
      Q1 pc' vm' ct' sf h_post → pc' = pc2 ∧ vm' = vm2 ∧ ct' = ct2 ∧ P2 sf h_post) :
    AllocCtExecFor envM oracle s0 h_fr pc1 vm1 ct1 P1 Q2 :=
  AllocCtExecFor.bind_fixed (allocConseq h1 (fun _ _ h => h) hmid) h2

private theorem allocBindInv {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {s0 : X86.State} {h_fr : AtomSep.GroundHeap}
    {pc1 pc2 : BitVec 64} {vm1 vm2 : AllocVmPub} {ct1 ct2 : List X86.Effect}
    {P1 P2 : X86.State → AtomSep.GroundHeap → Prop}
    {Q1 Q2 : BitVec 64 → AllocVmPub → List X86.Effect → X86.State → AtomSep.GroundHeap → Prop}
    (h1 : AllocCtExecFor envM oracle s0 h_fr pc1 vm1 ct1 P1 Q1)
    (h2 : AllocCtExecFor envM oracle s0 h_fr pc2 vm2 ct2 P2 Q2)
    (hmid : ∀ pc' vm' ct' sf tr' h_post,
      AllocVmFrameInv s0 h_fr pc' vm' ct' sf tr' h_post →
      Q1 pc' vm' ct' sf h_post → pc' = pc2 ∧ vm' = vm2 ∧ ct' = ct2 ∧ P2 sf h_post) :
    AllocCtExecFor envM oracle s0 h_fr pc1 vm1 ct1 P1 Q2 :=
  AllocCtExecFor.bind_fixed (allocConseqInv h1 (fun _ _ h => h) hmid) h2

/-! ## 3. Positive Test 1: Non-Fixed `SYS_mmap` + Moving `SYS_mremap` + `SYS_munmap` (`ComputesCT` + Moving-Oracle Witness) -/

/-- 128-byte x86-64 allocating subroutine computing `p ^^^ s` via non-fixed `SYS_mmap(4096)`,
    moving `SYS_mremap(4096 → 8192, MREMAP_MAYMOVE)` (handling BOTH relocation success and
    `-ENOMEM`/`EFAULT_RET` refusal), and `SYS_munmap`. -/
def mmapMremapBytes : List (BitVec 8) :=
  bXorRdiRsi ++ bMovR8Rdi ++ bXorEdiEdi ++ bMovEsi4096 ++ bMovEdx3 ++ bMovR10d22 ++
  bXorR9dR9d ++ bMovEax9 ++ bSyscall ++ bMovR9Rax ++ bStoreRaxR8 ++ bMovRdiRax ++
  bMovEsi4096 ++ bMovEdx8192 ++ bMovR10d1 ++ bMovEax25 ++ bSyscall ++ bTestRaxRax ++ bJs35 ++
  -- Move-success path (off 71..105, 35 bytes):
  bMovR9Rax ++ bLoadR8R9 ++ bLoadRdxR9_4096 ++ bXorR8Rdx ++ bMovRdiR9 ++
  bMovEsi8192 ++ bMovEax11 ++ bSyscall ++ bMovRaxR8 ++ bRet ++
  -- Refusal fallback path (off 106..127, 22 bytes):
  bLoadR8R9 ++ bMovRdiR9 ++ bMovEsi4096 ++ bMovEax11 ++ bSyscall ++ bMovRaxR8 ++ bRet

private theorem mmapMremapBytes_len : mmapMremapBytes.length = 128 := by decide +kernel

/-- Public constant-time trace emitted by `mmapMremapBytes` as a pure function of `(oracle, cenv, envPub)`. -/
noncomputable def mmapMremapTrace
    (oracle : SpecsX86.AllocOracle) (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) :
    List X86.Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ctPre : List X86.Effect :=
    [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
     .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64),
     .pc (testCodeBase + 24#64), .pc (testCodeBase + 27#64)]
  let base := allocMmapBase oracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let ct1 : List X86.Effect :=
    ctPre ++
    [.pc (testCodeBase + 32#64),
     .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
     .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite base 8,
     .pc (testCodeBase + 40#64), .pc (testCodeBase + 43#64), .pc (testCodeBase + 48#64),
     .pc (testCodeBase + 53#64), .pc (testCodeBase + 59#64)]
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  let mret := allocMremapRet oracle vm1 ct1 base 4096#64 8192#64
  let ct2 : List X86.Effect :=
    ct1 ++
    [.pc (testCodeBase + 64#64),
     .svcObs __NR_mremap [base, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, mret],
     .pc (testCodeBase + 66#64),
     .pc (testCodeBase + 69#64), .branch mret.msb]
  if mret.msb then
    ct2 ++
    [.pc (testCodeBase + 106#64), .memRead base 8,
     .pc (testCodeBase + 109#64), .pc (testCodeBase + 112#64), .pc (testCodeBase + 117#64),
     .pc (testCodeBase + 122#64), .svcObs __NR_munmap [base, 4096#64, 0#64],
     .pc (testCodeBase + 124#64), .pc (testCodeBase + 127#64), .memRead cenv.rsp 8]
  else
    ct2 ++
    [.pc (testCodeBase + 71#64),
     .pc (testCodeBase + 74#64), .memRead mret 8,
     .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8,
     .pc (testCodeBase + 84#64), .pc (testCodeBase + 87#64), .pc (testCodeBase + 90#64),
     .pc (testCodeBase + 95#64),
     .pc (testCodeBase + 100#64), .svcObs __NR_munmap [mret, 8192#64, 0#64],
     .pc (testCodeBase + 102#64), .pc (testCodeBase + 105#64), .memRead cenv.rsp 8]

/-- End-to-end inhabited `SpecsX86.ComputesCT .classicCt EnvModel.linuxAlloc` for `mmapMremapBytes`
    exercising non-fixed `SYS_mmap`, moving `SYS_mremap` (both relocation and refusal), and `SYS_munmap`. -/
theorem mmapMremapMunmap_computesCt :
    SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.linuxAlloc
      (SpecsX86.CodeBytesLoaded testCodeBase mmapMremapBytes) testCodeBase
      (fun p s => p ^^^ s) regPairEnc .sysv allocEntryInv := by
  refine computesCt_linuxAlloc_of_allocCtExec _ testCodeBase (fun p s => p ^^^ s) regPairEnc .sysv
    (fun _ h => allocEntryInv_wf h)
    (regPairEnc_total_alloc mmapMremapBytes (by rw [mmapMremapBytes_len]; omega))
    (fun oracle cenv envPub _ _ => mmapMremapTrace oracle cenv envPub) ?_
  intro oracle horacle cenv envPub _ p _ s R s0 h_ret h_pre h_fr
    hentry hpub hret_h hpre_h hfr_h hd_rp hd_rp_fr hm_all
  have hcode0 : SpecsX86.CodeBytesLoaded testCodeBase mmapMremapBytes s0.mem := hentry.2.2.2.2
  have hpre_eq : h_pre = SpecsX86.Heap.empty ∧ s0.readReg64 .rdi = p ∧ s0.readReg64 .rsi = s := hpre_h
  obtain ⟨rfl, hrdi0, hrsi0⟩ := hpre_eq
  have hret_g : toGroundHeap h_ret = rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr) :=
    pointsTo64_holds_eq_rwGroundHeap hret_h
  have hown0_eq : (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty) =
      rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr) := by
    rw [hret_g]; apply AtomSep.GroundHeap.ext
    · funext a; simp only [AtomSep.GroundHeap.union, toGroundHeap, SpecsX86.Heap.empty]
      cases (rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)).phys a <;> rfl
    · funext γ; rfl
    · funext γ k; rfl
  let hRetG := rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hslice : ∀ (off : Nat) (bs : List (BitVec 8)),
      off + bs.length ≤ mmapMremapBytes.length →
      (mmapMremapBytes.drop off).take bs.length = bs →
      SpecsX86.CodeBytesLoaded (testCodeBase + BitVec.ofNat 64 off) bs s0.mem :=
    fun off bs hle hs => codeBytesLoaded_slice_eq hcode0 hle hs
  have hrsp0 : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
  -- Step 1: off 0 (xor rdi, rsi; 3B)
  have s1 := allocStep_xor64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 0#64) (vm := vm0) (ct := [])
    (P := fun st h_own => st = s0 ∧ h_own = hRetG)
    (hslice 0 bXorRdiRsi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorRdiRsi
  -- Step 2: off 3 (mov r8, rdi; 3B)
  have s2 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 3#64) (vm := vm0) (ct := [.pc (testCodeBase + 0#64)])
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .rdi = p ^^^ s)
    (hslice 3 bMovR8Rdi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR8Rdi
  -- Step 3: off 6 (xor edi, edi; 2B)
  have s3 := allocStep_xor32_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 6#64) (vm := vm0) (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64)])
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s)
    (hslice 6 bXorEdiEdi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorEdiEdi
  -- Step 4: off 8 (mov esi, 4096; 5B)
  have s4 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 8#64) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64)])
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
      st.readReg64 .rdi = 0#64)
    (hslice 8 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
  -- Step 5: off 13 (mov edx, 3; 5B)
  have s5 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 13#64) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
      .pc (testCodeBase + 8#64)])
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
      st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64)
    (hslice 13 bMovEdx3 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEdx3 (by decide)
  -- Step 6: off 18 (mov r10d, 0x22; 6B)
  have s6 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 18#64) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
      .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64)])
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
      st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW)
    (hslice 18 bMovR10d22 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR10d22 (by decide)
  -- Step 7: off 24 (xor r9d, r9d; 3B)
  have s7 := allocStep_xor32_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 24#64) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
      .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64)])
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
      st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW ∧
      st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON)
    (hslice 24 bXorR9dR9d (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorR9dR9d
  -- Step 8: off 27 (mov eax, 9; 5B)
  have s8 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 27#64) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
      .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64),
      .pc (testCodeBase + 24#64)])
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
      st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW ∧
      st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ st.readReg64 .r9 = 0#64)
    (hslice 27 bMovEax9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax9 (by decide)
  -- Compose prefix steps 1..8 up to off 32 (SYS_mmap):
  let ctPre : List X86.Effect :=
    [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
     .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64),
     .pc (testCodeBase + 24#64), .pc (testCodeBase + 27#64)]
  have hPre : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
      (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 32#64 ∧ vm' = vm0 ∧ ct' = ctPre ∧
        h_post = hRetG ∧ CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = p ^^^ s ∧
        sf.readReg64 .rdi = 0#64 ∧ sf.readReg64 .rsi = 4096#64 ∧ sf.readReg64 .rdx = MMAP_PROT_RW ∧
        sf.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ sf.readReg64 .r9 = 0#64 ∧
        sf.readReg64 .rax = __NR_mmap) := by
    have h1 : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
        (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
        (fun pc' vm' ct' sf h_post =>
          pc' = testCodeBase + 3#64 ∧ vm' = vm0 ∧ ct' = [.pc (testCodeBase + 0#64)] ∧
          h_post = hRetG ∧ CallerMetaPreserved s0 sf ∧ sf.readReg64 .rdi = p ^^^ s) := by
      have s1' : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
          (fun st h_own => st = s0 ∧ h_own = hRetG)
          (fun pc' vm' ct' sf h_post =>
            pc' = testCodeBase + BitVec.ofNat 64 bXorRdiRsi.length ∧ vm' = vm0 ∧
            ct' = [] ++ [.pc testCodeBase] ∧
            ∃ sPrev, (sPrev = s0 ∧ h_post = hRetG) ∧
              sf.regs = sPrev.regs.set .rdi (sPrev.readReg64 .rdi ^^^ sPrev.readReg64 .rsi) ∧
              sf.rflags.df = sPrev.rflags.df ∧ sf.mxcsr = sPrev.mxcsr ∧
              sf.fsBase = sPrev.fsBase ∧ sf.gsBase = sPrev.gsBase) := by
        simpa [BitVec.add_zero] using s1
      exact allocConseq s1'
        (by rintro _ _ ⟨rfl, ho⟩; exact ⟨rfl, ho.trans hown0_eq⟩)
        (by
          rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hsp, ho⟩, hregs, hdf, hmx, hfs, hgs⟩
          rw [hsp] at hregs hdf hmx hfs hgs
          exact ⟨hpc.trans (by decide), hvm, hct, ho,
            callerMeta_of_setCallerReg (CallerMetaPreserved.refl s0) rfl hregs hfs hgs hdf hmx,
            by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t, hrdi0, hrsi0]⟩)
    have h12 := allocBind h1 s2 (by rintro _ _ _ _ _ ⟨hpc, hvm, hct, h⟩; exact ⟨hpc, hvm, hct, h⟩)
    have h13 := allocBind h12 s3 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hrdi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrdi⟩)
    have h14 := allocBind h13 s4 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8⟩, hregs, hdf, hmx, hfs, hgs⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr8,
        by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t]⟩)
    have h15 := allocBind h14 s5 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have h16 := allocBind h15 s6 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
    have h17 := allocBind h16 s7 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
    have h18 := allocBind h17 s8 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx, hr10⟩, hregs, hdf, hmx, hfs, hgs⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr8,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdi,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrsi,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr10,
        by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t]⟩)
    exact allocConseq h18 (fun _ _ h => h) (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx, hr10, hr9⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr10,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
  -- Bind SYS_mmap at off 32 and continue with the rest of the subroutine:
  let base := allocMmapBase oracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  let ctAfterMmap : List X86.Effect :=
    ctPre ++ [.pc (testCodeBase + 32#64),
      .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
  have hAfterMmap : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
      (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 34#64 ∧ vm' = vm1 ∧ ct' = ctAfterMmap ∧
        X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_post = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = p ^^^ s ∧ sf.readReg64 .rax = base) :=
    AllocCtExec.bind_state hPre fun _ _ _ sPre _ ⟨hpc, hvm, hct, ho, hc, hr8, hrdi, hrsi, hrdx, hr10, hr9, hrax⟩ => by
      subst hpc; subst hvm; subst hct; subst ho
      have hready := mmapAnonReady_of_allocEntryInv hentry.2.2.2.1 hpub
      have hrsi_r : (X86Regs.ofState sPre).readReg64 .rsi = 4096#64 := hrsi
      have hr10_r : (X86Regs.ofState sPre).readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := hr10
      have hstep := AllocCtExec.step_mmap_anon_rw (oracle := oracle) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 32#64) (vm := vm0) (ct := ctPre)
        (rb := X86Regs.ofState sPre) (h_prev := hRetG)
        (hslice 32 bSyscall (by decide +kernel) (by decide +kernel))
        hrax hrdx hr9 (by rw [hrsi_r, hr10_r]; exact hready)
      refine allocConseqInv hstep (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
        (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', hval', ⟨rcx', r11', hregs'⟩, hd', hp'⟩ => by
          have hrdi_s : (X86Regs.ofState sPre).readReg64 .rdi = 0#64 := hrdi
          have hrsi_s : (X86Regs.ofState sPre).readReg64 .rsi = 4096#64 := hrsi
          have hr10_s : (X86Regs.ofState sPre).readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := hr10
          simp only [hrdi_s, hrsi_s, hr10_s, pageAlignUp_4096] at hvm' hct' hval' hregs' hd' hp'
          have hr8' : sf.readReg64 .r8 = p ^^^ s := by
            have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
            simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
              RegFile.get, RegFile.set] using this.trans hr8
          have hrax' : sf.readReg64 .rax = base := by
            have := congrArg (fun x : X86Regs => x.regs.get .rax) hregs'
            simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
              RegFile.get, RegFile.set] using this
          exact ⟨hpc'.trans (by decide), hvm', hct', hval', hd', hp',
            callerMeta_of_afterSyscall hc hregs' hinv'.fsBase_eq hinv'.gsBase_eq, hr8', hrax'⟩)
  -- Middle sequence off 34..64: mov r9, rax; mov [rax], r8; mov rdi, rax; mov esi, 4096;
  -- mov edx, 8192; mov r10d, 1; mov eax, 25
  let storedBs : List (BitVec 8) := AsmCore.leBytes64 (p ^^^ s) ++ (List.replicate 4096 0#8).drop 8
  have hstoredBs_len : storedBs.length = 4096 := by
    simp only [storedBs, List.length_append, List.length_drop, List.length_replicate,
      show (AsmCore.leBytes64 (p ^^^ s)).length = 8 from rfl]
  let ct1 : List X86.Effect :=
    ctPre ++
    [.pc (testCodeBase + 32#64),
     .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
     .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite base 8,
     .pc (testCodeBase + 40#64), .pc (testCodeBase + 43#64), .pc (testCodeBase + 48#64),
     .pc (testCodeBase + 53#64), .pc (testCodeBase + 59#64)]
  have hBeforeMremap : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
      (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 64#64 ∧ vm' = vm1 ∧ ct' = ct1 ∧
        X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base storedBs).Disjoint hRetG ∧
        h_post = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 sf ∧
        sf.readReg64 .r9 = base ∧ sf.readReg64 .rdi = base ∧ sf.readReg64 .rsi = 4096#64 ∧
        sf.readReg64 .rdx = 8192#64 ∧ sf.readReg64 .r10 = MREMAP_MAYMOVE ∧ sf.readReg64 .rax = __NR_mremap) := by
    have st1 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 34#64) (vm := vm1) (ct := ctAfterMmap)
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rax = base)
      (hslice 34 bMovR9Rax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR9Rax
    have st2 := allocStep_store64_rax_r8 (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 37#64) (base := base) (vm := vm1)
      (ct := ctAfterMmap ++ [.pc (testCodeBase + 34#64)])
      (oldBs := List.replicate 4096 0#8) (h_rest := hRetG) (val := p ^^^ s)
      (P := fun st => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .rax = base ∧ st.readReg64 .r9 = base)
      (hslice 37 bStoreRaxR8 (by decide +kernel) (by decide +kernel))
      (by rw [List.length_replicate]; decide) (by rw [List.length_replicate]; decide)
    have st3 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 40#64) (vm := vm1)
      (ct := ctAfterMmap ++ [.pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite base 8])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base storedBs).Disjoint hRetG ∧
        h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .rax = base ∧ st.readReg64 .r9 = base)
      (hslice 40 bMovRdiRax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRdiRax
    have st4 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 43#64) (vm := vm1)
      (ct := ctAfterMmap ++ [.pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite base 8,
        .pc (testCodeBase + 40#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base storedBs).Disjoint hRetG ∧
        h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = base ∧ st.readReg64 .rdi = base)
      (hslice 43 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
    have st5 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 48#64) (vm := vm1)
      (ct := ctAfterMmap ++ [.pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite base 8,
        .pc (testCodeBase + 40#64), .pc (testCodeBase + 43#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base storedBs).Disjoint hRetG ∧
        h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = base ∧ st.readReg64 .rdi = base ∧
        st.readReg64 .rsi = 4096#64)
      (hslice 48 bMovEdx8192 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEdx8192 (by decide)
    have st6 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 53#64) (vm := vm1)
      (ct := ctAfterMmap ++ [.pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite base 8,
        .pc (testCodeBase + 40#64), .pc (testCodeBase + 43#64), .pc (testCodeBase + 48#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base storedBs).Disjoint hRetG ∧
        h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = base ∧ st.readReg64 .rdi = base ∧
        st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = 8192#64)
      (hslice 53 bMovR10d1 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR10d1 (by decide)
    have st7 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 59#64) (vm := vm1)
      (ct := ctAfterMmap ++ [.pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite base 8,
        .pc (testCodeBase + 40#64), .pc (testCodeBase + 43#64), .pc (testCodeBase + 48#64),
        .pc (testCodeBase + 53#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base storedBs).Disjoint hRetG ∧
        h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = base ∧ st.readReg64 .rdi = base ∧
        st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = 8192#64 ∧ st.readReg64 .r10 = MREMAP_MAYMOVE)
      (hslice 59 bMovEax25 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax25 (by decide)
    have hm1 := allocBind hAfterMmap st1 (by rintro _ _ _ _ _ ⟨hpc, hvm, hct, h⟩; exact ⟨hpc, hvm, hct, h⟩)
    have hm2 := allocBind hm1 st2 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr8, hrax⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        hd, ho, hv, callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrax⟩)
    have hm3 := allocBindInv hm2 st3 (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc, hvm, hct, hd', ho', sp, ⟨hv, hc, hrax, hr9⟩, hregs⟩ => by
      have hr : ∀ r, sf.readReg64 r = sp.readReg64 r := fun r =>
        congrArg (fun x : X86Regs => x.regs.get r) hregs
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd', ho',
        callerMeta_of_sameRegs hc (congrArg X86Regs.regs hregs)
          (hinv'.fsBase_eq.trans hc.2.2.1.symm) (hinv'.gsBase_eq.trans hc.2.2.2.1.symm)
          (congrArg (fun x : X86Regs => x.rflags.df) hregs)
          (congrArg X86Regs.mxcsr hregs),
        (hr .rax).trans hrax, (hr .r9).trans hr9⟩)
    have hm4 := allocBind hm3 st4 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hrax, hr9⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrax⟩)
    have hm5 := allocBind hm4 st5 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr9, hrdi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have hm6 := allocBind hm5 st6 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr9, hrdi, hrsi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have hm7 := allocBind hm6 st7 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr9, hrdi, hrsi, hrdx⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
    exact allocConseq hm7 (fun _ _ h => h) (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr9, hrdi, hrsi, hrdx, hr10⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [ct1, ctAfterMmap, List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr10,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
  -- Step SYS_mremap (off 64) + test rax, rax (off 66) + js +35 (off 69), branching on public `mret.msb`:
  let mret := allocMremapRet oracle vm1 ct1 base 4096#64 8192#64
  let movedBs : List (BitVec 8) := storedBs.take 8192 ++ List.replicate 4096 0#8
  have hmovedBs_len : movedBs.length = 8192 := by
    simp only [movedBs, List.length_append, List.length_take, List.length_replicate, hstoredBs_len]
    decide
  have hvm0_eq : AllocVmPub.ofState s0 = vm0 := by dsimp only [vm0]; rw [← hpub]; rfl
  have hrlAs0 : vm0.rlimits.rlimAs = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.2.2.as_unbounded
  have hrlData0 : vm0.rlimits.rlimData = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.2.2.data_unbounded
  have hphys0 : vm0.physMemAvail ≥ 16384 := by rw [← hvm0_eq]; exact hentry.2.2.2.1.2.1
  refine AllocCtExec.bind_state hBeforeMremap fun _ _ _ sMr _ ⟨hpc, hvm, hct, hv0, hd_st, ho_st, hc_mr, hr9, hrdi, hrsi, hrdx, hr10, hrax⟩ => ?_
  subst hpc; subst hvm; subst hct; subst ho_st
  have hmr_ready : MremapMaymoveReady vm1 base 4096#64 8192#64 :=
    mremapMaymoveReady_after_mmap hrlAs0 hrlData0 hphys0 hv0
  have hrdi_mr : (X86Regs.ofState sMr).readReg64 .rdi = base := hrdi
  have hrsi_mr : (X86Regs.ofState sMr).readReg64 .rsi = 4096#64 := hrsi
  have hrdx_mr : (X86Regs.ofState sMr).readReg64 .rdx = 8192#64 := hrdx
  have hstepMr := AllocCtExec.step_mremap_maymove (oracle := oracle) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 64#64) (vm := vm1) (ct := ct1)
    (rb := X86Regs.ofState sMr) (oldBs := storedBs) (h_rest := hRetG)
    (hslice 64 bSyscall (by decide +kernel) (by decide +kernel)) hrax hr10
    (by rw [hrsi_mr, pageAlignUp_4096]; exact hstoredBs_len)
    (by rw [hrdi_mr, hrsi_mr, hrdx_mr]; exact hmr_ready)
  let ctAfterMr := ct1 ++ [.pc (testCodeBase + 64#64),
    .svcObs __NR_mremap [base, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, mret]]
  have hMrDone : AllocCtExec oracle s0 (toGroundHeap h_fr) (testCodeBase + 64#64) vm1 ct1
      (fun st h_own => st = sMr ∧ h_own = (rwGroundHeap base storedBs).union hRetG)
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 66#64 ∧ ct' = ctAfterMr ∧
        CallerMetaPreserved s0 sf ∧ sf.readReg64 .rax = mret ∧ sf.readReg64 .r9 = base ∧
        ((X86.ValidMmapAddr (vm1.toMem.unmapNonFrozen base 4096) mret 8192 ∧
          vm' = vm1.afterMremapMove base 4096 mret 8192 ∧
          (rwGroundHeap mret movedBs).Disjoint hRetG ∧
          h_post = (rwGroundHeap mret movedBs).union hRetG) ∨
         ((mret = -ENOMEM ∨ mret = EFAULT_RET) ∧
          vm' = vm1 ∧
          h_post = (rwGroundHeap base storedBs).union hRetG))) :=
    allocConseqInv hstepMr
      (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, by rw [hrdi_mr]; exact hd_st, by rw [hrdi_mr]⟩)
      (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hct', ⟨rcx', r11', hregs'⟩, hcases⟩ => by
        simp only [hrdi_mr, hrsi_mr, hrdx_mr, pageAlignUp_4096, pageAlignUp_8192] at hct' hregs' hcases
        have hrax' : sf.readReg64 .rax = mret := by
          have := congrArg (fun x : X86Regs => x.regs.get .rax) hregs'
          simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
            RegFile.get, RegFile.set] using this
        have hr9' : sf.readReg64 .r9 = base := by
          have := congrArg (fun x : X86Regs => x.regs.get .r9) hregs'
          simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
            RegFile.get, RegFile.set] using this.trans hr9
        exact ⟨hpc'.trans (by decide), hct',
          callerMeta_of_afterSyscall hc_mr hregs' hinv'.fsBase_eq hinv'.gsBase_eq,
          hrax', hr9', hcases⟩)
  refine AllocCtExec.bind_state hMrDone
    fun _ _ _ sPostMr hPostMr ⟨hpc_mr, hct_mr, hc_pmr, hrax_mr, hr9_mr, hcases⟩ => ?_
  subst hpc_mr; subst hct_mr
  rcases hcases with ⟨hval_new, hvm_new, hd_new, ho_new⟩ | ⟨herr, hvm_ref, ho_ref⟩
  · -- Case A: `SYS_mremap` succeeded and relocated/resized `[base, +4096)` to `[mret, +8192)`!
    subst hvm_new; subst ho_new
    have hmsb : mret.msb = false := validMmapAddr_msb_false hval_new
    let vm2 := vm1.afterMremapMove base 4096 mret 8192
    have hTest := allocStep_test64_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 66#64) (vm := vm2) (ct := ctAfterMr)
      (P := fun st h_own => st = sPostMr ∧ h_own = (rwGroundHeap mret movedBs).union hRetG)
      (hslice 66 bTestRaxRax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_testRaxRax
    have hJs := allocStep_jcc_rel (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 69#64) (disp := 35#64) (vm := vm2)
      (ct := ctAfterMr ++ [.pc (testCodeBase + 66#64)]) (cc := .s) (taken := false)
      (P := fun st h_own => h_own = (rwGroundHeap mret movedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .rax = mret ∧ st.rflags.sf = false)
      (hslice 69 bJs35 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_js35
      (fun _ _ h => h.2.2.2)
    have hBr := allocBind hTest hJs (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hsp, ho⟩, hregs, _, hsf, hdf, hmx, hfs, hgs⟩
      rw [hsp] at hregs hsf hdf hmx hfs hgs
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_sameRegs hc_pmr hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs]; exact hrax_mr,
        by rw [hsf, hrax_mr, hmsb]⟩)
    let ct2F := ctAfterMr ++ [.pc (testCodeBase + 66#64), .pc (testCodeBase + 69#64), .branch false]
    -- off 71: mov r9, rax; off 74: mov r8, [r9]; off 77: mov rdx, [r9+4096]; off 84: xor r8, rdx;
    -- off 87: mov rdi, r9; off 90: mov esi, 8192; off 95: mov eax, 11; off 100: syscall;
    -- off 102: mov rax, r8; off 105: ret
    have hmoved_lo : ∀ (i : Nat) (hi : i < 8),
        movedBs[0 + i]'(by omega) = (AsmCore.leBytes64 (p ^^^ s))[i]'(by simpa [AsmCore.leBytes64] using hi) := by
      intro i hi
      have hlen_le : (AsmCore.leBytes64 (p ^^^ s)).length = 8 := rfl
      have htake_eq : storedBs.take 8192 = storedBs := List.take_of_length_le (by omega)
      have h1 : i < storedBs.length := by omega
      have h2 : i < (AsmCore.leBytes64 (p ^^^ s)).length := by omega
      simp only [Nat.zero_add, movedBs, htake_eq]
      rw [List.getElem_append_left h1]
      dsimp only [storedBs]
      rw [List.getElem_append_left h2]
    have hmoved_hi : ∀ (i : Nat) (hi : i < 8),
        movedBs[4096 + i]'(by omega) = (AsmCore.leBytes64 0#64)[i]'(by simpa [AsmCore.leBytes64] using hi) := by
      intro i hi
      have htake_eq : storedBs.take 8192 = storedBs := List.take_of_length_le (by omega)
      simp only [movedBs, htake_eq, List.getElem_append_right (by omega : storedBs.length ≤ 4096 + i),
        List.getElem_replicate]
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      | n + 8 => omega
    have st71 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 71#64) (vm := vm2) (ct := ct2F)
      (P := fun st h_own => h_own = (rwGroundHeap mret movedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .rax = mret)
      (hslice 71 bMovR9Rax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR9Rax
    have st74 := allocStep_load64_r9 (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 74#64) (base := mret) (vm := vm2)
      (ct := ct2F ++ [.pc (testCodeBase + 71#64)])
      (bs := movedBs) (h_rest := hRetG) (bsCode := bLoadR8R9) (dst := .r8) (disp := 0) (val := p ^^^ s)
      (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = mret)
      (hslice 74 bLoadR8R9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_loadR8R9
      (by omega) (by omega) hmoved_lo
    have st77 := allocStep_load64_r9 (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 77#64) (base := mret) (vm := vm2)
      (ct := ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8])
      (bs := movedBs) (h_rest := hRetG) (bsCode := bLoadRdxR9_4096) (dst := .rdx) (disp := 4096) (val := 0#64)
      (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = mret ∧ st.readReg64 .r8 = p ^^^ s)
      (hslice 77 bLoadRdxR9_4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_loadRdxR9_4096
      (by omega) (by omega) hmoved_hi
    have st84 := allocStep_xor64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 84#64) (vm := vm2)
      (ct := ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
        .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8])
      (P := fun st h_own => h_own = (rwGroundHeap mret movedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = mret ∧ st.readReg64 .r8 = p ^^^ s ∧
        st.readReg64 .rdx = 0#64)
      (hslice 84 bXorR8Rdx (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorR8Rdx
    have st87 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 87#64) (vm := vm2)
      (ct := ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
        .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8, .pc (testCodeBase + 84#64)])
      (P := fun st h_own => h_own = (rwGroundHeap mret movedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = mret ∧ st.readReg64 .r8 = p ^^^ s)
      (hslice 87 bMovRdiR9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRdiR9
    have st90 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 90#64) (vm := vm2)
      (ct := ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
        .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8, .pc (testCodeBase + 84#64),
        .pc (testCodeBase + 87#64)])
      (P := fun st h_own => h_own = (rwGroundHeap mret movedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rdi = mret)
      (hslice 90 bMovEsi8192 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi8192 (by decide)
    have st95 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 95#64) (vm := vm2)
      (ct := ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
        .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8, .pc (testCodeBase + 84#64),
        .pc (testCodeBase + 87#64), .pc (testCodeBase + 90#64)])
      (P := fun st h_own => h_own = (rwGroundHeap mret movedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rdi = mret ∧
        st.readReg64 .rsi = 8192#64)
      (hslice 95 bMovEax11 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax11 (by decide)
    have h71 := allocBind hBr st71 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hrax, _⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho, hc, hrax⟩)
    have h74 := allocBind h71 st74 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hrax⟩, rfl⟩
      have hr9 : ((sp.writeReg64 .r9 (sp.readReg64 .rax)).setRip (testCodeBase + 71#64 + BitVec.ofNat 64 bMovR9Rax.length)).readReg64 .r9 = mret := by
        simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrax
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct,
        hr9, hd_new, ho, callerMeta_of_writeCallerReg hc rfl, hr9⟩)
    have h77 := allocBind h74 st77 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, ho, sp, ⟨hc, hr9⟩, rfl⟩
      have hr9' : ((sp.writeReg64 .r8 (p ^^^ s)).setRip (testCodeBase + 74#64 + BitVec.ofNat 64 bLoadR8R9.length)).readReg64 .r9 = mret := by
        simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc, BitVec.add_zero] using hct,
        hr9', hd_new, ho, callerMeta_of_writeCallerReg hc rfl, hr9',
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have h84 := allocBind h77 st84 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, ho, sp, ⟨hc, hr9, hr8⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have h87 := allocBind h84 st87 (fun pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr9, hr8, hrdx⟩, hregs, hdf, hmx, hfs, hgs⟩ =>
      ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
        callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr9,
        by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t, hr8, hrdx, BitVec.xor_zero]⟩)
    have h90 := allocBind h87 st90 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr9, hr8⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr9⟩)
    have h95 := allocBind h90 st95 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    refine AllocCtExec.bind_state h95 fun _ _ _ sUn _ ⟨hpc_u, hvm_u, hct_u, sp_u, ⟨ho_u, hc_u0, hr8_u0, hrdi_u0, hrsi_u0⟩, hsUn_eq⟩ => ?_
    have hpc_u' : testCodeBase + 95#64 + BitVec.ofNat 64 bMovEax11.length = testCodeBase + 100#64 := by decide
    rw [hpc_u'] at hpc_u
    have hct_u' : (ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
        .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8, .pc (testCodeBase + 84#64),
        .pc (testCodeBase + 87#64), .pc (testCodeBase + 90#64)]) ++ [.pc (testCodeBase + 95#64)] =
      ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
        .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8, .pc (testCodeBase + 84#64),
        .pc (testCodeBase + 87#64), .pc (testCodeBase + 90#64), .pc (testCodeBase + 95#64)] := by
      simp [List.append_assoc]
    rw [hct_u'] at hct_u
    subst hpc_u; subst hvm_u; subst hct_u; subst ho_u
    have hc_u : CallerMetaPreserved s0 sUn := by rw [hsUn_eq]; exact callerMeta_of_writeCallerReg hc_u0 rfl
    have hr8_u : sUn.readReg64 .r8 = p ^^^ s := by
      rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8_u0
    have hrdi_u : sUn.readReg64 .rdi = mret := by
      rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi_u0
    have hrsi_u : sUn.readReg64 .rsi = 8192#64 := by
      rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi_u0
    have hrax_u : sUn.readReg64 .rax = __NR_munmap := by
      rw [hsUn_eq]; simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide
    have hstepUn := AllocCtExec.step_munmap oracle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 100#64) (vm := vm2)
      (ct := ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
        .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8, .pc (testCodeBase + 84#64),
        .pc (testCodeBase + 87#64), .pc (testCodeBase + 90#64), .pc (testCodeBase + 95#64)])
      (rb := X86Regs.ofState sUn) (h_free := rwGroundHeap mret movedBs) (h_rest := hRetG)
      (hslice 100 bSyscall (by decide +kernel) (by decide +kernel)) hrax_u
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = mret from hrdi_u]; exact hval_new.2.2.2.1)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rsi = 8192#64 from hrsi_u]; decide)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = mret from hrdi_u,
              show (X86Regs.ofState sUn).readReg64 .rsi = 8192#64 from hrsi_u, pageAlignUp_8192]
          exact hval_new.2.2.2.2.1)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = mret from hrdi_u,
              show (X86Regs.ofState sUn).readReg64 .rsi = 8192#64 from hrsi_u, pageAlignUp_8192]
          exact afterMremapMove_allNotFrozen (by decide) hval_new.2.2.2.2.2)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = mret from hrdi_u,
              show (X86Regs.ofState sUn).readReg64 .rsi = 8192#64 from hrsi_u, pageAlignUp_8192]
          exact rwGroundHeap_cover hmovedBs_len)
    let vm3 := vm2.afterMunmap mret 8192
    let ct102 := ct2F ++ [.pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead mret 8,
      .pc (testCodeBase + 77#64), .memRead (mret + 4096#64) 8, .pc (testCodeBase + 84#64),
      .pc (testCodeBase + 87#64), .pc (testCodeBase + 90#64), .pc (testCodeBase + 95#64),
      .pc (testCodeBase + 100#64), .svcObs __NR_munmap [mret, 8192#64, 0#64]]
    have st102 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 102#64) (vm := vm3) (ct := ct102)
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s)
      (hslice 102 bMovRaxR8 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRaxR8
    have st105 := allocStep_ret (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 105#64) (rsp := cenv.rsp) (retAddr := cenv.retAddr)
      (vm := vm3) (ct := ct102 ++ [.pc (testCodeBase + 102#64)])
      (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .rax = p ^^^ s)
      (hslice 105 bRet (by decide +kernel) (by decide +kernel))
    have h102 := allocBindInv hstepUn st102 (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', ⟨rcx', r11', hregs'⟩, hp'⟩ => by
      have hrdi_s : (X86Regs.ofState sUn).readReg64 .rdi = mret := hrdi_u
      have hrsi_s : (X86Regs.ofState sUn).readReg64 .rsi = 8192#64 := hrsi_u
      simp only [hrdi_s, hrsi_s, pageAlignUp_8192] at hvm' hct'
      have hr8' : sf.readReg64 .r8 = p ^^^ s := by
        have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
        simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
          RegFile.get, RegFile.set] using this.trans hr8_u
      exact ⟨hpc'.trans (by decide), hvm', by simpa [List.append_assoc] using hct', hp',
        callerMeta_of_afterSyscall hc_u hregs' hinv'.fsBase_eq hinv'.gsBase_eq, hr8'⟩)
    have h105 := allocBind h102 st105 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8⟩, rfl⟩
      have hc' : CallerMetaPreserved s0
          ((sp.writeReg64 .rax (sp.readReg64 .r8)).setRip
            (testCodeBase + 102#64 + BitVec.ofNat 64 bMovRaxR8.length)) :=
        callerMeta_of_writeCallerReg hc rfl
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct,
        hc'.1.trans hrsp0, ho, hc',
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr8⟩)
    exact allocConseq h105 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, hd_new, rfl⟩) (by
      rintro pc' vm' ct' sf h_post ⟨hpc, _, hct, ho, sp, ⟨hc, hrax⟩, rfl⟩
      refine ⟨hpc, ?_, callingConventionPreserved_of_ret hentry hc,
        hRetG, AtomSep.GroundHeap.empty,
        gh_disjoint_empty_right hRetG,
        by rw [gh_union_empty_right, ho]; exact AtomSep.GroundHeap.sub_refl _,
        pointsTo64_holds_rwGroundHeap cenv.rsp cenv.retAddr,
        ⟨rfl, by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax⟩⟩
      unfold mmapMremapTrace
      change ct' = if mret.msb then _ else _
      rw [hmsb]
      simpa [ct102, ct2F, ctAfterMr, mret, vm1, ct1, ctPre, base, vm0, List.append_assoc] using hct)
  · -- Case B: `SYS_mremap` refused (`-ENOMEM` or `EFAULT_RET`); clean fallback at original `base`!
    subst hvm_ref; subst ho_ref
    have hmsb : mret.msb = true := by
      rcases herr with h | h <;> rw [h] <;> decide
    have hTest := allocStep_test64_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 66#64) (vm := vm1) (ct := ctAfterMr)
      (P := fun st h_own => st = sPostMr ∧ h_own = (rwGroundHeap base storedBs).union hRetG)
      (hslice 66 bTestRaxRax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_testRaxRax
    have hJs := allocStep_jcc_rel (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 69#64) (disp := 35#64) (vm := vm1)
      (ct := ctAfterMr ++ [.pc (testCodeBase + 66#64)]) (cc := .s) (taken := true)
      (P := fun st h_own => h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = base ∧ st.rflags.sf = true)
      (hslice 69 bJs35 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_js35
      (fun _ _ h => h.2.2.2)
    have hBr := allocBind hTest hJs (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hsp, ho⟩, hregs, _, hsf, hdf, hmx, hfs, hgs⟩
      rw [hsp] at hregs hsf hdf hmx hfs hgs
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_sameRegs hc_pmr hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs]; exact hr9_mr,
        by rw [hsf, hrax_mr, hmsb]⟩)
    let ct2T := ctAfterMr ++ [.pc (testCodeBase + 66#64), .pc (testCodeBase + 69#64), .branch true]
    have hstored_lo : ∀ (i : Nat) (hi : i < 8),
        storedBs[0 + i]'(by omega) = (AsmCore.leBytes64 (p ^^^ s))[i]'(by simpa [AsmCore.leBytes64] using hi) := by
      intro i hi
      simp only [Nat.zero_add, storedBs,
        List.getElem_append_left (show i < (AsmCore.leBytes64 (p ^^^ s)).length by simp [AsmCore.leBytes64]; omega)]
    have st106 := allocStep_load64_r9 (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 106#64) (base := base) (vm := vm1) (ct := ct2T)
      (bs := storedBs) (h_rest := hRetG) (bsCode := bLoadR8R9) (dst := .r8) (disp := 0) (val := p ^^^ s)
      (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = base)
      (hslice 106 bLoadR8R9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_loadR8R9
      (by omega) (by omega) hstored_lo
    have st109 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 109#64) (vm := vm1)
      (ct := ct2T ++ [.pc (testCodeBase + 106#64), .memRead base 8])
      (P := fun st h_own => h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r9 = base ∧ st.readReg64 .r8 = p ^^^ s)
      (hslice 109 bMovRdiR9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRdiR9
    have st112 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 112#64) (vm := vm1)
      (ct := ct2T ++ [.pc (testCodeBase + 106#64), .memRead base 8, .pc (testCodeBase + 109#64)])
      (P := fun st h_own => h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rdi = base)
      (hslice 112 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
    have st117 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 117#64) (vm := vm1)
      (ct := ct2T ++ [.pc (testCodeBase + 106#64), .memRead base 8,
        .pc (testCodeBase + 109#64), .pc (testCodeBase + 112#64)])
      (P := fun st h_own => h_own = (rwGroundHeap base storedBs).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rdi = base ∧
        st.readReg64 .rsi = 4096#64)
      (hslice 117 bMovEax11 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax11 (by decide)
    have h106 := allocBind hBr st106 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr9, _⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct,
        hr9, hd_st, ho, hc, hr9⟩)
    have h109 := allocBind h106 st109 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, ho, sp, ⟨hc, hr9⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc, BitVec.add_zero] using hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have h112 := allocBind h109 st112 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr9, hr8⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr9⟩)
    have h117 := allocBind h112 st117 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    refine AllocCtExec.bind_state h117 fun _ _ _ sUn _ ⟨hpc_u, hvm_u, hct_u, sp_u, ⟨ho_u, hc_u0, hr8_u0, hrdi_u0, hrsi_u0⟩, hsUn_eq⟩ => ?_
    have hpc_u' : testCodeBase + 117#64 + BitVec.ofNat 64 bMovEax11.length = testCodeBase + 122#64 := by decide
    rw [hpc_u'] at hpc_u
    have hct_u' : (ct2T ++ [.pc (testCodeBase + 106#64), .memRead base 8,
        .pc (testCodeBase + 109#64), .pc (testCodeBase + 112#64)]) ++ [.pc (testCodeBase + 117#64)] =
      ct2T ++ [.pc (testCodeBase + 106#64), .memRead base 8,
        .pc (testCodeBase + 109#64), .pc (testCodeBase + 112#64), .pc (testCodeBase + 117#64)] := by
      simp [List.append_assoc]
    rw [hct_u'] at hct_u
    subst hpc_u; subst hvm_u; subst hct_u; subst ho_u
    have hc_u : CallerMetaPreserved s0 sUn := by rw [hsUn_eq]; exact callerMeta_of_writeCallerReg hc_u0 rfl
    have hr8_u : sUn.readReg64 .r8 = p ^^^ s := by
      rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8_u0
    have hrdi_u : sUn.readReg64 .rdi = base := by
      rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi_u0
    have hrsi_u : sUn.readReg64 .rsi = 4096#64 := by
      rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi_u0
    have hrax_u : sUn.readReg64 .rax = __NR_munmap := by
      rw [hsUn_eq]; simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide
    have hstepUn := AllocCtExec.step_munmap oracle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 122#64) (vm := vm1)
      (ct := ct2T ++ [.pc (testCodeBase + 106#64), .memRead base 8,
        .pc (testCodeBase + 109#64), .pc (testCodeBase + 112#64), .pc (testCodeBase + 117#64)])
      (rb := X86Regs.ofState sUn) (h_free := rwGroundHeap base storedBs) (h_rest := hRetG)
      (hslice 122 bSyscall (by decide +kernel) (by decide +kernel)) hrax_u
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u]; exact hv0.2.2.2.1)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u]; decide)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
              show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
          exact hv0.2.2.2.2.1)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
              show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
          exact afterMmap_allNotFrozen (by decide) (by decide) hrlAs0 hrlData0 (by omega) hv0.2.2.2.2.2)
      (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
              show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
          exact rwGroundHeap_cover hstoredBs_len)
    let vm3 := vm1.afterMunmap base 4096
    let ct124 := ct2T ++ [.pc (testCodeBase + 106#64), .memRead base 8,
      .pc (testCodeBase + 109#64), .pc (testCodeBase + 112#64), .pc (testCodeBase + 117#64),
      .pc (testCodeBase + 122#64), .svcObs __NR_munmap [base, 4096#64, 0#64]]
    have st124 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 124#64) (vm := vm3) (ct := ct124)
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s)
      (hslice 124 bMovRaxR8 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRaxR8
    have st127 := allocStep_ret (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 127#64) (rsp := cenv.rsp) (retAddr := cenv.retAddr)
      (vm := vm3) (ct := ct124 ++ [.pc (testCodeBase + 124#64)])
      (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .rax = p ^^^ s)
      (hslice 127 bRet (by decide +kernel) (by decide +kernel))
    have h124 := allocBindInv hstepUn st124 (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', ⟨rcx', r11', hregs'⟩, hp'⟩ => by
      have hrdi_s : (X86Regs.ofState sUn).readReg64 .rdi = base := hrdi_u
      have hrsi_s : (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 := hrsi_u
      simp only [hrdi_s, hrsi_s, pageAlignUp_4096] at hvm' hct'
      have hr8' : sf.readReg64 .r8 = p ^^^ s := by
        have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
        simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
          RegFile.get, RegFile.set] using this.trans hr8_u
      exact ⟨hpc'.trans (by decide), hvm', by simpa [List.append_assoc] using hct', hp',
        callerMeta_of_afterSyscall hc_u hregs' hinv'.fsBase_eq hinv'.gsBase_eq, hr8'⟩)
    have h127 := allocBind h124 st127 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8⟩, rfl⟩
      have hc' : CallerMetaPreserved s0
          ((sp.writeReg64 .rax (sp.readReg64 .r8)).setRip
            (testCodeBase + 124#64 + BitVec.ofNat 64 bMovRaxR8.length)) :=
        callerMeta_of_writeCallerReg hc rfl
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct,
        hc'.1.trans hrsp0, ho, hc',
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr8⟩)
    exact allocConseq h127 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, hd_st, rfl⟩) (by
      rintro pc' vm' ct' sf h_post ⟨hpc, _, hct, ho, sp, ⟨hc, hrax⟩, rfl⟩
      refine ⟨hpc, ?_, callingConventionPreserved_of_ret hentry hc,
        hRetG, AtomSep.GroundHeap.empty,
        gh_disjoint_empty_right hRetG,
        by rw [gh_union_empty_right, ho]; exact AtomSep.GroundHeap.sub_refl _,
        pointsTo64_holds_rwGroundHeap cenv.rsp cenv.retAddr,
        ⟨rfl, by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax⟩⟩
      unfold mmapMremapTrace
      change ct' = if mret.msb then _ else _
      rw [hmsb]
      simpa [ct124, ct2T, ctAfterMr, mret, vm1, ct1, ctPre, base, vm0, List.append_assoc] using hct)

/-! ### Non-Vacuity Moving-Oracle Witness (`0x400000#64` → `0x500000#64`) -/

/-- Valid `AllocOracle` overriding `baseAllocOracle` to return `0x400000#64` for 4 KiB anonymous
    `mmap` and relocate `0x400000#64` (4 KiB) to `0x500000#64` (8 KiB) on `SYS_mremap`. -/
private noncomputable def movingAllocOracle : SpecsX86.AllocOracle := fun q =>
  if q.nr == __NR_mmap && q.a1 == 4096#64 && q.a2 == MMAP_PROT_RW &&
      q.a3 == MMAP_FLAGS_PRIVATE_ANON && q.a5 == 0#64 then
    let m := queryMemOf q
    let os := queryOsOf q
    if @decide (X86.ValidMmapAddr m 0x400000#64 4096) (Classical.propDecidable _) then
      pickMmapAtOutcomeTest os 0x400000#64 4096 MMAP_PROT_RW
    else baseAllocOracle q
  else if q.nr == __NR_mremap && q.a0 == 0x400000#64 && q.a1 == 4096#64 &&
      q.a2 == 8192#64 && q.a3 == MREMAP_MAYMOVE then
    let m := queryMemOf q
    let os := queryOsOf q
    if @decide (X86.ValidMmapAddr (m.unmapNonFrozen 0x400000#64 4096) 0x500000#64 8192)
        (Classical.propDecidable _) &&
       m.allPerm (· == some Perm.rw) 0x400000#64 4096 &&
       m.allAnon 0x400000#64 4096 &&
       !os.rlimitAsExceeded 4096 &&
       (os.isStackByte 0x400000#64 || !os.rlimitDataExceeded 4096) &&
       decide (8192 ≤ os.physMemAvail + 4096) then
      .ret 0x500000#64
    else baseAllocOracle q
  else baseAllocOracle q

private theorem allAnon_of_perm_isAnon_eq {m₁ m₂ : X86.Memory}
    (ha : ∀ a, m₁.isAnon a = (if (m₂.perm a).isSome then m₂.isAnon a else false))
    (hrw : m₂.allPerm (· == some Perm.rw) 0x400000#64 4096 = true)
    (h1 : m₁.allAnon 0x400000#64 4096 = true) :
    m₂.allAnon 0x400000#64 4096 = true := by
  have haux : ∀ (addr : BitVec 64) (n : Nat),
      m₂.allPerm (· == some Perm.rw) addr n = true →
      m₁.allAnon addr n = true → m₂.allAnon addr n = true := by
    intro addr n; induction n generalizing addr with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hr ha1
      simp only [AsmCore.Mem.allPerm, AsmCore.Mem.allAnon, Bool.and_eq_true, beq_iff_eq] at hr ha1 ⊢
      have hm2a : m₂.isAnon addr = true := by
        have h := ha addr
        rw [hr.1] at h; simpa [h] using ha1.1
      exact ⟨hm2a, ih (addr + 1#64) hr.2 ha1.2⟩
  exact haux 0x400000#64 4096 hrw h1

private theorem movingAllocOracle_valid : movingAllocOracle.Valid := by
  intro tr s hrun halloc
  let q := SpecsX86.AllocQuery.ofState tr s
  change ∃ s', X86.Step X86.Program.alloc s s' ∧ (movingAllocOracle q).Matches s'
  have hperm' : ∀ a, (queryMemOf q).perm a = s.mem.perm a := fun a => by
    rw [queryMemOf_perm]; rfl
  by_cases h1 : (q.nr == __NR_mmap && q.a1 == 4096#64 && q.a2 == MMAP_PROT_RW &&
      q.a3 == MMAP_FLAGS_PRIVATE_ANON && q.a5 == 0#64) = true
  · by_cases hv : X86.ValidMmapAddr (queryMemOf q) 0x400000#64 4096
    · have hval_mov : movingAllocOracle q = pickMmapAtOutcomeTest (queryOsOf q) 0x400000#64 4096 MMAP_PROT_RW := by
        unfold movingAllocOracle; simp [h1, hv]
      rw [hval_mov]
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨⟨hnr, ha1⟩, ha2⟩, ha3⟩, ha5⟩ := h1
      unfold SpecsX86.isAllocSvc at halloc
      cases hf : X86.Program.alloc.fetchMem s.mem s.rip with
      | none => rw [hf] at halloc; cases halloc
      | some p =>
        rcases p with ⟨inst, len⟩
        rw [hf] at halloc
        cases inst with
        | syscall =>
          let sPre := X86.syscallPreState len s
          have hPreArgs : X86.x86Args sPre = X86.x86Args s := by
            simp [sPre, X86.syscallPreState, X86.x86Args, CpuState.readReg64, CpuState.writeReg64,
              RegFile.get, RegFile.set]
          have hnr_s : s.readReg64 .rax = __NR_mmap := hnr
          have hdisp : X86.Syscall.alloc sPre = X86.execMmapRel sPre := by
            funext s'; simp only [X86.Syscall.alloc, X86.Syscall.dispatch]
            have : sPre.readReg64 .rax = __NR_mmap := hnr_s
            rw [this]; rfl
          have ha1_s : s.readReg64 .rsi = 4096#64 := ha1
          have ha2_s : s.readReg64 .rdx = MMAP_PROT_RW := ha2
          have ha3_s : s.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := ha3
          have ha5_s : s.readReg64 .r9 = 0#64 := by
            have : q.a5 = s.readReg64 .r9 := by
              simp [q, SpecsX86.AllocQuery.ofState, hnr_s]
            exact this.symm.trans ha5
          have hv_s : X86.ValidMmapAddr s.mem 0x400000#64 4096 :=
            (validMmapAddr_iff_perm_eq_t hperm' _ _).mp hv
          have hpick_os : pickMmapAtOutcomeTest (queryOsOf q) 0x400000#64 4096 MMAP_PROT_RW =
              pickMmapAtOutcomeTest s.os 0x400000#64 4096 MMAP_PROT_RW := rfl
          rw [hpick_os]
          refine ⟨wrapSvcPostTest sPre (X86.applySyscallResult sPre
              (AsmCore.execMmapAt s.mem s.os 0x400000#64 4096 MMAP_PROT_RW)),
            .exec_svc hrun hf ⟨_, 0#64, 0#64, ?_, rfl⟩,
            matches_execMmapAt_test sPre s.mem s.os _ _ _ s.mem 0 0 0⟩
          change X86.Syscall.alloc sPre _
          rw [hdisp]
          have hargs_eq : X86.x86Args sPre =
              { a0 := s.readReg64 .rdi, a1 := 4096#64, a2 := MMAP_PROT_RW,
                a3 := MMAP_FLAGS_PRIVATE_ANON, a4 := s.readReg64 .r8, a5 := 0#64,
                sp := s.readReg64 .rsp } := by
            rw [hPreArgs]; simp [X86.x86Args, ha1_s, ha2_s, ha3_s, ha5_s]
          dsimp only [X86.execMmapRel, X86.liftRel]
          rw [hargs_eq]
          dsimp only [AsmCore.execMmapRel, X86.x86Abi, id]
          rw [pageAlignUp_4096]
          have hc1 : ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE &&
                MMAP_PROT_RW != MMAP_PROT_READ) ||
              !AsmCore.mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON || (0#64 : BitVec 64) != 0#64) = false := by decide
          have hc2 : ((4096#64 : BitVec 64).toNat == 0) = false := by decide
          have hc2b : (!decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by decide
          have hc3n : ((MMAP_FLAGS_PRIVATE_ANON &&& MAP_FIXED_NOREPLACE) != 0#64) = false := by decide
          have hc3 : ((MMAP_FLAGS_PRIVATE_ANON &&& MAP_FIXED) != 0#64) = false := by decide
          simp only [hc1, hc2, hc2b, hc3n, hc3, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl ⟨0x400000#64, hv_s, rfl⟩
        | _ => cases halloc
    · have hval_base : movingAllocOracle q = baseAllocOracle q := by
        unfold movingAllocOracle; simp only [h1, hv, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hval_base]; exact baseAllocOracle_valid tr s hrun halloc
  · have h1f := Bool.eq_false_iff.mpr h1
    by_cases h2 : (q.nr == __NR_mremap && q.a0 == 0x400000#64 && q.a1 == 4096#64 &&
        q.a2 == 8192#64 && q.a3 == MREMAP_MAYMOVE) = true
    · by_cases hcond : (@decide (X86.ValidMmapAddr ((queryMemOf q).unmapNonFrozen 0x400000#64 4096) 0x500000#64 8192)
            (Classical.propDecidable _) &&
          (queryMemOf q).allPerm (· == some Perm.rw) 0x400000#64 4096 &&
          (queryMemOf q).allAnon 0x400000#64 4096 &&
          !(queryOsOf q).rlimitAsExceeded 4096 &&
          ((queryOsOf q).isStackByte 0x400000#64 || !(queryOsOf q).rlimitDataExceeded 4096) &&
          decide (8192 ≤ (queryOsOf q).physMemAvail + 4096)) = true
      · have hval_mov : movingAllocOracle q = .ret 0x500000#64 := by
          unfold movingAllocOracle; simp only [h1f, h2, hcond, Bool.false_eq_true, ↓reduceIte]
        rw [hval_mov]
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true,
          decide_eq_true_eq] at h2 hcond
        obtain ⟨⟨⟨⟨hnr, ha0⟩, ha1⟩, ha2⟩, ha3⟩ := h2
        obtain ⟨⟨⟨⟨⟨hv_un, hrw_q⟩, han_q⟩, has_q⟩, hdata_q⟩, hphys_q⟩ := hcond
        unfold SpecsX86.isAllocSvc at halloc
        cases hf : X86.Program.alloc.fetchMem s.mem s.rip with
        | none => rw [hf] at halloc; cases halloc
        | some p =>
          rcases p with ⟨inst, len⟩
          rw [hf] at halloc
          cases inst with
          | syscall =>
            let sPre := X86.syscallPreState len s
            have hPreArgs : X86.x86Args sPre = X86.x86Args s := by
              simp [sPre, X86.syscallPreState, X86.x86Args, CpuState.readReg64, CpuState.writeReg64,
                RegFile.get, RegFile.set]
            have hnr_s : s.readReg64 .rax = __NR_mremap := hnr
            have hdisp : X86.Syscall.alloc sPre = X86.execMremapRel sPre := by
              funext s'; simp only [X86.Syscall.alloc, X86.Syscall.dispatch]
              have : sPre.readReg64 .rax = __NR_mremap := hnr_s
              rw [this]; rfl
            have ha0_s : s.readReg64 .rdi = 0x400000#64 := ha0
            have ha1_s : s.readReg64 .rsi = 4096#64 := ha1
            have ha2_s : s.readReg64 .rdx = 8192#64 := ha2
            have ha3_s : s.readReg64 .r10 = MREMAP_MAYMOVE := ha3
            have hrw_s : s.mem.allPerm (· == some Perm.rw) 0x400000#64 4096 = true := by
              rwa [allPerm_of_perm_eq_t hperm'] at hrw_q
            have hnf_s : s.mem.allPerm (fun p => !p.frozen) 0x400000#64 4096 = true :=
              allPerm_notFrozen_of_rw hrw_s
            have hncm_s : s.mem.canMap 0x400000#64 4096 = false := by
              have h0 : s.mem.perm 0x400000#64 = some Perm.rw := by
                have hr1 := hrw_s
                rw [AsmCore.Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at hr1
                exact hr1.1
              unfold AsmCore.Mem.canMap
              rw [AsmCore.Mem.allPerm, h0]; rfl
            have han_s : s.mem.allAnon 0x400000#64 4096 = true :=
              allAnon_of_perm_isAnon_eq (fun a => by rw [queryMemOf_isAnon]; rfl) hrw_s han_q
            have hperm_un : ∀ a, ((queryMemOf q).unmapNonFrozen 0x400000#64 4096).perm a =
                (s.mem.unmapNonFrozen 0x400000#64 4096).perm a := fun a => by
              have hpa := hperm' a
              unfold AsmCore.Mem.perm AsmCore.Mem.unmapNonFrozen; dsimp only []
              rw [hpa]
              by_cases hc : ((a - 0x400000#64).toNat < 4096 && !(s.mem.perm a).frozen) = true
              · simp only [hc, ↓reduceIte]
              · have hcf := Bool.eq_false_iff.mpr hc
                simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                exact hpa
            have hv_un_s : X86.ValidMmapAddr (s.mem.unmapNonFrozen 0x400000#64 4096) 0x500000#64 8192 :=
              (validMmapAddr_iff_perm_eq_t hperm_un _ _).mp hv_un
            have has_s : s.os.rlimitAsExceeded 4096 = false := has_q
            have hdata_s : (!s.os.isStackByte 0x400000#64 && s.os.rlimitDataExceeded 4096) = false := by
              rcases hdata_q with hs | hd
              · rw [show s.os.isStackByte 0x400000#64 = true from hs]; rfl
              · rw [show s.os.rlimitDataExceeded 4096 = false from hd]; simp
            have hphys_s : 8192 ≤ s.os.physMemAvail + 4096 := hphys_q
            let isStk := s.os.isStackByte 0x400000#64
            let mem' := s.mem.remapRw 0x400000#64 4096 0x500000#64 8192
            let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + 4096 - 8192)).setVmAccounting
              (s.os.totalVm + 4096) (s.os.dataVm + (if isStk then 0 else 4096))).remapStackRange
              0x400000#64 4096 0x500000#64 8192 isStk
            refine ⟨wrapSvcPostTest sPre (X86.applySyscallResult sPre (SyscallResult.retVal mem' os' 0x500000#64)),
              .exec_svc hrun hf ⟨_, 0#64, 0#64, ?_, rfl⟩,
              matches_wrap_ret ..⟩
            change X86.Syscall.alloc sPre _
            rw [hdisp]
            have hargs_eq : X86.x86Args sPre =
                { a0 := 0x400000#64, a1 := 4096#64, a2 := 8192#64,
                  a3 := MREMAP_MAYMOVE, a4 := s.readReg64 .r8, a5 := s.readReg64 .r9,
                  sp := s.readReg64 .rsp } := by
              rw [hPreArgs]; simp [X86.x86Args, ha0_s, ha1_s, ha2_s, ha3_s]
            dsimp only [X86.execMremapRel, X86.liftRel]
            rw [hargs_eq]
            have hsPre_mem : sPre.mem = s.mem := rfl
            have hsPre_os : sPre.os = s.os := rfl
            rw [hsPre_mem, hsPre_os]
            dsimp only [AsmCore.execMremapRel, X86.x86Abi, id]
            rw [pageAlignUp_4096, pageAlignUp_8192]
            have hc1 : (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false := by decide
            have hc2 : ((0x400000#64 : BitVec 64).toNat % PAGE_SIZE != 0 ||
              (8192#64 : BitVec 64).toNat == 0 ||
              !decide ((8192#64 : BitVec 64).toNat ≤ X86_USER_VA_LIMIT.toNat)) = false := by decide
            have hc3 : ((4096#64 : BitVec 64).toNat == 0 ||
              !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by decide
            have hc4 : (!decide ((0x400000#64 : BitVec 64).toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat)) = false := by decide
            have hc5 : (MREMAP_MAYMOVE == 0#64) = false := by decide
            simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
            right
            simp only [hc4, hnf_s, hncm_s, hrw_s, han_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            right
            simp only [hc5, show (8192 - 4096 : Nat) = 4096 from rfl, has_s, hdata_s,
              Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            left
            refine ⟨0x500000#64, hv_un_s, ?_⟩
            simp only [hphys_s, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              show (4096 ≤ 8192 : Prop) by decide]
            rfl
          | _ => cases halloc
      · have hcondf := Bool.eq_false_iff.mpr hcond
        have hval_base : movingAllocOracle q = baseAllocOracle q := by
          unfold movingAllocOracle; simp only [h1f, h2, hcondf, Bool.false_eq_true, ↓reduceIte]
        rw [hval_base]; exact baseAllocOracle_valid tr s hrun halloc
    · have h2f := Bool.eq_false_iff.mpr h2
      have hval_base : movingAllocOracle q = baseAllocOracle q := by
        unfold movingAllocOracle; simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
      rw [hval_base]; exact baseAllocOracle_valid tr s hrun halloc

/-- Non-vacuity moving-oracle witness for `mmapMremapMunmap_computesCt`: on a concrete valid
    `AllocOracle` (`movingAllocOracle`) and a concrete inhabited entry state `s0` satisfying
    `CallEnvOk`, `regPairEnc.validLayout`, `CtEntryOk` (including `CodeBytesLoaded testCodeBase
    mmapMremapBytes` and `allocEntryInv`), `LinuxVmPub.ofState s0 = envPub`, and exclusive
    `(cenv.rsp ↦₆₄ cenv.retAddr)` framing, `mmapMremapBytes` genuinely allocates `0x400000#64`,
    relocates via `SYS_mremap` to `0x500000#64 ≠ 0x400000#64`, reads `[0x500000#64 + 4096]`,
    and unmaps `8192` bytes at `0x500000#64`. -/
theorem mmapMremapMunmap_nonvacuous_moving_oracle :
    ∃ (oracle : SpecsX86.AllocOracle) (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub)
      (s0 : X86.State) (base newBase : BitVec 64),
      oracle.Valid ∧
      SpecsX86.LeakageModel.classicCt.CallEnvOk cenv ∧
      regPairEnc.validLayout cenv.rsp () 0#64 ∧
      SpecsX86.CtEntryOk .classicCt (SpecsX86.CodeBytesLoaded testCodeBase mmapMremapBytes)
        testCodeBase allocEntryInv cenv s0 ∧
      SpecsX86.LinuxVmPub.ofState s0 = envPub ∧
      s0.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ regPairEnc.pre () 0#64 0#64 s0 ∗ SpecsX86.emp ∧
      base = 0x400000#64 ∧
      newBase = 0x500000#64 ∧
      newBase ≠ base ∧
      let tr := mmapMremapTrace oracle cenv envPub
      X86.Effect.svcObs __NR_mremap [base, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, newBase] ∈ tr ∧
      X86.Effect.memRead (newBase + 4096#64) 8 ∈ tr ∧
      X86.Effect.svcObs __NR_munmap [newBase, 8192#64, 0#64] ∈ tr := by
  let cenv : SpecsX86.CallEnv :=
    { rsp := testRsp, retAddr := testRetAddr, fsBase := 0#64, gsBase := 0#64, mxcsrCtrl := 0x1F80#32 }
  let s0 : X86.State :=
    { regs := RegFile.empty.set .rsp testRsp
      rip := testCodeBase
      mxcsr := 0x1F80#32
      mem := patchRwBytesOnlyList (mkRxRspMem mmapMremapBytes testRsp)
        [(testRsp, AsmCore.leBytes64 testRetAddr)]
      os := { physMemAvail := 65536 } }
  let envPub := SpecsX86.LinuxVmPub.ofState s0
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hperm0 : ∀ a, s0.mem.perm a = (mkRxRspMem mmapMremapBytes testRsp).perm a := fun a =>
    patchRwBytesOnlyList_perm _ _ a
  have hbound : mmapMremapBytes.length ≤ 4096 := by rw [mmapMremapBytes_len]; omega
  have hdisj_rsp : ∀ j, j < 8 → ¬ (testRsp + BitVec.ofNat 64 j - testCodeBase).toNat < 4096 := by
    intro j hj
    have hcb : testCodeBase.toNat = 0x100000 := rfl
    have hr : testRsp.toNat = 0x200008 := rfl
    have hadd : (testRsp + BitVec.ofNat 64 j).toNat = 0x200008 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub, hadd, hcb]; omega
  have hs0_rsp_cells : ∀ i (hi : i < 8),
      s0.mem.perm (testRsp + BitVec.ofNat 64 i) = some Perm.rw ∧
      s0.mem.isLazyFree (testRsp + BitVec.ofNat 64 i) = false ∧
      s0.mem.read8 (testRsp + BitVec.ofNat 64 i) =
        (AsmCore.leBytes64 testRetAddr)[i]'(by simpa [AsmCore.leBytes64] using hi) := by
    intro i hi
    have hrw := mkRxRspMem_rsp_rw mmapMremapBytes testRsp (fun j hj hlt => hdisj_rsp j hj (by omega)) i hi
    have hlf_eq := patchRwBytesOnlyList_isLazyFree (mkRxRspMem mmapMremapBytes testRsp)
      [(testRsp, AsmCore.leBytes64 testRetAddr)]
    refine ⟨by rw [hperm0]; exact hrw.1, by change (patchRwBytesOnlyList _ _).isLazyFree _ = false; rw [hlf_eq]; exact hrw.2, ?_⟩
    have hhi : i < (AsmCore.leBytes64 testRetAddr).length := by simpa [AsmCore.leBytes64] using hi
    have hsub : (testRsp + BitVec.ofNat 64 i - testRsp).toNat = i := by
      have : testRsp + BitVec.ofNat 64 i - testRsp = BitVec.ofNat 64 i := by bv_omega
      rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (patchRwBytesOnlyList (mkRxRspMem mmapMremapBytes testRsp)
      [(testRsp, AsmCore.leBytes64 testRetAddr)]).read8 (testRsp + BitVec.ofNat 64 i) = _
    simp only [patchRwBytesOnlyList, List.foldl]
    unfold patchRwBytesOnly AsmCore.Mem.read8
    dsimp only []
    have hcond : (testRsp + BitVec.ofNat 64 i - testRsp).toNat < (AsmCore.leBytes64 testRetAddr).length := by
      rw [hsub]; exact hhi
    simp only [hcond, ↓reduceDIte]
    have hcell : (mkRxRspMem mmapMremapBytes testRsp).cells (testRsp + BitVec.ofNat 64 i) =
        some (some (Perm.rw, AsmCore.VmMeta.defaultMeta), 0#8) := by
      unfold mkRxRspMem; dsimp only []
      have hnc : ¬ (testRsp + BitVec.ofNat 64 i - testCodeBase).toNat < mmapMremapBytes.length :=
        fun hlt => hdisj_rsp i hi (by omega)
      have hnr : (testRsp + BitVec.ofNat 64 i - testRsp).toNat < 8 := by rw [hsub]; exact hi
      simp only [hnc, hnr, ↓reduceDIte, ↓reduceIte]
      rfl
    simp only [hcell, hsub]
    rfl
  have hs0_read64 : s0.mem.read64 testRsp = testRetAddr :=
    read64_of_leBytes64_slice fun i hi => (hs0_rsp_cells i hi).2.2
  have hcenvOk : SpecsX86.LeakageModel.classicCt.CallEnvOk cenv :=
    ⟨by change (testRsp &&& 0xF#64) = 8#64; decide,
     by change (0x1F80#32 &&& mxcsrCtrlMask) = 0x1F80#32; decide,
     by decide⟩
  have hvalidLayout : regPairEnc.validLayout cenv.rsp () 0#64 :=
    ⟨by change testRsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat; decide, hdisj_rsp⟩
  have hEntryOk : SpecsX86.CtEntryOk .classicCt (SpecsX86.CodeBytesLoaded testCodeBase mmapMremapBytes)
      testCodeBase allocEntryInv cenv s0 := by
    have hcode : SpecsX86.CodeBytesLoaded testCodeBase mmapMremapBytes s0.mem :=
      X86.Effects.patchRwBytesOnlyList_codeBytesLoaded (mkRxRspMem_codeLoaded mmapMremapBytes testRsp hbound)
    have halloc : allocEntryInv s0 := by
      refine allocEntryInv_perm_os
        { mem := mkRxRspMem mmapMremapBytes testRsp, os := { physMemAvail := 65536 } }
        s0 (funext hperm0) rfl ?_
      refine ⟨⟨mkRxRspMem_userVa mmapMremapBytes testRsp hbound (by decide),
        ⟨by change (0#64 &&& ~~~0#64) = 0#64; decide,
         by change (0#64 &&& ~~~SIGABRT_MASK) = 0#64; decide⟩,
        ⟨rfl, rfl, rfl⟩⟩, by change 65536 ≥ 16384; decide,
        mkRxRspMem_hasMmap4096 mmapMremapBytes testRsp hbound (by decide)⟩
    refine ⟨⟨rfl, rfl,
        by change (testRsp &&& 0xF#64) = 8#64; decide,
        rfl,
        by change (0x1F80#32 &&& mxcsrReservedMask) = 0#32; decide⟩,
      ?_, trivial, halloc, hcode⟩
    have hrsp : s0.readReg64 .rsp = testRsp := by
      simp [s0, CpuState.readReg64, RegFile.get, RegFile.set]
    dsimp only [SpecsX86.CallEnv.ofState, cenv]
    rw [hrsp, hs0_read64]
    simp only [s0]
    decide
  have hsat : s0.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ regPairEnc.pre () 0#64 0#64 s0 ∗ SpecsX86.emp := by
    refine sat_ret_pure_emp (by simp [s0, CpuState.readReg64, RegFile.get, RegFile.set]; exact ⟨rfl, rfl⟩) ?_
    refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
    dsimp only [rwGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have hi : (a - testRsp).toNat < 8 := by simpa [cenv, AsmCore.leBytes64] using hlt
      have ha_eq : testRsp + BitVec.ofNat 64 (a - testRsp).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      have hsp := hs0_rsp_cells (a - testRsp).toNat hi
      rw [ha_eq] at hsp
      exact ⟨hsp.2.2, hsp.1, hsp.2.1⟩
    · cases hc
  let ctPre : List X86.Effect :=
    [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
     .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64),
     .pc (testCodeBase + 24#64), .pc (testCodeBase + 27#64)]
  have hv400_s0 : X86.ValidMmapAddr s0.mem 0x400000#64 4096 :=
    (validMmapAddr_iff_perm_eq_t hperm0 _ _).mpr
      (mkRxRspMem_validMmapAddr_400000 mmapMremapBytes testRsp hbound (by decide))
  have hvm0_ph : vm0.physMemAvail = 65536 := rfl
  let qMm := vm0.mkQuery ctPre __NR_mmap 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
  have hv400 : X86.ValidMmapAddr (queryMemOf qMm) 0x400000#64 4096 := by
    have hp : ∀ a, (queryMemOf qMm).perm a = s0.mem.perm a := fun a => by
      rw [queryMemOf_perm]
      dsimp only [qMm, vm0, envPub]
      rw [mkQuery_perm, ofLinuxVmPub_ofState_perm]
    exact (validMmapAddr_iff_perm_eq_t hp _ _).mpr hv400_s0
  have hbase_eq : allocMmapBase movingAllocOracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW
      MMAP_FLAGS_PRIVATE_ANON = 0x400000#64 := by
    have hq_eq : movingAllocOracle qMm = .ret 0x400000#64 := by
      unfold movingAllocOracle
      have hcond1 : (qMm.nr == __NR_mmap && qMm.a1 == 4096#64 && qMm.a2 == MMAP_PROT_RW &&
          qMm.a3 == MMAP_FLAGS_PRIVATE_ANON && qMm.a5 == 0#64) = true := by decide
      have hqMm_rl : (queryOsOf qMm).rlimits = {} := rfl
      have hqMm_ph : (queryOsOf qMm).physMemAvail = 65536 := rfl
      simp only [hcond1, hv400, decide_true, ↓reduceIte]
      unfold pickMmapAtOutcomeTest
      simp only [AsmCore.LinuxOsState.rlimitAsExceeded, AsmCore.LinuxOsState.rlimitDataExceeded,
        hqMm_rl, hqMm_ph, show (MMAP_PROT_RW == MMAP_PROT_NONE) = false by decide,
        show (MMAP_PROT_RW == MMAP_PROT_READ) = false by decide,
        show (4096 ≤ 65536 : Prop) by decide, decide_true, Bool.not_true, Bool.and_false,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    unfold allocMmapBase
    change AllocOutcome.casesOn (movingAllocOracle qMm) (fun b => b) 0#64 0#64 = 0x400000#64
    rw [hq_eq]
  let vm1 := vm0.afterMmapAnon 0x400000#64 4096 MMAP_PROT_RW
  have hvm1_eq : vm1 = AllocVmPub.ofMemOs (vm0.toMem.mapZero 0x400000#64 4096)
      (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - 4096)).setVmAccounting
        (vm0.totalVm + 4096) (vm0.dataVm + 4096)).clearStackRange 0x400000#64 4096) :=
    afterMmapAnon_rw_eq (by decide) rfl rfl (by rw [hvm0_ph]; omega)
  let ct1 : List X86.Effect :=
    ctPre ++
    [.pc (testCodeBase + 32#64),
     .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, 0x400000#64],
     .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64), .memWrite 0x400000#64 8,
     .pc (testCodeBase + 40#64), .pc (testCodeBase + 43#64), .pc (testCodeBase + 48#64),
     .pc (testCodeBase + 53#64), .pc (testCodeBase + 59#64)]
  let qMr := vm1.mkQuery ct1 __NR_mremap 0x400000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
  have hvm0_toMem_perm : ∀ a, vm0.toMem.perm a = s0.mem.perm a := fun a =>
    ofLinuxVmPub_ofState_toMem_perm s0 a
  have hv400_vm0 : X86.ValidMmapAddr vm0.toMem 0x400000#64 4096 :=
    (validMmapAddr_iff_perm_eq_t hvm0_toMem_perm _ _).mpr hv400_s0
  have hqMr_perm : ∀ a, (queryMemOf qMr).perm a = (vm0.toMem.mapZero 0x400000#64 4096).perm a := fun a => by
    rw [queryMemOf_perm]
    simp only [qMr, AllocVmPub.mkQuery, hvm1_eq, AllocVmPub.ofMemOs]
  have hqMr_unmap_perm : ∀ a, ((queryMemOf qMr).unmapNonFrozen 0x400000#64 4096).perm a =
      (if (a - 0x400000#64).toNat < 4096 then none else s0.mem.perm a) := fun a => by
    by_cases h : (a - 0x400000#64).toNat < 4096
    · have hpa : (queryMemOf qMr).perm a = some Perm.rw := by
        have hcm := hv400_vm0.2.2.2.2.2
        have hnone : vm0.toMem.perm a = none := by
          have ha_eq : 0x400000#64 + BitVec.ofNat 64 (a - 0x400000#64).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
          have haux : ∀ (base : BitVec 64) (n k : Nat), k < n →
              vm0.toMem.allPerm (·.isNone) base n = true →
              vm0.toMem.perm (base + BitVec.ofNat 64 k) = none := by
            intro base n; induction n generalizing base with
            | zero => intro _ hk; omega
            | succ m ih =>
              intro k hk hall
              simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, Option.isNone_iff_eq_none] at hall
              cases k with
              | zero => simpa using hall.1
              | succ j =>
                have hadd : base + BitVec.ofNat 64 (j + 1) = (base + 1#64) + BitVec.ofNat 64 j := by
                  rw [BitVec.add_assoc, BitVec.add_comm 1#64, ← BitVec.ofNat_add]
                rw [hadd]; exact ih (base + 1#64) j (by omega) hall.2
          rw [← ha_eq]; exact haux 0x400000#64 4096 _ h (by simpa [AsmCore.Mem.canMap] using hcm)
        have hcond : (decide ((a - 0x400000#64).toNat < 4096) && !(vm0.toMem.perm a).mapped) = true := by
          simp only [h, decide_true, hnone, Option.mapped]; rfl
        rw [hqMr_perm a]; unfold AsmCore.Mem.perm AsmCore.Mem.mapZero; dsimp only []; rw [hcond]; rfl
      have hnf_a : ((queryMemOf qMr).perm a).frozen = false := by rw [hpa]; rfl
      simp only [h, ↓reduceIte]
      unfold AsmCore.Mem.perm AsmCore.Mem.unmapNonFrozen; dsimp only []
      simp only [h, hnf_a, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      have hpa := hqMr_perm a
      rw [← hvm0_toMem_perm a]
      have hun_eq : ((queryMemOf qMr).unmapNonFrozen 0x400000#64 4096).perm a = (queryMemOf qMr).perm a := by
        unfold AsmCore.Mem.perm AsmCore.Mem.unmapNonFrozen; dsimp only []
        simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hun_eq, hpa]
      unfold AsmCore.Mem.perm AsmCore.Mem.mapZero; dsimp only []
      simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hv500 : X86.ValidMmapAddr ((queryMemOf qMr).unmapNonFrozen 0x400000#64 4096) 0x500000#64 8192 := by
    have hbase500 := mkRxRspMem_validMmapAddr_500000 mmapMremapBytes testRsp
      (by rw [mmapMremapBytes_len]; omega) (by decide)
    refine ⟨hbase500.1, hbase500.2.1, hbase500.2.2.1, hbase500.2.2.2.1, hbase500.2.2.2.2.1, ?_⟩
    have haux : ∀ off rem, off + rem = 8192 →
        ((queryMemOf qMr).unmapNonFrozen 0x400000#64 4096).allPerm (·.isNone)
          (0x500000#64 + BitVec.ofNat 64 off) rem = true := by
      intro off rem; induction rem generalizing off with
      | zero => intro _; rfl
      | succ k ih =>
        intro hsum
        have hadd : (0x500000#64 + BitVec.ofNat 64 off).toNat = 0x500000 + off := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hdisj : ¬ ((0x500000#64 + BitVec.ofNat 64 off) - 0x400000#64).toNat < 4096 := by
          have h2 : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
          rw [BitVec.toNat_sub, hadd, h2]; omega
        have hp500 : ((queryMemOf qMr).unmapNonFrozen 0x400000#64 4096).perm
            (0x500000#64 + BitVec.ofNat 64 off) = none := by
          rw [hqMr_unmap_perm, ite_eq_right (fun h => absurd h hdisj)]
          have hnc : ¬ ((0x500000#64 + BitVec.ofNat 64 off) - testCodeBase).toNat < mmapMremapBytes.length := by
            have hcb : testCodeBase.toNat = 0x100000 := rfl
            rw [BitVec.toNat_sub, hadd, hcb, mmapMremapBytes_len]; omega
          have hnr : ¬ ((0x500000#64 + BitVec.ofNat 64 off) - testRsp).toNat < 8 := by
            have hr : testRsp.toNat = 0x200008 := rfl
            rw [BitVec.toNat_sub, hadd, hr]; omega
          rw [hperm0]
          unfold AsmCore.Mem.perm mkRxRspMem; dsimp only []
          simp only [hnc, hnr, ↓reduceDIte, ↓reduceIte]
        have hadd1 : (0x500000#64 + BitVec.ofNat 64 off) + 1#64 = 0x500000#64 + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [AsmCore.Mem.allPerm, hp500, Option.isNone_none, Bool.true_and, hadd1]
        exact ih (off + 1) (by omega)
    simpa [AsmCore.Mem.canMap] using haux 0 8192 (Nat.zero_add 8192)
  have hmret_eq : allocMremapRet movingAllocOracle vm1 ct1 0x400000#64 4096#64 8192#64 = 0x500000#64 := by
    have hq_eq : movingAllocOracle qMr = .ret 0x500000#64 := by
      unfold movingAllocOracle
      have hnot1 : (qMr.nr == __NR_mmap && qMr.a1 == 4096#64 && qMr.a2 == MMAP_PROT_RW &&
          qMr.a3 == MMAP_FLAGS_PRIVATE_ANON && qMr.a5 == 0#64) = false := by decide
      have his2 : (qMr.nr == __NR_mremap && qMr.a0 == 0x400000#64 && qMr.a1 == 4096#64 &&
          qMr.a2 == 8192#64 && qMr.a3 == MREMAP_MAYMOVE) = true := by decide
      have hrw : (queryMemOf qMr).allPerm (· == some Perm.rw) 0x400000#64 4096 = true := by
        have hp_vm : ∀ a, (queryMemOf qMr).perm a = vm1.toMem.perm a := fun a => by
          rw [queryMemOf_perm]; unfold AllocVmPub.toMem AsmCore.Mem.perm; dsimp only [qMr, AllocVmPub.mkQuery]
          cases vm1.perm a <;> rfl
        rw [allPerm_of_perm_eq_t hp_vm]
        exact afterMmapAnon_allPerm_rw (by decide) (by decide) rfl rfl
          (by rw [hvm0_ph]; omega) hv400_vm0.2.2.2.2.2
      have han : (queryMemOf qMr).allAnon 0x400000#64 4096 = true := by
        have han_vm := afterMmapAnon_allAnon (vm0 := vm0) (base := 0x400000#64) (len := 4096)
          (by decide) (by decide) rfl rfl (by rw [hvm0_ph]; omega) hv400_vm0.2.2.2.2.2
        have haux : ∀ a n, (queryMemOf qMr).allAnon a n = vm1.toMem.allAnon a n := by
          intro a n; induction n generalizing a with
          | zero => rfl
          | succ k ih =>
            have ha1 : (queryMemOf qMr).isAnon a = vm1.toMem.isAnon a := by
              rw [queryMemOf_isAnon]
              simp only [qMr, AllocVmPub.mkQuery, AllocVmPub.toMem, AsmCore.Mem.isAnon]
              cases vm1.perm a <;> rfl
            simp only [AsmCore.Mem.allAnon, ha1, ih (a + 1#64)]
        rw [haux]; exact han_vm
      have hos_rl : (queryOsOf qMr).rlimitAsExceeded 4096 = false ∧
          (queryOsOf qMr).rlimitDataExceeded 4096 = false ∧
          8192 ≤ (queryOsOf qMr).physMemAvail + 4096 := by
        have hqOs_rl : (queryOsOf qMr).rlimits = {} := by
          change vm1.rlimits = {}; rw [hvm1_eq]; rfl
        have hqOs_ph : (queryOsOf qMr).physMemAvail = 65536 - 4096 := by
          change vm1.physMemAvail = 65536 - 4096; rw [hvm1_eq]; rfl
        refine ⟨by simp [AsmCore.LinuxOsState.rlimitAsExceeded, hqOs_rl],
          by simp [AsmCore.LinuxOsState.rlimitDataExceeded, hqOs_rl],
          by omega⟩
      simp only [hnot1, his2, hv500, hrw, han, hos_rl.1, hos_rl.2.1, hos_rl.2.2,
        decide_true, Bool.not_false, Bool.or_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    unfold allocMremapRet; rw [hq_eq]
  have htrace_eq : mmapMremapTrace movingAllocOracle cenv envPub =
      ct1 ++
      [.pc (testCodeBase + 64#64),
       .svcObs __NR_mremap [0x400000#64, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, 0x500000#64],
       .pc (testCodeBase + 66#64), .pc (testCodeBase + 69#64), .branch false,
       .pc (testCodeBase + 71#64), .pc (testCodeBase + 74#64), .memRead 0x500000#64 8,
       .pc (testCodeBase + 77#64), .memRead (0x500000#64 + 4096#64) 8,
       .pc (testCodeBase + 84#64), .pc (testCodeBase + 87#64), .pc (testCodeBase + 90#64),
       .pc (testCodeBase + 95#64), .pc (testCodeBase + 100#64),
       .svcObs __NR_munmap [0x500000#64, 8192#64, 0#64],
       .pc (testCodeBase + 102#64), .pc (testCodeBase + 105#64), .memRead cenv.rsp 8] := by
    unfold mmapMremapTrace
    change (let base := allocMmapBase movingAllocOracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON; _) = _
    dsimp only []
    rw [hbase_eq]
    have hm' : allocMremapRet movingAllocOracle vm1 ct1 0x400000#64 4096#64 8192#64 = 0x500000#64 := hmret_eq
    change (if (allocMremapRet movingAllocOracle vm1 ct1 0x400000#64 4096#64 8192#64).msb then _ else _) = _
    rw [hm', show (0x500000#64 : BitVec 64).msb = false by decide]
    rfl
  refine ⟨movingAllocOracle, cenv, envPub, s0, 0x400000#64, 0x500000#64,
    movingAllocOracle_valid, hcenvOk, hvalidLayout, hEntryOk, rfl, hsat,
    rfl, rfl, by decide, ?_, ?_, ?_⟩
  · rw [htrace_eq]; simp only [List.mem_append, List.mem_cons, true_or, or_true]
  · rw [htrace_eq]; simp only [List.mem_append, List.mem_cons, true_or, or_true]
  · rw [htrace_eq]; simp only [List.mem_append, List.mem_cons, true_or, or_true]

/-! ## 4. Positive Test 2: `EnvModel.linuxAlloc` + Strictly Demonic `SYS_getrandom` (`318`) -/

/-- 79-byte x86-64 allocating subroutine combining non-fixed `SYS_mmap(4096)` with strictly demonic
    `SYS_getrandom(8)`: computes `(s ^^^ rand) ^^^ rand = s` and unmaps cleanly. -/
def allocGetrandomBytes : List (BitVec 8) :=
  bMovR8Rsi ++ bXorEdiEdi ++ bMovEsi4096 ++ bMovEdx3 ++ bMovR10d22 ++ bXorR9dR9d ++
  bMovEax9 ++ bSyscall ++ bMovR9Rax ++ bMovRdiRax ++ bMovEsi8 ++ bXorEdxEdx ++
  bMovEax318 ++ bSyscall ++ bLoadRdxR9 ++ bXorR8Rdx ++ bXorR8Rdx ++ bMovRdiR9 ++
  bMovEsi4096 ++ bMovEax11 ++ bSyscall ++ bMovRaxR8 ++ bRet

private theorem allocGetrandomBytes_len : allocGetrandomBytes.length = 79 := by decide +kernel

/-- Public constant-time trace emitted by `allocGetrandomBytes` (independent of both the secret `s`
    and the strictly demonic `SYS_getrandom` output bytes). -/
noncomputable def allocGetrandomTrace
    (oracle : SpecsX86.AllocOracle) (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) :
    List X86.Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ctPre : List X86.Effect :=
    [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 5#64),
     .pc (testCodeBase + 10#64), .pc (testCodeBase + 15#64), .pc (testCodeBase + 21#64),
     .pc (testCodeBase + 24#64)]
  let base := allocMmapBase oracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  ctPre ++
  [.pc (testCodeBase + 29#64),
   .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
   .pc (testCodeBase + 31#64), .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64),
   .pc (testCodeBase + 42#64), .pc (testCodeBase + 44#64),
   .pc (testCodeBase + 49#64),
   .svcObs __NR_getrandom [base, 8#64, 0#64],
   .memWrite base 8,
   .syscall (.getrandom 8 0#32 8#64),
   .pc (testCodeBase + 51#64), .memRead base 8,
   .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64),
   .pc (testCodeBase + 60#64), .pc (testCodeBase + 63#64), .pc (testCodeBase + 68#64),
   .pc (testCodeBase + 73#64), .svcObs __NR_munmap [base, 4096#64, 0#64],
   .pc (testCodeBase + 75#64), .pc (testCodeBase + 78#64), .memRead cenv.rsp 8]

/-- End-to-end inhabited `SpecsX86.ComputesCT .classicCt EnvModel.linuxAllocRand` combining
    non-fixed `SYS_mmap` with strictly demonic `SYS_getrandom` (`318`). -/
theorem allocGetrandom_computesCt :
    SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.linuxAllocRand
      (SpecsX86.CodeBytesLoaded testCodeBase allocGetrandomBytes) testCodeBase
      (fun _ s => s) regPairEnc .sysv allocEntryInv := by
  refine computesCt_linuxAllocRand_of_allocCtExecRand _ testCodeBase (fun _ s => s) regPairEnc .sysv
    (fun _ h => allocEntryInv_wf h)
    (regPairEnc_total_alloc allocGetrandomBytes (by rw [allocGetrandomBytes_len]; omega))
    (fun oracle cenv envPub _ _ => allocGetrandomTrace oracle cenv envPub) ?_
  intro oracle horacle cenv envPub _ p _ s R s0 h_ret h_pre h_fr
    hentry hpub hret_h hpre_h hfr_h hd_rp hd_rp_fr hm_all
  have hcode0 : SpecsX86.CodeBytesLoaded testCodeBase allocGetrandomBytes s0.mem := hentry.2.2.2.2
  have hpre_eq : h_pre = SpecsX86.Heap.empty ∧ s0.readReg64 .rdi = p ∧ s0.readReg64 .rsi = s := hpre_h
  obtain ⟨rfl, _, hrsi0⟩ := hpre_eq
  have hret_g : toGroundHeap h_ret = rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr) :=
    pointsTo64_holds_eq_rwGroundHeap hret_h
  have hown0_eq : (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty) =
      rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr) := by
    rw [hret_g]; apply AtomSep.GroundHeap.ext
    · funext a; simp only [AtomSep.GroundHeap.union, toGroundHeap, SpecsX86.Heap.empty]
      cases (rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)).phys a <;> rfl
    · funext γ; rfl
    · funext γ k; rfl
  let hRetG := rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hslice : ∀ (off : Nat) (bs : List (BitVec 8)),
      off + bs.length ≤ allocGetrandomBytes.length →
      (allocGetrandomBytes.drop off).take bs.length = bs →
      SpecsX86.CodeBytesLoaded (testCodeBase + BitVec.ofNat 64 off) bs s0.mem :=
    fun off bs hle hs => codeBytesLoaded_slice_eq hcode0 hle hs
  have hrsp0 : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
  let ctPre : List X86.Effect :=
    [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 5#64),
     .pc (testCodeBase + 10#64), .pc (testCodeBase + 15#64), .pc (testCodeBase + 21#64),
     .pc (testCodeBase + 24#64)]
  -- Prefix off 0..29 (mov r8, rsi; xor edi, edi; mov esi, 4096; mov edx, 3; mov r10d, 0x22; xor r9d, r9d; mov eax, 9):
  have hPre : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
      (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 29#64 ∧ vm' = vm0 ∧ ct' = ctPre ∧
        h_post = hRetG ∧ CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = s ∧
        sf.readReg64 .rdi = 0#64 ∧ sf.readReg64 .rsi = 4096#64 ∧ sf.readReg64 .rdx = MMAP_PROT_RW ∧
        sf.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ sf.readReg64 .r9 = 0#64 ∧
        sf.readReg64 .rax = __NR_mmap) := by
    have s1 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 0#64) (vm := vm0) (ct := [])
      (P := fun st h_own => st = s0 ∧ h_own = hRetG)
      (hslice 0 bMovR8Rsi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR8Rsi
    have h1 : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
        (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
        (fun pc' vm' ct' sf h_post =>
          pc' = testCodeBase + 3#64 ∧ vm' = vm0 ∧ ct' = [.pc (testCodeBase + 0#64)] ∧
          h_post = hRetG ∧ CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = s) := by
      have s1' : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
          (fun st h_own => st = s0 ∧ h_own = hRetG)
          (fun pc' vm' ct' sf h_post =>
            pc' = testCodeBase + BitVec.ofNat 64 bMovR8Rsi.length ∧ vm' = vm0 ∧
            ct' = [] ++ [.pc testCodeBase] ∧
            ∃ sPrev, (sPrev = s0 ∧ h_post = hRetG) ∧
              sf = (sPrev.writeReg64 .r8 (sPrev.readReg64 .rsi)).setRip
                (testCodeBase + BitVec.ofNat 64 bMovR8Rsi.length)) := by
        simpa [BitVec.add_zero] using s1
      exact allocConseq s1'
        (by rintro _ _ ⟨rfl, ho⟩; exact ⟨rfl, ho.trans hown0_eq⟩)
        (by
          rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hsp, ho⟩, rfl⟩
          rw [hsp]
          exact ⟨hpc.trans (by decide), hvm, hct, ho,
            callerMeta_of_writeCallerReg (CallerMetaPreserved.refl s0) rfl,
            by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrsi0⟩)
    have s2 := allocStep_xor32_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 3#64) (vm := vm0) (ct := [.pc (testCodeBase + 0#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s)
      (hslice 3 bXorEdiEdi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorEdiEdi
    have s3 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 5#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧
        st.readReg64 .rdi = 0#64)
      (hslice 5 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
    have s4 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 10#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 5#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64)
      (hslice 10 bMovEdx3 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEdx3 (by decide)
    have s5 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 15#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 5#64),
        .pc (testCodeBase + 10#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW)
      (hslice 15 bMovR10d22 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR10d22 (by decide)
    have s6 := allocStep_xor32_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 21#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 5#64),
        .pc (testCodeBase + 10#64), .pc (testCodeBase + 15#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW ∧
        st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON)
      (hslice 21 bXorR9dR9d (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorR9dR9d
    have s7 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 24#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 5#64),
        .pc (testCodeBase + 10#64), .pc (testCodeBase + 15#64), .pc (testCodeBase + 21#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW ∧
        st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ st.readReg64 .r9 = 0#64)
      (hslice 24 bMovEax9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax9 (by decide)
    have h2 := allocBind h1 s2 (by rintro _ _ _ _ _ ⟨hpc, hvm, hct, h⟩; exact ⟨hpc, hvm, hct, h⟩)
    have h3 := allocBind h2 s3 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8⟩, hregs, hdf, hmx, hfs, hgs⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr8,
        by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t]⟩)
    have h4 := allocBind h3 s4 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have h5 := allocBind h4 s5 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
    have h6 := allocBind h5 s6 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
    have h7 := allocBind h6 s7 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx, hr10⟩, hregs, hdf, hmx, hfs, hgs⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr8,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdi,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrsi,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr10,
        by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t]⟩)
    exact allocConseq h7 (fun _ _ h => h) (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx, hr10, hr9⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr10,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
  let base := allocMmapBase oracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  let ct29 : List X86.Effect :=
    ctPre ++ [.pc (testCodeBase + 29#64),
      .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
  -- Step SYS_mmap (off 29):
  have hAfterMmap : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
      (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 31#64 ∧ vm' = vm1 ∧ ct' = ct29 ∧
        X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_post = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = s ∧ sf.readReg64 .rax = base) :=
    AllocCtExec.bind_state hPre fun _ _ _ sPre _ ⟨hpc, hvm, hct, ho, hc, hr8, hrdi, hrsi, hrdx, hr10, hr9, hrax⟩ => by
      subst hpc; subst hvm; subst hct; subst ho
      have hready := mmapAnonReady_of_allocEntryInv hentry.2.2.2.1 hpub
      have hrsi_r : (X86Regs.ofState sPre).readReg64 .rsi = 4096#64 := hrsi
      have hr10_r : (X86Regs.ofState sPre).readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := hr10
      have hstep := AllocCtExec.step_mmap_anon_rw (oracle := oracle) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 29#64) (vm := vm0) (ct := ctPre)
        (rb := X86Regs.ofState sPre) (h_prev := hRetG)
        (hslice 29 bSyscall (by decide +kernel) (by decide +kernel))
        hrax hrdx hr9 (by rw [hrsi_r, hr10_r]; exact hready)
      refine allocConseqInv hstep (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
        (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', hval', ⟨rcx', r11', hregs'⟩, hd', hp'⟩ => by
          have hrdi_s : (X86Regs.ofState sPre).readReg64 .rdi = 0#64 := hrdi
          have hrsi_s : (X86Regs.ofState sPre).readReg64 .rsi = 4096#64 := hrsi
          have hr10_s : (X86Regs.ofState sPre).readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := hr10
          simp only [hrdi_s, hrsi_s, hr10_s, pageAlignUp_4096] at hvm' hct' hval' hregs' hd' hp'
          have hr8' : sf.readReg64 .r8 = s := by
            have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
            simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
              RegFile.get, RegFile.set] using this.trans hr8
          have hrax' : sf.readReg64 .rax = base := by
            have := congrArg (fun x : X86Regs => x.regs.get .rax) hregs'
            simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
              RegFile.get, RegFile.set] using this
          exact ⟨hpc'.trans (by decide), hvm', hct', hval', hd', hp',
            callerMeta_of_afterSyscall hc hregs' hinv'.fsBase_eq hinv'.gsBase_eq, hr8', hrax'⟩)
  -- Setup getrandom args (off 31..49): mov r9, rax; mov rdi, rax; mov esi, 8; xor edx, edx; mov eax, 318
  let ct49 := ct29 ++
    [.pc (testCodeBase + 31#64), .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64),
     .pc (testCodeBase + 42#64), .pc (testCodeBase + 44#64)]
  have hBeforeGr : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
      (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 49#64 ∧ vm' = vm1 ∧ ct' = ct49 ∧
        X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_post = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = s ∧ sf.readReg64 .r9 = base ∧
        sf.readReg64 .rdi = base ∧ sf.readReg64 .rsi = 8#64 ∧ sf.readReg64 .rdx = 0#64 ∧
        sf.readReg64 .rax = __NR_getrandom) := by
    have sg1 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 31#64) (vm := vm1) (ct := ct29)
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .rax = base)
      (hslice 31 bMovR9Rax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR9Rax
    have sg2 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 34#64) (vm := vm1) (ct := ct29 ++ [.pc (testCodeBase + 31#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .rax = base ∧
        st.readReg64 .r9 = base)
      (hslice 34 bMovRdiRax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRdiRax
    have sg3 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 37#64) (vm := vm1)
      (ct := ct29 ++ [.pc (testCodeBase + 31#64), .pc (testCodeBase + 34#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .r9 = base ∧
        st.readReg64 .rdi = base)
      (hslice 37 bMovEsi8 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi8 (by decide)
    have sg4 := allocStep_xor32_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 42#64) (vm := vm1)
      (ct := ct29 ++ [.pc (testCodeBase + 31#64), .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .r9 = base ∧
        st.readReg64 .rdi = base ∧ st.readReg64 .rsi = 8#64)
      (hslice 42 bXorEdxEdx (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorEdxEdx
    have sg5 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 44#64) (vm := vm1)
      (ct := ct29 ++ [.pc (testCodeBase + 31#64), .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64),
        .pc (testCodeBase + 42#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .r9 = base ∧
        st.readReg64 .rdi = base ∧ st.readReg64 .rsi = 8#64 ∧ st.readReg64 .rdx = 0#64)
      (hslice 44 bMovEax318 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax318 (by decide)
    have g1 := allocBind hAfterMmap sg1 (by rintro _ _ _ _ _ ⟨hpc, hvm, hct, h⟩; exact ⟨hpc, hvm, hct, h⟩)
    have g2 := allocBind g1 sg2 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr8, hrax⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrax⟩)
    have g3 := allocBind g2 sg3 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr8, hrax, hr9⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrax⟩)
    have g4 := allocBind g3 sg4 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr8, hr9, hrdi⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have g5 := allocBind g4 sg5 (fun pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr8, hr9, hrdi, hrsi⟩, hregs, hdf, hmx, hfs, hgs⟩ =>
      ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr8,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr9,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdi,
        by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrsi,
        by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t]⟩)
    exact allocConseq g5 (fun _ _ h => h) (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc, hr8, hr9, hrdi, hrsi, hrdx⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
  -- Split the 4096-byte page into `[base, +8)` ++ `[base+8, +4088)` for strictly demonic `SYS_getrandom(8)`:
  refine AllocCtExec.bind_state hBeforeGr.toRand fun _ _ _ sGr _ ⟨hpc, hvm, hct, hv0, hd_pg, ho_pg, hc_gr, hr8, hr9, hrdi, hrsi, hrdx, hrax⟩ => ?_
  subst hpc; subst hvm; subst hct; subst ho_pg
  have hrep_split : List.replicate 4096 (0#8) = List.replicate 8 (0#8) ++ List.replicate 4088 (0#8) := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_replicate]
    · intro i h1 h2
      by_cases hlt : i < 8
      · simp only [List.getElem_append_left (show i < (List.replicate 8 (0#8)).length by rw [List.length_replicate]; exact hlt),
          List.getElem_replicate]
      · simp only [List.getElem_append_right (show (List.replicate 8 (0#8)).length ≤ i by rw [List.length_replicate]; omega),
          List.getElem_replicate]
  have ⟨hd_8_tail, hunion_8_tail⟩ := rwGroundHeap_append base (List.replicate 8 0#8) (List.replicate 4088 0#8)
    (by simp only [List.length_replicate]; decide)
  rw [← hrep_split, List.length_replicate] at hunion_8_tail
  rw [List.length_replicate] at hd_8_tail
  let hTail := rwGroundHeap (base + 8#64) (List.replicate 4088 0#8)
  have hd_pg_split : ((rwGroundHeap base (List.replicate 8 0#8)).union hTail).Disjoint hRetG := by
    rw [hunion_8_tail]; exact hd_pg
  have hd_8_ret : (rwGroundHeap base (List.replicate 8 0#8)).Disjoint hRetG :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_right_fst (AtomSep.GroundHeap.disjoint_symm hd_pg_split))
  have hd_tail_ret : hTail.Disjoint hRetG :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_right_snd hd_8_tail (AtomSep.GroundHeap.disjoint_symm hd_pg_split))
  have hd_8_rest : (rwGroundHeap base (List.replicate 8 0#8)).Disjoint (hTail.union hRetG) :=
    AtomSep.GroundHeap.disjoint_symm
      (gh_disjoint_union_left (AtomSep.GroundHeap.disjoint_symm hd_8_tail)
        (AtomSep.GroundHeap.disjoint_symm hd_8_ret))
  have hrdi_gr : (X86Regs.ofState sGr).readReg64 .rdi = base := hrdi
  have hrsi_gr : (X86Regs.ofState sGr).readReg64 .rsi = 8#64 := hrsi
  have hrdx_gr : (X86Regs.ofState sGr).readReg64 .rdx = 0#64 := hrdx
  have hstepGr := AllocCtExec.step_getrandom oracle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 49#64) (vm := vm1) (ct := ct49)
    (rb := X86Regs.ofState sGr) (oldBs := List.replicate 8 0#8) (h_rest := hTail.union hRetG)
    (hslice 49 bSyscall (by decide +kernel) (by decide +kernel)) hrax
    (by rw [hrdx_gr]; decide) (by rw [hrdx_gr]; decide)
    (by rw [hrsi_gr]; decide) (by rw [hrsi_gr]; decide)
    (by rw [hrsi_gr, List.length_replicate]; decide)
  let ct51 := ct49 ++
    [.pc (testCodeBase + 49#64), .svcObs __NR_getrandom [base, 8#64, 0#64],
     .memWrite base 8, .syscall (.getrandom 8 0#32 8#64)]
  have hGrDone : AllocCtExecRand oracle s0 (toGroundHeap h_fr) (testCodeBase + 49#64) vm1 ct49
      (fun st h_own => st = sGr ∧ h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG)
      (fun pc' vm' ct' sf h_post =>
        pc' = testCodeBase + 51#64 ∧ vm' = vm1 ∧ ct' = ct51 ∧
        CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = s ∧ sf.readReg64 .r9 = base ∧
        ∃ randBs : List (BitVec 8), randBs.length = 8 ∧
          (rwGroundHeap base randBs).Disjoint (hTail.union hRetG) ∧
          h_post = (rwGroundHeap base randBs).union (hTail.union hRetG)) :=
    allocConseqInv hstepGr
      (by
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨rfl, by rw [hrdi_gr]; exact hd_8_rest,
          by rw [hrdi_gr, ← groundHeap_union_assoc, hunion_8_tail]⟩)
      (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', ⟨rcx', r11', hregs'⟩, randBs, hrandLen, hd_rand, ho_rand⟩ => by
        simp only [hrdi_gr, hrsi_gr, hrdx_gr] at hct' hrandLen hd_rand ho_rand
        have hr8' : sf.readReg64 .r8 = s := by
          have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
          simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
            RegFile.get, RegFile.set] using this.trans hr8
        have hr9' : sf.readReg64 .r9 = base := by
          have := congrArg (fun x : X86Regs => x.regs.get .r9) hregs'
          simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
            RegFile.get, RegFile.set] using this.trans hr9
        exact ⟨hpc'.trans (by decide), hvm', by simpa [List.append_assoc] using hct',
          callerMeta_of_afterSyscall hc_gr hregs' hinv'.fsBase_eq hinv'.gsBase_eq,
          hr8', hr9', randBs, hrandLen, hd_rand, ho_rand⟩)
  refine AllocCtExec.bind_state hGrDone
    fun _ _ _ sPostGr hPostGr ⟨hpc_g, hvm_g, hct_g, hc_pg, hr8_g, hr9_g, randBs, hrandLen, hd_rand, ho_rand⟩ => ?_
  subst hpc_g; subst hvm_g; subst hct_g; subst ho_rand
  -- Recombine `randBs ++ replicate 4088 0#8` into one 4096-byte page `pageBs`!
  let pageBs : List (BitVec 8) := randBs ++ List.replicate 4088 0#8
  have hpageBs_len : pageBs.length = 4096 := by
    simp only [pageBs, List.length_append, List.length_replicate, hrandLen]
  have ⟨hd_r_t, hunion_r_t⟩ := rwGroundHeap_append base randBs (List.replicate 4088 0#8)
    (by simp only [List.length_replicate, hrandLen]; decide)
  rw [hrandLen] at hd_r_t hunion_r_t
  have hd_rand_ret : (rwGroundHeap base randBs).Disjoint hRetG :=
    gh_disjoint_union_right_snd hd_tail_ret hd_rand
  have hd_page_ret : (rwGroundHeap base pageBs).Disjoint hRetG := by
    dsimp only [pageBs]; rw [← hunion_r_t]
    exact gh_disjoint_union_left hd_rand_ret hd_tail_ret
  have hown_page : (rwGroundHeap base randBs).union (hTail.union hRetG) =
      (rwGroundHeap base pageBs).union hRetG := by
    rw [← groundHeap_union_assoc, hunion_r_t]
  let randVal : BitVec 64 := bv64OfBytes8 randBs
  -- off 51: mov rdx, [r9]; off 54: xor r8, rdx; off 57: xor r8, rdx;
  -- off 60: mov rdi, r9; off 63: mov esi, 4096; off 68: mov eax, 11; off 73: syscall;
  -- off 75: mov rax, r8; off 78: ret
  have h51 := allocStep_load64_r9 (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 51#64) (base := base) (vm := vm1) (ct := ct51)
    (bs := pageBs) (h_rest := hRetG) (bsCode := bLoadRdxR9) (dst := .rdx) (disp := 0) (val := randVal)
    (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .r9 = base)
    (hslice 51 bLoadRdxR9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_loadRdxR9
    (by omega) (by omega) (fun i hi => by
      simp only [Nat.zero_add, pageBs, List.getElem_append_left (show i < randBs.length by omega)]
      exact leBytes64_bv64OfBytes8 randBs hrandLen i hi)
  have st54 := allocStep_xor64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 54#64) (vm := vm1)
    (ct := ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8])
    (P := fun st h_own => h_own = (rwGroundHeap base pageBs).union hRetG ∧
      CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .r9 = base ∧
      st.readReg64 .rdx = randVal)
    (hslice 54 bXorR8Rdx (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorR8Rdx
  have st57 := allocStep_xor64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 57#64) (vm := vm1)
    (ct := ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8, .pc (testCodeBase + 54#64)])
    (P := fun st h_own => h_own = (rwGroundHeap base pageBs).union hRetG ∧
      CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ^^^ randVal ∧ st.readReg64 .r9 = base ∧
      st.readReg64 .rdx = randVal)
    (hslice 57 bXorR8Rdx (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorR8Rdx
  have st60 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 60#64) (vm := vm1)
    (ct := ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8,
      .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64)])
    (P := fun st h_own => h_own = (rwGroundHeap base pageBs).union hRetG ∧
      CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .r9 = base)
    (hslice 60 bMovRdiR9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRdiR9
  have st63 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 63#64) (vm := vm1)
    (ct := ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8,
      .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64), .pc (testCodeBase + 60#64)])
    (P := fun st h_own => h_own = (rwGroundHeap base pageBs).union hRetG ∧
      CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .rdi = base)
    (hslice 63 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
  have st68 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 68#64) (vm := vm1)
    (ct := ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8,
      .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64), .pc (testCodeBase + 60#64),
      .pc (testCodeBase + 63#64)])
    (P := fun st h_own => h_own = (rwGroundHeap base pageBs).union hRetG ∧
      CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s ∧ st.readReg64 .rdi = base ∧
      st.readReg64 .rsi = 4096#64)
    (hslice 68 bMovEax11 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax11 (by decide)
  have h54 := allocBind h51 st54 (by
    rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, ho, sp, ⟨hc, hr8, hr9⟩, rfl⟩
    exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc, BitVec.add_zero] using hct, ho,
      callerMeta_of_writeCallerReg hc rfl,
      by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
      by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
      by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
  have h57 := allocBind h54 st57 (fun pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hr9, hrdx⟩, hregs, hdf, hmx, hfs, hgs⟩ =>
    ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
      callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
      by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t, hr8, hrdx],
      by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr9,
      by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdx⟩)
  have h60 := allocBind h57 st60 (fun pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hr9, hrdx⟩, hregs, hdf, hmx, hfs, hgs⟩ =>
    ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
      callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
      by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t, hr8, hrdx, BitVec.xor_assoc,
             BitVec.xor_self, BitVec.xor_zero],
      by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr9⟩)
  have h63 := allocBind h60 st63 (by
    rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hr9⟩, rfl⟩
    exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
      callerMeta_of_writeCallerReg hc rfl,
      by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
      by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr9⟩)
  have h68 := allocBind h63 st68 (by
    rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi⟩, rfl⟩
    exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
      callerMeta_of_writeCallerReg hc rfl,
      by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
      by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
      by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
  have h68_pre := allocConseq
    (P' := fun st h => st = sPostGr ∧ h = (rwGroundHeap base randBs).union (hTail.union hRetG))
    h68
    (by rintro _ _ ⟨rfl, ho⟩; exact ⟨hr9_g, hd_page_ret, ho.trans hown_page, hc_pg, hr8_g, hr9_g⟩)
    (fun _ _ _ _ _ h => h)
  refine AllocCtExec.bind_state h68_pre.toRand fun _ _ _ sUn _ ⟨hpc_u, hvm_u, hct_u, sp_u, ⟨ho_u, hc_u0, hr8_u0, hrdi_u0, hrsi_u0⟩, hsUn_eq⟩ => ?_
  have hpc_u' : testCodeBase + 68#64 + BitVec.ofNat 64 bMovEax11.length = testCodeBase + 73#64 := by decide
  rw [hpc_u'] at hpc_u
  have hct_u' : (ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8,
      .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64), .pc (testCodeBase + 60#64),
      .pc (testCodeBase + 63#64)]) ++ [.pc (testCodeBase + 68#64)] =
    ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8,
      .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64), .pc (testCodeBase + 60#64),
      .pc (testCodeBase + 63#64), .pc (testCodeBase + 68#64)] := by
    simp [List.append_assoc]
  rw [hct_u'] at hct_u
  subst hpc_u; subst hvm_u; subst hct_u; subst ho_u
  have hc_u : CallerMetaPreserved s0 sUn := by rw [hsUn_eq]; exact callerMeta_of_writeCallerReg hc_u0 rfl
  have hr8_u : sUn.readReg64 .r8 = s := by
    rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8_u0
  have hrdi_u : sUn.readReg64 .rdi = base := by
    rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi_u0
  have hrsi_u : sUn.readReg64 .rsi = 4096#64 := by
    rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi_u0
  have hrax_u : sUn.readReg64 .rax = __NR_munmap := by
    rw [hsUn_eq]; simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide
  have hstepUn := AllocCtExec.step_munmap oracle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 73#64) (vm := vm1)
    (ct := ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8,
      .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64), .pc (testCodeBase + 60#64),
      .pc (testCodeBase + 63#64), .pc (testCodeBase + 68#64)])
    (rb := X86Regs.ofState sUn) (h_free := rwGroundHeap base pageBs) (h_rest := hRetG)
    (hslice 73 bSyscall (by decide +kernel) (by decide +kernel)) hrax_u
    (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u]; exact hv0.2.2.2.1)
    (by rw [show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u]; decide)
    (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
            show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
        exact hv0.2.2.2.2.1)
    (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
            show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
        have hvm0_eq : AllocVmPub.ofState s0 = vm0 := by dsimp only [vm0]; rw [← hpub]; rfl
        have hrlAs0 : vm0.rlimits.rlimAs = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.2.2.as_unbounded
        have hrlData0 : vm0.rlimits.rlimData = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.2.2.data_unbounded
        have hphys0 : vm0.physMemAvail ≥ 16384 := by rw [← hvm0_eq]; exact hentry.2.2.2.1.2.1
        exact afterMmap_allNotFrozen (by decide) (by decide) hrlAs0 hrlData0 (by omega) hv0.2.2.2.2.2)
    (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
            show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
        exact rwGroundHeap_cover hpageBs_len)
  let vm2 := vm1.afterMunmap base 4096
  let ct75 := ct51 ++ [.pc (testCodeBase + 51#64), .memRead base 8,
    .pc (testCodeBase + 54#64), .pc (testCodeBase + 57#64), .pc (testCodeBase + 60#64),
    .pc (testCodeBase + 63#64), .pc (testCodeBase + 68#64),
    .pc (testCodeBase + 73#64), .svcObs __NR_munmap [base, 4096#64, 0#64]]
  have st75 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 75#64) (vm := vm2) (ct := ct75)
    (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = s)
    (hslice 75 bMovRaxR8 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRaxR8
  have st78 := allocStep_ret (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
    (pc := testCodeBase + 78#64) (rsp := cenv.rsp) (retAddr := cenv.retAddr)
    (vm := vm2) (ct := ct75 ++ [.pc (testCodeBase + 75#64)])
    (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .rax = s)
    (hslice 78 bRet (by decide +kernel) (by decide +kernel))
  have h75 := allocBindInv hstepUn st75 (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', ⟨rcx', r11', hregs'⟩, hp'⟩ => by
    have hrdi_s : (X86Regs.ofState sUn).readReg64 .rdi = base := hrdi_u
    have hrsi_s : (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 := hrsi_u
    simp only [hrdi_s, hrsi_s, pageAlignUp_4096] at hvm' hct'
    have hr8' : sf.readReg64 .r8 = s := by
      have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
      simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64,
        RegFile.get, RegFile.set] using this.trans hr8_u
    exact ⟨hpc'.trans (by decide), hvm', by simpa [List.append_assoc] using hct', hp',
      callerMeta_of_afterSyscall hc_u hregs' hinv'.fsBase_eq hinv'.gsBase_eq, hr8'⟩)
  have h78 := allocBind h75 st78 (by
    rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8⟩, rfl⟩
    have hc' : CallerMetaPreserved s0
        ((sp.writeReg64 .rax (sp.readReg64 .r8)).setRip
          (testCodeBase + 75#64 + BitVec.ofNat 64 bMovRaxR8.length)) :=
      callerMeta_of_writeCallerReg hc rfl
    exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct,
      hc'.1.trans hrsp0, ho, hc',
      by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr8⟩)
  exact (allocConseq h78 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, hd_page_ret, rfl⟩) (by
    rintro pc' vm' ct' sf h_post ⟨hpc, _, hct, ho, sp, ⟨hc, hrax⟩, rfl⟩
    refine ⟨hpc, ?_, callingConventionPreserved_of_ret hentry hc,
      hRetG, AtomSep.GroundHeap.empty,
      gh_disjoint_empty_right hRetG,
      by rw [gh_union_empty_right, ho]; exact AtomSep.GroundHeap.sub_refl _,
      pointsTo64_holds_rwGroundHeap cenv.rsp cenv.retAddr,
      ⟨rfl, by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax⟩⟩
    unfold allocGetrandomTrace
    simpa [ct75, ct51, ct49, ct29, ctPre, base, vm0, List.append_assoc] using hct)).toRand

/-! ## 5. Positive Test 3: Direct `X86.ReachesEffHistInv` Allocating `ComputesCT` Proof -/

/-- 59-byte x86-64 allocating subroutine computing `p + s` via non-fixed `SYS_mmap(4096)` and
    `SYS_munmap(4096)` using strictly flag-deterministic pure instructions (`undefFlags = {}`),
    verified directly through `X86.ReachesEffHistInv` and
    `computesCt_linuxAlloc_of_reachesEffHistInv`. -/
def histAllocBytes : List (BitVec 8) :=
  bAddRdiRsi ++ bMovR8Rdi ++ bMovEdi0 ++ bMovEsi4096 ++ bMovEdx3 ++
  bMovR10d22 ++ bMovR9d0 ++ bMovEax9 ++ bSyscall ++
  bMovRdiRax ++ bMovEsi4096 ++ bMovEax11 ++ bSyscall ++
  bMovRaxR8 ++ bRet

private theorem histAllocBytes_len : histAllocBytes.length = 59 := by decide +kernel

/-- Public constant-time trace emitted by `histAllocBytes` as a pure function of
    `(oracle, cenv, envPub)`. -/
noncomputable def histAllocTrace
    (oracle : SpecsX86.AllocOracle) (cenv : SpecsX86.CallEnv) (envPub : SpecsX86.LinuxVmPub) :
    List X86.Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ctPre : List X86.Effect :=
    [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
     .pc (testCodeBase + 11#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 21#64),
     .pc (testCodeBase + 27#64), .pc (testCodeBase + 33#64)]
  let base := allocMmapBase oracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  ctPre ++
    [.pc (testCodeBase + 38#64),
     .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
     .pc (testCodeBase + 40#64), .pc (testCodeBase + 43#64), .pc (testCodeBase + 48#64),
     .pc (testCodeBase + 53#64), .svcObs __NR_munmap [base, 4096#64, 0#64],
     .pc (testCodeBase + 55#64), .pc (testCodeBase + 58#64), .memRead cenv.rsp 8]

section HistInvHelpers
open scoped _root_.X86.SepNotation

private theorem codeAt_slice_t {base : BitVec 64} {code : List (BitVec 8)} (off len : Nat)
    (hbound : code.length ≤ 2 ^ 64) (hle : off + len ≤ code.length) :
    X86.Entails (X86.codeAt base code)
      (X86.codeAt (base + BitVec.ofNat 64 off) ((code.drop off).take len)) := by
  have hsplit : code = code.take off ++ ((code.drop off).take len ++ code.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have htake_len : (code.take off).length = off := List.length_take_of_le (by omega)
  have h1len : (code.take off).length + ((code.drop off).take len ++ code.drop (off + len)).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsplit
    rw [List.length_append] at this; omega
  have h2len : ((code.drop off).take len).length + (code.drop (off + len)).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsplit
    rw [List.length_append, List.length_append] at this; omega
  have hca : X86.codeAt base code =
      X86.codeAt base (code.take off ++ ((code.drop off).take len ++ code.drop (off + len))) :=
    congrArg (X86.codeAt base) hsplit
  rw [hca, X86.codeAt_append h1len, htake_len, X86.codeAt_append h2len]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem codeAt_extract_slice_t {base : BitVec 64} {code : List (BitVec 8)} (off : Nat)
    (bs : List (BitVec 8)) (hbound : code.length ≤ 2 ^ 64)
    (hle : off + bs.length ≤ code.length) (hdrop : (code.drop off).take bs.length = bs) :
    X86.Entails (X86.codeAt base code)
      (X86.codeAt base code ∗ X86.codeAt (base + BitVec.ofNat 64 off) bs) := by
  have h := X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base code)))
    (X86.sepConj_mono (X86.Entails.refl _) (codeAt_slice_t off bs.length hbound hle))
  rwa [hdrop] at h

private theorem computeAdd_Q64_fst (a b : BitVec 64) (df : Bool) :
    (X86.computeAdd .Q64 a b false df).1 = a + b := by
  have hmask : ∀ x : BitVec 64, x &&& 0xFFFFFFFFFFFFFFFF#64 = x := fun x => by
    rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  simp only [X86.computeAdd, X86.opSizeMask, hmask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem keepsFrozen_trans_t {m1 m2 m3 : X86.Memory}
    (h12 : m1.KeepsFrozen m2) (h23 : m2.KeepsFrozen m3) : m1.KeepsFrozen m3 := fun a hf =>
  let ⟨hr, hp, hm⟩ := h12 a hf
  let hf2 : m2.Frozen a := by simp only [AsmCore.Mem.Frozen, hp]; exact hf
  let ⟨hr', hp', hm'⟩ := h23 a hf2
  ⟨hr'.trans hr, hp'.trans hp, hm'.trans hm⟩

private theorem agreeExcept_zero_eq {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 RFlagsMask.none rb1 rb2) : rb2 = rb1 := by
  rcases h with ⟨hreg, hxmm, ⟨hcf, hpf, haf, hzf, hsf, hof, hdf⟩, hmx, hvh⟩
  have hr : rb2.regs = rb1.regs := by
    have he : ∀ r : Reg64, rb2.regs.get r = rb1.regs.get r := fun r =>
      (hreg r (by cases r <;> rfl)).symm
    have hrax := he .rax; have hrcx := he .rcx; have hrdx := he .rdx; have hrbx := he .rbx
    have hrsp := he .rsp; have hrbp := he .rbp; have hrsi := he .rsi; have hrdi := he .rdi
    have hr8  := he .r8;  have hr9  := he .r9;  have hr10 := he .r10; have hr11 := he .r11
    have hr12 := he .r12; have hr13 := he .r13; have hr14 := he .r14; have hr15 := he .r15
    cases h1 : rb1.regs; cases h2 : rb2.regs
    simp only [h1, h2, RegFile.get] at hrax hrcx hrdx hrbx hrsp hrbp hrsi hrdi hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15
    subst hrax; subst hrcx; subst hrdx; subst hrbx; subst hrsp; subst hrbp; subst hrsi; subst hrdi
    subst hr8; subst hr9; subst hr10; subst hr11; subst hr12; subst hr13; subst hr14; subst hr15
    rfl
  have hf : rb2.rflags = rb1.rflags := by
    cases h1 : rb1.rflags; cases h2 : rb2.rflags
    simp only [h1, h2] at hcf hpf haf hzf hsf hof hdf
    have hcf' := (hcf rfl).symm; have hpf' := (hpf rfl).symm; have haf' := (haf rfl).symm
    have hzf' := (hzf rfl).symm; have hsf' := (hsf rfl).symm; have hof' := (hof rfl).symm
    have hdf' := hdf.symm
    subst hcf'; subst hpf'; subst haf'; subst hzf'; subst hsf'; subst hof'; subst hdf'; rfl
  cases rb1; cases rb2
  dsimp only [] at hr hxmm hf hmx hvh
  rw [hr, hxmm.symm, hf, hmx, hvh]

/-- Reusable single-step `X86.ReachesEffHistInv` helper for deterministic non-syscall instructions
    in `EnvModel.linuxAlloc` with `codeAt testCodeBase code` and an arbitrary resource frame `F`. -/
private theorem histStep_pure_det_framed (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {code bs : List (BitVec 8)} {off : Nat} {inst : Instr}
    {vm : AllocVmPub} {Rst Rst' : X86.State → Prop}
    {rb rb' : X86Regs} {ct0 : List X86.Effect} {F : X86.SepProp}
    (hcode0 : SpecsX86.CodeBytesLoaded testCodeBase code s0.mem)
    (hbound : code.length ≤ 2 ^ 64)
    (hle : off + bs.length ≤ code.length)
    (hdrop : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall)
    (heff : ∀ s s' : X86.State, X86.instEffects s s' inst bs.length = [])
    (hRst : ∀ s s' : X86.State, s.status = .Running → s.rip = testCodeBase + BitVec.ofNat 64 off →
      Rst s → (X86.execInstPure inst bs.length s).Agrees s' → Rst' s')
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = testCodeBase + BitVec.ofNat 64 off → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧
      res.state.rip = testCodeBase + BitVec.ofNat 64 (off + bs.length) ∧
      X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = {})
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    let P1 : X86.State → Prop := fun st =>
      st.rip = testCodeBase + BitVec.ofNat 64 off ∧ AllocVmPub.ofState st = vm ∧
      s0.mem.KeepsFrozen st.mem ∧ Rst st
    let P2 : BitVec 64 → X86.State → Prop := fun pc' st =>
      st.rip = pc' ∧ AllocVmPub.ofState st = vm ∧ s0.mem.KeepsFrozen st.mem ∧ Rst' st
    X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
      (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
      P1 P2
      (testCodeBase + BitVec.ofNat 64 off)
      (X86.codeAt testCodeBase code ∗ X86.regsOwn rb ∗ F ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct0)
      (fun pc' =>
        ⌜pc' = testCodeBase + BitVec.ofNat 64 (off + bs.length)⌝ ∗
        X86.codeAt testCodeBase code ∗ X86.regsOwn rb' ∗ F ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct0 ++ [.pc (testCodeBase + BitVec.ofNat 64 off)])) := by
  intro P1 P2
  have hfetch_of : ∀ s : X86.State, s.rip = testCodeBase + BitVec.ofNat 64 off →
      s0.mem.KeepsFrozen s.mem →
      X86.Program.pureMem.fetchMem s.mem s.rip = some (inst, bs.length) := fun s hrip hkf => by
    rw [hrip]
    exact fetchMem_pureMem_of_slice (codeBytesLoaded_of_keepsFrozen hkf hcode0) hle hdrop hpos hle15 hdec
  have hstep := X86.ReachesEffHistInv.step_pure_det_ct
    (stepRel := SpecsX86.EnvModel.linuxAlloc.step oracle)
    (stepEffects := X86.stepEffects X86.Program.pureMem)
    (onExit := fun _ _ => False)
    (Pstate := P1) (Pstate' := P2)
    (pc := testCodeBase + BitVec.ofNat 64 off)
    (nextPc := testCodeBase + BitVec.ofNat 64 (off + bs.length))
    (bs := bs) (inst := inst) (rb := rb) (rb' := rb')
    (ct0 := ct0) (ctDelta := [.pc (testCodeBase + BitVec.ofNat 64 off)])
    hpos hle15 hdec
    (fun eff s hrun ⟨hrip, _, hkf, _⟩ => by
      have hf := hfetch_of s hrip hkf
      have hfa : X86.Program.alloc.fetchMem s.mem s.rip = some (inst, bs.length) := hf
      have hnotAlloc : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
        unfold SpecsX86.isAllocSvc; rw [hfa]; cases inst <;> simp_all
      exact ⟨(X86.execInstPure inst bs.length s).state,
        .exec hrun hfa hnsvc (Or.inl hdet) (evalResult_agrees_self _),
        fun h => by rw [hnotAlloc] at h; cases h⟩)
    (fun eff0 s s' hrun hrip ⟨_, hvm, hkf, hrst⟩ _ hs' => by
      have hf := hfetch_of s hrip hkf
      have hfa : X86.Program.alloc.fetchMem s.mem s.rip = some (inst, bs.length) := hf
      have hm : X86.Step X86.Program.pureMem s s' :=
        step_alloc_to_pureMem_of_nonSyscall (fun _ hf' => by
          rw [hfa] at hf'; injection hf' with hp; injection hp with hi _; exact hnsvc hi) hs'.1
      refine ⟨hm, fun _ hrip' => ?_⟩
      have hag : (X86.execInstPure inst bs.length s).Agrees s' := by
        cases hm with
        | exec _ hf' _ _ hag =>
          rw [hf] at hf'; injection hf' with hp; injection hp with hi hl
          subst hi; subst hl; exact hag
        | exec_nondet _ hf' hnondet _ =>
          rw [hf] at hf'; injection hf' with hp; injection hp with hi _
          subst hi; exact absurd hnondet (by simp [hdet])
        | exec_svc _ hf' _ =>
          rw [hf] at hf'; injection hf' with hp; injection hp with hi _
          exact absurd hi hnsvc
        | halt_unmapped _ hf' _ => rw [hf] at hf'; cases hf'
        | extern _ hext _ => cases hext
        | extern_fault _ hext _ => cases hext
      have hpres := evalResult_agrees_presVm hag
      have hste : X86.stepEffects X86.Program.pureMem s s' = [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
        unfold X86.stepEffects; rw [hf, hrip]; dsimp only []; rw [heff]
      exact ⟨⟨hrip', hpres.1.trans hvm, keepsFrozen_trans_t hkf hpres.2.1, hRst s s' hrun hrip hrst hag⟩,
        by rw [hste]; rfl⟩)
    heval hdet hnoHi32
  have hfr := X86.ReachesEffHistInv.frame (X86.codeAt testCodeBase code ∗ F) hstep
  refine X86.ReachesEffHistInv.conseq ?_ (fun _ h => h) hfr (fun pc' => ?_) (fun _ _ h => h)
  · refine X86.Entails.trans (X86.sepConj_mono (codeAt_extract_slice_t off bs hbound hle hdrop) (X86.Entails.refl _)) ?_
    sep_perm
  · sep_perm

private theorem histStep_mov64_reg_framed (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {code bs : List (BitVec 8)} {off : Nat} {dst src : Reg64}
    {vm : AllocVmPub} {Rst Rst' : X86.State → Prop}
    {rb : X86Regs} {ct0 : List X86.Effect} {F : X86.SepProp}
    (hcode0 : SpecsX86.CodeBytesLoaded testCodeBase code s0.mem)
    (hbound : code.length ≤ 2 ^ 64)
    (hle : off + bs.length ≤ code.length)
    (hdrop : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length))
    (hRst : ∀ s : X86.State, Rst s →
      Rst' ((s.writeReg64 dst (s.readReg64 src)).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length)))) :
    let rb' := { rb with regs := rb.regs.set dst (rb.regs.get src) }
    let P1 : X86.State → Prop := fun st =>
      st.rip = testCodeBase + BitVec.ofNat 64 off ∧ AllocVmPub.ofState st = vm ∧
      s0.mem.KeepsFrozen st.mem ∧ Rst st
    let P2 : BitVec 64 → X86.State → Prop := fun pc' st =>
      st.rip = pc' ∧ AllocVmPub.ofState st = vm ∧ s0.mem.KeepsFrozen st.mem ∧ Rst' st
    X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
      (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
      P1 P2
      (testCodeBase + BitVec.ofNat 64 off)
      (X86.codeAt testCodeBase code ∗ X86.regsOwn rb ∗ F ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct0)
      (fun pc' =>
        ⌜pc' = testCodeBase + BitVec.ofNat 64 (off + bs.length)⌝ ∗
        X86.codeAt testCodeBase code ∗ X86.regsOwn rb' ∗ F ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct0 ++ [.pc (testCodeBase + BitVec.ofNat 64 off)])) := by
  have heq_exec : ∀ s : X86.State, s.rip = testCodeBase + BitVec.ofNat 64 off →
      X86.execInstPure (.mov .Q64 (.reg dst) (.reg src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (s.readReg64 src)).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length))) := by
    intro s hrip
    have hadd : testCodeBase + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length =
        testCodeBase + BitVec.ofNat 64 (off + bs.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.readOperand, X86.writeRmOperand,
      X86.CpuState.readRegSize, X86.CpuState.writeRegSize, hrip, hadd]
  exact histStep_pure_det_framed oracle hcode0 hbound hle hdrop hpos hle15 hdec (by simp)
    (fun _ _ => by dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]; simp [X86.rmWriteEff])
    (fun s s' _ hrip hrst hag => by
      rw [heq_exec s hrip] at hag
      have hs' := evalResult_agrees_pure_eq hag
      rw [hs']; exact hRst s hrst)
    (fun s hrun hrip hrb => by
      rw [heq_exec s hrip]
      refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      subst hrb; rfl)

private theorem histStep_mov32_imm_framed (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {code bs : List (BitVec 8)} {off : Nat} {dst : Reg64} {imm : BitVec 64}
    {vm : AllocVmPub} {Rst Rst' : X86.State → Prop}
    {rb : X86Regs} {ct0 : List X86.Effect} {F : X86.SepProp}
    (hcode0 : SpecsX86.CodeBytesLoaded testCodeBase code s0.mem)
    (hbound : code.length ≤ 2 ^ 64)
    (hle : off + bs.length ≤ code.length)
    (hdrop : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length))
    (himm32 : (imm.setWidth 32).setWidth 64 &&& 0xFFFFFFFF#64 = imm)
    (hRst : ∀ s : X86.State, Rst s →
      Rst' ((s.writeReg64 dst imm).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length)))) :
    let rb' := { rb with regs := rb.regs.set dst imm }
    let P1 : X86.State → Prop := fun st =>
      st.rip = testCodeBase + BitVec.ofNat 64 off ∧ AllocVmPub.ofState st = vm ∧
      s0.mem.KeepsFrozen st.mem ∧ Rst st
    let P2 : BitVec 64 → X86.State → Prop := fun pc' st =>
      st.rip = pc' ∧ AllocVmPub.ofState st = vm ∧ s0.mem.KeepsFrozen st.mem ∧ Rst' st
    X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
      (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
      P1 P2
      (testCodeBase + BitVec.ofNat 64 off)
      (X86.codeAt testCodeBase code ∗ X86.regsOwn rb ∗ F ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct0)
      (fun pc' =>
        ⌜pc' = testCodeBase + BitVec.ofNat 64 (off + bs.length)⌝ ∗
        X86.codeAt testCodeBase code ∗ X86.regsOwn rb' ∗ F ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct0 ++ [.pc (testCodeBase + BitVec.ofNat 64 off)])) := by
  have heq_exec : ∀ s : X86.State, s.rip = testCodeBase + BitVec.ofNat 64 off →
      X86.execInstPure (.mov .D32 (.reg dst) (.imm imm)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst imm).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length))) := by
    intro s hrip
    have hadd : testCodeBase + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length =
        testCodeBase + BitVec.ofNat 64 (off + bs.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.readOperand, X86.writeRmOperand,
      X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64,
      X86.CpuState.setRip, X86.opSizeMask, hrip, hadd, himm32]
  exact histStep_pure_det_framed oracle hcode0 hbound hle hdrop hpos hle15 hdec (by simp)
    (fun _ _ => by dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]; simp [X86.rmWriteEff])
    (fun s s' _ hrip hrst hag => by
      rw [heq_exec s hrip] at hag
      have hs' := evalResult_agrees_pure_eq hag
      rw [hs']; exact hRst s hrst)
    (fun s hrun hrip hrb => by
      rw [heq_exec s hrip]
      refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      subst hrb; rfl)

private theorem histStep_ret_framed (oracle : SpecsX86.AllocOracle)
    {s0 : X86.State} {code : List (BitVec 8)} {off : Nat} {rsp retAddr : BitVec 64}
    {vm : AllocVmPub} {rb : X86Regs} {ct0 : List X86.Effect} {F : X86.SepProp}
    (hcode0 : SpecsX86.CodeBytesLoaded testCodeBase code s0.mem)
    (hbound : code.length ≤ 2 ^ 64)
    (hle : off + bRet.length ≤ code.length)
    (hdrop : (code.drop off).take bRet.length = bRet)
    (hrsp : rb.regs.get .rsp = rsp) :
    let rb' := { rb with regs := rb.regs.set .rsp (rsp + 8#64) }
    let P1 : X86.State → Prop := fun st =>
      st.rip = testCodeBase + BitVec.ofNat 64 off ∧ AllocVmPub.ofState st = vm ∧
      s0.mem.KeepsFrozen st.mem ∧ st.readReg64 .rsp = rsp
    let P2 : BitVec 64 → X86.State → Prop := fun pc' st =>
      st.rip = pc' ∧ AllocVmPub.ofState st = vm ∧ s0.mem.KeepsFrozen st.mem
    X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
      (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
      P1 P2
      (testCodeBase + BitVec.ofNat 64 off)
      (X86.codeAt testCodeBase code ∗ X86.regsOwn rb ∗
        X86.ptsTo rsp .full (AsmCore.leBytes64 retAddr) ∗ F ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct0)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        X86.codeAt testCodeBase code ∗ X86.regsOwn rb' ∗
        X86.ptsTo rsp .full (AsmCore.leBytes64 retAddr) ∗ F ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct0 ++ [.pc (testCodeBase + BitVec.ofNat 64 off), .memRead rsp 8])) := by
  intro rb' P1 P2
  have hfetch_of : ∀ s : X86.State, s.rip = testCodeBase + BitVec.ofNat 64 off →
      s0.mem.KeepsFrozen s.mem →
      X86.Program.pureMem.fetchMem s.mem s.rip = some (.ret 0#16, 1) := fun s hrip hkf => by
    rw [hrip]
    exact fetchMem_pureMem_of_slice (codeBytesLoaded_of_keepsFrozen hkf hcode0) hle hdrop (by decide) (by decide) dec_ret
  have hstep := X86.ReachesEffHistInv.step_mem_read_ct
    (stepRel := SpecsX86.EnvModel.linuxAlloc.step oracle)
    (stepEffects := X86.stepEffects X86.Program.pureMem)
    (onExit := fun _ _ => False)
    (Pstate := P1) (Pstate' := P2)
    (pc := testCodeBase + BitVec.ofNat 64 off) (nextPc := retAddr) (addr := rsp)
    (bs := bRet) (inst := .ret 0#16) (rb := rb) (rb' := rb')
    (q := .full) (memBs := AsmCore.leBytes64 retAddr)
    (ug := 0#16) (uf := RFlagsMask.none)
    (ct0 := ct0) (ctDelta := [.pc (testCodeBase + BitVec.ofNat 64 off), .memRead rsp 8])
    (by decide) (by decide) dec_ret
    (fun eff s hrun ⟨hrip, _, hkf, _⟩ => by
      have hf := hfetch_of s hrip hkf
      have hfa : X86.Program.alloc.fetchMem s.mem s.rip = some (.ret 0#16, 1) := hf
      have hna : SpecsX86.isAllocSvc X86.Program.alloc s = false := by
        simp [SpecsX86.isAllocSvc, hfa]
      exact ⟨(X86.execInstPure (.ret 0#16) 1 s).state,
        .exec hrun hfa (by simp) (Or.inl rfl) (evalResult_agrees_self _),
        fun h => by rw [hna] at h; cases h⟩)
    (fun eff0 s s' hrun hrip ⟨_, hvm, hkf, hsRsp⟩ _ hs' => by
      have hf := hfetch_of s hrip hkf
      have hfa : X86.Program.alloc.fetchMem s.mem s.rip = some (.ret 0#16, 1) := hf
      have hm : X86.Step X86.Program.pureMem s s' :=
        step_alloc_to_pureMem_of_nonSyscall (fun _ hf' => by rw [hfa] at hf'; cases hf') hs'.1
      refine ⟨hm, fun hrun' hrip' => ?_⟩
      have hag : (X86.execInstPure (.ret 0#16) 1 s).Agrees s' := by
        cases hm with
        | exec _ hf' _ _ hag =>
          rw [hf] at hf'; injection hf' with hp; injection hp with hi hl
          subst hi; subst hl; exact hag
        | exec_nondet _ hf' hnondet _ =>
          rw [hf] at hf'; injection hf' with hp; injection hp with hi _
          subst hi; exact Bool.noConfusion hnondet
        | exec_svc _ hf' _ =>
          rw [hf] at hf'; injection hf' with hp; injection hp with hi _; cases hi
        | halt_unmapped _ hf' _ => rw [hf] at hf'; cases hf'
        | extern _ hext _ => cases hext
        | extern_fault _ hext _ => cases hext
      have hpres := evalResult_agrees_presVm hag
      have hcan8 : s.mem.canRead rsp 8 = true := by
        cases hc : s.mem.canRead rsp 8
        · dsimp only [X86.execInstPure, X86.execInstWithSvc] at hag
          simp [X86.readOpSize, hsRsp, hc,
            EvalResult.fault, EvalResult.Agrees, CpuState.fault, hrun'] at hag
        · rfl
      have hste : X86.stepEffects X86.Program.pureMem s s' =
          [.pc (testCodeBase + BitVec.ofNat 64 off), .memRead rsp 8] := by
        unfold X86.stepEffects
        rw [hf, hrip]
        dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
        simp only [X86.memReadEff, hsRsp, hcan8, ↓reduceIte]
      exact ⟨⟨hrip', hpres.1.trans hvm, keepsFrozen_trans_t hkf hpres.2.1⟩, by rw [hste]; rfl⟩)
    (fun s hrun hrip hrb hcan hbytes => by
      have hsRsp : s.readReg64 .rsp = rsp := by
        have := congrArg (fun x : X86Regs => x.regs.get .rsp) hrb
        exact this.trans hrsp
      have hcan8 : s.mem.canRead rsp 8 = true := by simpa [AsmCore.leBytes64] using hcan
      have hread64 : s.mem.read64 rsp = retAddr :=
        read64_of_leBytes64_slice fun i hi => hbytes i (by simpa [AsmCore.leBytes64] using hi)
      have hexec : X86.execInstPure (.ret 0#16) bRet.length s =
          EvalResult.pure ((s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp [X86.readOpSize, hsRsp, hcan8, hread64]
      change (X86.execInstPure (.ret 0#16) bRet.length s).state.status = .Running ∧ _
      rw [hexec]
      refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      subst hrb; rfl)
  have hfr := X86.ReachesEffHistInv.frame (X86.codeAt testCodeBase code ∗ F) hstep
  refine X86.ReachesEffHistInv.conseq ?_ (fun _ h => h) hfr (fun pc' => ?_) (fun _ _ h => h)
  · refine X86.Entails.trans (X86.sepConj_mono (codeAt_extract_slice_t off bRet hbound hle hdrop) (X86.Entails.refl _)) ?_
    sep_perm
  · have hcollapse :
        X86.Entails
          (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb' rbFinal⌝ ∗ X86.regsOwn rbFinal)
          (X86.regsOwn rb') :=
      X86.sepExists_elim fun rbFinal => X86.pure_sepConj_elim_left fun hag => by
        rw [agreeExcept_zero_eq hag]; exact X86.Entails.refl _
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono (X86.Entails.refl _)
      (X86.sepConj_mono hcollapse (X86.Entails.refl _))) (X86.Entails.refl _)) ?_
    sep_perm

private theorem gh_sub_union_left (h1 h2 : AtomSep.GroundHeap) : h1.Sub (h1.union h2) := by
  refine ⟨fun a c hc => Or.inl ?_, fun γ m ha => ?_, fun γ k v hf => ?_⟩
  · simp only [AtomSep.GroundHeap.union, hc]
  · simp only [AtomSep.GroundHeap.union, ha]
  · simp only [AtomSep.GroundHeap.union, hf]

/-- End-to-end positive x86-64 `SpecsX86.ComputesCT .classicCt EnvModel.linuxAlloc` proof
    established directly via `X86.ReachesEffHistInv` (`step_pure_det_ct`,
    `step_sys_mmap_anon_rw_zero_at .gib64`, `step_sys_munmap`, `step_mem_read_ct`),
    `X86.GroundHoldsAt.fsBase_gsBase_physMem_vaSlotsAt_holdsAt .gib64`, and
    `computesCt_linuxAlloc_of_reachesEffHistInv`. -/
theorem histInvAlloc_computesCt :
    SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.linuxAlloc
      (SpecsX86.CodeBytesLoaded testCodeBase histAllocBytes) testCodeBase
      (fun p s => p + s) regPairEnc .sysv histEntryInv := by
  refine computesCt_linuxAlloc_of_reachesEffHistInv
    (SpecsX86.CodeBytesLoaded testCodeBase histAllocBytes) testCodeBase
    (fun p s => p + s) regPairEnc .sysv
    (fun _ h => histEntryInv_wf h)
    (regPairEnc_total_hist histAllocBytes (by rw [histAllocBytes_len]; omega))
    (fun oracle cenv envPub _ _ => histAllocTrace oracle cenv envPub) ?_
  intro oracle horacle cenv envPub loc p _ s s0 h_ret h_pre hentry hpub hret_h hpre_h hd_rp hm_rp
  have hcode0 : SpecsX86.CodeBytesLoaded testCodeBase histAllocBytes s0.mem := hentry.2.2.2.2
  have hret_eq : toGroundHeap h_ret = rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr) :=
    pointsTo64_holds_eq_rwGroundHeap hret_h
  rcases hpre_h with ⟨hpre_emp, hrdi0, hrsi0⟩
  subst hpre_emp
  let hRetG := rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)
  have hown0_eq : (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty) = hRetG := by
    rw [hret_eq, show toGroundHeap SpecsX86.Heap.empty = AtomSep.GroundHeap.empty from rfl]
    exact gh_union_empty_right hRetG
  have hrsp0 : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
  have hwf0 := histEntryInv_wf hentry.2.2.2.1
  have hva0 : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat := hwf0.1
  have hsig0 : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
      (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {} := by
    refine ⟨hwf0.2.1.1, hwf0.2.1.2, ?_⟩
    cases hrl : s0.os.rlimits with
    | mk a d f =>
      have ha := hwf0.2.2.as_unbounded; have hd := hwf0.2.2.data_unbounded; have hf := hwf0.2.2.fsize_unbounded
      rw [hrl] at ha hd hf; dsimp only [] at ha hd hf; subst ha; subst hd; subst hf; rfl
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hvm0_eq : AllocVmPub.ofState s0 = vm0 := by dsimp only [vm0]; rw [← hpub]; rfl
  have hphys0_ge : 4096 ≤ s0.os.physMemAvail := by have := hentry.2.2.2.1.1.2.1; omega
  have hvas0_ge : 2 ≤ X86.countFreeVaSlotsAt .gib64 s0.mem := hentry.2.2.2.1.2
  let P_pre : X86.SepProp :=
    X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr) ∗
    X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
    X86.physMemOwn s0.os.physMemAvail ∗ X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem)
  let P_reg : BitVec 64 → X86Regs → Prop := fun pc' rb' =>
    pc' = cenv.retAddr ∧
    rb'.regs.get .rsp = s0.readReg64 .rsp + 8#64 ∧
    (rb'.regs.get .rbx = s0.readReg64 .rbx ∧
     rb'.regs.get .rbp = s0.readReg64 .rbp ∧
     rb'.regs.get .r12 = s0.readReg64 .r12 ∧
     rb'.regs.get .r13 = s0.readReg64 .r13 ∧
     rb'.regs.get .r14 = s0.readReg64 .r14 ∧
     rb'.regs.get .r15 = s0.readReg64 .r15) ∧
    rb'.rflags.df = false ∧
    (rb'.mxcsr &&& SpecsX86.mxcsrCtrlMask) = (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) ∧
    (rb'.mxcsr &&& SpecsX86.mxcsrReservedMask) = 0#32 ∧
    rb'.regs.get .rax = p + s
  let R_post : BitVec 64 → X86Regs → X86.SepProp := fun _ _ =>
    X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
    X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr)
  let Pstate0 : X86.State → Prop := fun st =>
    st.rip = testCodeBase + BitVec.ofNat 64 0 ∧ AllocVmPub.ofState st = vm0 ∧
    s0.mem.KeepsFrozen st.mem ∧ st.readReg64 .rsp = cenv.rsp
  let PstateEnd : BitVec 64 → X86.State → Prop := fun pc' st =>
    st.rip = pc' ∧ AllocVmPub.ofState st = (vm0.afterMmapAnon
      (allocMmapBase oracle vm0
        [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
         .pc (testCodeBase + 11#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 21#64),
         .pc (testCodeBase + 27#64), .pc (testCodeBase + 33#64)]
        0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON) 4096 MMAP_PROT_RW).afterMunmap
      (allocMmapBase oracle vm0
        [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
         .pc (testCodeBase + 11#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 21#64),
         .pc (testCodeBase + 27#64), .pc (testCodeBase + 33#64)]
        0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON) 4096 ∧
    s0.mem.KeepsFrozen st.mem
  refine ⟨fun a => decide ((a - testCodeBase).toNat < histAllocBytes.length),
    X86.codeAt testCodeBase histAllocBytes, P_pre, Pstate0, PstateEnd, P_reg, R_post,
    fun _ _ => inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Frozen domain validity on `s0.mem`:
    intro a ha
    have hlt : (a - testCodeBase).toNat < histAllocBytes.length := of_decide_eq_true ha
    have ha_eq : testCodeBase + BitVec.ofNat 64 (a - testCodeBase).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have hc := hcode0 (a - testCodeBase).toNat hlt
    rw [ha_eq] at hc
    exact ⟨Or.inl hc.1, hc.2.1⟩
  · -- `memPool s0.mem frozenDom ⊢ |==> codeAt testCodeBase histAllocBytes`:
    exact codeBytesLoaded_memPool_to_codeAt (by rw [histAllocBytes_len]; decide) hcode0
  · -- `Pstate0 s0`:
    exact ⟨by simpa using hentry.1.1, hvm0_eq, fun _ _ => ⟨rfl, rfl, rfl⟩, hrsp0⟩
  · -- `GroundHoldsAt s0 ((toGroundHeap h_ret).union (toGroundHeap Heap.empty)) P_pre`:
    rw [hown0_eq]
    have hmRet : hRetG.Matches s0.mem := by rw [← hown0_eq]; exact hm_rp
    have hsep := X86.GroundHoldsExact.sep_holdsAt (gh_disjoint_empty_right hRetG) hmRet
      (X86.GroundHoldsExact.ptsTo_full cenv.rsp (AsmCore.leBytes64 cenv.retAddr) (by simp [AsmCore.leBytes64]))
      (X86.GroundHoldsAt.fsBase_gsBase_physMem_vaSlotsAt_holdsAt .gib64 hva0 hsig0)
    rwa [gh_union_empty_right] at hsep
  · -- Main `X86.ReachesEffHistInv` derivation:
    let rb0 := X86Regs.ofState s0
    let r0 := rb0.regs
    let sum := r0.rdi + r0.rsi
    let addRes := X86.computeAdd .Q64 r0.rdi r0.rsi false rb0.rflags.df
    let rb1 : X86Regs := { regs := { r0 with rdi := sum }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let rb2 : X86Regs := { regs := { r0 with rdi := sum, r8 := sum }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let rb3 : X86Regs := { regs := { r0 with rdi := 0#64, r8 := sum }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let rb4 : X86Regs := { regs := { r0 with rdi := 0#64, rsi := 4096#64, r8 := sum }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let rb5 : X86Regs := { regs := { r0 with rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let rb6 : X86Regs := { regs := { r0 with rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r10 := MMAP_FLAGS_PRIVATE_ANON }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let rb7 : X86Regs := { regs := { r0 with rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let rb8 : X86Regs := { regs := { r0 with rax := __NR_mmap, rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON }, xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
    let ctPre : List X86.Effect :=
      [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
       .pc (testCodeBase + 11#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 21#64),
       .pc (testCodeBase + 27#64), .pc (testCodeBase + 33#64)]
    let base := allocMmapBase oracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
    let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
    let F0 : X86.SepProp :=
      X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr) ∗
      X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
      X86.physMemOwn (s0.os.physMemAvail - 4096) ∗
      X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem - 2)
    let F_pre : X86.SepProp := X86.physMemOwn 4096 ∗ X86.vaSlotsAt .gib64 2 ∗ F0
    -- Step 0 (off 0): `add rdi, rsi` (3B → 3)
    have hs0 := histStep_pure_det_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bAddRdiRsi) (off := 0) (inst := .alu .add .Q64 (.reg .rdi) (.reg .rsi))
      (vm := vm0) (Rst := fun st => st.readReg64 .rsp = cenv.rsp)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp)
      (rb := rb0) (rb' := rb1) (ct0 := []) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_addRdiRsi (by simp)
      (fun _ _ => by dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]; simp [X86.rmRmwEff])
      (fun s s' _ hrip hrsp hag => by
        have heq : X86.execInstPure (.alu .add .Q64 (.reg .rdi) (.reg .rsi)) bAddRdiRsi.length s =
            let r := X86.computeAdd .Q64 (s.readReg64 .rdi) (s.readReg64 .rsi) false s.rflags.df
            EvalResult.pure (((s.writeReg64 .rdi r.1).setRFlags r.2).setRip
              (testCodeBase + BitVec.ofNat 64 (0 + bAddRdiRsi.length))) := by
          dsimp only [X86.execInstPure, X86.execInstWithSvc]
          simp [X86.evalAlu, X86.readOperand, X86.readRmOperand,
            X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, EvalResult.pure, hrip]
        rw [heq] at hag
        have hs' := evalResult_agrees_pure_eq hag
        rw [hs']
        simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip,
          regFile_get_set_ne_t] using hrsp)
      (fun s hrun hrip hrb => by
        have heq : X86.execInstPure (.alu .add .Q64 (.reg .rdi) (.reg .rsi)) bAddRdiRsi.length s =
            let r := X86.computeAdd .Q64 (s.readReg64 .rdi) (s.readReg64 .rsi) false s.rflags.df
            EvalResult.pure (((s.writeReg64 .rdi r.1).setRFlags r.2).setRip
              (testCodeBase + BitVec.ofNat 64 (0 + bAddRdiRsi.length))) := by
          dsimp only [X86.execInstPure, X86.execInstWithSvc]
          simp [X86.evalAlu, X86.readOperand, X86.readRmOperand,
            X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, EvalResult.pure, hrip]
        rw [heq]
        refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hrdi_eq : s.readReg64 .rdi = rb0.regs.get .rdi := congrArg (fun x : X86Regs => x.regs.get .rdi) hrb
        have hrsi_eq : s.readReg64 .rsi = rb0.regs.get .rsi := congrArg (fun x : X86Regs => x.regs.get .rsi) hrb
        have hdf_eq : s.rflags.df = rb0.rflags.df := congrArg (fun x : X86Regs => x.rflags.df) hrb
        have hrx_eq : s.regs = rb0.regs := congrArg X86Regs.regs hrb
        have hxm_eq : s.xmms = rb0.xmms := congrArg X86Regs.xmms hrb
        have hmx_eq : s.mxcsr = rb0.mxcsr := congrArg X86Regs.mxcsr hrb
        have hvh_eq : s.vecHi = rb0.vecHi := congrArg X86Regs.vecHi hrb
        simp only [X86Regs.ofState, EvalResult.pure, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64,
          hrdi_eq, hrsi_eq, hdf_eq, hrx_eq, hxm_eq, hmx_eq, hvh_eq, computeAdd_Q64_fst, rb1, addRes]
        rfl)
    -- Steps 1..7 (off 3..33): pure `mov` setup for `SYS_mmap`
    have hs1 := histStep_mov64_reg_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bMovR8Rdi) (off := 3) (dst := .r8) (src := .rdi) (vm := vm0)
      (Rst := fun st => st.readReg64 .rsp = cenv.rsp)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp)
      (rb := rb1) (ct0 := [.pc (testCodeBase + 0#64)]) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_movR8Rdi
      (fun s h => by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h)
    have hs2 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bMovEdi0) (off := 6) (dst := .rdi) (imm := 0#64) (vm := vm0)
      (Rst := fun st => st.readReg64 .rsp = cenv.rsp)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64)
      (rb := rb2) (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64)]) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_movEdi0 (by decide)
      (fun s h => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have hs3 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bMovEsi4096) (off := 11) (dst := .rsi) (imm := 4096#64) (vm := vm0)
      (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64)
      (rb := rb3) (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64)]) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_movEsi4096 (by decide)
      (fun s ⟨h1, h2⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h2,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have hs4 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bMovEdx3) (off := 16) (dst := .rdx) (imm := MMAP_PROT_RW) (vm := vm0)
      (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
        st.readReg64 .rdx = MMAP_PROT_RW)
      (rb := rb4) (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 11#64)]) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_movEdx3 (by decide)
      (fun s ⟨h1, h2, h3⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h2,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h3,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have hs5 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bMovR10d22) (off := 21) (dst := .r10) (imm := MMAP_FLAGS_PRIVATE_ANON) (vm := vm0)
      (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
        st.readReg64 .rdx = MMAP_PROT_RW)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
        st.readReg64 .rdx = MMAP_PROT_RW ∧ st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON)
      (rb := rb5) (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 11#64), .pc (testCodeBase + 16#64)]) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_movR10d22 (by decide)
      (fun s ⟨h1, h2, h3, h4⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h2,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h3,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h4,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have hs6 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bMovR9d0) (off := 27) (dst := .r9) (imm := 0#64) (vm := vm0)
      (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
        st.readReg64 .rdx = MMAP_PROT_RW ∧ st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
        st.readReg64 .rdx = MMAP_PROT_RW ∧ st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ st.readReg64 .r9 = 0#64)
      (rb := rb6) (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 11#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 21#64)]) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_movR9d0 (by decide)
      (fun s ⟨h1, h2, h3, h4, h5⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h2,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h3,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h4,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h5,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    have hs7 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
      (bs := bMovEax9) (off := 33) (dst := .rax) (imm := __NR_mmap) (vm := vm0)
      (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
        st.readReg64 .rdx = MMAP_PROT_RW ∧ st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ st.readReg64 .r9 = 0#64)
      (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
        st.readReg64 .rdx = MMAP_PROT_RW ∧ st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ st.readReg64 .r9 = 0#64 ∧
        st.readReg64 .rax = __NR_mmap)
      (rb := rb7) (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 11#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 21#64),
        .pc (testCodeBase + 27#64)]) (F := F_pre)
      hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
      (by decide +kernel) (by decide) (by decide) dec_movEax9 (by decide)
      (fun s ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h2,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h3,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h4,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h5,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h6,
        by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
    -- Step 8 (off 38): `SYS_mmap` via `X86.ReachesEffHistInv.step_sys_mmap_anon_rw_zero_at .gib64`!
    have hready := mmapAnonReady_of_allocEntryInv hentry.2.2.2.1.1 hpub
    have hcode_mm : SpecsX86.CodeBytesLoaded (testCodeBase + 38#64) X86.Reaches.syscallBytes s0.mem :=
      codeBytesLoaded_slice_eq hcode0 (by rw [histAllocBytes_len]; decide) (by decide +kernel)
    have hcode_un : SpecsX86.CodeBytesLoaded (testCodeBase + 53#64) X86.Reaches.syscallBytes s0.mem :=
      codeBytesLoaded_slice_eq hcode0 (by rw [histAllocBytes_len]; decide) (by decide +kernel)
    let P_mm : X86.State → Prop := fun st =>
      st.rip = testCodeBase + BitVec.ofNat 64 38 ∧ AllocVmPub.ofState st = vm0 ∧
      s0.mem.KeepsFrozen st.mem ∧
      (st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧
       st.readReg64 .rdx = MMAP_PROT_RW ∧ st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧
       st.readReg64 .r9 = 0#64 ∧ st.readReg64 .rax = __NR_mmap)
    let P_postMm : BitVec 64 → X86.State → Prop := fun pc' st =>
      st.rip = pc' ∧ AllocVmPub.ofState st = vm1 ∧ s0.mem.KeepsFrozen st.mem ∧
      (st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rax = base)
    have hrb8_rax : rb8.regs.get .rax = __NR_mmap := rfl
    have hrb8_rsi : rb8.regs.get .rsi = 4096#64 := rfl
    have hrb8_rdx : rb8.regs.get .rdx = MMAP_PROT_RW := rfl
    have hrb8_r10 : rb8.regs.get .r10 = MMAP_FLAGS_PRIVATE_ANON := rfl
    have hrb8_r9 : rb8.regs.get .r9 = 0#64 := rfl
    let ctMmD : List X86.Effect :=
      [.pc (testCodeBase + 38#64),
       .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
    have hstepMm_raw := X86.ReachesEffHistInv.step_sys_mmap_anon_rw_zero_at .gib64
      (stepRel := SpecsX86.EnvModel.linuxAlloc.step oracle)
      (stepEffects := X86.stepEffects X86.Program.pureMem)
      (onExit := fun _ _ => False)
      (Pstate := P_mm) (Pstate' := P_postMm)
      (pc := testCodeBase + 38#64) (rb := rb8) (ct0 := ctPre) (ctD := ctMmD) (base := base)
      hrb8_rax (by rw [hrb8_rsi]; decide) (by rw [hrb8_rsi, pageAlignUp_4096]; decide)
      hrb8_rdx (Or.inl hrb8_r10) hrb8_r9
      (fun eff s hrun ⟨hrip, _, hkf, _, _, _, _, _, _, hrax⟩ => by
        have hf : X86.Program.alloc.fetchMem s.mem s.rip = some (.syscall, 2) := by
          rw [hrip]; exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hkf hcode_mm)
        obtain ⟨s', hst, hmat⟩ := horacle eff s hrun (by simp [SpecsX86.isAllocSvc, hf, hrax])
        exact ⟨s', hst, fun _ => hmat⟩)
      (fun eff0 s s' hrun hrip ⟨_, hvm, hkf, hrsp, hrdi, hrsi, hrdx, hr10, hr9, hrax⟩ hct0 hs' => by
        have hf : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
          rw [hrip]; exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hkf hcode_mm)
        have hspec := allocOracle_mmap_anon_spec horacle hrun hf hct0 hvm hrax hr9
          (by rw [hrsi, hrdx, hr10]; exact hready)
        simp only [hrdi, hrsi, hrdx, hr10, pageAlignUp_4096] at hspec
        obtain ⟨_, _, _, hnext⟩ := hspec
        obtain ⟨_, _, hrun', _, hregs', _, _, hvm', hkf', heff'⟩ := hnext s' hs'
        refine ⟨step_alloc_to_pureMem_of_running hs'.1 hrun', fun _ hrip' => ?_⟩
        rcases hregs' with ⟨rcx', r11', hrb'⟩
        have hrax' : s'.readReg64 .rax = base := by
          have := congrArg (fun x : X86Regs => x.regs.get .rax) hrb'
          simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this
        have hrsp' : s'.readReg64 .rsp = cenv.rsp := by
          have := congrArg (fun x : X86Regs => x.regs.get .rsp) hrb'
          simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this.trans hrsp
        have hctD : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctMmD := by
          rw [heff', hrip]; rfl
        exact ⟨hrax', ⟨hrip', hvm', keepsFrozen_trans_t hkf hkf', hrsp', hrax'⟩, hctD⟩)
    simp only [hrb8_rsi, pageAlignUp_4096] at hstepMm_raw
    -- Post-mmap suffix (inside `rcx1, r11_1`): off 40 (`mov rdi, rax`), 43 (`mov esi, 4096`),
    -- 48 (`mov eax, 11`), 53 (`SYS_munmap`), 55 (`mov rax, r8`), 58 (`ret`).
    have hval_base : X86.ValidMmapAddr vm0.toMem base 4096 := by
      let sDummy : X86.State :=
        { s0 with
          rip := testCodeBase + 38#64
          regs := (((((s0.regs.set .rdi 0#64).set .rsi 4096#64).set .rdx MMAP_PROT_RW).set
            .r10 MMAP_FLAGS_PRIVATE_ANON).set .r9 0#64).set .rax __NR_mmap }
      have hfD : X86.Program.pureMem.fetchMem sDummy.mem sDummy.rip = some (.syscall, 2) :=
        fetchMem_syscall_of_codeBytesLoaded hcode_mm
      have hrdiD : sDummy.readReg64 .rdi = 0#64 := by
        simp [sDummy, CpuState.readReg64, regFile_get_set_ne_t, regFile_get_set_eq_t]
      have hrsiD : sDummy.readReg64 .rsi = 4096#64 := by
        simp [sDummy, CpuState.readReg64, regFile_get_set_ne_t, regFile_get_set_eq_t]
      have hrdxD : sDummy.readReg64 .rdx = MMAP_PROT_RW := by
        simp [sDummy, CpuState.readReg64, regFile_get_set_ne_t, regFile_get_set_eq_t]
      have hr10D : sDummy.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := by
        simp [sDummy, CpuState.readReg64, regFile_get_set_ne_t, regFile_get_set_eq_t]
      have hr9D : sDummy.readReg64 .r9 = 0#64 := by
        simp [sDummy, CpuState.readReg64, regFile_get_set_ne_t, regFile_get_set_eq_t]
      have hraxD : sDummy.readReg64 .rax = __NR_mmap := by
        simp [sDummy, CpuState.readReg64, regFile_get_set_eq_t]
      have hspecD := allocOracle_mmap_anon_spec horacle
        (s := sDummy) (tr := ctPre) (ct := ctPre) (vm := vm0)
        hentry.1.2.1 hfD rfl hvm0_eq hraxD hr9D (by rw [hrsiD, hrdxD, hr10D]; exact hready)
      dsimp only [] at hspecD
      rw [hrdiD, hrsiD, hrdxD, hr10D, pageAlignUp_4096] at hspecD
      exact hspecD.2.1
    have hnf_vm1 : vm1.toMem.allPerm (fun p => !p.frozen) base 4096 = true := by
      have hrlAs0 : vm0.rlimits.rlimAs = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.1.2.2.as_unbounded
      have hrlData0 : vm0.rlimits.rlimData = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.1.2.2.data_unbounded
      have hphys_vm0 : vm0.physMemAvail ≥ 16384 := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.2.1
      exact afterMmap_allNotFrozen (by decide) (by decide) hrlAs0 hrlData0 (by omega) hval_base.2.2.2.2.2
    let ct40 := ctPre ++ ctMmD
    let F_postMm : X86.SepProp :=
      X86.ptsTo base .full (List.replicate 4096 0#8) ∗ X86.anonRange base 4096 ∗
      X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (4096 / AsmCore.PAGE_SIZE) ∗ F0
    have hPostMm :
        X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
          (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
          (P_postMm (testCodeBase + 40#64)) PstateEnd
          (testCodeBase + 40#64)
          (X86.codeAt testCodeBase histAllocBytes ∗
            (⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
              base.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
             X86.Reaches.afterSyscallRegsOwn rb8 base ∗
             X86.ptsTo base .full (List.replicate 4096 0#8) ∗
             X86.anonRange base 4096 ∗
             X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (4096 / AsmCore.PAGE_SIZE)) ∗
            F0 ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct40)
          (fun pc' => ∃ₛ rb' : X86Regs,
            ⌜P_reg pc' rb'⌝ ∗ X86.regsOwn rb' ∗ R_post pc' rb' ∗
            X86.ctTraceOwn (histAllocTrace oracle cenv envPub)) := by
      refine X86.ReachesEffHistInv.mono_pre (P :=
        ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
          base.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        (∃ₛ rcx1 : BitVec 64, ∃ₛ r11_1 : BitVec 64,
          X86.codeAt testCodeBase histAllocBytes ∗
          X86.regsOwn (X86.Reaches.afterSyscallRegs rb8 rcx1 r11_1 base) ∗
          F_postMm ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct40)) (by
            dsimp only [F_postMm, X86.Reaches.afterSyscallRegsOwn]
            refine X86.Entails.trans (by sep_perm : X86.Entails _
              (⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
                base.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
               ((∃ₛ rcx1 : BitVec 64, ∃ₛ r11_1 : BitVec 64,
                  X86.regsOwn (X86.Reaches.afterSyscallRegs rb8 rcx1 r11_1 base)) ∗
                (X86.codeAt testCodeBase histAllocBytes ∗
                 X86.ptsTo base .full (List.replicate 4096 0#8) ∗
                 X86.anonRange base 4096 ∗
                 X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (4096 / AsmCore.PAGE_SIZE) ∗
                 F0 ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct40)))) ?_
            refine X86.sepConj_mono (X86.Entails.refl _) ?_
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
            refine X86.sepExists_mono fun rcx1 => ?_
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
            refine X86.sepExists_mono fun r11_1 => ?_
            sep_perm) ?_
      refine X86.ReachesEffHistInv.pure_left fun ⟨_, hbase_pg, hbase_lim⟩ => ?_
      refine X86.ReachesEffHistInv.exists_left fun rcx1 => ?_
      refine X86.ReachesEffHistInv.exists_left fun r11_1 => ?_
      let rb9 : X86Regs :=
        { regs := { r0 with rax := base, rcx := rcx1, rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON, r11 := r11_1 },
          xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
      let rb10 : X86Regs :=
        { regs := { r0 with rax := base, rcx := rcx1, rdi := base, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON, r11 := r11_1 },
          xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
      let rb11 : X86Regs := rb10
      let rb12 : X86Regs :=
        { regs := { r0 with rax := __NR_munmap, rcx := rcx1, rdi := base, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON, r11 := r11_1 },
          xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
      have hs40 := histStep_mov64_reg_framed oracle (s0 := s0) (code := histAllocBytes)
        (bs := bMovRdiRax) (off := 40) (dst := .rdi) (src := .rax) (vm := vm1)
        (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rax = base)
        (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = base)
        (rb := rb9) (ct0 := ct40) (F := F_postMm)
        hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_movRdiRax
        (fun s ⟨h1, h2⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using h2⟩)
      have hs43 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
        (bs := bMovEsi4096) (off := 43) (dst := .rsi) (imm := 4096#64) (vm := vm1)
        (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = base)
        (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = base ∧ st.readReg64 .rsi = 4096#64)
        (rb := rb10) (ct0 := ct40 ++ [.pc (testCodeBase + 40#64)]) (F := F_postMm)
        hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_movEsi4096 (by decide)
        (fun s ⟨h1, h2⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h2,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
      have hs48 := histStep_mov32_imm_framed oracle (s0 := s0) (code := histAllocBytes)
        (bs := bMovEax11) (off := 48) (dst := .rax) (imm := __NR_munmap) (vm := vm1)
        (Rst := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = base ∧ st.readReg64 .rsi = 4096#64)
        (Rst' := fun st => st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = base ∧ st.readReg64 .rsi = 4096#64 ∧
          st.readReg64 .rax = __NR_munmap)
        (rb := rb11) (ct0 := ct40 ++ [.pc (testCodeBase + 40#64)] ++ [.pc (testCodeBase + 43#64)]) (F := F_postMm)
        hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_movEax11 (by decide)
        (fun s ⟨h1, h2, h3⟩ => ⟨by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h1,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h2,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h3,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
      -- Step 53: `SYS_munmap` via `X86.ReachesEffHistInv.step_sys_munmap`!
      let ct53 := ct40 ++ [.pc (testCodeBase + 40#64)] ++ [.pc (testCodeBase + 43#64)] ++ [.pc (testCodeBase + 48#64)]
      let ctUnD : List X86.Effect := [.pc (testCodeBase + 53#64), .svcObs __NR_munmap [base, 4096#64, 0#64]]
      let vm2 := vm1.afterMunmap base 4096
      have hrb12_rax : rb12.regs.get .rax = __NR_munmap := rfl
      have hrb12_rdi : rb12.regs.get .rdi = base := rfl
      have hrb12_rsi : rb12.regs.get .rsi = 4096#64 := rfl
      have hreg : X86.MunmapRegion (X86.ptsTo base .full (List.replicate 4096 0#8))
          (rb12.regs.get .rdi) (AsmCore.pageAlignUp (rb12.regs.get .rsi).toNat) 4096 := by
        rw [hrb12_rdi, hrb12_rsi, pageAlignUp_4096]
        have h := X86.MunmapRegion.ptsTo base (List.replicate 4096 0#8) (by rw [List.length_replicate]; decide)
        rwa [List.length_replicate] at h
      let P_un : X86.State → Prop := fun st =>
        st.rip = testCodeBase + BitVec.ofNat 64 53 ∧ AllocVmPub.ofState st = vm1 ∧
        s0.mem.KeepsFrozen st.mem ∧
        (st.readReg64 .rsp = cenv.rsp ∧ st.readReg64 .rdi = base ∧ st.readReg64 .rsi = 4096#64 ∧
         st.readReg64 .rax = __NR_munmap)
      let P_postUn : BitVec 64 → X86.State → Prop := fun pc' st =>
        st.rip = pc' ∧ AllocVmPub.ofState st = vm2 ∧ s0.mem.KeepsFrozen st.mem ∧ st.readReg64 .rsp = cenv.rsp
      have hstepUn_raw := X86.ReachesEffHistInv.step_sys_munmap
        (stepRel := SpecsX86.EnvModel.linuxAlloc.step oracle)
        (stepEffects := X86.stepEffects X86.Program.pureMem)
        (onExit := fun _ _ => False)
        (Pstate := P_un) (Pstate' := P_postUn)
        (pc := testCodeBase + 53#64) (rb := rb12)
        (Preg := X86.ptsTo base .full (List.replicate 4096 0#8)) (refund := 4096)
        (ct0 := ct53) (ctD := ctUnD)
        hrb12_rax (by rw [hrb12_rdi]; exact hbase_pg) (by rw [hrb12_rsi]; decide)
        (by rw [hrb12_rdi, hrb12_rsi, pageAlignUp_4096]; exact hbase_lim)
        hreg
        (fun eff s hrun ⟨hrip, hvm, hkf, _, hrdi, hrsi, hrax⟩ => by
          have hf : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
            rw [hrip]; exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hkf hcode_un)
          exact (munmap_step_spec oracle hrun hf hvm hrax
            (by rw [hrdi]; exact hbase_pg) (by rw [hrsi]; decide)
            (by rw [hrdi, hrsi, pageAlignUp_4096]; exact hbase_lim)
            (by rw [hrdi, hrsi, pageAlignUp_4096]; exact hnf_vm1)).1)
        (fun eff0 s s' hrun hrip ⟨_, hvm, hkf, hrsp, hrdi, hrsi, hrax⟩ _ hs' => by
          have hf : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
            rw [hrip]; exact fetchMem_syscall_of_codeBytesLoaded (codeBytesLoaded_of_keepsFrozen hkf hcode_un)
          have hspec := munmap_step_spec oracle (tr := eff0) hrun hf hvm hrax
            (by rw [hrdi]; exact hbase_pg) (by rw [hrsi]; decide)
            (by rw [hrdi, hrsi, pageAlignUp_4096]; exact hbase_lim)
            (by rw [hrdi, hrsi, pageAlignUp_4096]; exact hnf_vm1)
          dsimp only [] at hspec
          obtain ⟨_, hnext⟩ := hspec
          obtain ⟨hrun', _, hregs', _, _, _, hvm', hkf', _, _, _, heff'⟩ := hnext s' hs'
          refine ⟨step_alloc_to_pureMem_of_running hs'.1 hrun', fun _ hrip' => ?_⟩
          rcases hregs' with ⟨rcx', r11', hrb'⟩
          have hrsp' : s'.readReg64 .rsp = cenv.rsp := by
            have := congrArg (fun x : X86Regs => x.regs.get .rsp) hrb'
            simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this.trans hrsp
          simp only [hrdi, hrsi, pageAlignUp_4096] at hvm' heff'
          have hctD : AsmCore.ctTrace? (X86.stepEffects X86.Program.pureMem s s') = some ctUnD := by
            rw [heff', hrip]; rfl
          exact ⟨⟨hrip', hvm', keepsFrozen_trans_t hkf hkf', hrsp'⟩, hctD⟩)
      simp only [hrb12_rdi, hrb12_rsi, pageAlignUp_4096] at hstepUn_raw
      -- Post-munmap suffix (inside `rcx2, r11_2`): off 55 (`mov rax, r8`), off 58 (`ret`)
      let ct55 := ct53 ++ ctUnD
      let F_tail : X86.SepProp :=
        X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
        X86.physMemOwn (s0.os.physMemAvail - 4096) ∗
        X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem - 2) ∗
        X86.anonRange base 4096 ∗ X86.physMemOwn 4096
      have hPostUn :
          X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
            (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
            (P_postUn (testCodeBase + 55#64)) PstateEnd
            (testCodeBase + 55#64)
            (X86.codeAt testCodeBase histAllocBytes ∗
              (X86.Reaches.afterSyscallRegsOwn rb12 0#64 ∗ X86.physMemOwn 4096) ∗
              X86.anonRange base 4096 ∗ F0 ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct55)
            (fun pc' => ∃ₛ rb' : X86Regs,
              ⌜P_reg pc' rb'⌝ ∗ X86.regsOwn rb' ∗ R_post pc' rb' ∗
              X86.ctTraceOwn (histAllocTrace oracle cenv envPub)) := by
        refine X86.ReachesEffHistInv.mono_pre (P :=
          ∃ₛ rcx2 : BitVec 64, ∃ₛ r11_2 : BitVec 64,
            X86.codeAt testCodeBase histAllocBytes ∗
            X86.regsOwn (X86.Reaches.afterSyscallRegs rb12 rcx2 r11_2 0#64) ∗
            (X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr) ∗ F_tail) ∗
            X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct55) (by
              dsimp only [F_tail, F0, X86.Reaches.afterSyscallRegsOwn]
              refine X86.Entails.trans (by sep_perm : X86.Entails _
                ((∃ₛ rcx2 : BitVec 64, ∃ₛ r11_2 : BitVec 64,
                    X86.regsOwn (X86.Reaches.afterSyscallRegs rb12 rcx2 r11_2 0#64)) ∗
                  (X86.codeAt testCodeBase histAllocBytes ∗
                   X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr) ∗
                   X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
                   X86.physMemOwn (s0.os.physMemAvail - 4096) ∗
                   X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem - 2) ∗
                   X86.anonRange base 4096 ∗ X86.physMemOwn 4096 ∗
                   X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct55))) ?_
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
              refine X86.sepExists_mono fun rcx2 => ?_
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
              refine X86.sepExists_mono fun r11_2 => ?_
              sep_perm) ?_
        refine X86.ReachesEffHistInv.exists_left fun rcx2 => ?_
        refine X86.ReachesEffHistInv.exists_left fun r11_2 => ?_
        let rb13 : X86Regs :=
          { regs := { r0 with rax := 0#64, rcx := rcx2, rdi := base, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON, r11 := r11_2 },
            xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
        let rb14 : X86Regs :=
          { regs := { r0 with rax := sum, rcx := rcx2, rdi := base, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON, r11 := r11_2 },
            xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
        have hs55 := histStep_mov64_reg_framed oracle (s0 := s0) (code := histAllocBytes)
          (bs := bMovRaxR8) (off := 55) (dst := .rax) (src := .r8) (vm := vm2)
          (Rst := fun st => st.readReg64 .rsp = cenv.rsp)
          (Rst' := fun st => st.readReg64 .rsp = cenv.rsp)
          (rb := rb13) (ct0 := ct55)
          (F := X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr) ∗ F_tail)
          hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
          (by decide +kernel) (by decide) (by decide) dec_movRaxR8
          (fun s h => by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using h)
        have hrb14_rsp : rb14.regs.get .rsp = cenv.rsp := hrsp0
        have hs58 := histStep_ret_framed oracle (s0 := s0) (code := histAllocBytes)
          (off := 58) (rsp := cenv.rsp) (retAddr := cenv.retAddr) (vm := vm2)
          (rb := rb14) (ct0 := ct55 ++ [.pc (testCodeBase + 55#64)]) (F := F_tail)
          hcode0 (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide)
          (by decide +kernel) hrb14_rsp
        have h55_58 := X86.ReachesEffHistInv.bind_at hs55
          (X86.ReachesEffHistInv.mono_pre (by sep_perm) hs58)
        let rbFinal : X86Regs :=
          { regs := { r0 with rax := sum, rcx := rcx2, rsp := cenv.rsp + 8#64, rdi := base, rsi := 4096#64, rdx := MMAP_PROT_RW, r8 := sum, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON, r11 := r11_2 },
            xmms := rb0.xmms, rflags := addRes.2, mxcsr := rb0.mxcsr, vecHi := rb0.vecHi }
        have hPreg : P_reg cenv.retAddr rbFinal :=
          ⟨rfl, by change cenv.rsp + 8#64 = s0.readReg64 .rsp + 8#64; rw [hrsp0],
            ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hentry.1.2.2.2.1, rfl, hentry.1.2.2.2.2,
            by change s0.readReg64 .rdi + s0.readReg64 .rsi = p + s; rw [hrdi0, hrsi0]⟩
        have htrace_eq : ct55 ++ [.pc (testCodeBase + 55#64)] ++
            [.pc (testCodeBase + 58#64), .memRead cenv.rsp 8] = histAllocTrace oracle cenv envPub := by
          unfold histAllocTrace
          simp only [ct55, ct53, ct40, ctMmD, ctUnD, ctPre, base, vm0, List.append_assoc,
            List.cons_append, List.nil_append]
        refine X86.ReachesEffHistInv.mono_post h55_58 fun pc' => ?_
        refine X86.pure_sepConj_elim_left fun hpc' => ?_
        subst hpc'
        rw [htrace_eq]
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
        refine X86.pure_sepConj_intro_left hPreg ?_
        dsimp only [R_post, F_tail]
        have hdrop :
            X86.Entails
              (X86.codeAt testCodeBase histAllocBytes ∗ X86.regsOwn rbFinal ∗
                X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr) ∗
                (X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
                  X86.physMemOwn (s0.os.physMemAvail - 4096) ∗
                  X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem - 2) ∗
                  X86.anonRange base 4096 ∗ X86.physMemOwn 4096) ∗
                X86.ctUnboundedCtx ∗ X86.ctTraceOwn (histAllocTrace oracle cenv envPub))
              (X86.regsOwn rbFinal ∗
                (X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
                  X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr)) ∗
                X86.ctTraceOwn (histAllocTrace oracle cenv envPub)) := by
          refine X86.Entails.trans (by sep_perm : X86.Entails _
            ((X86.regsOwn rbFinal ∗
              (X86.fsBaseOwn s0.fsBase ∗ X86.gsBaseOwn s0.gsBase ∗
                X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr)) ∗
              X86.ctTraceOwn (histAllocTrace oracle cenv envPub)) ∗
            (X86.codeAt testCodeBase histAllocBytes ∗ X86.physMemOwn (s0.os.physMemAvail - 4096) ∗
              X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem - 2) ∗
              X86.anonRange base 4096 ∗ X86.physMemOwn 4096 ∗ X86.ctUnboundedCtx))) ?_
          exact X86.sepConj_elim_left _ _
        exact hdrop
      -- Frame `hstepUn_raw` and compose `hs40 → hs43 → hs48 → hstepUn → hPostUn`:
      have hstepUn_fr := X86.ReachesEffHistInv.frame
        (X86.codeAt testCodeBase histAllocBytes ∗ X86.anonRange base 4096 ∗ F0) hstepUn_raw
      have hstepUn : X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
          (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
          P_un P_postUn (testCodeBase + 53#64)
          (X86.codeAt testCodeBase histAllocBytes ∗ X86.regsOwn rb12 ∗ F_postMm ∗
            X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct53)
          (fun pc' => ⌜pc' = testCodeBase + 55#64⌝ ∗
            X86.codeAt testCodeBase histAllocBytes ∗
            (X86.Reaches.afterSyscallRegsOwn rb12 0#64 ∗ X86.physMemOwn 4096) ∗
            X86.anonRange base 4096 ∗ F0 ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct55) := by
        refine X86.ReachesEffHistInv.conseq ?_ (fun _ h => h) hstepUn_fr (fun pc' => ?_) (fun _ _ h => h)
        · refine X86.Entails.trans (X86.sepConj_mono
            (codeAt_extract_slice_t 53 X86.Reaches.syscallBytes
              (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide) (by decide +kernel))
            (X86.Entails.refl _)) ?_
          dsimp only [F_postMm]; sep_perm
        · have hpc55 : testCodeBase + 53#64 + 2#64 = testCodeBase + 55#64 := by decide
          rw [hpc55]; sep_perm
      have h40_43 := X86.ReachesEffHistInv.bind_at hs40 hs43
      have h40_48 := X86.ReachesEffHistInv.bind_at h40_43 hs48
      have h40_53 := X86.ReachesEffHistInv.bind_at h40_48 hstepUn
      exact X86.ReachesEffHistInv.bind_at h40_53 hPostUn
    -- Frame `hstepMm_raw` and compose `hs0 → ... → hs7 → hstepMm → hPostMm`:
    have hstepMm_fr := X86.ReachesEffHistInv.frame (X86.codeAt testCodeBase histAllocBytes ∗ F0) hstepMm_raw
    have hstepMm : X86.ReachesEffHistInv (SpecsX86.EnvModel.linuxAlloc.step oracle)
        (X86.stepEffects X86.Program.pureMem) (fun _ _ => False)
        P_mm P_postMm (testCodeBase + 38#64)
        (X86.codeAt testCodeBase histAllocBytes ∗ X86.regsOwn rb8 ∗ F_pre ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn ctPre)
        (fun pc' => ⌜pc' = testCodeBase + 40#64⌝ ∗
          X86.codeAt testCodeBase histAllocBytes ∗
          (⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
            base.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
           X86.Reaches.afterSyscallRegsOwn rb8 base ∗
           X86.ptsTo base .full (List.replicate 4096 0#8) ∗
           X86.anonRange base 4096 ∗
           X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (4096 / AsmCore.PAGE_SIZE)) ∗
          F0 ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct40) := by
      refine X86.ReachesEffHistInv.conseq ?_ (fun _ h => h) hstepMm_fr (fun pc' => ?_) (fun _ _ h => h)
      · refine X86.Entails.trans (X86.sepConj_mono
          (codeAt_extract_slice_t 38 X86.Reaches.syscallBytes
            (by rw [histAllocBytes_len]; decide) (by rw [histAllocBytes_len]; decide) (by decide +kernel))
          (X86.Entails.refl _)) ?_
        dsimp only [F_pre]; sep_perm
      · have hpc40 : testCodeBase + 38#64 + 2#64 = testCodeBase + 40#64 := by decide
        rw [hpc40]; sep_perm
    have h01 := X86.ReachesEffHistInv.bind_at hs0 hs1
    have h02 := X86.ReachesEffHistInv.bind_at h01 hs2
    have h03 := X86.ReachesEffHistInv.bind_at h02 hs3
    have h04 := X86.ReachesEffHistInv.bind_at h03 hs4
    have h05 := X86.ReachesEffHistInv.bind_at h04 hs5
    have h06 := X86.ReachesEffHistInv.bind_at h05 hs6
    have h07 := X86.ReachesEffHistInv.bind_at h06 hs7
    have h08 := X86.ReachesEffHistInv.bind_at h07 hstepMm
    have hAll := X86.ReachesEffHistInv.bind_at h08 hPostMm
    rw [show testCodeBase = testCodeBase + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm]
    refine X86.ReachesEffHistInv.mono_pre (P' :=
      X86.codeAt (testCodeBase + BitVec.ofNat 64 0) histAllocBytes ∗ X86.regsOwn rb0 ∗ P_pre ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn []) ?_ hAll
    have hpm_split : X86.physMemOwn s0.os.physMemAvail =
        X86.physMemOwn 4096 ∗ X86.physMemOwn (s0.os.physMemAvail - 4096) := by
      rw [← X86.physMemOwn_add, show 4096 + (s0.os.physMemAvail - 4096) = s0.os.physMemAvail by omega]
    have hva_split : X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem) =
        X86.vaSlotsAt .gib64 2 ∗ X86.vaSlotsAt .gib64 (X86.countFreeVaSlotsAt .gib64 s0.mem - 2) := by
      rw [← X86.vaSlotsAt_add, show 2 + (X86.countFreeVaSlotsAt .gib64 s0.mem - 2) =
        X86.countFreeVaSlotsAt .gib64 s0.mem by omega]
    dsimp only [P_pre, F_pre, F0]
    rw [BitVec.add_zero, hpm_split, hva_split]
    sep_perm
  · -- Post-condition extraction at exit from `P_reg` and `GroundHoldsAt sf h_post R_post`:
    intro sf h_post _ ⟨hrip, hrsp, hcs, hdf, hmx, hmx_res, hrax⟩ hRpost
    obtain ⟨hfs, hR1⟩ := X86.GroundHoldsAt.peel_fsBase hRpost
    obtain ⟨hgs, hR2⟩ := X86.GroundHoldsAt.peel_gsBase hR1
    have hR2' : X86.GroundHoldsAt sf h_post
        (X86.ptsTo cenv.rsp .full (AsmCore.leBytes64 cenv.retAddr) ∗ X86.emp) :=
      X86.GroundHoldsAt.entails (by sep_perm) hR2
    obtain ⟨h2, _, hsub12, _⟩ := X86.GroundHoldsAt.peel_ptsTo_full (by simp [AsmCore.leBytes64]) hR2'
    have hsubRet : hRetG.Sub h_post := AtomSep.GroundHeap.sub_trans (gh_sub_union_left hRetG h2) hsub12
    refine ⟨hrip, ⟨hrsp, hcs, hfs, hgs, hdf, hmx, hmx_res⟩,
      hRetG, AtomSep.GroundHeap.empty,
      gh_disjoint_empty_right hRetG,
      by rw [gh_union_empty_right]; exact hsubRet,
      pointsTo64_holds_rwGroundHeap cenv.rsp cenv.retAddr,
      ⟨rfl, hrax⟩⟩

end HistInvHelpers

/-! ## 6. Positive Test 4: Allocating `ComputesCTDeclass .classicCt EnvModel.linuxAlloc` -/

/-- 82-byte x86-64 allocating subroutine performing non-fixed `SYS_mmap(4096)`, branching on
    `((p ^^^ s) == 0#64)` at the `.branch false` declassification cut `testCodeBase + 40#64`,
    and unmapping on BOTH branches (returning `1#64` if `p ^^^ s = 0#64`, else `p ^^^ s`). -/
def declassAllocBytes : List (BitVec 8) :=
  bXorRdiRsi ++ bMovR8Rdi ++ bXorEdiEdi ++ bMovEsi4096 ++ bMovEdx3 ++
  bMovR10d22 ++ bXorR9dR9d ++ bMovEax9 ++ bSyscall ++
  bMovR9Rax ++ bTestR8R8 ++ bJz19 ++
  -- Not-taken branch (off 42..60, 19B, `b = false`, returns `p ^^^ s`):
  bMovRdiR9 ++ bMovEsi4096 ++ bMovEax11 ++ bSyscall ++ bMovRaxR8 ++ bRet ++
  -- Taken branch (off 61..81, 21B, `b = true`, returns `1#64`):
  bMovRdiR9 ++ bMovEsi4096 ++ bMovEax11 ++ bSyscall ++ bMovEax1 ++ bRet

private theorem declassAllocBytes_len : declassAllocBytes.length = 82 := by decide +kernel

/-- End-to-end positive x86-64 `SpecsX86.ComputesCTDeclass .classicCt EnvModel.linuxAlloc` proof
    with a non-fixed `SYS_mmap` allocation, single `.branch false` declassification cut on
    `((p ^^^ s) == 0#64)` at `testCodeBase + 40#64`, and clean `SYS_munmap` + `ret` on both
    real and spliced executions. -/
theorem declassAlloc_computesCtDeclass :
    SpecsX86.ComputesCTDeclass .classicCt SpecsX86.EnvModel.linuxAlloc
      (SpecsX86.CodeBytesLoaded testCodeBase declassAllocBytes) testCodeBase
      (fun p s => if (p ^^^ s) == 0#64 then 1#64 else p ^^^ s)
      (fun p s => [.bit ((p ^^^ s) == 0#64)])
      regPairEnc .sysv allocEntryInv := by
  let ctPre : List X86.Effect :=
    [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
     .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64),
     .pc (testCodeBase + 24#64), .pc (testCodeBase + 27#64)]
  let baseOf := fun (oracle : SpecsX86.AllocOracle) (envPub : SpecsX86.LinuxVmPub) =>
    allocMmapBase oracle (AllocVmPub.ofLinuxVmPub envPub) ctPre
      0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let t1Of := fun (oracle : SpecsX86.AllocOracle) (_ : SpecsX86.CallEnv)
      (envPub : SpecsX86.LinuxVmPub) (_ : Unit) (_ : BitVec 64) =>
    let base := baseOf oracle envPub
    ctPre ++
      [.pc (testCodeBase + 32#64),
       .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
       .pc (testCodeBase + 34#64), .pc (testCodeBase + 37#64)]
  let vm1Of := fun (oracle : SpecsX86.AllocOracle) (_ : SpecsX86.CallEnv)
      (envPub : SpecsX86.LinuxVmPub) (_ : Unit) (_ : BitVec 64) =>
    (AllocVmPub.ofLinuxVmPub envPub).afterMmapAnon (baseOf oracle envPub) 4096 MMAP_PROT_RW
  let t2Of : SpecsX86.AllocOracle → SpecsX86.CallEnv → SpecsX86.LinuxVmPub → Unit → BitVec 64 →
      Bool → List X86.Effect :=
    fun oracle cenv envPub _ _ b =>
      let base := baseOf oracle envPub
      if b then
        [.pc (testCodeBase + 61#64), .pc (testCodeBase + 64#64), .pc (testCodeBase + 69#64),
         .pc (testCodeBase + 74#64), .svcObs __NR_munmap [base, 4096#64, 0#64],
         .pc (testCodeBase + 76#64), .pc (testCodeBase + 81#64), .memRead cenv.rsp 8]
      else
        [.pc (testCodeBase + 42#64), .pc (testCodeBase + 45#64), .pc (testCodeBase + 50#64),
         .pc (testCodeBase + 55#64), .svcObs __NR_munmap [base, 4096#64, 0#64],
         .pc (testCodeBase + 57#64), .pc (testCodeBase + 60#64), .memRead cenv.rsp 8]
  let Mid := fun (oracle : SpecsX86.AllocOracle) (cenv : SpecsX86.CallEnv)
      (envPub : SpecsX86.LinuxVmPub) (_ : Unit) (p s : BitVec 64)
      (s0 s1 : X86.State) (h1 : AtomSep.GroundHeap) =>
    let base := baseOf oracle envPub
    let vm0 := AllocVmPub.ofLinuxVmPub envPub
    let hRetG := rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)
    X86.ValidMmapAddr vm0.toMem base 4096 ∧
    (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
    h1 = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
    CallerMetaPreserved s0 s1 ∧
    s1.readReg64 .r8 = p ^^^ s ∧
    s1.readReg64 .r9 = base ∧
    s0.mem.KeepsFrozen s1.mem
  refine computesCtDeclass_linuxAlloc_of_single_branch_alloc
    (SpecsX86.CodeBytesLoaded testCodeBase declassAllocBytes) testCodeBase
    (fun p s => if (p ^^^ s) == 0#64 then 1#64 else p ^^^ s)
    (fun p s => (p ^^^ s) == 0#64)
    regPairEnc (testCodeBase + 40#64) false .sysv
    (fun _ h => allocEntryInv_wf h)
    (regPairEnc_total_alloc declassAllocBytes (by rw [declassAllocBytes_len]; omega))
    t1Of vm1Of t2Of Mid ?_ ?_ ?_ ?_
  · -- `ht1_avoid`: no `.pc (testCodeBase + 40#64)` in `t1Of`
    intro oracle cenv envPub loc p pc hmem
    simp only [t1Of, ctPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h | h | h | h | h | h | h | h) | (h | h | h | h) <;>
      cases h <;> decide
  · -- `ht2_avoid`: no `.pc (testCodeBase + 40#64)` in `t2Of`
    intro oracle cenv envPub loc p b pc hmem
    cases b <;>
      (simp only [t2Of, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
       rcases hmem with h | h | h | h | h | h | h | h <;> cases h <;> decide)
  · -- `hPhase1`: execute off 0..37 (`xor`, `mmap`, `mov r9, rax`, `test r8, r8`) up to `jz +19` at off 40
    intro oracle horacle cenv envPub loc p _ s R s0 h_ret h_pre h_fr hentry hpub
      hret_h hpre_h _ _ _ _
    have hcode0 : SpecsX86.CodeBytesLoaded testCodeBase declassAllocBytes s0.mem := hentry.2.2.2.2
    have hslice : ∀ (off : Nat) (bs : List (BitVec 8)), off + bs.length ≤ 82 →
        (declassAllocBytes.drop off).take bs.length = bs →
        SpecsX86.CodeBytesLoaded (testCodeBase + BitVec.ofNat 64 off) bs s0.mem :=
      fun off bs hle hdrop =>
        codeBytesLoaded_slice_eq hcode0 (by rw [declassAllocBytes_len]; omega) hdrop
    have hret_eq : toGroundHeap h_ret = rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr) :=
      pointsTo64_holds_eq_rwGroundHeap hret_h
    rcases hpre_h with ⟨hpre_emp, hrdi0, hrsi0⟩
    subst hpre_emp
    let hRetG := rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)
    have hown0_eq : (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty) = hRetG := by
      rw [hret_eq, show toGroundHeap SpecsX86.Heap.empty = AtomSep.GroundHeap.empty from rfl]
      exact gh_union_empty_right hRetG
    let vm0 := AllocVmPub.ofLinuxVmPub envPub
    let base := baseOf oracle envPub
    let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
    -- Steps 1..8 (off 0..27) up to off 32 (`SYS_mmap`):
    have s1 := allocStep_xor64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 0#64) (vm := vm0) (ct := [])
      (P := fun st h_own => st = s0 ∧ h_own = hRetG)
      (hslice 0 bXorRdiRsi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorRdiRsi
    have s2 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 3#64) (vm := vm0) (ct := [.pc (testCodeBase + 0#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .rdi = p ^^^ s)
      (hslice 3 bMovR8Rdi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR8Rdi
    have s3 := allocStep_xor32_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 6#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s)
      (hslice 6 bXorEdiEdi (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorEdiEdi
    have s4 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 8#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
        st.readReg64 .rdi = 0#64)
      (hslice 8 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
    have s5 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 13#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 8#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64)
      (hslice 13 bMovEdx3 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEdx3 (by decide)
    have s6 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 18#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW)
      (hslice 18 bMovR10d22 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR10d22 (by decide)
    have s7 := allocStep_xor32_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 24#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW ∧
        st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON)
      (hslice 24 bXorR9dR9d (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_xorR9dR9d
    have s8 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 27#64) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 6#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 13#64), .pc (testCodeBase + 18#64),
        .pc (testCodeBase + 24#64)])
      (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧
        st.readReg64 .rdi = 0#64 ∧ st.readReg64 .rsi = 4096#64 ∧ st.readReg64 .rdx = MMAP_PROT_RW ∧
        st.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ st.readReg64 .r9 = 0#64)
      (hslice 27 bMovEax9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax9 (by decide)
    have hPre : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
        (fun st h_own => st = s0 ∧ h_own = (toGroundHeap h_ret).union (toGroundHeap SpecsX86.Heap.empty))
        (fun pc' vm' ct' sf h_post =>
          pc' = testCodeBase + 32#64 ∧ vm' = vm0 ∧ ct' = ctPre ∧
          h_post = hRetG ∧ CallerMetaPreserved s0 sf ∧ sf.readReg64 .r8 = p ^^^ s ∧
          sf.readReg64 .rdi = 0#64 ∧ sf.readReg64 .rsi = 4096#64 ∧ sf.readReg64 .rdx = MMAP_PROT_RW ∧
          sf.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON ∧ sf.readReg64 .r9 = 0#64 ∧
          sf.readReg64 .rax = __NR_mmap) := by
      have s1' : AllocCtExec oracle s0 (toGroundHeap h_fr) testCodeBase vm0 []
          (fun st h_own => st = s0 ∧ h_own = hRetG)
          (fun pc' vm' ct' sf h_post =>
            pc' = testCodeBase + BitVec.ofNat 64 bXorRdiRsi.length ∧ vm' = vm0 ∧
            ct' = [] ++ [.pc testCodeBase] ∧
            ∃ sPrev, (sPrev = s0 ∧ h_post = hRetG) ∧
              sf.regs = sPrev.regs.set .rdi (sPrev.readReg64 .rdi ^^^ sPrev.readReg64 .rsi) ∧
              sf.rflags.df = sPrev.rflags.df ∧ sf.mxcsr = sPrev.mxcsr ∧
              sf.fsBase = sPrev.fsBase ∧ sf.gsBase = sPrev.gsBase) := by
        simpa [BitVec.add_zero] using s1
      have h12 := allocBind s1' s2 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hsp, ho⟩, hregs, hdf, hmx, hfs, hgs⟩
        rw [hsp] at hregs hdf hmx hfs hgs
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_setCallerReg (CallerMetaPreserved.refl s0) rfl hregs hfs hgs hdf hmx,
          by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t, hrdi0, hrsi0]⟩)
      have h13 := allocBind h12 s3 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hrdi⟩, rfl⟩
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_writeCallerReg hc rfl,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrdi⟩)
      have h14 := allocBind h13 s4 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8⟩, hregs, hdf, hmx, hfs, hgs⟩
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
          by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr8,
          by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t]⟩)
      have h15 := allocBind h14 s5 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi⟩, rfl⟩
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_writeCallerReg hc rfl,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
      have h16 := allocBind h15 s6 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi⟩, rfl⟩
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_writeCallerReg hc rfl,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
      have h17 := allocBind h16 s7 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx⟩, rfl⟩
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_writeCallerReg hc rfl,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
      have h18 := allocBind h17 s8 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx, hr10⟩, hregs, hdf, hmx, hfs, hgs⟩
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_setCallerReg hc rfl hregs hfs hgs hdf hmx,
          by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr8,
          by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdi,
          by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrsi,
          by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hrdx,
          by rw [CpuState.readReg64, hregs, regFile_get_set_ne_t _ _ (by decide)]; exact hr10,
          by rw [CpuState.readReg64, hregs, regFile_get_set_eq_t]⟩)
      exact allocConseq h18 (by rintro _ _ ⟨rfl, ho⟩; exact ⟨rfl, ho.trans hown0_eq⟩) (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi, hrsi, hrdx, hr10, hr9⟩, rfl⟩
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_writeCallerReg hc rfl,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdx,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr10,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr9,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide⟩)
    -- Step SYS_mmap (off 32) → `mov r9, rax` (off 34) → `test r8, r8` (off 37) → cut at off 40!
    refine AllocCtExec.bind_state hPre fun _ _ _ sPre _ ⟨hpc, hvm, hct, ho, hc, hr8, hrdi, hrsi, hrdx, hr10, hr9, hrax⟩ => ?_
    subst hpc; subst hvm; subst hct; subst ho
    have hready := mmapAnonReady_of_allocEntryInv hentry.2.2.2.1 hpub
    have hrdi_s : (X86Regs.ofState sPre).readReg64 .rdi = 0#64 := hrdi
    have hrsi_s : (X86Regs.ofState sPre).readReg64 .rsi = 4096#64 := hrsi
    have hr10_s : (X86Regs.ofState sPre).readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := hr10
    have hstepMm := AllocCtExec.step_mmap_anon_rw (oracle := oracle) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 32#64) (vm := vm0) (ct := ctPre)
      (rb := X86Regs.ofState sPre) (h_prev := hRetG)
      (hslice 32 bSyscall (by decide +kernel) (by decide +kernel))
      hrax hrdx hr9 (by rw [hrsi_s, hr10_s]; exact hready)
    let ct34 := ctPre ++ [.pc (testCodeBase + 32#64),
      .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
    have st34 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 34#64) (vm := vm1) (ct := ct34)
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rax = base)
      (hslice 34 bMovR9Rax (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movR9Rax
    have st37 := allocStep_test64_self (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
      (pc := testCodeBase + 37#64) (vm := vm1) (ct := ct34 ++ [.pc (testCodeBase + 34#64)])
      (P := fun st h_own => X86.ValidMmapAddr vm0.toMem base 4096 ∧
        (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint hRetG ∧
        h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
        CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .r9 = base)
      (hslice 37 bTestR8R8 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_testR8R8
    have h34 := allocBindInv hstepMm st34 (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', hval', ⟨rcx', r11', hregs'⟩, hd', hp'⟩ => by
      simp only [hrdi_s, hrsi_s, hr10_s, pageAlignUp_4096] at hvm' hct' hval' hregs' hd' hp'
      have hr8' : sf.readReg64 .r8 = p ^^^ s := by
        have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
        simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this.trans hr8
      have hrax' : sf.readReg64 .rax = base := by
        have := congrArg (fun x : X86Regs => x.regs.get .rax) hregs'
        simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this
      exact ⟨hpc'.trans (by decide), hvm', hct', hval', hd', hp',
        callerMeta_of_afterSyscall hc hregs' hinv'.fsBase_eq hinv'.gsBase_eq, hr8', hrax'⟩)
    have h37 := allocBind h34 st37 (by
      rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hv, hd, ho, hc', hr8', hrax'⟩, rfl⟩
      exact ⟨hpc.trans (by decide), hvm, hct, hv, hd, ho,
        callerMeta_of_writeCallerReg hc' rfl,
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8',
        by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hrax'⟩)
    exact allocConseqInv h37 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', sp, ⟨hv, hd, ho, hc', hr8', hr9'⟩, hregs, hzf, _, hdf, hmx, hfs, hgs⟩ => by
        have hpc40 : pc' = testCodeBase + 40#64 := hpc'.trans (by decide)
        have hrip40 : sf.rip = testCodeBase + 40#64 := hinv'.rip_eq.trans hpc40
        have hfetch40 : X86.Program.pureMem.fetchMem sf.mem (testCodeBase + 40#64) =
            some (.jccRel .e 19#64, 2) :=
          fetchMem_pureMem_of_slice (codeBytesLoaded_of_keepsFrozen hinv'.keepsFrozen hcode0)
            (by rw [declassAllocBytes_len]; decide) (by decide +kernel) (by decide) (by decide) dec_jz19
        have hzf_eq : sf.rflags.zf = ((p ^^^ s) == 0#64) := by rw [hzf, hr8']
        have hbr : SpecsX86.condBranchInfo? sf (.jccRel .e 19#64) 2 =
            some ((p ^^^ s) == 0#64, testCodeBase + 42#64, testCodeBase + 61#64) := by
          simp only [SpecsX86.condBranchInfo?, X86.evalCond, hzf_eq, hrip40]
          congr 2 <;> decide
        refine ⟨hpc40, hvm', by simpa [t1Of, ct34, List.append_assoc] using hct',
          ⟨.jccRel .e 19#64, 2, (p ^^^ s) == 0#64, testCodeBase + 42#64, testCodeBase + 61#64,
            hfetch40, hbr, by simp⟩,
          hv, hd, ho, callerMeta_of_sameRegs hc' hregs hfs hgs hdf hmx,
          by rw [CpuState.readReg64, hregs]; exact hr8',
          by rw [CpuState.readReg64, hregs]; exact hr9',
          hinv'.keepsFrozen⟩)
  · -- `hPhase2`: execute `munmap(base, 4096)` + `mov rax, ...` + `ret` on BOTH branches (`b = true` / `b = false`)
    intro oracle horacle cenv envPub loc p _ b _ s R s0 s1 h1 h_fr inst insnLen actual
      nextRip takenTarget hentry hpub _ ⟨hv0, hd_pg, hh1_eq, hc1, hr8_1, hr9_1, hkf1⟩
      _ hrip1 hfetch1 hbr1 _
    have hcode0 : SpecsX86.CodeBytesLoaded testCodeBase declassAllocBytes s0.mem := hentry.2.2.2.2
    have hslice : ∀ (off : Nat) (bs : List (BitVec 8)), off + bs.length ≤ 82 →
        (declassAllocBytes.drop off).take bs.length = bs →
        SpecsX86.CodeBytesLoaded (testCodeBase + BitVec.ofNat 64 off) bs s0.mem :=
      fun off bs hle hdrop =>
        codeBytesLoaded_slice_eq hcode0 (by rw [declassAllocBytes_len]; omega) hdrop
    have hfetch40 : X86.Program.pureMem.fetchMem s1.mem (testCodeBase + 40#64) =
        some (.jccRel .e 19#64, 2) :=
      fetchMem_pureMem_of_slice (codeBytesLoaded_of_keepsFrozen hkf1 hcode0)
        (by rw [declassAllocBytes_len]; decide) (by decide +kernel) (by decide) (by decide) dec_jz19
    rw [hfetch40] at hfetch1
    injection hfetch1 with hp_f; injection hp_f with hinst hlen; subst hinst; subst hlen
    simp only [SpecsX86.condBranchInfo?, hrip1] at hbr1
    injection hbr1 with hp_b; injection hp_b with _ hrest; injection hrest with hnext_eq htarget_eq
    have hnext42 : nextRip = testCodeBase + 42#64 := hnext_eq.symm.trans (by decide)
    have htarg61 : takenTarget = testCodeBase + 61#64 := htarget_eq.symm.trans (by decide)
    subst hnext42; subst htarg61
    let vm0 := AllocVmPub.ofLinuxVmPub envPub
    let base := baseOf oracle envPub
    let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
    let hRetG := rwGroundHeap cenv.rsp (AsmCore.leBytes64 cenv.retAddr)
    have hrsp0 : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hentry.2.1
    have hvm0_eq : AllocVmPub.ofState s0 = vm0 := by dsimp only [vm0]; rw [← hpub]; rfl
    have hrlAs0 : vm0.rlimits.rlimAs = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.2.2.as_unbounded
    have hrlData0 : vm0.rlimits.rlimData = none := by rw [← hvm0_eq]; exact hentry.2.2.2.1.1.2.2.data_unbounded
    have hphys0 : vm0.physMemAvail ≥ 16384 := by rw [← hvm0_eq]; exact hentry.2.2.2.1.2.1
    have hnf1 : vm1.toMem.allPerm (fun p => !p.frozen) base 4096 = true :=
      afterMmap_allNotFrozen (by decide) (by decide) hrlAs0 hrlData0 (by omega) hv0.2.2.2.2.2
    cases b with
    | false =>
      -- Not-taken branch: off 42..60 (`mov rdi, r9`; `mov esi, 4096`; `mov eax, 11`; `syscall`; `mov rax, r8`; `ret`)
      dsimp only [Bool.bne_false, Bool.false_eq_true, ↓reduceIte, CpuState.setRip]
      let ctStart := t1Of oracle cenv envPub loc p ++ [.pc (testCodeBase + 40#64), .branch false]
      let sStart := s1.setRip (testCodeBase + 42#64)
      have st42 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 42#64) (vm := vm1) (ct := ctStart)
        (P := fun st h_own => st = sStart ∧ h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG)
        (hslice 42 bMovRdiR9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRdiR9
      have st45 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 45#64) (vm := vm1) (ct := ctStart ++ [.pc (testCodeBase + 42#64)])
        (P := fun st h_own => h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
          CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rdi = base)
        (hslice 45 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
      have st50 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 50#64) (vm := vm1)
        (ct := ctStart ++ [.pc (testCodeBase + 42#64), .pc (testCodeBase + 45#64)])
        (P := fun st h_own => h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
          CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s ∧ st.readReg64 .rdi = base ∧
          st.readReg64 .rsi = 4096#64)
        (hslice 50 bMovEax11 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax11 (by decide)
      have h45 := allocBind st42 st45 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hsp, ho⟩, rfl⟩
        rw [hsp]
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_writeCallerReg hc1 rfl,
          by simpa [sStart, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8_1,
          by simpa [sStart, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr9_1⟩)
      have h50 := allocBind h45 st50 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8, hrdi⟩, rfl⟩
        exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
          callerMeta_of_writeCallerReg hc rfl,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
      have h50_pre := allocConseq
        (P' := fun st h => st = sStart ∧ h = h1)
        h50 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, hh1_eq⟩) (fun _ _ _ _ _ h => h)
      refine AllocCtExec.bind_state h50_pre fun _ _ _ sUn _ ⟨hpc_u, hvm_u, hct_u, sp_u, ⟨ho_u, hc_u0, hr8_u0, hrdi_u0, hrsi_u0⟩, hsUn_eq⟩ => ?_
      have hpc_u' : testCodeBase + 50#64 + BitVec.ofNat 64 bMovEax11.length = testCodeBase + 55#64 := by decide
      rw [hpc_u'] at hpc_u
      have hct_u' : (ctStart ++ [.pc (testCodeBase + 42#64), .pc (testCodeBase + 45#64)]) ++ [.pc (testCodeBase + 50#64)] =
          ctStart ++ [.pc (testCodeBase + 42#64), .pc (testCodeBase + 45#64), .pc (testCodeBase + 50#64)] := by
        simp [List.append_assoc]
      rw [hct_u'] at hct_u
      subst hpc_u; subst hvm_u; subst hct_u; subst ho_u
      have hc_u : CallerMetaPreserved s0 sUn := by rw [hsUn_eq]; exact callerMeta_of_writeCallerReg hc_u0 rfl
      have hr8_u : sUn.readReg64 .r8 = p ^^^ s := by
        rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hr8_u0
      have hrdi_u : sUn.readReg64 .rdi = base := by
        rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi_u0
      have hrsi_u : sUn.readReg64 .rsi = 4096#64 := by
        rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi_u0
      have hrax_u : sUn.readReg64 .rax = __NR_munmap := by
        rw [hsUn_eq]; simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide
      have hstepUn := AllocCtExec.step_munmap oracle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 55#64) (vm := vm1)
        (ct := ctStart ++ [.pc (testCodeBase + 42#64), .pc (testCodeBase + 45#64), .pc (testCodeBase + 50#64)])
        (rb := X86Regs.ofState sUn) (h_free := rwGroundHeap base (List.replicate 4096 0#8)) (h_rest := hRetG)
        (hslice 55 bSyscall (by decide +kernel) (by decide +kernel)) hrax_u
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u]; exact hv0.2.2.2.1)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u]; decide)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
                show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
            exact hv0.2.2.2.2.1)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
                show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
            exact hnf1)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
                show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
            exact rwGroundHeap_cover (List.length_replicate))
      let vm2 := vm1.afterMunmap base 4096
      let ct57 := ctStart ++ [.pc (testCodeBase + 42#64), .pc (testCodeBase + 45#64), .pc (testCodeBase + 50#64),
        .pc (testCodeBase + 55#64), .svcObs __NR_munmap [base, 4096#64, 0#64]]
      have st57 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 57#64) (vm := vm2) (ct := ct57)
        (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st ∧ st.readReg64 .r8 = p ^^^ s)
        (hslice 57 bMovRaxR8 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRaxR8
      have st60 := allocStep_ret (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 60#64) (rsp := cenv.rsp) (retAddr := cenv.retAddr)
        (vm := vm2) (ct := ct57 ++ [.pc (testCodeBase + 57#64)])
        (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .rax = p ^^^ s)
        (hslice 60 bRet (by decide +kernel) (by decide +kernel))
      have h57 := allocBindInv hstepUn st57 (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', ⟨rcx', r11', hregs'⟩, hp'⟩ => by
        have hrdi_s : (X86Regs.ofState sUn).readReg64 .rdi = base := hrdi_u
        have hrsi_s : (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 := hrsi_u
        simp only [hrdi_s, hrsi_s, pageAlignUp_4096] at hvm' hct'
        have hr8' : sf.readReg64 .r8 = p ^^^ s := by
          have := congrArg (fun x : X86Regs => x.regs.get .r8) hregs'
          simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this.trans hr8_u
        exact ⟨hpc'.trans (by decide), hvm', by simpa [List.append_assoc] using hct', hp',
          callerMeta_of_afterSyscall hc_u hregs' hinv'.fsBase_eq hinv'.gsBase_eq, hr8'⟩)
      have h60 := allocBind h57 st60 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hr8⟩, rfl⟩
        have hc' : CallerMetaPreserved s0
            ((sp.writeReg64 .rax (sp.readReg64 .r8)).setRip
              (testCodeBase + 57#64 + BitVec.ofNat 64 bMovRaxR8.length)) :=
          callerMeta_of_writeCallerReg hc rfl
        exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct,
          hc'.1.trans hrsp0, ho, hc',
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr8⟩)
      exact allocConseq h60 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, hd_pg, rfl⟩) (by
        rintro pc' vm' ct' sf h_post ⟨hpc, _, hct, ho, sp, ⟨hc, hrax⟩, rfl⟩
        refine ⟨hpc, by simpa [ct57, ctStart, t2Of, List.append_assoc] using hct,
          callingConventionPreserved_of_ret hentry hc, fun hbf => ?_⟩
        refine ⟨hRetG, AtomSep.GroundHeap.empty, gh_disjoint_empty_right hRetG,
          by rw [gh_union_empty_right, ho]; exact AtomSep.GroundHeap.sub_refl _,
          pointsTo64_holds_rwGroundHeap cenv.rsp cenv.retAddr,
          ⟨rfl, ?_⟩⟩
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax)
    | true =>
      -- Taken branch: off 61..81 (`mov rdi, r9`; `mov esi, 4096`; `mov eax, 11`; `syscall`; `mov eax, 1`; `ret`)
      dsimp only [Bool.bne_false, ↓reduceIte, CpuState.setRip]
      let ctStart := t1Of oracle cenv envPub loc p ++ [.pc (testCodeBase + 40#64), .branch true]
      let sStart := s1.setRip (testCodeBase + 61#64)
      have st61 := allocStep_mov64_reg (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 61#64) (vm := vm1) (ct := ctStart)
        (P := fun st h_own => st = sStart ∧ h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG)
        (hslice 61 bMovRdiR9 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movRdiR9
      have st64 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 64#64) (vm := vm1) (ct := ctStart ++ [.pc (testCodeBase + 61#64)])
        (P := fun st h_own => h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
          CallerMetaPreserved s0 st ∧ st.readReg64 .rdi = base)
        (hslice 64 bMovEsi4096 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEsi4096 (by decide)
      have st69 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 69#64) (vm := vm1)
        (ct := ctStart ++ [.pc (testCodeBase + 61#64), .pc (testCodeBase + 64#64)])
        (P := fun st h_own => h_own = (rwGroundHeap base (List.replicate 4096 0#8)).union hRetG ∧
          CallerMetaPreserved s0 st ∧ st.readReg64 .rdi = base ∧ st.readReg64 .rsi = 4096#64)
        (hslice 69 bMovEax11 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax11 (by decide)
      have h64 := allocBind st61 st64 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨hsp, ho⟩, rfl⟩
        rw [hsp]
        exact ⟨hpc.trans (by decide), hvm, hct, ho,
          callerMeta_of_writeCallerReg hc1 rfl,
          by simpa [sStart, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t] using hr9_1⟩)
      have h69 := allocBind h64 st69 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc, hrdi⟩, rfl⟩
        exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct, ho,
          callerMeta_of_writeCallerReg hc rfl,
          by simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi,
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
      have h69_pre := allocConseq
        (P' := fun st h => st = sStart ∧ h = h1)
        h69 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, hh1_eq⟩) (fun _ _ _ _ _ h => h)
      refine AllocCtExec.bind_state h69_pre fun _ _ _ sUn _ ⟨hpc_u, hvm_u, hct_u, sp_u, ⟨ho_u, hc_u0, hrdi_u0, hrsi_u0⟩, hsUn_eq⟩ => ?_
      have hpc_u' : testCodeBase + 69#64 + BitVec.ofNat 64 bMovEax11.length = testCodeBase + 74#64 := by decide
      rw [hpc_u'] at hpc_u
      have hct_u' : (ctStart ++ [.pc (testCodeBase + 61#64), .pc (testCodeBase + 64#64)]) ++ [.pc (testCodeBase + 69#64)] =
          ctStart ++ [.pc (testCodeBase + 61#64), .pc (testCodeBase + 64#64), .pc (testCodeBase + 69#64)] := by
        simp [List.append_assoc]
      rw [hct_u'] at hct_u
      subst hpc_u; subst hvm_u; subst hct_u; subst ho_u
      have hc_u : CallerMetaPreserved s0 sUn := by rw [hsUn_eq]; exact callerMeta_of_writeCallerReg hc_u0 rfl
      have hrdi_u : sUn.readReg64 .rdi = base := by
        rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrdi_u0
      have hrsi_u : sUn.readReg64 .rsi = 4096#64 := by
        rw [hsUn_eq]; simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrsi_u0
      have hrax_u : sUn.readReg64 .rax = __NR_munmap := by
        rw [hsUn_eq]; simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]; decide
      have hstepUn := AllocCtExec.step_munmap oracle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 74#64) (vm := vm1)
        (ct := ctStart ++ [.pc (testCodeBase + 61#64), .pc (testCodeBase + 64#64), .pc (testCodeBase + 69#64)])
        (rb := X86Regs.ofState sUn) (h_free := rwGroundHeap base (List.replicate 4096 0#8)) (h_rest := hRetG)
        (hslice 74 bSyscall (by decide +kernel) (by decide +kernel)) hrax_u
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u]; exact hv0.2.2.2.1)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u]; decide)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
                show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
            exact hv0.2.2.2.2.1)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
                show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
            exact hnf1)
        (by rw [show (X86Regs.ofState sUn).readReg64 .rdi = base from hrdi_u,
                show (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 from hrsi_u, pageAlignUp_4096]
            exact rwGroundHeap_cover (List.length_replicate))
      let vm2 := vm1.afterMunmap base 4096
      let ct76 := ctStart ++ [.pc (testCodeBase + 61#64), .pc (testCodeBase + 64#64), .pc (testCodeBase + 69#64),
        .pc (testCodeBase + 74#64), .svcObs __NR_munmap [base, 4096#64, 0#64]]
      have st76 := allocStep_mov32_imm (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 76#64) (vm := vm2) (ct := ct76)
        (P := fun st h_own => h_own = hRetG ∧ CallerMetaPreserved s0 st)
        (hslice 76 bMovEax1 (by decide +kernel) (by decide +kernel)) (by decide) (by decide) dec_movEax1 (by decide)
      have st81 := allocStep_ret (oracle := oracle) (s0 := s0) (h_fr := toGroundHeap h_fr)
        (pc := testCodeBase + 81#64) (rsp := cenv.rsp) (retAddr := cenv.retAddr)
        (vm := vm2) (ct := ct76 ++ [.pc (testCodeBase + 76#64)])
        (P := fun st => CallerMetaPreserved s0 st ∧ st.readReg64 .rax = 1#64)
        (hslice 81 bRet (by decide +kernel) (by decide +kernel))
      have h76 := allocBindInv hstepUn st76 (fun pc' vm' ct' sf _ h_post hinv' ⟨hpc', hvm', hct', ⟨rcx', r11', hregs'⟩, hp'⟩ => by
        have hrdi_s : (X86Regs.ofState sUn).readReg64 .rdi = base := hrdi_u
        have hrsi_s : (X86Regs.ofState sUn).readReg64 .rsi = 4096#64 := hrsi_u
        simp only [hrdi_s, hrsi_s, pageAlignUp_4096] at hvm' hct'
        exact ⟨hpc'.trans (by decide), hvm', by simpa [List.append_assoc] using hct', hp',
          callerMeta_of_afterSyscall hc_u hregs' hinv'.fsBase_eq hinv'.gsBase_eq⟩)
      have h81 := allocBind h76 st81 (by
        rintro pc' vm' ct' sf h_post ⟨hpc, hvm, hct, sp, ⟨ho, hc⟩, rfl⟩
        have hc' : CallerMetaPreserved s0
            ((sp.writeReg64 .rax 1#64).setRip
              (testCodeBase + 76#64 + BitVec.ofNat 64 bMovEax1.length)) :=
          callerMeta_of_writeCallerReg hc rfl
        exact ⟨hpc.trans (by decide), hvm, by simpa [List.append_assoc] using hct,
          hc'.1.trans hrsp0, ho, hc',
          by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t]⟩)
      exact allocConseq h81 (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, hd_pg, rfl⟩) (by
        rintro pc' vm' ct' sf h_post ⟨hpc, _, hct, ho, sp, ⟨hc, hrax⟩, rfl⟩
        refine ⟨hpc, by simpa [ct76, ctStart, t2Of, List.append_assoc] using hct,
          callingConventionPreserved_of_ret hentry hc, fun hbt => ?_⟩
        refine ⟨hRetG, AtomSep.GroundHeap.empty, gh_disjoint_empty_right hRetG,
          by rw [gh_union_empty_right, ho]; exact AtomSep.GroundHeap.sub_refl _,
          pointsTo64_holds_rwGroundHeap cenv.rsp cenv.retAddr,
          ⟨rfl, ?_⟩⟩
        simp only [hbt, ↓reduceIte]
        simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_ne_t] using hrax)

/-! ## 7. Negative Tests: Secret `SYS_mmap` Size & Demonic `SYS_getrandom` Branching -/

section NegativeTests

/-- Non-executable return address above `X86_USER_VA_LIMIT` (`2^47 > 2^47 - 4096`), guaranteeing
    `fetchMem sf.mem negRetAddr = none` whenever `UserVaMapped sf.mem` holds. -/
private def negRetAddr : BitVec 64 := 0x0000800000000000#64

private def negCenv : SpecsX86.CallEnv :=
  { rsp := testRsp, retAddr := negRetAddr, fsBase := 0#64, gsBase := 0#64, mxcsrCtrl := 0x1F80#32 }

private theorem negCenv_validLayout (p : BitVec 64) :
    regPairEnc.validLayout negCenv.rsp () p := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hcb : testCodeBase.toNat = 0x100000 := rfl
  have hr : negCenv.rsp.toNat = 0x200008 := rfl
  have hadd : (negCenv.rsp + BitVec.ofNat 64 i).toNat = 0x200008 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub, hadd, hcb]; omega

private theorem fetchMem_negRetAddr_none {m : X86.Memory} (hva : SpecsX86.UserVaMapped m) :
    X86.Program.pureMem.fetchMem m negRetAddr = none := by
  have hperm : m.perm negRetAddr = none := by
    cases hp : m.perm negRetAddr with
    | none => rfl
    | some p =>
      have hlt := hva negRetAddr (by simp [hp, Option.mapped])
      have hge : X86_USER_VA_LIMIT.toNat ≤ negRetAddr.toNat := by decide
      omega
  have hdec : X86.decode [] = none := by decide
  unfold X86.CpuProgram.fetchMem
  dsimp only [X86.Program.pureMem, X86.Program.pureWithSvc, X86.CpuProgram.ofSvc,
    X86.CpuProgram.externAt?, X86.CpuProgram.hookAtOff?, X86.fetchInst, X86.readExecBytes]
  simp [hperm, Option.x, hdec]

private theorem not_subroutineStop_of_running_rip_ne {retAddr : BitVec 64} {s0 s : X86.State}
    (hrun : s.status = .Running) (hne : s.rip ≠ retAddr) :
    ¬ SpecsX86.SubroutineStop retAddr s0 s := by
  intro h
  rcases h with ⟨hrip, _, _⟩ | h | ⟨_, h⟩ | h <;> simp_all

private theorem testCodeOff_ne_negRetAddr (off : Nat) (hoff : off < 4096) :
    testCodeBase + BitVec.ofNat 64 off ≠ negRetAddr := by
  intro h
  have hnat := congrArg BitVec.toNat h
  have hcb : testCodeBase.toNat = 0x100000 := rfl
  have hret : negRetAddr.toNat = 0x0000800000000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hcb, hret] at hnat
  omega

private theorem keepsFrozen_of_cells_t {m m' : X86.Memory}
    (h : AtomSep.KeepsFrozen m m') : m.KeepsFrozen m' := fun a hf => by
  have hc := h a hf
  exact ⟨by simp [AsmCore.Mem.read8, hc], by simp [AsmCore.Mem.perm, hc],
    by simp [AsmCore.Mem.vmMeta, hc]⟩

private theorem allPerm_at {m : X86.Memory} {pred : Option Perm → Bool} :
    ∀ (n : Nat) (base : BitVec 64), m.allPerm pred base n = true →
      ∀ i, i < n → pred (m.perm (base + BitVec.ofNat 64 i)) = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, base, h, 0, _ => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true] at h
    simpa using h.1
  | n + 1, base, h, i + 1, hi => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true] at h
    have hrec := allPerm_at n (base + 1#64) h.2 i (Nat.lt_of_succ_lt_succ hi)
    have hadd : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    rwa [hadd] at hrec

private theorem allPerm_of_forall {m : X86.Memory} {pred : Option Perm → Bool} :
    ∀ (n : Nat) (base : BitVec 64),
      (∀ i, i < n → pred (m.perm (base + BitVec.ofNat 64 i)) = true) →
      m.allPerm pred base n = true
  | 0, _, _ => rfl
  | n + 1, base, h => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ n), allPerm_of_forall n (base + 1#64) fun i hi => ?_⟩
    have hadd : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    rw [hadd]
    exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem allMetaReadable_of_forall {m : X86.Memory} :
    ∀ (n : Nat) (base : BitVec 64),
      (∀ i, i < n → m.isLazyFree (base + BitVec.ofNat 64 i) = false) →
      m.allMetaReadable base n = true
  | 0, _, _ => rfl
  | n + 1, base, h => by
    simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true]
    refine ⟨?_, allMetaReadable_of_forall n (base + 1#64) fun i hi => ?_⟩
    · have h0 := h 0 (Nat.zero_lt_succ n)
      simp only [BitVec.add_zero] at h0
      unfold AsmCore.Mem.metaReadable
      cases hc : m.cells base with
      | none => rfl
      | some cell =>
        rcases cell with ⟨opt, b⟩
        cases opt with
        | none => rfl
        | some pm =>
          have hlf : pm.2.lazyFree = false := by
            simpa only [AsmCore.Mem.isLazyFree, h0, hc] using h0
          change !pm.2.lazyFree = true
          simp [hlf]
    · have hadd : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      rw [hadd]
      exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem canWrite_of_forall_rw {m : X86.Memory} {base : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.perm (base + BitVec.ofNat 64 i) = some Perm.rw) :
    m.canWrite base n = true :=
  allPerm_of_forall n base fun i hi => by rw [h i hi]; decide

private theorem canRead_of_forall_rw {m : X86.Memory} {base : BitVec 64} {n : Nat}
    (hp : ∀ i, i < n → m.perm (base + BitVec.ofNat 64 i) = some Perm.rw)
    (hl : ∀ i, i < n → m.isLazyFree (base + BitVec.ofNat 64 i) = false) :
    m.canRead base n = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true]
  exact ⟨allPerm_of_forall n base fun i hi => by rw [hp i hi]; decide,
    allMetaReadable_of_forall n base hl⟩

private theorem not_in_range_of_validMmapAddr_mapped {m : X86.Memory} {base a : BitVec 64} {size : Nat}
    (hval : X86.ValidMmapAddr m base size) (hm : m.perm a ≠ none) :
    ¬ (a - base).toNat < size := by
  intro hlt
  have hunm := allPerm_at size base hval.2.2.2.2.2 (a - base).toNat hlt
  have ha_eq : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [ha_eq] at hunm
  cases hp : m.perm a with
  | none => exact hm hp
  | some _ => simp [hp, Option.mapped] at hunm

private theorem mapZero_cells_of_mapped {m : X86.Memory} {base a : BitVec 64} {size : Nat}
    (hm : m.perm a ≠ none) :
    (m.mapZero base size).cells a = m.cells a := by
  unfold AsmCore.Mem.mapZero
  dsimp only []
  have hmap : (m.perm a).mapped = true := by
    cases hp : m.perm a with
    | none => exact absurd hp hm
    | some _ => rfl
  simp only [hmap, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem mapZero_in_range_rw {m : X86.Memory} {base : BitVec 64} {size i : Nat}
    (hval : X86.ValidMmapAddr m base size) (hi : i < size) :
    (m.mapZero base size).perm (base + BitVec.ofNat 64 i) = some Perm.rw ∧
    (m.mapZero base size).isLazyFree (base + BitVec.ofNat 64 i) = false := by
  have hlim : base.toNat + size ≤ X86_USER_VA_LIMIT.toNat := hval.2.2.2.2.1
  have h64 : size ≤ 2 ^ 64 := by
    have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    omega
  have hunm : (m.perm (base + BitVec.ofNat 64 i)).mapped = false := by
    have h := allPerm_at size base hval.2.2.2.2.2 i hi
    revert h; cases (m.perm (base + BitVec.ofNat 64 i)).mapped <;> simp
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcell : (m.mapZero base size).cells (base + BitVec.ofNat 64 i) =
      some (some (Perm.rw, AsmCore.VmMeta.defaultMeta), 0#8) := by
    unfold AsmCore.Mem.mapZero
    dsimp only []
    rw [hsub]
    simp only [hi, decide_true, hunm, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact ⟨by simp [AsmCore.Mem.perm, hcell], by simp [AsmCore.Mem.isLazyFree, hcell]; rfl⟩

private theorem execMmapAt_rw_mem_eq {m : X86.Memory} {os : LinuxOsState} {base : BitVec 64}
    {size : Nat} (has : os.rlimitAsExceeded size = false)
    (hdata : os.rlimitDataExceeded size = false) (hphys : size ≤ os.physMemAvail) :
    (AsmCore.execMmapAt m os base size MMAP_PROT_RW).mem = m.mapZero base size := by
  have hne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hner : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
  simp [AsmCore.execMmapAt, SyscallResult.retVal, hne, hner, has, hdata, hphys]

/-- Build a concrete negative-test entry state with `code` at `testCodeBase`, `negRetAddr` written
    at `[testRsp, testRsp + 8)`, `rdi = p`, `rsi = s`, and `physMemAvail = 65536`. -/
private def mkNegEntryState (code : List (BitVec 8)) (p s : BitVec 64) : X86.State :=
  { rip    := testCodeBase
    status := .Running
    regs   := ((RegFile.empty.set .rsp testRsp).set .rdi p).set .rsi s
    xmms   := XmmRegFile.empty
    rflags := default
    mxcsr  := 0x1F80#32
    fsBase := 0#64
    gsBase := 0#64
    mem    := patchRwBytesOnlyList (mkRxRspMem code testRsp) [(testRsp, AsmCore.leBytes64 negRetAddr)]
    os     := { physMemAvail := 65536 } }

private theorem mkNegEntryState_mem_rsp (code : List (BitVec 8)) (hbound : code.length ≤ 4096)
    (p s : BitVec 64) (i : Nat) (hi : i < 8) :
    let m := (mkNegEntryState code p s).mem
    m.perm (testRsp + BitVec.ofNat 64 i) = some Perm.rw ∧
    m.isLazyFree (testRsp + BitVec.ofNat 64 i) = false ∧
    m.read8 (testRsp + BitVec.ofNat 64 i) = (AsmCore.leBytes64 negRetAddr)[i]'(by simpa [AsmCore.leBytes64] using hi) := by
  have hdisj : ∀ j, j < 8 → ¬ (testRsp + BitVec.ofNat 64 j - testCodeBase).toNat < code.length := by
    intro j hj
    have h4k : ¬ (testRsp + BitVec.ofNat 64 j - testCodeBase).toNat < 4096 := (negCenv_validLayout p).2 j hj
    omega
  have hrw := mkRxRspMem_rsp_rw code testRsp hdisj i hi
  have hperm_eq := patchRwBytesOnlyList_perm (mkRxRspMem code testRsp) [(testRsp, AsmCore.leBytes64 negRetAddr)]
  have hlf_eq := patchRwBytesOnlyList_isLazyFree (mkRxRspMem code testRsp) [(testRsp, AsmCore.leBytes64 negRetAddr)]
  refine ⟨by rw [mkNegEntryState, hperm_eq]; exact hrw.1,
    by rw [mkNegEntryState, hlf_eq]; exact hrw.2, ?_⟩
  have hhi : i < (AsmCore.leBytes64 negRetAddr).length := by simpa [AsmCore.leBytes64] using hi
  have hsub : (testRsp + BitVec.ofNat 64 i - testRsp).toNat = i := by
    have : testRsp + BitVec.ofNat 64 i - testRsp = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [mkNegEntryState, patchRwBytesOnlyList, List.foldl]
  unfold patchRwBytesOnly AsmCore.Mem.read8
  have hlt : (testRsp + BitVec.ofNat 64 i - testRsp).toNat < (AsmCore.leBytes64 negRetAddr).length := by
    rw [hsub]; exact hhi
  simp only [hlt, ↓reduceDIte]
  cases hcell : (mkRxRspMem code testRsp).cells (testRsp + BitVec.ofNat 64 i) with
  | none => simp [AsmCore.Mem.perm, hcell] at hrw
  | some cell =>
    rcases cell with ⟨op, b⟩
    cases op with
    | none => simp [AsmCore.Mem.perm, hcell] at hrw
    | some pv =>
      rcases pv with ⟨pm, vm⟩
      have hpm : pm = Perm.rw := by
        simp only [AsmCore.Mem.perm, hcell, Option.some.injEq] at hrw; exact hrw.1
      have hvm : vm.lazyFree = false := by
        simpa only [AsmCore.Mem.isLazyFree, hcell] using hrw.2
      subst hpm; simp [hvm, hsub]

private theorem mkNegEntryState_entryOk (code : List (BitVec 8)) (hbound : code.length ≤ 4096)
    (p s : BitVec 64) :
    SpecsX86.CtEntryOk .classicCt (SpecsX86.CodeBytesLoaded testCodeBase code)
      testCodeBase allocEntryInv negCenv (mkNegEntryState code p s) := by
  have hperm_eq : (mkNegEntryState code p s).mem.perm = (mkRxRspMem code testRsp).perm :=
    funext fun a => patchRwBytesOnlyList_perm _ _ a
  have hread64 : (mkNegEntryState code p s).mem.read64 testRsp = negRetAddr :=
    read64_of_leBytes64_slice fun i hi => (mkNegEntryState_mem_rsp code hbound p s i hi).2.2
  have hcode : SpecsX86.CodeBytesLoaded testCodeBase code (mkNegEntryState code p s).mem :=
    X86.Effects.patchRwBytesOnlyList_codeBytesLoaded (mkRxRspMem_codeLoaded code testRsp hbound)
  have halloc : allocEntryInv (mkNegEntryState code p s) := by
    refine allocEntryInv_perm_os
      { mem := mkRxRspMem code testRsp, os := { physMemAvail := 65536 } }
      (mkNegEntryState code p s) hperm_eq rfl ?_
    refine ⟨⟨mkRxRspMem_userVa code testRsp hbound (by decide),
      ⟨by change (0#64 &&& ~~~0#64) = 0#64; decide,
       by change (0#64 &&& ~~~SIGABRT_MASK) = 0#64; decide⟩,
      ⟨rfl, rfl, rfl⟩⟩, by change 65536 ≥ 16384; decide,
      mkRxRspMem_hasMmap4096 code testRsp hbound (by decide)⟩
  refine ⟨⟨rfl, rfl,
      by change (testRsp &&& 0xF#64) = 8#64; decide,
      rfl,
      by change (0x1F80#32 &&& mxcsrReservedMask) = 0#32; decide⟩,
    ?_, trivial, halloc, hcode⟩
  have hrsp : (mkNegEntryState code p s).readReg64 .rsp = testRsp := by
    simp [mkNegEntryState, CpuState.readReg64, RegFile.get, RegFile.set]
  dsimp only [SpecsX86.CallEnv.ofState, negCenv]
  rw [hrsp, hread64]
  simp only [mkNegEntryState]
  decide

private theorem mkNegEntryState_sat (code : List (BitVec 8)) (hbound : code.length ≤ 4096)
    (p s : BitVec 64) :
    (mkNegEntryState code p s).mem ⊨
      (negCenv.rsp ↦₆₄ negCenv.retAddr) ∗ regPairEnc.pre () p s (mkNegEntryState code p s) ∗ SpecsX86.emp := by
  refine sat_ret_pure_emp (by simp [mkNegEntryState, CpuState.readReg64, RegFile.get, RegFile.set]) ?_
  refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
  dsimp only [rwGroundHeap] at hc
  split at hc
  · next hlt =>
    cases hc
    have hi : (a - testRsp).toNat < 8 := by simpa [negCenv, AsmCore.leBytes64] using hlt
    have ha_eq : testRsp + BitVec.ofNat 64 (a - testRsp).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have hsp := mkNegEntryState_mem_rsp code hbound p s (a - testRsp).toNat hi
    rw [ha_eq] at hsp
    exact ⟨hsp.2.2, hsp.1, hsp.2.1⟩
  · cases hc

private theorem negStep_pure {envM : SpecsX86.EnvModel}
    {oracle : envM.Oracle} {code bs : List (BitVec 8)}
    {off : Nat} {inst : Instr} {st0 s1 sf : X86.State} {hist tr eff : List X86.Effect}
    (hrun : s1.status = .Running)
    (hrip : s1.rip = testCodeBase + BitVec.ofNat 64 off)
    (hoff : off < 4096)
    (hcode : SpecsX86.CodeBytesLoaded testCodeBase code s1.mem)
    (hle : off + bs.length ≤ code.length)
    (hdrop : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnsvc : inst ≠ .syscall)
    (heff : X86.stepEffects X86.Program.pureMem s1 (X86.execInstPure inst bs.length s1).state = eff)
    (hrest : SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) (hist ++ eff)
      (X86.execInstPure inst bs.length s1).state sf tr)
    (henv : envM = .linuxAlloc ∨ envM = .linuxAllocRand := by first | exact Or.inl rfl | exact Or.inr rfl)
    (hdet : inst.isNondetHw = false := by rfl) :
    SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) hist s1 sf (eff ++ tr) := by
  have hfetch : X86.Program.pureMem.fetchMem s1.mem s1.rip = some (inst, bs.length) := by
    rw [hrip]; exact fetchMem_pureMem_of_slice hcode hle hdrop hpos hle15 hdec
  have hne : s1.rip ≠ negRetAddr := hrip ▸ testCodeOff_ne_negRetAddr off hoff
  rcases henv with rfl | rfl
  · have hfa : X86.Program.alloc.fetchMem s1.mem s1.rip = some (inst, bs.length) := hfetch
    have hstep : SpecsX86.EnvModel.linuxAlloc.step oracle hist s1 (X86.execInstPure inst bs.length s1).state :=
      ⟨X86.Step.exec hrun hfa hnsvc (Or.inl hdet) (evalResult_agrees_self _),
        fun h => by unfold SpecsX86.isAllocSvc at h; rw [hfa] at h; cases inst <;> simp_all⟩
    have hmeff : SpecsX86.LeakageModel.classicCt.stepEffects SpecsX86.EnvModel.linuxAlloc.prog s1
        (X86.execInstPure inst bs.length s1).state = eff := heff
    rw [← hmeff]
    exact SpecsX86.StepsUntilTrace.step (not_subroutineStop_of_running_rip_ne hrun hne) hstep
      (by rwa [hmeff])
  · have hfr : X86.Program.allocRand.fetchMem s1.mem s1.rip = some (inst, bs.length) := hfetch
    have hstep : SpecsX86.EnvModel.linuxAllocRand.step oracle hist s1 (X86.execInstPure inst bs.length s1).state :=
      ⟨X86.Step.exec hrun hfr hnsvc (Or.inl hdet) (evalResult_agrees_self _),
        fun h => by unfold SpecsX86.isAllocSvc at h; rw [hfr] at h; cases inst <;> simp_all⟩
    have hmeff : SpecsX86.LeakageModel.classicCt.stepEffects SpecsX86.EnvModel.linuxAllocRand.prog s1
        (X86.execInstPure inst bs.length s1).state = eff := heff
    rw [← hmeff]
    exact SpecsX86.StepsUntilTrace.step (not_subroutineStop_of_running_rip_ne hrun hne) hstep
      (by rwa [hmeff])

private theorem writeReg32_eq_writeReg64_of_mask (s : X86.State) (dst : Reg64) (imm : BitVec 64)
    (himm : imm &&& 0xFFFFFFFF#64 = imm) :
    s.writeReg32 dst (imm.setWidth 32) = s.writeReg64 dst imm := by
  have hze : (imm.setWidth 32).zeroExtend 64 = imm := by
    apply BitVec.eq_of_toNat_eq
    have hm := congrArg BitVec.toNat himm
    have hlt : imm.toNat < 2 ^ 32 := by
      have : (imm &&& 0xFFFFFFFF#64).toNat = imm.toNat % 2 ^ 32 := by
        rw [show (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) by decide,
          BitVec.toNat_and]
        exact Nat.and_two_pow_sub_one_eq_mod imm.toNat 32
      rw [this] at hm
      have := Nat.mod_lt imm.toNat (by decide : 0 < 2 ^ 32)
      omega
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
    omega
  simp only [CpuState.writeReg32, CpuState.writeReg64, hze]

private theorem negStep_mov32_imm {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {code bs : List (BitVec 8)}
    {off : Nat} {dst : Reg64} {imm : BitVec 64} {st0 s1 sf : X86.State} {hist tr : List X86.Effect}
    (hrun : s1.status = .Running)
    (hrip : s1.rip = testCodeBase + BitVec.ofNat 64 off)
    (hoff : off < 4096)
    (hcode : SpecsX86.CodeBytesLoaded testCodeBase code s1.mem)
    (hle : off + bs.length ≤ code.length)
    (hdrop : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length))
    (himm : imm &&& 0xFFFFFFFF#64 = imm)
    (hrest : SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) (hist ++ [.pc (testCodeBase + BitVec.ofNat 64 off)])
      ((s1.writeReg64 dst imm).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length))) sf tr)
    (henv : envM = .linuxAlloc ∨ envM = .linuxAllocRand := by first | exact Or.inl rfl | exact Or.inr rfl) :
    SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) hist s1 sf
      ([.pc (testCodeBase + BitVec.ofNat 64 off)] ++ tr) := by
  have hfetch : X86.Program.pureMem.fetchMem s1.mem s1.rip = some (.mov .D32 (.reg dst) (.imm imm), bs.length) := by
    rw [hrip]; exact fetchMem_pureMem_of_slice hcode hle hdrop hpos hle15 hdec
  have hst : (X86.execInstPure (.mov .D32 (.reg dst) (.imm imm)) bs.length s1).state =
      (s1.writeReg64 dst imm).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length)) := by
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.readOperand, X86.writeRmOperand,
      X86.CpuState.writeRegSize, X86.opSizeMask, EvalResult.pure, himm, hrip,
      writeReg32_eq_writeReg64_of_mask s1 dst imm himm, BitVec.add_assoc, BitVec.ofNat_add]
  have heff : X86.stepEffects X86.Program.pureMem s1
      (X86.execInstPure (.mov .D32 (.reg dst) (.imm imm)) bs.length s1).state =
      [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
    unfold X86.stepEffects; rw [hfetch, hrip]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [X86.rmWriteEff]
  exact negStep_pure hrun hrip hoff hcode hle hdrop hpos hle15 hdec (by simp) heff (by rwa [hst]) henv

private theorem negStep_mov64_reg {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {code bs : List (BitVec 8)}
    {off : Nat} {dst src : Reg64} {st0 s1 sf : X86.State} {hist tr : List X86.Effect}
    (hrun : s1.status = .Running)
    (hrip : s1.rip = testCodeBase + BitVec.ofNat 64 off)
    (hoff : off < 4096)
    (hcode : SpecsX86.CodeBytesLoaded testCodeBase code s1.mem)
    (hle : off + bs.length ≤ code.length)
    (hdrop : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length))
    (hrest : SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) (hist ++ [.pc (testCodeBase + BitVec.ofNat 64 off)])
      ((s1.writeReg64 dst (s1.readReg64 src)).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length))) sf tr)
    (henv : envM = .linuxAlloc ∨ envM = .linuxAllocRand := by first | exact Or.inl rfl | exact Or.inr rfl) :
    SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) hist s1 sf
      ([.pc (testCodeBase + BitVec.ofNat 64 off)] ++ tr) := by
  have hfetch : X86.Program.pureMem.fetchMem s1.mem s1.rip = some (.mov .Q64 (.reg dst) (.reg src), bs.length) := by
    rw [hrip]; exact fetchMem_pureMem_of_slice hcode hle hdrop hpos hle15 hdec
  have hst : (X86.execInstPure (.mov .Q64 (.reg dst) (.reg src)) bs.length s1).state =
      (s1.writeReg64 dst (s1.readReg64 src)).setRip (testCodeBase + BitVec.ofNat 64 (off + bs.length)) := by
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.readOperand, X86.writeRmOperand,
      X86.CpuState.readRegSize, X86.CpuState.writeRegSize, EvalResult.pure, hrip,
      BitVec.add_assoc, BitVec.ofNat_add]
  have heff : X86.stepEffects X86.Program.pureMem s1
      (X86.execInstPure (.mov .Q64 (.reg dst) (.reg src)) bs.length s1).state =
      [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
    unfold X86.stepEffects; rw [hfetch, hrip]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [X86.rmWriteEff]
  exact negStep_pure hrun hrip hoff hcode hle hdrop hpos hle15 hdec (by simp) heff (by rwa [hst]) henv

private theorem negStep_xor32_self {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {code bs : List (BitVec 8)}
    {off : Nat} {dst : Reg64} {st0 s1 sf : X86.State} {hist tr : List X86.Effect}
    (hrun : s1.status = .Running)
    (hrip : s1.rip = testCodeBase + BitVec.ofNat 64 off)
    (hoff : off < 4096)
    (hcode : SpecsX86.CodeBytesLoaded testCodeBase code s1.mem)
    (hle : off + bs.length ≤ code.length)
    (hdrop : (code.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg dst) (.reg dst), bs.length))
    (hrest : SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) (hist ++ [.pc (testCodeBase + BitVec.ofNat 64 off)])
      (((s1.writeReg64 dst 0#64).setRFlags (X86.computeLogicFlags .D32 0#64 s1.rflags.df).1).setRip
        (testCodeBase + BitVec.ofNat 64 (off + bs.length))) sf tr)
    (henv : envM = .linuxAlloc ∨ envM = .linuxAllocRand := by first | exact Or.inl rfl | exact Or.inr rfl) :
    SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) hist s1 sf
      ([.pc (testCodeBase + BitVec.ofNat 64 off)] ++ tr) := by
  have hfetch : X86.Program.pureMem.fetchMem s1.mem s1.rip =
      some (.alu .xor .D32 (.reg dst) (.reg dst), bs.length) := by
    rw [hrip]; exact fetchMem_pureMem_of_slice hcode hle hdrop hpos hle15 hdec
  have hw0 : s1.writeReg32 dst 0#32 = s1.writeReg64 dst 0#64 :=
    writeReg32_eq_writeReg64_of_mask s1 dst 0#64 (by decide)
  have hst : (X86.execInstPure (.alu .xor .D32 (.reg dst) (.reg dst)) bs.length s1).state =
      ((s1.writeReg64 dst 0#64).setRFlags (X86.computeLogicFlags .D32 0#64 s1.rflags.df).1).setRip
        (testCodeBase + BitVec.ofNat 64 (off + bs.length)) := by
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.evalAlu, X86.readOperand, X86.readRmOperand,
      X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.opSizeMask,
      hw0, hrip, BitVec.add_assoc, BitVec.ofNat_add]
  have heff : X86.stepEffects X86.Program.pureMem s1
      (X86.execInstPure (.alu .xor .D32 (.reg dst) (.reg dst)) bs.length s1).state =
      [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
    unfold X86.stepEffects; rw [hfetch, hrip]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [X86.rmRmwEff]
  exact negStep_pure hrun hrip hoff hcode hle hdrop hpos hle15 hdec (by simp) heff (by rwa [hst]) henv

private theorem negStep_ret_done {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {code : List (BitVec 8)}
    {off : Nat} {st0 s1 : X86.State} {hist : List X86.Effect}
    (hrun : s1.status = .Running)
    (hrip : s1.rip = testCodeBase + BitVec.ofNat 64 off)
    (hoff : off < 4096)
    (hcode : SpecsX86.CodeBytesLoaded testCodeBase code s1.mem)
    (hle : off + bRet.length ≤ code.length)
    (hdrop : (code.drop off).take bRet.length = bRet)
    (hrsp : s1.readReg64 .rsp = testRsp)
    (hrsp0 : st0.readReg64 .rsp = testRsp)
    (hcan : s1.mem.canRead testRsp 8 = true)
    (hread : s1.mem.read64 testRsp = negRetAddr)
    (henv : envM = .linuxAlloc ∨ envM = .linuxAllocRand := by first | exact Or.inl rfl | exact Or.inr rfl) :
    SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0) hist s1
      ((s1.writeReg64 .rsp (testRsp + 8#64)).setRip negRetAddr)
      [.pc (testCodeBase + BitVec.ofNat 64 off), .memRead testRsp 8] := by
  have hfetch : X86.Program.pureMem.fetchMem s1.mem s1.rip = some (.ret 0#16, bRet.length) := by
    rw [hrip]; exact fetchMem_pureMem_of_slice hcode hle hdrop (by decide) (by decide) dec_ret
  have hst : (X86.execInstPure (.ret 0#16) bRet.length s1).state =
      (s1.writeReg64 .rsp (testRsp + 8#64)).setRip negRetAddr := by
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp [X86.readOpSize, hrsp, hcan, hread, EvalResult.pure]
  have heff : X86.stepEffects X86.Program.pureMem s1
      (X86.execInstPure (.ret 0#16) bRet.length s1).state =
      [.pc (testCodeBase + BitVec.ofNat 64 off), .memRead testRsp 8] := by
    unfold X86.stepEffects; rw [hfetch, hrip]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [X86.memReadEff, hrsp, hcan]
  have hdone : SpecsX86.StepsUntilTrace .classicCt envM oracle
      (SpecsX86.SubroutineStop negRetAddr st0)
      (hist ++ [.pc (testCodeBase + BitVec.ofNat 64 off), .memRead testRsp 8])
      ((s1.writeReg64 .rsp (testRsp + 8#64)).setRip negRetAddr)
      ((s1.writeReg64 .rsp (testRsp + 8#64)).setRip negRetAddr) [] :=
    SpecsX86.StepsUntilTrace.done (Or.inl ⟨rfl, by
      rw [hrsp0]
      simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, regFile_get_set_eq_t],
      hrun⟩)
  simpa using negStep_pure hrun hrip hoff hcode hle hdrop (by decide) (by decide) dec_ret
    (by simp) heff (by rwa [hst]) henv

private theorem negStep_getrandom8_bytes (oracle : SpecsX86.AllocOracle)
    {s : X86.State} {hist : List X86.Effect} (bytes : List (BitVec 8))
    (hlen : bytes.length = 8)
    (hrun : s.status = .Running)
    (hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2))
    (hnr : s.readReg64 .rax = __NR_getrandom)
    (hrsi : s.readReg64 .rsi = 8#64)
    (hrdx : s.readReg64 .rdx = 0#64)
    (hcw : s.mem.canWrite (s.readReg64 .rdi) 8 = true) :
    let buf := s.readReg64 .rdi
    ∃ s' : X86.State,
      SpecsX86.EnvModel.linuxAllocRand.step oracle hist s s' ∧
      s'.status = .Running ∧
      s'.rip = s.rip + 2#64 ∧
      s'.mem = s.mem.writeBytes buf bytes ∧
      s'.readReg64 .r9 = s.readReg64 .r9 ∧
      s'.readReg64 .rsp = s.readReg64 .rsp ∧
      X86.stepEffects X86.Program.pureMem s s' =
        [.pc s.rip, .svcObs __NR_getrandom [buf, 8#64, 0#64],
         .memWrite buf 8, .syscall (.getrandom 8 0#32 8#64)] := by
  intro buf
  obtain ⟨s', hstep, hs'_run, hs'_rip, ⟨_, _, hrb'⟩, hs'_mem, _, heff⟩ :=
    getrandom_step_bytes_exists oracle hrun hfetch hnr
      (by rw [hrdx]; decide) (by rw [hrdx]; decide)
      (by rw [hrsi]; decide) (by rw [hrsi]; decide)
      (by rw [hrsi]; exact hcw) (by rw [hrsi]; exact hlen)
  simp only [hrsi, hrdx] at heff
  have hr9' : s'.readReg64 .r9 = s.readReg64 .r9 := by
    have := congrArg (fun x : X86Regs => x.regs.get .r9) hrb'
    simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this
  have hrsp' : s'.readReg64 .rsp = s.readReg64 .rsp := by
    have := congrArg (fun x : X86Regs => x.regs.get .rsp) hrb'
    simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this
  exact ⟨s', hstep, hs'_run, hs'_rip, hs'_mem, hr9', hrsp', heff⟩

/-! ### Negative Test 1: Secret-Dependent `SYS_mmap` Size Fails CT Under `.linuxAlloc` -/

/-- 31-byte x86-64 subroutine requesting `SYS_mmap(0, (s + 1) * 4096, PROT_RW, MAP_PRIVATE|ANON, 0, 0)`
    where `s` is the secret in `rsi`:
    - `0`  (3B): `inc rsi` (`rsi := s + 1`)
    - `3`  (4B): `shl rsi, 12` (`rsi := (s + 1) * 4096`)
    - `7`  (2B): `xor edi, edi`
    - `9`  (5B): `mov edx, 3`
    - `14` (6B): `mov r10d, 0x22`
    - `20` (3B): `xor r9d, r9d`
    - `23` (5B): `mov eax, 9` (`__NR_mmap`)
    - `28` (2B): `syscall`
    - `30` (1B): `ret` -/
def secretMmapSizeBytes : List (BitVec 8) :=
  bIncRsi ++ bShlRsi12 ++ bXorEdiEdi ++ bMovEdx3 ++ bMovR10d22 ++
  bXorR9dR9d ++ bMovEax9 ++ bSyscall ++ bRet

private theorem secretMmapSizeBytes_len : secretMmapSizeBytes.length = 31 := by decide +kernel

private theorem secretMmapSize_run (sSec expectedSize : BitVec 64)
    (hsize : (sSec + 1#64) <<< 12 = expectedSize)
    (hpos : 0 < expectedSize.toNat)
    (halign : AsmCore.pageAlignUp expectedSize.toNat = expectedSize.toNat)
    (hphys : expectedSize.toNat ≤ 65536)
    (hvalid : X86.ValidMmapAddr (mkRxRspMem secretMmapSizeBytes testRsp) 0x400000#64 expectedSize.toNat) :
    let st0 := mkNegEntryState secretMmapSizeBytes 0#64 sSec
    let vm0 := AllocVmPub.ofState st0
    let ctPre : List X86.Effect :=
      [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 7#64),
       .pc (testCodeBase + 9#64), .pc (testCodeBase + 14#64), .pc (testCodeBase + 20#64),
       .pc (testCodeBase + 23#64)]
    let base := allocMmapBase baseAllocOracle vm0 ctPre 0#64 expectedSize MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
    let tr : List X86.Effect :=
      ctPre ++
      [.pc (testCodeBase + 28#64),
       .svcObs __NR_mmap [0#64, expectedSize, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
       .pc (testCodeBase + 30#64), .memRead testRsp 8]
    ∃ sf : X86.State,
      SpecsX86.StepsUntilTrace .classicCt .linuxAlloc baseAllocOracle
        (SpecsX86.SubroutineStop negRetAddr st0) [] st0 sf tr ∧
      (SpecsX86.Returned negRetAddr st0 sf → X86.Program.pureMem.fetchMem sf.mem sf.rip = none) := by
  intro st0 vm0 ctPre base tr
  have hcode0 : SpecsX86.CodeBytesLoaded testCodeBase secretMmapSizeBytes st0.mem :=
    X86.Effects.patchRwBytesOnlyList_codeBytesLoaded (mkRxRspMem_codeLoaded secretMmapSizeBytes testRsp (by rw [secretMmapSizeBytes_len]; decide))
  have hva0 : SpecsX86.UserVaMapped st0.mem := fun a hm =>
    mkRxRspMem_userVa secretMmapSizeBytes testRsp (by rw [secretMmapSizeBytes_len]; decide) (by decide) a
      (by simpa [st0, mkNegEntryState, patchRwBytesOnlyList_perm] using hm)
  have hperm0_eq : ∀ a, st0.mem.perm a = (mkRxRspMem secretMmapSizeBytes testRsp).perm a :=
    fun a => patchRwBytesOnlyList_perm _ _ a
  -- Step 0 (off 0): `inc rsi`
  let s1 := (X86.execInstPure (.unary .inc .Q64 (.reg .rsi)) bIncRsi.length st0).state
  let fl1 : RFlags :=
    let r := X86.computeAdd .Q64 sSec 1#64 false false
    { r.2 with cf := false }
  have hs1_eval : s1 = { st0 with rip := testCodeBase + 3#64, regs := { st0.regs with rsi := sSec + 1#64 }, rflags := fl1 } := by
    have hadd : (X86.computeAdd .Q64 (st0.readReg64 .rsi) 1#64 false st0.rflags.df).1 = sSec + 1#64 := by
      rw [computeAdd_Q64_fst]; rfl
    dsimp only [s1, X86.execInstPure, X86.execInstWithSvc]
    simp only [fl1, X86.evalUnary, X86.readRmOperand,
      X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, EvalResult.pure, bIncRsi, hadd]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eval]; rfl
  have hs1_rip : s1.rip = testCodeBase + 3#64 := by rw [hs1_eval]
  have hs1_mem : s1.mem = st0.mem := by rw [hs1_eval]
  have hs1_rsi : s1.readReg64 .rsi = sSec + 1#64 := by rw [hs1_eval]; rfl
  have heff0 : X86.stepEffects X86.Program.pureMem st0 s1 = [.pc (testCodeBase + 0#64)] := by
    have hf0 : X86.Program.pureMem.fetchMem st0.mem st0.rip = some (.unary .inc .Q64 (.reg .rsi), bIncRsi.length) := by
      have hr0 : st0.rip = testCodeBase + BitVec.ofNat 64 0 := by simp [st0, mkNegEntryState]
      rw [hr0]; exact fetchMem_pureMem_of_slice hcode0 (by rw [secretMmapSizeBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_incRsi
    unfold X86.stepEffects; rw [hf0]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [st0, mkNegEntryState, X86.rmRmwEff]
  -- Step 1 (off 3): `shl rsi, 12` → flat depth-1 state `s2`
  let fl2 : RFlags :=
    { cf := (sSec + 1#64).getLsbD 52, pf := X86.parity8 (expectedSize.truncate 8), af := false,
      zf := expectedSize == 0#64, sf := expectedSize.getLsbD 63, of := false, df := false }
  let s2 : X86.State := { st0 with rip := testCodeBase + 7#64, regs := { st0.regs with rsi := expectedSize }, rflags := fl2 }
  have hs2_eval : (X86.execInstPure (.shift .shl .Q64 (.reg .rsi) (.imm 12#8)) bShlRsi12.length s1).state = s2 := by
    have hmask : expectedSize &&& 0xFFFFFFFFFFFFFFFF#64 = expectedSize := by
      rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    have hcnt : ((12#8 : BitVec 8).toNat &&& (if (OpSize.Q64 == OpSize.Q64) then 63 else 31)) = 12 := by decide
    have hrip7 : testCodeBase + 3#64 + BitVec.ofNat 64 bShlRsi12.length = testCodeBase + 7#64 := by decide
    have h12ne0 : (12 == 0) = false := rfl
    have h12lt64 : ¬ (12 ≥ 64) := by decide
    have h12le64 : 12 ≤ 64 := by decide
    have h12ne1 : (12 == 1) = false := rfl
    rw [hs1_eval]
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp only [X86.evalShift, X86.readRmOperand,
      X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.readShiftCount,
      X86.opSizeMask, X86.OpSize.bits, hcnt, hrip7, h12ne0, h12lt64, h12le64, h12ne1,
      Bool.false_eq_true, ↓reduceIte]
    let shv : BitVec 64 := ((sSec + 1#64) <<< 12) &&& 0xFFFFFFFFFFFFFFFF#64
    let flSh : RFlags := { cf := (sSec + 1#64).getLsbD 52, pf := X86.parity8 (shv.truncate 8), af := false, zf := shv == 0#64, sf := shv.getLsbD 63, of := false, df := false }
    change ({ st0 with rip := testCodeBase + 7#64, regs := { st0.regs with rsi := shv }, rflags := flSh } : X86.State) = s2
    have hshv : shv = expectedSize := by dsimp only [shv]; rw [hsize, hmask]
    simp only [flSh, hshv, s2, fl2]
  have heff1 : X86.stepEffects X86.Program.pureMem s1
      (X86.execInstPure (.shift .shl .Q64 (.reg .rsi) (.imm 12#8)) bShlRsi12.length s1).state =
      [.pc (testCodeBase + 3#64)] := by
    have hf1 : X86.Program.pureMem.fetchMem s1.mem s1.rip =
        some (.shift .shl .Q64 (.reg .rsi) (.imm 12#8), bShlRsi12.length) := by
      rw [hs1_rip, hs1_mem]
      exact fetchMem_pureMem_of_slice hcode0 (by rw [secretMmapSizeBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_shlRsi12
    unfold X86.stepEffects; rw [hf1, hs1_rip]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [X86.rmRmwEff, X86.shiftCntVals]
    decide
  -- Flat depth-1 states `s3..s7` (all over `st0` directly — zero exponential `whnf`!):
  let flLogic : RFlags := (X86.computeLogicFlags .D32 0#64 false).1
  let s3 : X86.State := { st0 with rip := testCodeBase + 9#64, regs := { st0.regs with rsi := expectedSize, rdi := 0#64 }, rflags := flLogic }
  let s4 : X86.State := { st0 with rip := testCodeBase + 14#64, regs := { st0.regs with rsi := expectedSize, rdi := 0#64, rdx := MMAP_PROT_RW }, rflags := flLogic }
  let s5 : X86.State := { st0 with rip := testCodeBase + 20#64, regs := { st0.regs with rsi := expectedSize, rdi := 0#64, rdx := MMAP_PROT_RW, r10 := MMAP_FLAGS_PRIVATE_ANON }, rflags := flLogic }
  let s6 : X86.State := { st0 with rip := testCodeBase + 23#64, regs := { st0.regs with rsi := expectedSize, rdi := 0#64, rdx := MMAP_PROT_RW, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON }, rflags := flLogic }
  let s7 : X86.State := { st0 with rip := testCodeBase + 28#64, regs := { st0.regs with rax := __NR_mmap, rsi := expectedSize, rdi := 0#64, rdx := MMAP_PROT_RW, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON }, rflags := flLogic }
  -- Step 7 (off 28): `SYS_mmap(0, expectedSize, PROT_RW, MAP_PRIVATE|ANON, 0, 0)`
  have hs7_fetch : X86.Program.pureMem.fetchMem s7.mem s7.rip = some (.syscall, 2) :=
    fetchMem_pureMem_of_slice (bs := bSyscall) (off := 28) hcode0
      (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have hready : MmapAnonReady vm0 expectedSize MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON := by
    refine ⟨hpos, Or.inl rfl, Or.inl rfl, rfl, fun _ => ⟨rfl, by rw [halign]; exact hphys⟩,
      0x400000#64, ?_⟩
    rw [halign]
    exact (validMmapAddr_congr_perm fun a => by
      simp [AllocVmPub.toMem_perm, vm0, AllocVmPub.ofState, AllocVmPub.ofMemOs, hperm0_eq]).mpr hvalid
  obtain ⟨_, hval_b, ⟨s8, hs8_step⟩, hnextMm⟩ := allocOracle_mmap_anon_spec baseAllocOracle_valid
    (s := s7) (tr := ctPre) (ct := ctPre) (vm := vm0)
    rfl hs7_fetch rfl rfl rfl rfl hready
  obtain ⟨hs8_mem_raw, _, hs8_run, hs8_rip, ⟨_, _, hrb8⟩, _, _, _, hs8_kf, hs8_eff⟩ := hnextMm s8 hs8_step
  have hreg7_rdi : s7.readReg64 .rdi = 0#64 := rfl
  have hreg7_rsi : s7.readReg64 .rsi = expectedSize := rfl
  have hreg7_rdx : s7.readReg64 .rdx = MMAP_PROT_RW := rfl
  have hreg7_r10 : s7.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := rfl
  rw [hreg7_rdi, hreg7_rsi, hreg7_rdx, hreg7_r10] at hval_b hs8_mem_raw hrb8 hs8_eff
  rw [halign] at hval_b hs8_mem_raw
  have hs8_mem : s8.mem = st0.mem.mapZero base expectedSize.toNat := by
    rw [hs8_mem_raw]
    exact execMmapAt_rw_mem_eq rfl rfl hphys
  have hval_b_st0 : X86.ValidMmapAddr st0.mem base expectedSize.toNat :=
    (validMmapAddr_congr_perm fun a => by
      simp [AllocVmPub.toMem_perm, vm0, AllocVmPub.ofState, AllocVmPub.ofMemOs]).mp hval_b
  have hs8_rsp : s8.readReg64 .rsp = testRsp := by
    have := congrArg (fun x : X86Regs => x.regs.get .rsp) hrb8
    simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set, s7, st0, mkNegEntryState] using this
  have hs8_code : SpecsX86.CodeBytesLoaded testCodeBase secretMmapSizeBytes s8.mem :=
    codeBytesLoaded_of_keepsFrozen hs8_kf hcode0
  have hs8_rsp_cells : ∀ i (hi : i < 8),
      s8.mem.perm (testRsp + BitVec.ofNat 64 i) = some Perm.rw ∧
      s8.mem.isLazyFree (testRsp + BitVec.ofNat 64 i) = false ∧
      s8.mem.read8 (testRsp + BitVec.ofNat 64 i) = (AsmCore.leBytes64 negRetAddr)[i]'(by simpa [AsmCore.leBytes64] using hi) := by
    intro i hi
    have hsp0 := mkNegEntryState_mem_rsp secretMmapSizeBytes (by rw [secretMmapSizeBytes_len]; decide) 0#64 sSec i hi
    have hcell : s8.mem.cells (testRsp + BitVec.ofNat 64 i) = st0.mem.cells (testRsp + BitVec.ofNat 64 i) := by
      rw [hs8_mem]
      exact mapZero_cells_of_mapped (by rw [show st0.mem.perm (testRsp + BitVec.ofNat 64 i) = some Perm.rw from hsp0.1]; simp)
    refine ⟨by simp only [AsmCore.Mem.perm, hcell]; exact hsp0.1,
      by simp only [AsmCore.Mem.isLazyFree, hcell]; exact hsp0.2.1,
      by simp only [AsmCore.Mem.read8, hcell]; exact hsp0.2.2⟩
  have hs8_can : s8.mem.canRead testRsp 8 = true :=
    canRead_of_forall_rw (fun i hi => (hs8_rsp_cells i hi).1) (fun i hi => (hs8_rsp_cells i hi).2.1)
  have hs8_read64 : s8.mem.read64 testRsp = negRetAddr :=
    read64_of_leBytes64_slice fun i hi => (hs8_rsp_cells i hi).2.2
  have hs8_va : SpecsX86.UserVaMapped s8.mem := by
    rw [hs8_mem]
    exact AtomSep.LinuxMem.mapZero_userVaMapped (by decide) hva0 hval_b_st0.2.2.2.2.1
  -- Step 8 (off 30): `ret` → `negRetAddr`
  let sf := (s8.writeReg64 .rsp (testRsp + 8#64)).setRip negRetAddr
  have hret := negStep_ret_done (envM := .linuxAlloc) (oracle := baseAllocOracle) (code := secretMmapSizeBytes)
    (off := 30) (st0 := st0) (s1 := s8)
    (hist := ctPre ++ [.pc (testCodeBase + 28#64),
      .svcObs __NR_mmap [0#64, expectedSize, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]])
    hs8_run (hs8_rip.trans (by change testCodeBase + 28#64 + 2#64 = testCodeBase + 30#64; decide))
    (by decide) hs8_code
    (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel)
    hs8_rsp rfl hs8_can hs8_read64
  have h7_end : SpecsX86.StepsUntilTrace .classicCt .linuxAlloc baseAllocOracle
      (SpecsX86.SubroutineStop negRetAddr st0) ctPre s7 sf
      ([.pc (testCodeBase + 28#64),
        .svcObs __NR_mmap [0#64, expectedSize, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]] ++
       [.pc (testCodeBase + 30#64), .memRead testRsp 8]) := by
    have hmeff7 : SpecsX86.LeakageModel.classicCt.stepEffects SpecsX86.EnvModel.linuxAlloc.prog s7 s8 =
        [.pc (testCodeBase + 28#64),
         .svcObs __NR_mmap [0#64, expectedSize, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]] := hs8_eff
    rw [← hmeff7]
    exact SpecsX86.StepsUntilTrace.step
      (not_subroutineStop_of_running_rip_ne rfl (testCodeOff_ne_negRetAddr 28 (by decide)))
      hs8_step (by rwa [hmeff7])
  have h6_end := negStep_mov32_imm (s1 := s6) (off := 23) (dst := .rax) (imm := __NR_mmap)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 7#64),
      .pc (testCodeBase + 9#64), .pc (testCodeBase + 14#64), .pc (testCodeBase + 20#64)])
    rfl rfl (by decide) hcode0 (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movEax9 (by decide) h7_end
  have h5_end := negStep_xor32_self (s1 := s5) (off := 20) (dst := .r9)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 7#64),
      .pc (testCodeBase + 9#64), .pc (testCodeBase + 14#64)])
    rfl rfl (by decide) hcode0 (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_xorR9dR9d h6_end
  have h4_end := negStep_mov32_imm (s1 := s4) (off := 14) (dst := .r10) (imm := MMAP_FLAGS_PRIVATE_ANON)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 7#64),
      .pc (testCodeBase + 9#64)])
    rfl rfl (by decide) hcode0 (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movR10d22 (by decide) h5_end
  have h3_end := negStep_mov32_imm (s1 := s3) (off := 9) (dst := .rdx) (imm := MMAP_PROT_RW)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64), .pc (testCodeBase + 7#64)])
    rfl rfl (by decide) hcode0 (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movEdx3 (by decide) h4_end
  have h2_end := negStep_xor32_self (s1 := s2) (off := 7) (dst := .rdi)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 3#64)])
    rfl rfl (by decide) hcode0 (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_xorEdiEdi h3_end
  have h1_end := negStep_pure (s1 := s1) (off := 3) (inst := .shift .shl .Q64 (.reg .rsi) (.imm 12#8))
    (bs := bShlRsi12) (hist := [.pc (testCodeBase + 0#64)])
    hs1_run hs1_rip (by decide) (hs1_mem ▸ hcode0)
    (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel) (by decide) (by decide)
    dec_shlRsi12 (by simp) heff1 (by rw [hs2_eval]; exact h2_end)
  have h0_end := negStep_pure (s1 := st0) (off := 0) (inst := .unary .inc .Q64 (.reg .rsi))
    (bs := bIncRsi) (hist := [])
    rfl (by simp [st0, mkNegEntryState]) (by decide) hcode0
    (by rw [secretMmapSizeBytes_len]; decide) (by decide +kernel) (by decide) (by decide)
    dec_incRsi (by simp) heff0 h1_end
  refine ⟨sf, ?_, fun _ => fetchMem_negRetAddr_none hs8_va⟩
  simpa [tr, ctPre, List.append_assoc] using h0_end

/-- Negative Test 1a: Secret-dependent `SYS_mmap` size (`(s + 1) * 4096`) exhibits genuine
    `.varTime`-free trace divergence under `LeakageModel.classicCt` and `EnvModel.linuxAlloc`. -/
theorem secretMmapSize_hasTraceDivergence :
    SpecsX86.HasTraceDivergence .classicCt .linuxAlloc
      (SpecsX86.CodeBytesLoaded testCodeBase secretMmapSizeBytes) testCodeBase
      regPairEnc.validLayout (fun loc p s => regPairEnc.pre loc p s) allocEntryInv := by
  have hv4 : X86.ValidMmapAddr (mkRxRspMem secretMmapSizeBytes testRsp) 0x400000#64 4096 :=
    mkRxRspMem_validMmapAddr_at secretMmapSizeBytes testRsp 0x400000#64 4096
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a ha => by
        have ha_lt := a.isLt; have hcb : testCodeBase.toNat = 0x100000 := rfl
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        have hl : secretMmapSizeBytes.length = 31 := secretMmapSizeBytes_len
        rw [BitVec.toNat_sub] at ha ⊢; omega)
      (fun a ha => by
        have ha_lt := a.isLt; have hr : testRsp.toNat = 0x200008 := rfl
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [BitVec.toNat_sub] at ha ⊢; omega)
  have hv8 : X86.ValidMmapAddr (mkRxRspMem secretMmapSizeBytes testRsp) 0x400000#64 8192 :=
    mkRxRspMem_validMmapAddr_at secretMmapSizeBytes testRsp 0x400000#64 8192
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a ha => by
        have ha_lt := a.isLt; have hcb : testCodeBase.toNat = 0x100000 := rfl
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        have hl : secretMmapSizeBytes.length = 31 := secretMmapSizeBytes_len
        rw [BitVec.toNat_sub] at ha ⊢; omega)
      (fun a ha => by
        have ha_lt := a.isLt; have hr : testRsp.toNat = 0x200008 := rfl
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [BitVec.toNat_sub] at ha ⊢; omega)
  obtain ⟨sf₁, hrun₁, hnf₁⟩ := secretMmapSize_run 0#64 4096#64 (by decide) (by decide)
    pageAlignUp_4096 (by decide) hv4
  obtain ⟨sf₂, hrun₂, hnf₂⟩ := secretMmapSize_run 1#64 8192#64 (by decide) (by decide)
    pageAlignUp_8192 (by decide) hv8
  let st₁ := mkNegEntryState secretMmapSizeBytes 0#64 0#64
  let st₂ := mkNegEntryState secretMmapSizeBytes 0#64 1#64
  have hpub_eq : SpecsX86.LinuxVmPub.ofState st₂ = SpecsX86.LinuxVmPub.ofState st₁ := rfl
  refine ⟨baseAllocOracle, negCenv, SpecsX86.LinuxVmPub.ofState st₁, (), 0#64, 0#64, 1#64,
    SpecsX86.emp, SpecsX86.emp, st₁, st₂, sf₁, sf₂, _, _, _, _,
    baseAllocOracle_valid, negCenv_validLayout 0#64,
    mkNegEntryState_entryOk secretMmapSizeBytes (by rw [secretMmapSizeBytes_len]; decide) 0#64 0#64,
    rfl,
    mkNegEntryState_sat secretMmapSizeBytes (by rw [secretMmapSizeBytes_len]; decide) 0#64 0#64,
    mkNegEntryState_entryOk secretMmapSizeBytes (by rw [secretMmapSizeBytes_len]; decide) 0#64 1#64,
    hpub_eq,
    mkNegEntryState_sat secretMmapSizeBytes (by rw [secretMmapSizeBytes_len]; decide) 0#64 1#64,
    hrun₁, hrun₂, hnf₁, hnf₂, rfl, rfl, fun h => ?_⟩
  have h8 := congrArg (fun l => l[8]?) h
  simp at h8

/-- Negative Test 1b: Secret-dependent `SYS_mmap` size fails `ComputesCT .classicCt .linuxAlloc`
    for every functional spec `f`. -/
theorem secretMmapSize_not_computesCt (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ SpecsX86.ComputesCT .classicCt .linuxAlloc
        (SpecsX86.CodeBytesLoaded testCodeBase secretMmapSizeBytes) testCodeBase
        f regPairEnc .sysv allocEntryInv :=
  not_computesCt_linuxAlloc_of_hasTraceDivergence secretMmapSize_hasTraceDivergence

/-! ### Negative Test 2: `SYS_getrandom`-Dependent Branching Fails CT Under `.linuxAllocRand` -/

/-- 65-byte x86-64 subroutine allocating 4096B via non-fixed `SYS_mmap`, filling 8B via strictly
    demonic `SYS_getrandom(buf, 8, 0)`, loading the 64-bit word, and branching on whether it is 0:
    - `0`  (2B): `xor edi, edi`
    - `2`  (5B): `mov esi, 4096`
    - `7`  (5B): `mov edx, 3`
    - `12` (6B): `mov r10d, 0x22`
    - `18` (3B): `xor r9d, r9d`
    - `21` (5B): `mov eax, 9` (`__NR_mmap`)
    - `26` (2B): `syscall`
    - `28` (3B): `mov r9, rax`
    - `31` (3B): `mov rdi, rax`
    - `34` (5B): `mov esi, 8`
    - `39` (2B): `xor edx, edx`
    - `41` (5B): `mov eax, 318` (`__NR_getrandom`)
    - `46` (2B): `syscall`
    - `48` (3B): `mov rax, [r9]`
    - `51` (3B): `test rax, rax`
    - `54` (2B): `jz +6` (taken → `62`, fallthrough → `56`)
    - `56` (5B): `mov eax, 1`
    - `61` (1B): `ret`
    - `62` (2B): `xor eax, eax`
    - `64` (1B): `ret` -/
def getrandomBranchBytes : List (BitVec 8) :=
  bXorEdiEdi ++ bMovEsi4096 ++ bMovEdx3 ++ bMovR10d22 ++ bXorR9dR9d ++ bMovEax9 ++ bSyscall ++
  bMovR9Rax ++ bMovRdiRax ++ bMovEsi8 ++ bXorEdxEdx ++ bMovEax318 ++ bSyscall ++
  bLoadRaxR9 ++ bTestRaxRax ++ bJz6 ++ bMovEax1 ++ bRet ++ bXorEaxEax ++ bRet

private theorem getrandomBranchBytes_len : getrandomBranchBytes.length = 65 := by decide +kernel

private theorem getrandomBranch_suffix
    (st0 s13 : X86.State) (base randVal : BitVec 64) (hist48 : List X86.Effect)
    (hrand : randVal = 0#64 ∨ randVal = 1#64)
    (hst0_rsp : st0.readReg64 .rsp = testRsp)
    (hs13_run : s13.status = .Running)
    (hs13_rip48 : s13.rip = testCodeBase + 48#64)
    (hs13_r9 : s13.readReg64 .r9 = base)
    (hs13_rsp : s13.readReg64 .rsp = testRsp)
    (hs13_code : SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes s13.mem)
    (hs13_va : SpecsX86.UserVaMapped s13.mem)
    (hs13_base_canRead : s13.mem.canRead base 8 = true)
    (hs13_base_read64 : s13.mem.read64 base = randVal)
    (hs13_rsp_canRead : s13.mem.canRead testRsp 8 = true)
    (hs13_rsp_read64 : s13.mem.read64 testRsp = negRetAddr) :
    let taken : Bool := randVal == 0#64
    let tail : List X86.Effect :=
      if taken then [.pc (testCodeBase + 62#64), .pc (testCodeBase + 64#64), .memRead testRsp 8]
      else [.pc (testCodeBase + 56#64), .pc (testCodeBase + 61#64), .memRead testRsp 8]
    ∃ sf : X86.State,
      SpecsX86.StepsUntilTrace .classicCt .linuxAllocRand baseAllocOracle
        (SpecsX86.SubroutineStop negRetAddr st0) hist48 s13 sf
        ([.pc (testCodeBase + 48#64), .memRead base 8] ++
          ([.pc (testCodeBase + 51#64)] ++ ([.pc (testCodeBase + 54#64), .branch taken] ++ tail))) ∧
      (SpecsX86.Returned negRetAddr st0 sf → X86.Program.pureMem.fetchMem sf.mem sf.rip = none) := by
  intro taken tail
  let s14 : X86.State := { s13 with rip := testCodeBase + 51#64, regs := { s13.regs with rax := randVal } }
  let s15 : X86.State := { s13 with rip := testCodeBase + 54#64, regs := { s13.regs with rax := randVal }, rflags := (X86.computeLogicFlags .Q64 randVal s13.rflags.df).1 }
  have hs14_eq : (X86.execInstPure (.mov .Q64 (.reg .rax) (.mem { base := some .r9 })) bLoadRaxR9.length s13).state = s14 := by
    have hrip51 : testCodeBase + 48#64 + BitVec.ofNat 64 bLoadRaxR9.length = testCodeBase + 51#64 := by decide
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp only [s14, X86.readOperand, X86.writeRmOperand,
      X86.evalAddr, X86.evalEffectiveOffset, X86.readOpSize, X86.CpuState.writeRegSize,
      EvalResult.pure, hs13_r9, hs13_rip48, hs13_base_canRead, hs13_base_read64, hrip51,
      BitVec.add_zero, Bool.false_eq_true, ↓reduceIte]
    rfl
  have heff48 : X86.stepEffects X86.Program.pureMem s13
      (X86.execInstPure (.mov .Q64 (.reg .rax) (.mem { base := some .r9 })) bLoadRaxR9.length s13).state =
      [.pc (testCodeBase + 48#64), .memRead base 8] := by
    have hf48 : X86.Program.pureMem.fetchMem s13.mem s13.rip =
        some (.mov .Q64 (.reg .rax) (.mem { base := some .r9 }), bLoadRaxR9.length) := by
      rw [hs13_rip48]
      exact fetchMem_pureMem_of_slice hs13_code (by rw [getrandomBranchBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_loadRaxR9
    unfold X86.stepEffects; rw [hf48, hs13_rip48]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp only [X86.rmWriteEff,
      X86.evalAddr, X86.evalEffectiveOffset, X86.OpSize.bytes, hs13_r9, BitVec.add_zero,
      Bool.false_eq_true, ↓reduceIte, hs13_base_canRead]
  have hs15_eq : (X86.execInstPure (.test .Q64 (.reg .rax) (.reg .rax)) bTestRaxRax.length s14).state = s15 := by
    have hand : randVal &&& randVal = randVal := BitVec.and_self
    have hmask : randVal &&& 0xFFFFFFFFFFFFFFFF#64 = randVal := by
      rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    have hrip54 : testCodeBase + 51#64 + BitVec.ofNat 64 bTestRaxRax.length = testCodeBase + 54#64 := by decide
    dsimp only [X86.execInstPure, X86.execInstWithSvc]
    simp only [s15, s14, X86.evalTest, X86.readOperand,
      X86.readRmOperand, X86.CpuState.readRegSize, X86.opSizeMask, CpuState.readReg64,
      RegFile.get, hand, hmask, hrip54]
    rfl
  have heff51 : X86.stepEffects X86.Program.pureMem s14
      (X86.execInstPure (.test .Q64 (.reg .rax) (.reg .rax)) bTestRaxRax.length s14).state =
      [.pc (testCodeBase + 51#64)] := by
    have hf51 : X86.Program.pureMem.fetchMem s14.mem s14.rip =
        some (.test .Q64 (.reg .rax) (.reg .rax), bTestRaxRax.length) :=
      fetchMem_pureMem_of_slice hs13_code (by rw [getrandomBranchBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_testRaxRax
    unfold X86.stepEffects; rw [hf51]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [s14, X86.opReadEff]
  have heff54 : X86.stepEffects X86.Program.pureMem s15
      (X86.execInstPure (.jccRel .e 6#64) bJz6.length s15).state =
      [.pc (testCodeBase + 54#64), .branch taken] := by
    have hf54 : X86.Program.pureMem.fetchMem s15.mem s15.rip =
        some (.jccRel .e 6#64, bJz6.length) :=
      fetchMem_pureMem_of_slice hs13_code (by rw [getrandomBranchBytes_len]; decide)
        (by decide +kernel) (by decide) (by decide) dec_jz6
    have hmask : randVal &&& 0xFFFFFFFFFFFFFFFF#64 = randVal := by
      rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    unfold X86.stepEffects; rw [hf54]
    dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
    simp [s15, X86.evalCond,
      X86.computeLogicFlags, X86.opSizeMask, hmask, taken]
  have h15_end : ∃ sf : X86.State,
      SpecsX86.StepsUntilTrace .classicCt .linuxAllocRand baseAllocOracle
        (SpecsX86.SubroutineStop negRetAddr st0)
        (hist48 ++ [.pc (testCodeBase + 48#64), .memRead base 8] ++ [.pc (testCodeBase + 51#64)])
        s15 sf ([.pc (testCodeBase + 54#64), .branch taken] ++ tail) ∧
      (SpecsX86.Returned negRetAddr st0 sf → X86.Program.pureMem.fetchMem sf.mem sf.rip = none) := by
    rcases hrand with rfl | rfl
    · -- `randVal = 0#64`: taken → off 62 (`xor eax, eax`) → off 64 (`ret`)
      let s16 : X86.State := { s13 with rip := testCodeBase + 62#64, regs := { s13.regs with rax := 0#64 }, rflags := (X86.computeLogicFlags .Q64 0#64 s13.rflags.df).1 }
      let s17 : X86.State := { s13 with rip := testCodeBase + 64#64, regs := { s13.regs with rax := 0#64 }, rflags := (X86.computeLogicFlags .D32 0#64 s13.rflags.df).1 }
      have hs16_eq : (X86.execInstPure (.jccRel .e 6#64) bJz6.length s15).state = s16 := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp [s16, s15, X86.evalCond, X86.computeLogicFlags,
          X86.opSizeMask, EvalResult.pure, bJz6, CpuState.setRip]
        decide
      have hret := negStep_ret_done (envM := .linuxAllocRand) (oracle := baseAllocOracle) (code := getrandomBranchBytes)
        (off := 64) (st0 := st0) (s1 := s17)
        (hist := (hist48 ++ [.pc (testCodeBase + 48#64), .memRead base 8] ++ [.pc (testCodeBase + 51#64)]) ++
          [.pc (testCodeBase + 54#64), .branch taken] ++ [.pc (testCodeBase + 62#64)])
        (henv := Or.inr rfl)
        hs13_run rfl (by decide) hs13_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
        hs13_rsp hst0_rsp hs13_rsp_canRead hs13_rsp_read64
      have h62 := negStep_xor32_self (s1 := s16) (off := 62) (dst := .rax) (henv := Or.inr rfl)
        hs13_run rfl (by decide) hs13_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
        (by decide) (by decide) dec_xorEaxEax hret
      have h54 := negStep_pure (s1 := s15) (off := 54) (inst := .jccRel .e 6#64) (bs := bJz6) (henv := Or.inr rfl)
        hs13_run rfl (by decide) hs13_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
        (by decide) (by decide) dec_jz6 (by simp) heff54 (by rwa [hs16_eq])
      exact ⟨(s17.writeReg64 .rsp (testRsp + 8#64)).setRip negRetAddr,
        by simpa [tail, taken, List.append_assoc] using h54,
        fun _ => fetchMem_negRetAddr_none hs13_va⟩
    · -- `randVal = 1#64`: not taken → off 56 (`mov eax, 1`) → off 61 (`ret`)
      let s16 : X86.State := { s13 with rip := testCodeBase + 56#64, regs := { s13.regs with rax := 1#64 }, rflags := (X86.computeLogicFlags .Q64 1#64 s13.rflags.df).1 }
      let s17 : X86.State := { s13 with rip := testCodeBase + 61#64, regs := { s13.regs with rax := 1#64 }, rflags := (X86.computeLogicFlags .Q64 1#64 s13.rflags.df).1 }
      have hs16_eq : (X86.execInstPure (.jccRel .e 6#64) bJz6.length s15).state = s16 := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp [s16, s15, X86.evalCond, X86.computeLogicFlags,
          X86.opSizeMask, EvalResult.pure, bJz6, CpuState.setRip]
        decide
      have hret := negStep_ret_done (envM := .linuxAllocRand) (oracle := baseAllocOracle) (code := getrandomBranchBytes)
        (off := 61) (st0 := st0) (s1 := s17)
        (hist := (hist48 ++ [.pc (testCodeBase + 48#64), .memRead base 8] ++ [.pc (testCodeBase + 51#64)]) ++
          [.pc (testCodeBase + 54#64), .branch taken] ++ [.pc (testCodeBase + 56#64)])
        (henv := Or.inr rfl)
        hs13_run rfl (by decide) hs13_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
        hs13_rsp hst0_rsp hs13_rsp_canRead hs13_rsp_read64
      have h56 := negStep_mov32_imm (s1 := s16) (off := 56) (dst := .rax) (imm := 1#64) (henv := Or.inr rfl)
        hs13_run rfl (by decide) hs13_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
        (by decide) (by decide) dec_movEax1 (by decide) hret
      have h54 := negStep_pure (s1 := s15) (off := 54) (inst := .jccRel .e 6#64) (bs := bJz6) (henv := Or.inr rfl)
        hs13_run rfl (by decide) hs13_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
        (by decide) (by decide) dec_jz6 (by simp) heff54 (by rwa [hs16_eq])
      exact ⟨(s17.writeReg64 .rsp (testRsp + 8#64)).setRip negRetAddr,
        by simpa [tail, taken, List.append_assoc] using h54,
        fun _ => fetchMem_negRetAddr_none hs13_va⟩
  obtain ⟨sf, h15_tr, hnf⟩ := h15_end
  have h51 := negStep_pure (s1 := s14) (off := 51) (inst := .test .Q64 (.reg .rax) (.reg .rax)) (bs := bTestRaxRax)
    (henv := Or.inr rfl)
    hs13_run rfl (by decide) hs13_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_testRaxRax (by simp) heff51 (by rwa [hs15_eq])
  have h48 := negStep_pure (s1 := s13) (off := 48) (inst := .mov .Q64 (.reg .rax) (.mem { base := some .r9 }))
    (bs := bLoadRaxR9) (henv := Or.inr rfl) hs13_run hs13_rip48 (by decide) hs13_code
    (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel) (by decide) (by decide)
    dec_loadRaxR9 (by simp) heff48 (by rwa [hs14_eq])
  exact ⟨sf, h48, hnf⟩

private theorem getrandomBranch_run (randVal : BitVec 64)
    (hrand : randVal = 0#64 ∨ randVal = 1#64) :
    let st0 := mkNegEntryState getrandomBranchBytes 0#64 0#64
    let vm0 := AllocVmPub.ofState st0
    let ctPre : List X86.Effect :=
      [.pc (testCodeBase + 0#64), .pc (testCodeBase + 2#64), .pc (testCodeBase + 7#64),
       .pc (testCodeBase + 12#64), .pc (testCodeBase + 18#64), .pc (testCodeBase + 21#64)]
    let base := allocMmapBase baseAllocOracle vm0 ctPre 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
    let taken := (randVal == 0#64)
    let tail : List X86.Effect :=
      if taken then
        [.pc (testCodeBase + 62#64), .pc (testCodeBase + 64#64), .memRead testRsp 8]
      else
        [.pc (testCodeBase + 56#64), .pc (testCodeBase + 61#64), .memRead testRsp 8]
    let tr : List X86.Effect :=
      ctPre ++
      [.pc (testCodeBase + 26#64),
       .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
       .pc (testCodeBase + 28#64), .pc (testCodeBase + 31#64), .pc (testCodeBase + 34#64),
       .pc (testCodeBase + 39#64), .pc (testCodeBase + 41#64),
       .pc (testCodeBase + 46#64), .svcObs __NR_getrandom [base, 8#64, 0#64],
       .memWrite base 8, .syscall (.getrandom 8 0#32 8#64),
       .pc (testCodeBase + 48#64), .memRead base 8,
       .pc (testCodeBase + 51#64),
       .pc (testCodeBase + 54#64), .branch taken] ++ tail
    ∃ sf : X86.State,
      SpecsX86.StepsUntilTrace .classicCt .linuxAllocRand baseAllocOracle
        (SpecsX86.SubroutineStop negRetAddr st0) [] st0 sf tr ∧
      (SpecsX86.Returned negRetAddr st0 sf → X86.Program.pureMem.fetchMem sf.mem sf.rip = none) := by
  intro st0 vm0 ctPre base taken tail tr
  have hcode0 : SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes st0.mem :=
    X86.Effects.patchRwBytesOnlyList_codeBytesLoaded
      (mkRxRspMem_codeLoaded getrandomBranchBytes testRsp (by rw [getrandomBranchBytes_len]; decide))
  have hva0 : SpecsX86.UserVaMapped st0.mem := fun a hm =>
    mkRxRspMem_userVa getrandomBranchBytes testRsp (by rw [getrandomBranchBytes_len]; decide) (by decide) a
      (by simpa [st0, mkNegEntryState, patchRwBytesOnlyList_perm] using hm)
  have hperm0_eq : ∀ a, st0.mem.perm a = (mkRxRspMem getrandomBranchBytes testRsp).perm a :=
    fun a => patchRwBytesOnlyList_perm _ _ a
  have hv4 : X86.ValidMmapAddr (mkRxRspMem getrandomBranchBytes testRsp) 0x400000#64 4096 :=
    mkRxRspMem_validMmapAddr_at getrandomBranchBytes testRsp 0x400000#64 4096
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a ha => by
        have ha_lt := a.isLt; have hcb : testCodeBase.toNat = 0x100000 := rfl
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        have hl : getrandomBranchBytes.length = 65 := getrandomBranchBytes_len
        rw [BitVec.toNat_sub] at ha ⊢; omega)
      (fun a ha => by
        have ha_lt := a.isLt; have hr : testRsp.toNat = 0x200008 := rfl
        have ht : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [BitVec.toNat_sub] at ha ⊢; omega)
  -- Flat depth-1 prefix states `s1..s6` (over `st0`):
  let flLogic : RFlags := (X86.computeLogicFlags .D32 0#64 false).1
  let s1 : X86.State := { st0 with rip := testCodeBase + 2#64, regs := { st0.regs with rdi := 0#64 }, rflags := flLogic }
  let s2 : X86.State := { st0 with rip := testCodeBase + 7#64, regs := { st0.regs with rdi := 0#64, rsi := 4096#64 }, rflags := flLogic }
  let s3 : X86.State := { st0 with rip := testCodeBase + 12#64, regs := { st0.regs with rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW }, rflags := flLogic }
  let s4 : X86.State := { st0 with rip := testCodeBase + 18#64, regs := { st0.regs with rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r10 := MMAP_FLAGS_PRIVATE_ANON }, rflags := flLogic }
  let s5 : X86.State := { st0 with rip := testCodeBase + 21#64, regs := { st0.regs with rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON }, rflags := flLogic }
  let s6 : X86.State := { st0 with rip := testCodeBase + 26#64, regs := { st0.regs with rax := __NR_mmap, rdi := 0#64, rsi := 4096#64, rdx := MMAP_PROT_RW, r9 := 0#64, r10 := MMAP_FLAGS_PRIVATE_ANON }, rflags := flLogic }
  have hs6_fetch : X86.Program.pureMem.fetchMem s6.mem s6.rip = some (.syscall, 2) :=
    fetchMem_pureMem_of_slice (bs := bSyscall) (off := 26) hcode0
      (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have hready : MmapAnonReady vm0 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON := by
    refine ⟨by decide, Or.inl rfl, Or.inl rfl, rfl,
      fun _ => ⟨rfl, by rw [pageAlignUp_4096]; decide⟩,
      0x400000#64, ?_⟩
    rw [pageAlignUp_4096]
    exact (validMmapAddr_congr_perm fun a => by
      simp [AllocVmPub.toMem_perm, vm0, AllocVmPub.ofState, AllocVmPub.ofMemOs, hperm0_eq]).mpr hv4
  obtain ⟨_, hval_b, ⟨s7, hs7_step⟩, hnextMm⟩ := allocOracle_mmap_anon_spec baseAllocOracle_valid
    (s := s6) (tr := ctPre) (ct := ctPre) (vm := vm0)
    rfl hs6_fetch rfl rfl rfl rfl hready
  obtain ⟨hs7_mem_raw, _, hs7_run, hs7_rip, ⟨_, _, hrb7⟩, _, _, _, hs7_kf, hs7_eff⟩ := hnextMm s7 hs7_step
  have hreg6_rdi : s6.readReg64 .rdi = 0#64 := rfl
  have hreg6_rsi : s6.readReg64 .rsi = 4096#64 := rfl
  have hreg6_rdx : s6.readReg64 .rdx = MMAP_PROT_RW := rfl
  have hreg6_r10 : s6.readReg64 .r10 = MMAP_FLAGS_PRIVATE_ANON := rfl
  rw [hreg6_rdi, hreg6_rsi, hreg6_rdx, hreg6_r10] at hval_b hs7_mem_raw hrb7 hs7_eff
  rw [pageAlignUp_4096] at hval_b hs7_mem_raw
  have hs7_mem : s7.mem = st0.mem.mapZero base 4096 := by
    rw [hs7_mem_raw]
    exact execMmapAt_rw_mem_eq rfl rfl (by decide)
  have hval_b_st0 : X86.ValidMmapAddr st0.mem base 4096 :=
    (validMmapAddr_congr_perm fun a => by
      simp [AllocVmPub.toMem_perm, vm0, AllocVmPub.ofState, AllocVmPub.ofMemOs]).mp hval_b
  have hs7_rax : s7.readReg64 .rax = base := by
    have := congrArg (fun x : X86Regs => x.regs.get .rax) hrb7
    simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set] using this
  have hs7_rsp : s7.readReg64 .rsp = testRsp := by
    have := congrArg (fun x : X86Regs => x.regs.get .rsp) hrb7
    simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, CpuState.readReg64, RegFile.get, RegFile.set, s6, st0, mkNegEntryState] using this
  have hs7_df : s7.rflags.df = false := by
    have := congrArg (fun x : X86Regs => x.rflags.df) hrb7
    simpa [X86.Reaches.afterSyscallRegs, X86Regs.ofState, s6, flLogic, X86.computeLogicFlags] using this
  have hs7_code : SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes s7.mem :=
    codeBytesLoaded_of_keepsFrozen hs7_kf hcode0
  have hs7_va : SpecsX86.UserVaMapped s7.mem := by
    rw [hs7_mem]
    exact AtomSep.LinuxMem.mapZero_userVaMapped (by decide) hva0 hval_b_st0.2.2.2.2.1
  -- Flat depth-1 states `s8..s12` (over `s7`, setting up `SYS_getrandom(base, 8, 0)`):
  let s8 : X86.State := { s7 with rip := testCodeBase + 31#64, regs := { s7.regs with r9 := s7.regs.rax } }
  let s9 : X86.State := { s7 with rip := testCodeBase + 34#64, regs := { s7.regs with r9 := s7.regs.rax, rdi := s7.regs.rax } }
  let s10 : X86.State := { s7 with rip := testCodeBase + 39#64, regs := { s7.regs with r9 := s7.regs.rax, rdi := s7.regs.rax, rsi := 8#64 } }
  let s11 : X86.State := { s7 with rip := testCodeBase + 41#64, regs := { s7.regs with r9 := s7.regs.rax, rdi := s7.regs.rax, rsi := 8#64, rdx := 0#64 }, rflags := (X86.computeLogicFlags .D32 0#64 s7.rflags.df).1 }
  let s12 : X86.State := { s7 with rip := testCodeBase + 46#64, regs := { s7.regs with rax := __NR_getrandom, r9 := s7.regs.rax, rdi := s7.regs.rax, rsi := 8#64, rdx := 0#64 }, rflags := (X86.computeLogicFlags .D32 0#64 s7.rflags.df).1 }
  have hs12_rdi : s12.readReg64 .rdi = base := hs7_rax
  have hs12_r9 : s12.readReg64 .r9 = base := hs7_rax
  have hs12_rsp : s12.readReg64 .rsp = testRsp := hs7_rsp
  have hs12_fetch : X86.Program.pureMem.fetchMem s12.mem s12.rip = some (.syscall, 2) :=
    fetchMem_pureMem_of_slice (bs := bSyscall) (off := 46) hs7_code
      (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have hs12_cw : s12.mem.canWrite (s12.readReg64 .rdi) 8 = true := by
    rw [hs12_rdi]
    refine canWrite_of_forall_rw fun i hi => ?_
    change s7.mem.perm (base + BitVec.ofNat 64 i) = some Perm.rw
    rw [hs7_mem]
    exact (mapZero_in_range_rw hval_b_st0 (by omega)).1
  -- Step 12 (off 46): demonic `SYS_getrandom(base, 8, 0)` writing `leBytes64 randVal`!
  let hMmEff : List X86.Effect :=
    [.pc (testCodeBase + 26#64),
     .svcObs __NR_mmap [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
  let hist28 : List X86.Effect := ctPre ++ hMmEff
  let hist31 : List X86.Effect := hist28 ++ [.pc (testCodeBase + 28#64)]
  let hist34 : List X86.Effect := hist31 ++ [.pc (testCodeBase + 31#64)]
  let hist39 : List X86.Effect := hist34 ++ [.pc (testCodeBase + 34#64)]
  let hist41 : List X86.Effect := hist39 ++ [.pc (testCodeBase + 39#64)]
  let hist46 : List X86.Effect := hist41 ++ [.pc (testCodeBase + 41#64)]
  let randBytes := AsmCore.leBytes64 randVal
  have hrb_len : randBytes.length = 8 := by simp [randBytes, AsmCore.leBytes64]
  obtain ⟨s13, hs13_step, hs13_run, hs13_rip, hs13_mem, hs13_r9, hs13_rsp, hs13_eff⟩ :=
    negStep_getrandom8_bytes baseAllocOracle (s := s12) (hist := hist46)
      randBytes hrb_len hs7_run hs12_fetch rfl rfl rfl hs12_cw
  rw [hs12_rdi] at hs13_mem hs13_eff
  rw [hs12_r9] at hs13_r9
  rw [hs12_rsp] at hs13_rsp
  have hs13_rip48 : s13.rip = testCodeBase + 48#64 :=
    hs13_rip.trans (by change testCodeBase + 46#64 + 2#64 = testCodeBase + 48#64; decide)
  have hs13_code : SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes s13.mem := by
    have hkf13 : s12.mem.KeepsFrozen s13.mem := by
      rw [hs13_mem]
      exact keepsFrozen_of_cells_t (AtomSep.LinuxMem.writeBytes_keepsFrozen (by rw [hrb_len]; exact hs12_rdi ▸ hs12_cw))
    exact codeBytesLoaded_of_keepsFrozen hkf13 hs7_code
  have hs13_va : SpecsX86.UserVaMapped s13.mem := fun a hm => by
    rw [hs13_mem, AtomSep.LinuxMem.writeBytes_perm] at hm
    exact hs7_va a hm
  have hs13_base_canRead : s13.mem.canRead base 8 = true := by
    refine canRead_of_forall_rw (fun i hi => ?_) (fun i hi => ?_)
    · rw [hs13_mem, AtomSep.LinuxMem.writeBytes_perm]
      change s7.mem.perm (base + BitVec.ofNat 64 i) = some Perm.rw
      rw [hs7_mem]; exact (mapZero_in_range_rw hval_b_st0 (by omega)).1
    · rw [hs13_mem]
      exact AtomSep.LinuxMem.writeBytes_isLazyFree (by
        change s7.mem.isLazyFree (base + BitVec.ofNat 64 i) = false
        rw [hs7_mem]; exact (mapZero_in_range_rw hval_b_st0 (by omega)).2)
  have hs13_base_read64 : s13.mem.read64 base = randVal := by
    refine read64_of_leBytes64_slice fun i hi => ?_
    rw [hs13_mem]
    have hlen64 : randBytes.length ≤ 2 ^ 64 := by rw [hrb_len]; decide
    have hin := AtomSep.LinuxMem.writeBytes_in s12.mem base randBytes hlen64 i (by omega)
    simpa [randBytes] using hin.2
  have hs13_rsp_cells : ∀ i (hi : i < 8),
      s13.mem.perm (testRsp + BitVec.ofNat 64 i) = some Perm.rw ∧
      s13.mem.isLazyFree (testRsp + BitVec.ofNat 64 i) = false ∧
      s13.mem.read8 (testRsp + BitVec.ofNat 64 i) = (AsmCore.leBytes64 negRetAddr)[i]'(by simpa [AsmCore.leBytes64] using hi) := by
    intro i hi
    have hsp0 := mkNegEntryState_mem_rsp getrandomBranchBytes (by rw [getrandomBranchBytes_len]; decide) 0#64 0#64 i hi
    have hsp0_perm : st0.mem.perm (testRsp + BitVec.ofNat 64 i) = some Perm.rw := hsp0.1
    have hout4096 : ¬ (testRsp + BitVec.ofNat 64 i - base).toNat < 4096 :=
      not_in_range_of_validMmapAddr_mapped hval_b_st0 (by rw [hsp0_perm]; simp)
    have hcell13 : s13.mem.cells (testRsp + BitVec.ofNat 64 i) = st0.mem.cells (testRsp + BitVec.ofNat 64 i) := by
      rw [hs13_mem]
      have h1 := AtomSep.LinuxMem.writeBytes_cells_out s12.mem base randBytes
        (a := testRsp + BitVec.ofNat 64 i) (by rw [hrb_len]; decide) (by rw [hrb_len]; omega)
      rw [h1]
      change s7.mem.cells (testRsp + BitVec.ofNat 64 i) = _
      rw [hs7_mem]
      exact mapZero_cells_of_mapped (by rw [hsp0_perm]; simp)
    refine ⟨by simp only [AsmCore.Mem.perm, hcell13]; exact hsp0.1,
      by simp only [AsmCore.Mem.isLazyFree, hcell13]; exact hsp0.2.1,
      by simp only [AsmCore.Mem.read8, hcell13]; exact hsp0.2.2⟩
  have hs13_rsp_canRead : s13.mem.canRead testRsp 8 = true :=
    canRead_of_forall_rw (fun i hi => (hs13_rsp_cells i hi).1) (fun i hi => (hs13_rsp_cells i hi).2.1)
  have hs13_rsp_read64 : s13.mem.read64 testRsp = negRetAddr :=
    read64_of_leBytes64_slice fun i hi => (hs13_rsp_cells i hi).2.2
  let hist48 : List X86.Effect :=
    hist46 ++ [.pc (testCodeBase + 46#64), .svcObs __NR_getrandom [base, 8#64, 0#64],
      .memWrite base 8, .syscall (.getrandom 8 0#32 8#64)]
  obtain ⟨sf, h48, hnf⟩ := getrandomBranch_suffix st0 s13 base randVal hist48 hrand rfl
    hs13_run hs13_rip48 hs13_r9 hs13_rsp hs13_code hs13_va
    hs13_base_canRead hs13_base_read64 hs13_rsp_canRead hs13_rsp_read64
  have h46 : SpecsX86.StepsUntilTrace .classicCt .linuxAllocRand baseAllocOracle
      (SpecsX86.SubroutineStop negRetAddr st0) hist46 s12 sf
      ([.pc (testCodeBase + 46#64), .svcObs __NR_getrandom [base, 8#64, 0#64],
        .memWrite base 8, .syscall (.getrandom 8 0#32 8#64)] ++
       ([.pc (testCodeBase + 48#64), .memRead base 8] ++
        ([.pc (testCodeBase + 51#64)] ++ ([.pc (testCodeBase + 54#64), .branch taken] ++ tail)))) := by
    have hmeff46 : SpecsX86.LeakageModel.classicCt.stepEffects SpecsX86.EnvModel.linuxAllocRand.prog s12 s13 =
        [.pc (testCodeBase + 46#64), .svcObs __NR_getrandom [base, 8#64, 0#64],
         .memWrite base 8, .syscall (.getrandom 8 0#32 8#64)] := hs13_eff
    rw [← hmeff46]
    exact SpecsX86.StepsUntilTrace.step
      (not_subroutineStop_of_running_rip_ne hs7_run (testCodeOff_ne_negRetAddr 46 (by decide)))
      hs13_step (by rwa [hmeff46])
  have h41 := negStep_mov32_imm (s1 := s11) (off := 41) (dst := .rax) (imm := __NR_getrandom)
    (hist := hist41) (henv := Or.inr rfl)
    hs7_run rfl (by decide) hs7_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movEax318 (by decide) h46
  have h39 := negStep_xor32_self (s1 := s10) (off := 39) (dst := .rdx)
    (hist := hist39) (henv := Or.inr rfl)
    hs7_run rfl (by decide) hs7_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_xorEdxEdx h41
  have h34 := negStep_mov32_imm (s1 := s9) (off := 34) (dst := .rsi) (imm := 8#64)
    (hist := hist34) (henv := Or.inr rfl)
    hs7_run rfl (by decide) hs7_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movEsi8 (by decide) h39
  have h31 := negStep_mov64_reg (s1 := s8) (off := 31) (dst := .rdi) (src := .rax)
    (hist := hist31) (henv := Or.inr rfl)
    hs7_run rfl (by decide) hs7_code (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movRdiRax h34
  have h28 := negStep_mov64_reg (s1 := s7) (off := 28) (dst := .r9) (src := .rax)
    (hist := hist28) (henv := Or.inr rfl)
    hs7_run (hs7_rip.trans (by change testCodeBase + 26#64 + 2#64 = testCodeBase + 28#64; decide))
    (by decide) hs7_code
    (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel) (by decide) (by decide)
    dec_movR9Rax h31
  have h26 : SpecsX86.StepsUntilTrace .classicCt .linuxAllocRand baseAllocOracle
      (SpecsX86.SubroutineStop negRetAddr st0) ctPre s6 sf
      (hMmEff ++
       ([.pc (testCodeBase + 28#64)] ++ ([.pc (testCodeBase + 31#64)] ++
        ([.pc (testCodeBase + 34#64)] ++ ([.pc (testCodeBase + 39#64)] ++
         ([.pc (testCodeBase + 41#64)] ++
          ([.pc (testCodeBase + 46#64), .svcObs __NR_getrandom [base, 8#64, 0#64],
            .memWrite base 8, .syscall (.getrandom 8 0#32 8#64)] ++
           ([.pc (testCodeBase + 48#64), .memRead base 8] ++
            ([.pc (testCodeBase + 51#64)] ++ ([.pc (testCodeBase + 54#64), .branch taken] ++ tail)))))))))) := by
    have hmeff26 : SpecsX86.LeakageModel.classicCt.stepEffects SpecsX86.EnvModel.linuxAllocRand.prog s6 s7 =
        hMmEff := hs7_eff
    have hs7_step_rand : SpecsX86.EnvModel.linuxAllocRand.step baseAllocOracle ctPre s6 s7 :=
      linuxAlloc_step_to_linuxAllocRand_of_ne (by decide) hs7_step
    rw [← hmeff26]
    exact SpecsX86.StepsUntilTrace.step
      (not_subroutineStop_of_running_rip_ne rfl (testCodeOff_ne_negRetAddr 26 (by decide)))
      hs7_step_rand (by rwa [hmeff26])
  have h21 := negStep_mov32_imm (s1 := s5) (off := 21) (dst := .rax) (imm := __NR_mmap)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 2#64), .pc (testCodeBase + 7#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 18#64)]) (henv := Or.inr rfl)
    rfl rfl (by decide) hcode0 (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movEax9 (by decide) h26
  have h18 := negStep_xor32_self (s1 := s4) (off := 18) (dst := .r9)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 2#64), .pc (testCodeBase + 7#64),
      .pc (testCodeBase + 12#64)]) (henv := Or.inr rfl)
    rfl rfl (by decide) hcode0 (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_xorR9dR9d h21
  have h12 := negStep_mov32_imm (s1 := s3) (off := 12) (dst := .r10) (imm := MMAP_FLAGS_PRIVATE_ANON)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 2#64), .pc (testCodeBase + 7#64)])
    (henv := Or.inr rfl)
    rfl rfl (by decide) hcode0 (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movR10d22 (by decide) h18
  have h7 := negStep_mov32_imm (s1 := s2) (off := 7) (dst := .rdx) (imm := MMAP_PROT_RW)
    (hist := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 2#64)]) (henv := Or.inr rfl)
    rfl rfl (by decide) hcode0 (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movEdx3 (by decide) h12
  have h2 := negStep_mov32_imm (s1 := s1) (off := 2) (dst := .rsi) (imm := 4096#64)
    (hist := [.pc (testCodeBase + 0#64)]) (henv := Or.inr rfl)
    rfl rfl (by decide) hcode0 (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel)
    (by decide) (by decide) dec_movEsi4096 (by decide) h7
  have h0 := negStep_xor32_self (s1 := st0) (off := 0) (dst := .rdi)
    (hist := []) (henv := Or.inr rfl)
    rfl (by simp [st0, mkNegEntryState]) (by decide) hcode0
    (by rw [getrandomBranchBytes_len]; decide) (by decide +kernel) (by decide) (by decide)
    dec_xorEdiEdi h2
  exact ⟨sf, by simpa [tr, ctPre, hMmEff, List.append_assoc] using h0, hnf⟩

/-- Negative Test 2a (explicit single-entry-state witness): from a **single** entry state `st0`
    and a **single** valid `AllocOracle`, `getrandomBranchBytes` admits two `.varTime`-free
    executions with strictly diverging CT traces (`t₁ ≠ t₂`), making visible in the theorem
    signature that `SYS_getrandom` (`318`) remains strictly demonic under `EnvModel.linuxAllocRand`
    and is never coupled to `AllocOracle`. -/
theorem getrandomBranch_singleState_traceDivergence :
    ∃ (oracle : SpecsX86.AllocOracle) (cenv : SpecsX86.CallEnv)
      (st0 sf₁ sf₂ : X86.State) (tr₁ tr₂ t₁ t₂ : List X86.Effect),
      oracle.Valid ∧
      regPairEnc.validLayout cenv.rsp () 0#64 ∧
      SpecsX86.CtEntryOk .classicCt (SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes)
        testCodeBase allocEntryInv cenv st0 ∧
      st0.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ regPairEnc.pre () 0#64 0#64 st0 ∗ SpecsX86.emp ∧
      SpecsX86.StepsUntilTrace .classicCt .linuxAllocRand oracle
        (SpecsX86.SubroutineStop cenv.retAddr st0) [] st0 sf₁ tr₁ ∧
      SpecsX86.StepsUntilTrace .classicCt .linuxAllocRand oracle
        (SpecsX86.SubroutineStop cenv.retAddr st0) [] st0 sf₂ tr₂ ∧
      (SpecsX86.Returned cenv.retAddr st0 sf₁ → X86.Program.pureMem.fetchMem sf₁.mem sf₁.rip = none) ∧
      (SpecsX86.Returned cenv.retAddr st0 sf₂ → X86.Program.pureMem.fetchMem sf₂.mem sf₂.rip = none) ∧
      AsmCore.ctTrace? tr₁ = some t₁ ∧
      AsmCore.ctTrace? tr₂ = some t₂ ∧
      t₁ ≠ t₂ := by
  obtain ⟨sf₁, hrun₁, hnf₁⟩ := getrandomBranch_run 0#64 (Or.inl rfl)
  obtain ⟨sf₂, hrun₂, hnf₂⟩ := getrandomBranch_run 1#64 (Or.inr rfl)
  let st0 := mkNegEntryState getrandomBranchBytes 0#64 0#64
  have hok := mkNegEntryState_entryOk getrandomBranchBytes (by rw [getrandomBranchBytes_len]; decide) 0#64 0#64
  have hsat := mkNegEntryState_sat getrandomBranchBytes (by rw [getrandomBranchBytes_len]; decide) 0#64 0#64
  refine ⟨baseAllocOracle, negCenv, st0, sf₁, sf₂, _, _, _, _,
    baseAllocOracle_valid, negCenv_validLayout 0#64, hok, hsat,
    hrun₁, hrun₂, hnf₁, hnf₂, rfl, rfl, fun h => ?_⟩
  have h21 := congrArg (fun l => l[21]?) h
  simp at h21

/-- Negative Test 2b: Branching on bytes returned by `SYS_getrandom` (`318`) exhibits genuine
    `.varTime`-free `HasTraceDivergence` under `EnvModel.linuxAllocRand` (direct projection from
    `getrandomBranch_singleState_traceDivergence`). -/
theorem getrandomBranch_hasTraceDivergence :
    SpecsX86.HasTraceDivergence .classicCt .linuxAllocRand
      (SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes) testCodeBase
      regPairEnc.validLayout (fun loc p s => regPairEnc.pre loc p s) allocEntryInv := by
  obtain ⟨oracle, cenv, st0, sf₁, sf₂, tr₁, tr₂, t₁, t₂, hval, hlay, hok, hsat,
    hrun₁, hrun₂, hnf₁, hnf₂, hct₁, hct₂, hne⟩ := getrandomBranch_singleState_traceDivergence
  exact ⟨oracle, cenv, SpecsX86.LinuxVmPub.ofState st0, (), 0#64, 0#64, 0#64,
    SpecsX86.emp, SpecsX86.emp, st0, st0, sf₁, sf₂, tr₁, tr₂, t₁, t₂, hval, hlay,
    hok, rfl, hsat, hok, rfl, hsat, hrun₁, hrun₂, hnf₁, hnf₂, hct₁, hct₂, hne⟩

/-- Negative Test 2c: Branching on `SYS_getrandom` output fails
    `subroutine_ct_with .classicCt .linuxAllocRand` for every functional spec `f`. -/
theorem getrandomBranch_not_subroutineCt (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ SpecsX86.subroutine_ct_with .classicCt .linuxAllocRand .sysv
        (SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes) testCodeBase
        regPairEnc.validLayout (regPairEnc.toSpec f) allocEntryInv :=
  not_subroutine_ct_linuxAllocRand_of_hasTraceDivergence getrandomBranch_hasTraceDivergence

/-- Negative Test 2d: Branching on `SYS_getrandom` output fails
    `ComputesCT .classicCt .linuxAllocRand` for every functional spec `f`. -/
theorem getrandomBranch_not_computesCt (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ SpecsX86.ComputesCT .classicCt .linuxAllocRand
        (SpecsX86.CodeBytesLoaded testCodeBase getrandomBranchBytes) testCodeBase
        f regPairEnc .sysv allocEntryInv :=
  not_computesCt_linuxAllocRand_of_hasTraceDivergence getrandomBranch_hasTraceDivergence

/-! ### Negative Test 3: `EnvModel.linuxAlloc` & `EnvModel.linuxAllocRand` Exclude Non-Allowed Syscalls -/

/-- Negative Test 3a: `SYS_write` (`1`) fails closed with `.Exception` under `EnvModel.linuxAlloc`. -/
theorem linuxAlloc_write_traps (oracle : SpecsX86.AllocOracle) (tr : List X86.Effect)
    (s s' : X86.State)
    (hfetch : X86.Program.alloc.fetchMem s.mem s.rip = some (.syscall, 2))
    (hnr : s.readReg64 .rax = __NR_write)
    (hstep : SpecsX86.EnvModel.linuxAlloc.step oracle tr s s') :
    s'.status = .Exception "unmodeled syscall" := by
  cases hstep.1 with
  | exec _ hf hns _ _ =>
    rw [hfetch] at hf; injection hf with hp; injection hp with hi _; exact absurd hi.symm hns
  | exec_nondet _ hf hnondet _ =>
    rw [hfetch] at hf; injection hf with hp; injection hp with hi _; subst hi; cases hnondet
  | halt_unmapped _ hf _ => rw [hfetch] at hf; cases hf
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext
  | exec_svc _ hf hsvc =>
    rw [hfetch] at hf; injection hf with hp; injection hp with _ hl; subst hl
    rcases hsvc with ⟨sRaw, rcx', r11', hsys, rfl⟩
    have hrax : (X86.syscallPreState 2 s).readReg64 .rax = __NR_write := hnr
    unfold X86.Program.alloc X86.Program.pureWithSvc X86.CpuProgram.ofSvc
      X86.Syscall.alloc X86.Syscall.dispatch at hsys
    dsimp only at hsys
    rw [hrax] at hsys
    have hnone : X86.Syscall.allocTable.find? (fun p => p.1 == __NR_write) = none := rfl
    rw [hnone] at hsys
    have hsRaw : sRaw = (X86.syscallPreState 2 s).setStatus (.Exception "unmodeled syscall") := hsys
    rw [hsRaw]; rfl

/-- Negative Test 3b: `SYS_getrandom` (`318`) fails closed with `.Exception` under
    `EnvModel.linuxAlloc` (`Program.alloc`). -/
theorem linuxAlloc_getrandom_traps (oracle : SpecsX86.AllocOracle) (tr : List X86.Effect)
    (s s' : X86.State)
    (hfetch : X86.Program.alloc.fetchMem s.mem s.rip = some (.syscall, 2))
    (hnr : s.readReg64 .rax = __NR_getrandom)
    (hstep : SpecsX86.EnvModel.linuxAlloc.step oracle tr s s') :
    s'.status = .Exception "unmodeled syscall" := by
  cases hstep.1 with
  | exec _ hf hns _ _ =>
    rw [hfetch] at hf; injection hf with hp; injection hp with hi _; exact absurd hi.symm hns
  | exec_nondet _ hf hnondet _ =>
    rw [hfetch] at hf; injection hf with hp; injection hp with hi _; subst hi; cases hnondet
  | halt_unmapped _ hf _ => rw [hfetch] at hf; cases hf
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext
  | exec_svc _ hf hsvc =>
    rw [hfetch] at hf; injection hf with hp; injection hp with _ hl; subst hl
    rcases hsvc with ⟨sRaw, rcx', r11', hsys, rfl⟩
    have hrax : (X86.syscallPreState 2 s).readReg64 .rax = __NR_getrandom := hnr
    unfold X86.Program.alloc X86.Program.pureWithSvc X86.CpuProgram.ofSvc
      X86.Syscall.alloc X86.Syscall.dispatch at hsys
    dsimp only at hsys
    rw [hrax] at hsys
    have hnone : X86.Syscall.allocTable.find? (fun p => p.1 == __NR_getrandom) = none := rfl
    rw [hnone] at hsys
    have hsRaw : sRaw = (X86.syscallPreState 2 s).setStatus (.Exception "unmodeled syscall") := hsys
    rw [hsRaw]; rfl

/-- Negative Test 3c: `SYS_write` (`1`) fails closed with `.Exception` under
    `EnvModel.linuxAllocRand` (`Program.allocRand`). -/
theorem linuxAllocRand_write_traps (oracle : SpecsX86.AllocOracle) (tr : List X86.Effect)
    (s s' : X86.State)
    (hfetch : X86.Program.allocRand.fetchMem s.mem s.rip = some (.syscall, 2))
    (hnr : s.readReg64 .rax = __NR_write)
    (hstep : SpecsX86.EnvModel.linuxAllocRand.step oracle tr s s') :
    s'.status = .Exception "unmodeled syscall" := by
  cases hstep.1 with
  | exec _ hf hns _ _ =>
    rw [hfetch] at hf; injection hf with hp; injection hp with hi _; exact absurd hi.symm hns
  | exec_nondet _ hf hnondet _ =>
    rw [hfetch] at hf; injection hf with hp; injection hp with hi _; subst hi; cases hnondet
  | halt_unmapped _ hf _ => rw [hfetch] at hf; cases hf
  | extern _ hext _ => cases hext
  | extern_fault _ hext _ => cases hext
  | exec_svc _ hf hsvc =>
    rw [hfetch] at hf; injection hf with hp; injection hp with _ hl; subst hl
    rcases hsvc with ⟨sRaw, rcx', r11', hsys, rfl⟩
    have hrax : (X86.syscallPreState 2 s).readReg64 .rax = __NR_write := hnr
    unfold X86.Program.allocRand X86.Program.pureWithSvc X86.CpuProgram.ofSvc
      X86.Syscall.allocRand X86.Syscall.dispatch at hsys
    dsimp only at hsys
    rw [hrax] at hsys
    have hnone : X86.Syscall.allocRandTable.find? (fun p => p.1 == __NR_write) = none := rfl
    rw [hnone] at hsys
    have hsRaw : sRaw = (X86.syscallPreState 2 s).setStatus (.Exception "unmodeled syscall") := hsys
    rw [hsRaw]; rfl

end NegativeTests

section MappedPageTokTests

open scoped _root_.X86.SepNotation

/-- Sanity check: `X86.mappedPageTok` is exclusive (two copies of the same page derive `False`). -/
theorem x86_mappedPageTok_excl_check (p : Nat) :
    X86.Entails (X86.mappedPageTok p ∗ X86.mappedPageTok p) ⌜False⌝ :=
  X86.mappedPageTok_excl p

/-- Sanity check: `X86.mappedPageRange` splits across page-aligned byte offsets and reduces to
    single-page `X86.mappedPageTok` tokens. -/
theorem x86_mappedPageRange_split_check :
    X86.mappedPageRange ((0x20000#64 : BitVec 64).toNat / AsmCore.PAGE_SIZE)
        ((4096 + 4096) / AsmCore.PAGE_SIZE) =
      (X86.mappedPageTok ((0x20000#64 : BitVec 64).toNat / AsmCore.PAGE_SIZE) ∗
       X86.mappedPageTok (((0x20000#64 : BitVec 64) + BitVec.ofNat 64 4096).toNat / AsmCore.PAGE_SIZE)) := by
  rw [X86.mappedPageRange_split_bytes (addr := 0x20000#64) (n1 := 4096) (n2 := 4096)
    (by decide) (by decide) (by decide) (by decide)]
  simp only [show 4096 / AsmCore.PAGE_SIZE = 1 by decide, X86.mappedPageRange_one]

end MappedPageTokTests

end ProofLib.X86.Testing.Effects.SubroutineCtAllocTests

