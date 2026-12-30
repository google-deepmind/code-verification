/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Specs.Dsl.Ct
import ProofLib.Arm64.Effects.SubroutineCtAlloc
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Testing.Effects.SubroutineCtTests

/-!
# End-to-End `EnvModel.linuxAlloc` Bridge Tests (`ProofLib.Effects.SubroutineCtAlloc`)

Verifies the 0-TCB ARM64 oracle-coupled `EnvModel.linuxAlloc` adequacy bridge end-to-end strictly
through `ProofLib.Effects` (`AllocCtExec` + `ReachesEff` + direct `ReachesEffHistInv`):
1. **`.armFeatDit .callerEnabled` + `.linuxAlloc` (non-fixed `SYS_mmap` + moving `SYS_mremap` +
   `TBNZ` + `SYS_munmap`):** proves full `ComputesCT` (with `TotalOnSecrets`) for an allocating
   subroutine that stores a secret-dependent word into a non-fixed anonymous page, calls moving
   `SYS_mremap(base, 4096, 8192, MREMAP_MAYMOVE)`, handles BOTH move-success (reading the moved
   secret at `+0` and zero-filled grown page at `+4096`) and refusal fallback (`-ENOMEM` /
   `EFAULT_RET`), and unmaps cleanly. Accompanied by an explicit non-vacuity witness constructing a
   valid `AllocOracle` that genuinely moves the mapping (`newBase = 0x40000#64 ≠ 0x20000#64 = base`).
2. **`.classicCt` + `.linuxAllocRand` (`DIT = 0` + `MRS X9, NZCV` before non-fixed `SYS_mmap` +
   strictly demonic `SYS_getrandom` + `SYS_munmap`):** directly exercises `model.stepEffects`
   filtering `.nonDit` before `AllocQuery.ofState` and proves full `ComputesCT` while masking with
   strictly demonic `SYS_getrandom` bytes (`(s ^^^ rand) ^^^ rand = s`).
3. **`.armFeatDitPlusFmov .callerEnabled` + `.linuxAlloc` (bitwise `FMOV` before non-fixed
   `SYS_mmap` + `SYS_munmap`):** verifies `.armFeatDitPlusFmov` strips `.nonDit` on bitwise
   `FMOV D0, X1; FMOV X11, D0` prior to `AllocQuery.ofState` and proves full `ComputesCT`.
4. **Direct `ReachesEffHistInv` + `ComputesCTDeclass` under `.linuxAlloc`:**
   - (4a) Proves `ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc` directly via
     `ReachesEffHistInv.{step_pure_instr, step_sys_mmap_anon_rw_zero_at, step_sys_munmap}`,
     `GroundHoldsAt.physMem_vaSlotsAt_holdsAt`, and `computesCt_linuxAlloc_of_reachesEffHistInv`.
   - (4b) Proves `ComputesCTDeclass (.armFeatDit .callerEnabled) .linuxAlloc` for a non-fixed
     `SYS_mmap` + `.branch` cut + `SYS_munmap` subroutine via
     `computesCtDeclass_linuxAlloc_of_single_branch_alloc`.
5. **Negative tests under `.linuxAlloc` and `.linuxAllocRand`:**
   - Secret-dependent `SYS_mmap` allocation size (`(s + 1) * 4096`): proves `HasTraceDivergence`
     and `¬ ComputesCT` under `.linuxAlloc`.
   - `SYS_getrandom`-dependent branching under `.linuxAllocRand`: proves `¬ subroutine_ct_with`
     from a single entry state and single valid `AllocOracle`, confirming `SYS_getrandom` remains
     strictly demonic.
   - Syscall isolation: confirms `SYS_write` (`64`) and `SYS_getrandom` (`278`) fail closed with
     `.Exception` under `.linuxAlloc`, and `SYS_write` fails closed under `.linuxAllocRand`.
-/

set_option autoImplicit false

namespace ProofLib.Testing.Effects.SubroutineCtAllocTests

open Arm64 Arm64.Process AtomSep AtomSep.Effects AtomSep.DslBridge Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Shared Test Helpers, Instruction Words, and `AllocCtExec` Step Combinators -/

private def testCodeBase : BitVec 64 := 0x1000#64

private def wordMovX10X0 : BitVec 32 := 0xaa0003ea#32
private def wordMovX11X1 : BitVec 32 := 0xaa0103eb#32
private def wordMovX12X0 : BitVec 32 := 0xaa0003ec#32
private def wordMovX0X12 : BitVec 32 := 0xaa0c03e0#32
private def wordMovX0X14 : BitVec 32 := 0xaa0e03e0#32

private def wordMovzX0_0 : BitVec 32 := 0xd2800000#32
private def wordMovzX0_1 : BitVec 32 := 0xd2800020#32
private def wordMovzX1_8 : BitVec 32 := 0xd2800101#32
private def wordMovzX1_4096 : BitVec 32 := 0xd2820001#32
private def wordMovzX1_8192 : BitVec 32 := 0xd2840001#32
private def wordMovzX2_0 : BitVec 32 := 0xd2800002#32
private def wordMovzX2_3 : BitVec 32 := 0xd2800062#32
private def wordMovzX2_8192 : BitVec 32 := 0xd2840002#32
private def wordMovzX3_1 : BitVec 32 := 0xd2800023#32
private def wordMovzX3_22 : BitVec 32 := 0xd2800443#32
private def wordMovzX5_0 : BitVec 32 := 0xd2800005#32
private def wordMovzX8_215 : BitVec 32 := 0xd2801ae8#32
private def wordMovzX8_216 : BitVec 32 := 0xd2801b08#32
private def wordMovzX8_222 : BitVec 32 := 0xd2801bc8#32
private def wordMovzX8_278 : BitVec 32 := 0xd28022c8#32

private def wordEorX13X10X11 : BitVec 32 := 0xca0b014d#32
private def wordEorX14X14X15 : BitVec 32 := 0xca0f01ce#32
private def wordEorX14X11X13 : BitVec 32 := 0xca0d016e#32
private def wordEorX14X14X13 : BitVec 32 := 0xca0d01ce#32
private def wordEorX0X10X11 : BitVec 32 := 0xca0b0140#32

private def wordStrX13X12_0 : BitVec 32 := 0xf900018d#32
private def wordLdrX13X12_0 : BitVec 32 := 0xf940018d#32
private def wordLdrX14X12_0 : BitVec 32 := 0xf940018e#32
private def wordLdrX15X12_4096 : BitVec 32 := 0xf948018f#32
private def wordLdrX9X12_0 : BitVec 32 := 0xf9400189#32

private def wordTbnzX0_63_44 : BitVec 32 := 0xb7f80160#32
private def wordCbzX11_28 : BitVec 32 := 0xb40000eb#32
private def wordCbzX9_12 : BitVec 32 := 0xb4000069#32

private def wordAddX1X1_1 : BitVec 32 := 0x91000421#32
private def wordLslX1X1_12 : BitVec 32 := 0xd374cc21#32
private def wordFmovD0X1 : BitVec 32 := 0x9e670020#32
private def wordFmovX11D0 : BitVec 32 := 0x9e66000b#32
private def wordMrsX9Nzcv : BitVec 32 := 0xd53b4209#32
private def wordRet : BitVec 32 := 0xd65f03c0#32

private theorem dec_movX10X0 :
    Arm64.decode wordMovX10X0 = some (.logicalShift .W64 .ORR .x10 .xzr .x0 .LSL 0) := by decide
private theorem dec_movX11X1 :
    Arm64.decode wordMovX11X1 = some (.logicalShift .W64 .ORR .x11 .xzr .x1 .LSL 0) := by decide
private theorem dec_movX12X0 :
    Arm64.decode wordMovX12X0 = some (.logicalShift .W64 .ORR .x12 .xzr .x0 .LSL 0) := by decide
private theorem dec_movX0X12 :
    Arm64.decode wordMovX0X12 = some (.logicalShift .W64 .ORR .x0 .xzr .x12 .LSL 0) := by decide
private theorem dec_movX0X14 :
    Arm64.decode wordMovX0X14 = some (.logicalShift .W64 .ORR .x0 .xzr .x14 .LSL 0) := by decide
private theorem dec_movzX0_0 :
    Arm64.decode wordMovzX0_0 = some (.moveWide .W64 .MOVZ .x0 0#16 0) := by decide
private theorem dec_movzX0_1 :
    Arm64.decode wordMovzX0_1 = some (.moveWide .W64 .MOVZ .x0 1#16 0) := by decide
private theorem dec_movzX1_8 :
    Arm64.decode wordMovzX1_8 = some (.moveWide .W64 .MOVZ .x1 8#16 0) := by decide
private theorem dec_movzX1_4096 :
    Arm64.decode wordMovzX1_4096 = some (.moveWide .W64 .MOVZ .x1 4096#16 0) := by decide
private theorem dec_movzX1_8192 :
    Arm64.decode wordMovzX1_8192 = some (.moveWide .W64 .MOVZ .x1 8192#16 0) := by decide
private theorem dec_movzX2_0 :
    Arm64.decode wordMovzX2_0 = some (.moveWide .W64 .MOVZ .x2 0#16 0) := by decide
private theorem dec_movzX2_3 :
    Arm64.decode wordMovzX2_3 = some (.moveWide .W64 .MOVZ .x2 3#16 0) := by decide
private theorem dec_movzX2_8192 :
    Arm64.decode wordMovzX2_8192 = some (.moveWide .W64 .MOVZ .x2 8192#16 0) := by decide
private theorem dec_movzX3_1 :
    Arm64.decode wordMovzX3_1 = some (.moveWide .W64 .MOVZ .x3 1#16 0) := by decide
private theorem dec_movzX3_22 :
    Arm64.decode wordMovzX3_22 = some (.moveWide .W64 .MOVZ .x3 0x22#16 0) := by decide
private theorem dec_movzX5_0 :
    Arm64.decode wordMovzX5_0 = some (.moveWide .W64 .MOVZ .x5 0#16 0) := by decide
private theorem dec_movzX8_215 :
    Arm64.decode wordMovzX8_215 = some (.moveWide .W64 .MOVZ .x8 215#16 0) := by decide
private theorem dec_movzX8_216 :
    Arm64.decode wordMovzX8_216 = some (.moveWide .W64 .MOVZ .x8 216#16 0) := by decide
private theorem dec_movzX8_222 :
    Arm64.decode wordMovzX8_222 = some (.moveWide .W64 .MOVZ .x8 222#16 0) := by decide
private theorem dec_movzX8_278 :
    Arm64.decode wordMovzX8_278 = some (.moveWide .W64 .MOVZ .x8 278#16 0) := by decide
private theorem dec_eorX13X10X11 :
    Arm64.decode wordEorX13X10X11 = some (.logicalShift .W64 .EOR .x13 .x10 .x11 .LSL 0) := by decide
private theorem dec_eorX14X14X15 :
    Arm64.decode wordEorX14X14X15 = some (.logicalShift .W64 .EOR .x14 .x14 .x15 .LSL 0) := by decide
private theorem dec_eorX14X11X13 :
    Arm64.decode wordEorX14X11X13 = some (.logicalShift .W64 .EOR .x14 .x11 .x13 .LSL 0) := by decide
private theorem dec_eorX14X14X13 :
    Arm64.decode wordEorX14X14X13 = some (.logicalShift .W64 .EOR .x14 .x14 .x13 .LSL 0) := by decide
private theorem dec_eorX0X10X11 :
    Arm64.decode wordEorX0X10X11 = some (.logicalShift .W64 .EOR .x0 .x10 .x11 .LSL 0) := by decide
private theorem dec_strX13X12_0 :
    Arm64.decode wordStrX13X12_0 = some (.str .X64 .x13 (.Offset .x12 0#64)) := by decide
private theorem dec_ldrX13X12_0 :
    Arm64.decode wordLdrX13X12_0 = some (.ldr .W64 .X64 false .x13 (.Offset .x12 0#64)) := by decide
private theorem dec_ldrX14X12_0 :
    Arm64.decode wordLdrX14X12_0 = some (.ldr .W64 .X64 false .x14 (.Offset .x12 0#64)) := by decide
private theorem dec_ldrX15X12_4096 :
    Arm64.decode wordLdrX15X12_4096 = some (.ldr .W64 .X64 false .x15 (.Offset .x12 4096#64)) := by decide
private theorem dec_ldrX9X12_0 :
    Arm64.decode wordLdrX9X12_0 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 0#64)) := by decide
private theorem dec_tbnzX0_63_44 :
    Arm64.decode wordTbnzX0_63_44 = some (.tbz .W64 true .x0 63 44#64) := by decide
private theorem dec_cbzX11_28 :
    Arm64.decode wordCbzX11_28 = some (.cbz .W64 false .x11 28#64) := by decide
private theorem dec_cbzX9_12 :
    Arm64.decode wordCbzX9_12 = some (.cbz .W64 false .x9 12#64) := by decide
private theorem dec_addX1X1_1 :
    Arm64.decode wordAddX1X1_1 = some (.addSubImm .W64 .ADD .x1 .x1 1#12 false) := by decide
private theorem dec_lslX1X1_12 :
    Arm64.decode wordLslX1X1_12 = some (.bitfield .W64 .UBFM .x1 .x1 52 51) := by decide
private theorem dec_fmovD0X1 :
    Arm64.decode wordFmovD0X1 = some (.fmovGprVec true 0b01#2 0b00#2 0b111#3 1#5 0#5) := by decide
private theorem dec_fmovX11D0 :
    Arm64.decode wordFmovX11D0 = some (.fmovGprVec true 0b01#2 0b00#2 0b110#3 0#5 11#5) := by decide
private theorem dec_mrsX9Nzcv :
    Arm64.decode wordMrsX9Nzcv = some (.sysReg true 0x5a10#15 .x9) := by decide
private theorem dec_svc0 :
    Arm64.decode svc0InstrWord = some (.system false 0#16) := by decide
private theorem dec_ret :
    Arm64.decode wordRet = some (.ret .lr) := by decide

private def codeWords : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => leBytes32 w ++ codeWords ws

private theorem codeWords_length (ws : List (BitVec 32)) :
    (codeWords ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [codeWords, List.length_append, List.length_cons, ih]
    have h4 : (leBytes32 w).length = 4 := rfl
    omega

private theorem codeWords_drop_take4 (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    ((codeWords ws).drop (4 * i)).take 4 = leBytes32 (ws[i]'hi) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [codeWords, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      have h4 : (leBytes32 w).length = 4 := rfl
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ k =>
      simp only [codeWords, List.getElem_cons_succ]
      have h4 : (leBytes32 w).length = 4 := rfl
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h4,
        show 4 * (k + 1) - 4 = 4 * k by omega]
      exact ih k (by simp at hi; omega)

private theorem pageAlignUp_4096 : AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide

private theorem pageAlignUp_8192 : AsmCore.pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide

private theorem allocTable_find_mmap_test :
    Syscall.allocTable.find? (fun p => p.1 == SYS_MMAP) = some (SYS_MMAP, Arm64.execMmapRel) := rfl

private theorem allocTable_find_mremap_test :
    Syscall.allocTable.find? (fun p => p.1 == SYS_MREMAP) = some (SYS_MREMAP, Arm64.execMremapRel) := rfl

private theorem allocRandTable_find_getrandom_test :
    Syscall.allocRandTable.find? (fun p => p.1 == SYS_GETRANDOM) =
      some (SYS_GETRANDOM, Arm64.execGetrandomRel) := rfl

private theorem execPure_movz_eq (rd : Reg) (imm : BitVec 16) (st : State) :
    execInstPure (.moveWide .W64 .MOVZ rd imm 0) st =
      (st.writeReg64 rd (imm.zeroExtend 64)).advancePC := by
  simp only [execInstPure, execMoveWide, CpuState.writeReg, BitVec.shiftLeft_zero]

private theorem execPure_mov_reg_eq (rd rm : Reg) (st : State) :
    execInstPure (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) st =
      (st.writeReg64 rd (st.readReg64 rm)).advancePC := by
  simp only [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
    CpuState.writeReg, CpuState.readReg64, RegFile.read, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or]

private theorem execPure_add_imm_eq (rd rn : Reg) (imm : BitVec 12) (st : State) :
    execInstPure (.addSubImm .W64 .ADD rd rn imm false) st =
      (st.writeReg64 rd (st.readReg64 rn + imm.zeroExtend 64)).advancePC := by
  simp only [execInstPure, execAddSubImm, evalAddSub, AddWithCarry64, CpuState.readReg,
    CpuState.writeReg, Bool.false_eq_true, ↓reduceIte]
  congr 2; bv_omega

private theorem execPure_ubfm_eq (rd rn : Reg) (immr imms : Nat) (st : State) :
    execInstPure (.bitfield .W64 .UBFM rd rn immr imms) st =
      (st.writeReg64 rd (evalBitfield .W64 .UBFM (st.readReg64 rd) (st.readReg64 rn) immr imms)).advancePC := by
  simp only [execInstPure, execBitfield, CpuState.readReg, CpuState.writeReg]

private theorem codeWords_hoff {ws : List (BitVec 32)} {off : Nat} (h : off + 4 ≤ 4 * ws.length) :
    off + 4 ≤ (codeWords ws).length := by
  rw [codeWords_length]; exact h

private theorem codeWords_hbytes {ws : List (BitVec 32)} {off : Nat} {w : BitVec 32}
    (hdiv : off % 4 = 0) (hword : ws[off / 4]? = some w) :
    ((codeWords ws).drop off).take 4 = leBytes32 w := by
  have hi : off / 4 < ws.length := by
    rcases Nat.lt_or_ge (off / 4) ws.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hword; cases hword
  rw [List.getElem?_eq_getElem hi] at hword
  injection hword with hw
  have hmul : off = 4 * (off / 4) := by omega
  rw [hmul, ← hw]
  exact codeWords_drop_take4 ws (off / 4) hi

private theorem replicate_add_eq {α : Type _} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private def mkRxCodeMem (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    if h : (a - base).toNat < bs.length then
      some (some (Perm.rx, {}), bs[(a - base).toNat]'h)
    else none⟩

private theorem mkRxCodeMem_loaded (base : BitVec 64) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length ≤ 2 ^ 64) :
    CodeBytesLoaded base bs (mkRxCodeMem base bs) := by
  intro i hi
  have hsub : ((base + BitVec.ofNat 64 i) - base).toNat = i := by
    rw [BitVec.add_comm base (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : ((base + BitVec.ofNat 64 i) - base).toNat < bs.length := by omega
  have hc : (mkRxCodeMem base bs).cells (base + BitVec.ofNat 64 i) =
      some (some (Perm.rx, {}), bs[i]'hi) := by
    simp only [mkRxCodeMem, hlt, ↓reduceDIte]
    congr 2; simp only [hsub]
  exact ⟨by simp [Mem.perm, hc], by simp [Mem.isLazyFree, hc], by simp [Mem.read8, hc]⟩

private theorem mkRxCodeMem_userVa (base : BitVec 64) (bs : List (BitVec 8))
    (hva : base.toNat + bs.length ≤ USER_VA_LIMIT) :
    Specs.Dsl.UserVaMapped (mkRxCodeMem base bs) := by
  intro a hmap
  by_cases hlt : (a - base).toNat < bs.length
  · have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    have ha := a.isLt
    have hb := base.isLt
    rw [BitVec.toNat_sub] at hlt
    omega
  · simp only [Mem.perm, mkRxCodeMem, hlt, ↓reduceDIte] at hmap
    cases hmap

private theorem mkRxCodeMem_validMmapAddr_at (ws : List (BitVec 32)) (target : BitVec 64) (size : Nat)
    (hws : 4 * ws.length ≤ 4096)
    (htarg_min : MMAP_MIN_ADDR ≤ target.toNat)
    (htarg_pg : target.toNat % PAGE_SIZE = 0)
    (hsize_pos : 0 < size)
    (hsize_pg : size % PAGE_SIZE = 0)
    (hlim : target.toNat + size ≤ USER_VA_LIMIT) :
    ValidMmapAddr (mkRxCodeMem testCodeBase (codeWords ws)) target size := by
  let bs := codeWords ws
  have hbs : bs.length ≤ 4096 := by dsimp only [bs]; rw [codeWords_length]; exact hws
  refine ⟨hsize_pos, hsize_pg, htarg_min, htarg_pg, hlim, ?_⟩
  have haux : ∀ (addr : BitVec 64) (n : Nat),
      MMAP_MIN_ADDR ≤ addr.toNat → addr.toNat + n ≤ USER_VA_LIMIT →
      (mkRxCodeMem testCodeBase bs).canMap addr n = true := by
    intro addr n; induction n generalizing addr with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hmin hle
      simp only [Mem.canMap, Mem.allPerm, Bool.and_eq_true]
      have hout : ¬ (addr - testCodeBase).toNat < bs.length := by
        have hmin_v : MMAP_MIN_ADDR = 0x10000 := rfl
        have hbase_v : testCodeBase.toNat = 0x1000 := rfl
        have hlim_v : USER_VA_LIMIT = 2 ^ 48 := rfl
        have hsub : (addr - testCodeBase).toNat = (2 ^ 64 - testCodeBase.toNat + addr.toNat) % 2 ^ 64 := by
          simp [BitVec.toNat_sub]
        omega
      have hp : (mkRxCodeMem testCodeBase bs).perm addr = none := by
        simp only [Mem.perm, mkRxCodeMem, hout, ↓reduceDIte]
      have hadd_toNat : (addr + 1#64).toNat = addr.toNat + 1 := by
        have hlim_v : USER_VA_LIMIT = 2 ^ 48 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨by rw [hp]; rfl, ih (addr + 1#64) (by omega) (by omega)⟩
  exact haux target size htarg_min hlim

private theorem codeBytesLoaded_isRxWord {base : BitVec 64} {ws : List (BitVec 32)} {m : Memory}
    {off : Nat} (hcode : CodeBytesLoaded base (codeWords ws) m) (hoff0 : off + 4 ≤ 4 * ws.length) :
    isRxWord m (base + BitVec.ofNat 64 off) = true := by
  have hoff : off + 4 ≤ (codeWords ws).length := codeWords_hoff hoff0
  have hat : ∀ j, j < 4 → m.perm ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = some Perm.rx := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hcode (off + j) (by omega)).1
  have h0 := hat 0 (by omega); have h1 := hat 1 (by omega)
  have h2 := hat 2 (by omega); have h3 := hat 3 (by omega)
  have ha0 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 0 = base + BitVec.ofNat 64 off := by bv_omega
  have ha1 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 = (base + BitVec.ofNat 64 off) + 1#64 := rfl
  have ha2 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 := by bv_omega
  have ha3 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 3 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 + 1#64 := by bv_omega
  rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  simp [isRxWord, Mem.allPerm, h0, h1, h2, h3]

private theorem codeBytesLoaded_fetchWord {base : BitVec 64} {ws : List (BitVec 32)} {m : Memory}
    {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded base (codeWords ws) m) (hoff0 : off + 4 ≤ 4 * ws.length)
    (halign : (base + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some w) (hdiv : off % 4 = 0 := by decide) :
    fetchMemStatic m (base + BitVec.ofNat 64 off) = Arm64.decode w := by
  have hoff : off + 4 ≤ (codeWords ws).length := codeWords_hoff hoff0
  have hbytes : ((codeWords ws).drop off).take 4 = leBytes32 w := codeWords_hbytes hdiv hword
  let bs := codeWords ws
  change CodeBytesLoaded base bs m at hcode
  change off + 4 ≤ bs.length at hoff
  change (bs.drop off).take 4 = leBytes32 w at hbytes
  have hat : ∀ j (hj : j < 4),
      m.perm ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = some Perm.rx ∧
      m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
        (leBytes32 w)[j]'(by simp [leBytes32]; omega) := by
    intro j hj
    have h1 := hcode (off + j) (by omega)
    have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    refine ⟨h1.1, ?_⟩
    rw [h1.2.2]
    have hget : ((bs.drop off).take 4)[j]'(by simp; omega) = bs[off + j]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    rw [← hget]
    exact congrArg (fun l => l.getD j 0#8) hbytes |> fun heq => by
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show j < ((bs.drop off).take 4).length by simp; omega),
        List.getElem?_eq_getElem (show j < (leBytes32 w).length by simp [leBytes32]; omega)] using heq
  have hce : m.canExec (base + BitVec.ofNat 64 off) 4 = true := by
    have h0 := (hat 0 (by omega)).1; have h1 := (hat 1 (by omega)).1
    have h2 := (hat 2 (by omega)).1; have h3 := (hat 3 (by omega)).1
    have ha0 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 0 = base + BitVec.ofNat 64 off := by bv_omega
    have ha1 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 = (base + BitVec.ofNat 64 off) + 1#64 := rfl
    have ha2 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 := by bv_omega
    have ha3 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 3 = (base + BitVec.ofNat 64 off) + 1#64 + 1#64 + 1#64 := by bv_omega
    rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
    simp [Mem.canExec, Mem.allPerm, h0, h1, h2, h3, Perm.rx]
  have hr32 : m.read32 (base + BitVec.ofNat 64 off) = w := by
    unfold Mem.read32
    have r0 := (hat 0 (by omega)).2; have r1 := (hat 1 (by omega)).2
    have r2 := (hat 2 (by omega)).2; have r3 := (hat 3 (by omega)).2
    rw [r0, r1, r2, r3]
    have hround := word32OfBytesLE_leBytes32 w
    simpa [AsmCore.word32OfBytesLE, leBytes32] using hround
  unfold fetchMemStatic CpuProgram.fetchMem
  simp only [halign, hce, hr32]; rfl

private theorem fetchState_eq_fetchMem_test {prog : Program} {s : State}
    (hic : ∀ a, s.icache a = .synced) :
    prog.fetchState s = prog.fetchMem s.mem s.pc := by
  have hall : s.allIcacheSynced s.pc 4 = true := by
    simp [CpuState.allIcacheSynced, hic]
  simp [CpuProgram.fetchState, hall]

private theorem step_svc_keepsFrozen_icache {prog : Program} {m0 : Memory} {s s' : State}
    (hstep : Step prog s s')
    (hfetch : prog.fetchState s = some (.system false 0#16))
    (hkf : KeepsFrozen m0 s.mem)
    (hic : ∀ a, (m0.perm a).frozen = true → s.icache a = .synced) :
    ∀ a, (m0.perm a).frozen = true → s'.icache a = .synced := by
  cases hstep with
  | exec _ hf hne _ => rw [hfetch] at hf; cases hf; exact absurd rfl hne
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  | exec_svc_movprfx _ _ _ => exact hic
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', _, _, _, rfl⟩
    intro a hfr
    have hfr_s : (s.mem.perm a).frozen = true := by
      have hcell := hkf a hfr
      simpa [Mem.perm, hcell] using hfr
    simp [wrapSvcState, hfr_s, hic a hfr]

private theorem step_svc_pendingMovprfx_none {prog : Program} {s s' : State}
    (hstep : Step prog s s')
    (hfetch : prog.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none) :
    s'.sve.pendingMovprfx = none := by
  cases hstep with
  | exec _ hf hne _ => rw [hfetch] at hf; cases hf; exact absurd rfl hne
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨_, _, _, _, hmp', rfl⟩
    exact hmp'

private theorem codeBytesLoaded_word_ctx {base : BitVec 64} {ws : List (BitVec 32)} {m0 m : Memory}
    {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded base (codeWords ws) m0) (hkf : KeepsFrozen m0 m)
    (hoff0 : off + 4 ≤ 4 * ws.length) (hword : ws[off / 4]? = some w) (hdiv : off % 4 = 0 := by decide) :
    memPool m (addrRangeDom (base + BitVec.ofNat 64 off) 4) ⊢
      |==> codeAt (base + BitVec.ofNat 64 off) (leBytes32 w) := by
  have hoff : off + 4 ≤ (codeWords ws).length := codeWords_hoff hoff0
  have hbytes : ((codeWords ws).drop off).take 4 = leBytes32 w := codeWords_hbytes hdiv hword
  let bs := codeWords ws
  change CodeBytesLoaded base bs m0 at hcode
  change off + 4 ≤ bs.length at hoff
  change (bs.drop off).take 4 = leBytes32 w at hbytes
  have hword_loaded : CodeBytesLoaded (base + BitVec.ofNat 64 off) (leBytes32 w) m := by
    intro i hi
    have hi4 : i < 4 := by simpa [leBytes32] using hi
    have h0 := hcode (off + i) (by omega)
    have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    have hfr : (m0.perm (base + BitVec.ofNat 64 (off + i))).frozen = true := by
      rw [h0.1]; decide
    have hcell := hkf (base + BitVec.ofNat 64 (off + i)) hfr
    have hget : bs[off + i]'(by omega) = (leBytes32 w)[i]'hi := by
      have h1 : ((bs.drop off).take 4)[i]'(by simp; omega) = bs[off + i]'(by omega) := by
        simp [List.getElem_take, List.getElem_drop]
      rw [← h1]
      exact congrArg (fun l => l.getD i 0#8) hbytes |> fun heq => by
        simpa [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < ((bs.drop off).take 4).length by simp; omega),
          List.getElem?_eq_getElem hi] using heq
    refine ⟨by simp only [Mem.perm, hcell]; exact h0.1,
      by simp only [AsmCore.Mem.isLazyFree, hcell]; exact h0.2.1,
      by simp only [Mem.read8, hcell]; exact h0.2.2.trans hget⟩
  have hpool := memPool_range_rx m (base + BitVec.ofNat 64 off) (leBytes32 w)
    (by simp [leBytes32]) hword_loaded
  simp only [leBytes32, List.length_cons, List.length_nil] at hpool
  rw [hpool]
  exact Entails.trans (sepConj_elim_left _ _) (bupd_intro _)

private theorem codeBytesLoaded_word_frozen {base : BitVec 64} {ws : List (BitVec 32)} {m : Memory}
    {off : Nat} (hcode : CodeBytesLoaded base (codeWords ws) m) (hoff0 : off + 4 ≤ 4 * ws.length) :
    ∀ a, addrRangeDom (base + BitVec.ofNat 64 off) 4 a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  have hoff : off + 4 ≤ (codeWords ws).length := codeWords_hoff hoff0
  intro a ha
  simp only [addrRangeDom, decide_eq_true_eq] at ha
  have heq : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 (a - (base + BitVec.ofNat 64 off)).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 (a - (base + BitVec.ofNat 64 off)).toNat =
      base + BitVec.ofNat 64 (off + (a - (base + BitVec.ofNat 64 off)).toNat) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := hcode (off + (a - (base + BitVec.ofNat 64 off)).toNat) (by omega)
  rw [← hadd, heq] at hc
  exact ⟨Or.inl hc.1, hc.2.1⟩

private theorem codeBytesLoaded_frozen {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    (hcode : CodeBytesLoaded base bs m) :
    ∀ a, addrRangeDom base bs.length a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  simp only [addrRangeDom, decide_eq_true_eq] at ha
  have heq : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hc := hcode (a - base).toNat ha
  rw [heq] at hc
  exact ⟨Or.inl hc.1, hc.2.1⟩

private theorem codeBytesLoaded_to_codeAt {base : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    (hbound : bs.length ≤ 2 ^ 64) (hcode : CodeBytesLoaded base bs m) :
    memPool m (addrRangeDom base bs.length) ⊢ |==> codeAt base bs := by
  rw [memPool_range_rx m base bs hbound hcode]
  exact Entails.trans (sepConj_elim_left _ _) (bupd_intro _)

private theorem codeAt_codeWords_cons {base : BitVec 64} {w : BitVec 32} {ws : List (BitVec 32)}
    (hbound : 4 + 4 * ws.length ≤ 2 ^ 64) :
    codeAt base (codeWords (w :: ws)) =
      (codeAt base (leBytes32 w) ∗ codeAt (base + 4#64) (codeWords ws)) :=
  codeAt_append (by rw [codeWords_length]; simpa [leBytes32] using hbound)

private theorem dslHeap_empty_matches (m : Memory) : Specs.Dsl.Heap.empty.Matches m :=
  ⟨(fun _ _ h => nomatch h),
   ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => ⟨0, fun _ _ => rfl⟩,
    fun _ _ _ _ h _ => nomatch h⟩⟩

private def regPairEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun _ _ _ => True
  pre  := fun _ p s s0 =>
    Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = s)
  post := fun _ _ _ out _ sf =>
    Specs.Dsl.SepProp.pure (sf.readReg64 .x0 = out)

/-- Entry invariant for allocating tests: `WellFormedEntry`, sufficient physical RAM budget for
    two pages (`16384` bytes), and at least one free 4 KiB page for non-fixed `SYS_mmap`. -/
private def allocEntryInv (s0 : State) : Prop :=
  WellFormedEntry s0 ∧ 16384 ≤ s0.os.physMemAvail ∧ ∃ b : BitVec 64, ValidMmapAddr s0.mem b 4096

private theorem allocEntryInv_wf {s0 : State} (h : allocEntryInv s0) : WellFormedEntry s0 := h.1

private theorem allocEntryInv_mmapReady {s0 : State} {vm : AllocVmPub}
    (hinv : allocEntryInv s0) (hvm : AllocVmPub.ofState s0 = vm) :
    MmapAnonReady vm 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON := by
  have hrl : vm.rlimits = {} := by
    have hr := hinv.1.2.2.1
    have hreq : vm.rlimits = s0.os.rlimits := by rw [← hvm]; rfl
    rw [hreq]
    cases h : s0.os.rlimits with
    | mk a d f => rw [h] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl
  have hphys : 4096 ≤ vm.physMemAvail := by
    have hp : vm.physMemAvail = s0.os.physMemAvail := by rw [← hvm]; rfl
    have := hinv.2.1; omega
  obtain ⟨b, hb⟩ := hinv.2.2
  refine ⟨by decide, Or.inl rfl, Or.inl rfl, ?_, fun _ => ⟨?_, hphys⟩,
    ⟨b, (validMmapAddr_toMem_iff hvm).mpr hb⟩⟩
  · unfold AllocVmPub.rlimitAsExceeded AllocVmPub.toOs LinuxOsState.rlimitAsExceeded
    rw [hrl]
  · unfold AllocVmPub.rlimitDataExceeded AllocVmPub.toOs LinuxOsState.rlimitDataExceeded
    rw [hrl]

private theorem regPairEnc_total_linuxAlloc {model : LeakageModel} {ws : List (BitVec 32)}
    (hlen0 : 4 * ws.length ≤ 4096) :
    regPairEnc.TotalOnSecrets model .linuxAlloc (CodeBytesLoaded testCodeBase (codeWords ws)) testCodeBase
      allocEntryInv := by
  let code := codeWords ws
  have hlen : code.length ≤ 4096 := by rw [codeWords_length]; exact hlen0
  have hva : testCodeBase.toNat + code.length ≤ USER_VA_LIMIT := by
    have h1 : testCodeBase.toNat = 0x1000 := rfl
    have h2 : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega
  have hload : CodeBytesLoaded testCodeBase code (mkRxCodeMem testCodeBase code) :=
    mkRxCodeMem_loaded testCodeBase code (by have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl; omega)
  have huva : Specs.Dsl.UserVaMapped (mkRxCodeMem testCodeBase code) :=
    mkRxCodeMem_userVa testCodeBase code hva
  have hval4 : ValidMmapAddr (mkRxCodeMem testCodeBase code) 0x20000#64 4096 :=
    mkRxCodeMem_validMmapAddr_at ws 0x20000#64 4096 hlen0
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpre_mk : ∀ (s0 : State) (p s : BitVec 64),
      s0.readReg64 .x0 = p → s0.readReg64 .x1 = s →
      s0.mem ⊨ regPairEnc.pre () p s s0 ∗ Specs.Dsl.emp := by
    intro s0 p s hx0 hx1
    exact ⟨Specs.Dsl.Heap.empty,
      ⟨Specs.Dsl.Heap.empty, Specs.Dsl.Heap.empty,
        ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
         fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩,
        rfl, ⟨rfl, hx0, hx1⟩, rfl⟩,
      dslHeap_empty_matches _⟩
  refine ⟨⟨0#64⟩, fun _ => ⟨0#64⟩, linuxAlloc_valid_nonempty,
    fun _ => ⟨0x2000#64, (), by decide, trivial⟩, ?_, ?_⟩
  · intro sp loc p hsp _
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    have hcpu0 : model.entryCpu cpu0 := by
      cases model
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
      · exact (by decide : cpu0.Valid)
    let sRef : State :=
      { sp := sp, pc := testCodeBase, mem := mkRxCodeMem testCodeBase code,
        os := { physMemAvail := 65536 } }
    refine ⟨0#64, 0#32, cpu0, EnvModel.linuxAlloc.pubState sRef, fun lr dit exclFails fpsr hdit s => ?_⟩
    let cenv : CallEnv := { sp, lr, tpidrEl0 := 0#64, dit, exclFails, fpcr := 0#32, fpsr, cpu := cpu0 }
    let s0 : State :=
      { regs := ((RegFile.empty.write 30#5 lr).write 0#5 p).write 1#5 s
        sp := sp, pc := testCodeBase, tpidrEl0 := 0#64, dit := dit, exclFails := exclFails,
        fpcr := 0#32, fpsr := fpsr, cpu := cpu0
        mem := mkRxCodeMem testCodeBase code, os := { physMemAvail := 65536 } }
    refine ⟨s0, Specs.Dsl.emp,
      ⟨⟨rfl, rfl, by simp [CpuState.spAligned, s0, hsp], rfl⟩,
       by simp [CallEnv.ofState, s0, CpuState.readReg64, RegFile.read, RegFile.write],
       ⟨hdit, hcpu0⟩, ⟨⟨huva, ⟨by show (0#64 &&& ~~~0#64) = 0#64; decide,
         by show (0#64 &&& ~~~SIGABRT_MASK) = 0#64; decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, by simp [s0],
         ⟨0x20000#64, hval4⟩⟩, hload, fun _ _ => rfl⟩,
      rfl,
      hpre_mk s0 p s (by simp [s0, CpuState.readReg64, RegFile.read, RegFile.write])
        (by simp [s0, CpuState.readReg64, RegFile.read, RegFile.write])⟩
  · intro cenv envPub loc p s₁ R₁ s0₁ _ hOk hpub hsat₁ s₂
    let s0₂ : State := { s0₁ with regs := s0₁.regs.write 1#5 s₂ }
    have hsat₂ : s0₂.mem ⊨ regPairEnc.pre loc p s₂ s0₂ ∗ R₁ := by
      rcases hsat₁ with ⟨h_all, ⟨h_p, h_r, hd, rfl, ⟨rfl, hx0, _⟩, hr⟩, hm⟩
      exact ⟨Specs.Dsl.Heap.empty.union h_r,
        ⟨Specs.Dsl.Heap.empty, h_r, hd, rfl,
          ⟨rfl, by simpa [s0₂, CpuState.readReg64, RegFile.read, RegFile.write] using hx0,
           by simp [s0₂, CpuState.readReg64, RegFile.read, RegFile.write]⟩, hr⟩, hm⟩
    have hcenv₂ : CallEnv.ofState s0₂ = cenv := by
      have h1 := hOk.2.1
      rw [← h1]
      simp [CallEnv.ofState, s0₂, CpuState.readReg64, RegFile.read, RegFile.write]
    exact ⟨s0₂, R₁,
      ⟨hOk.1, hcenv₂, hOk.2.2.1, hOk.2.2.2.1, hOk.2.2.2.2⟩, hpub, hsat₂⟩

private theorem gh_disjoint_of_union_left {h1 h2 h3 : GroundHeap}
    (h : (h1.union h2).Disjoint h3) : h1.Disjoint h3 :=
  GroundHeap.sub_disjoint_left (gh_sub_union_left h1 h2) h

private theorem gh_disjoint_of_union_right {h1 h2 h3 : GroundHeap}
    (hd12 : h1.Disjoint h2) (h : (h1.union h2).Disjoint h3) : h2.Disjoint h3 :=
  GroundHeap.sub_disjoint_left (gh_sub_union_right hd12) h

private theorem gh_disjoint_of_right_union_left {h1 h2 h3 : GroundHeap}
    (h : h1.Disjoint (h2.union h3)) : h1.Disjoint h2 :=
  GroundHeap.disjoint_symm (gh_disjoint_of_union_left (GroundHeap.disjoint_symm h))

private theorem gh_disjoint_of_right_union_right {h1 h2 h3 : GroundHeap}
    (hd23 : h2.Disjoint h3) (h : h1.Disjoint (h2.union h3)) : h1.Disjoint h3 :=
  GroundHeap.disjoint_symm (gh_disjoint_of_union_right hd23 (GroundHeap.disjoint_symm h))

private def isNotBitwiseFmov : Instr → Bool
  | .fmovGprVec sf ftype rmode opcode _ _ => !fmovGprVecIsBitwise sf ftype rmode opcode
  | _ => true

private def isNotMsrDitReg : Instr → Bool
  | .sysReg false 0x5a15#15 _ => false
  | _ => true

private theorem discard_effects_syscall (dit : Bool) :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full dit ∗ memCreditsUnbounded) ⊢
    |==> (effectsIgnored ∗ ctTraceOwn [] ∗ syscallTraceIgnored ∗ ditOwn .full dit ∗ memCreditsUnbounded) := by
  refine Entails.trans (sepConj_mono (effectsOwn_discard [])
    (sepConj_mono_right _ (sepConj_mono_left _ (syscallTraceOwn_discard [])))) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _)))) ?_
  refine Entails.trans (bupd_mono (sepConj_mono_right _ (bupd_frame_l _ _))) ?_
  refine Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_
  rw [bupd_trans]
  exact Entails.rfl

private theorem allocCtExec_conseq_pre
    {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P P' : State → GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hpre : ∀ st h, P' st h → P st h)
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q) :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P' Q :=
  AllocCtExecFor.conseq (fun st _ h _ hp => hpre st h hp) h1 (fun _ _ _ _ _ _ _ _ hq => hq)

private theorem allocCtExec_conseq_post
    {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q)
    (hpost : ∀ pc' vm' ct' dit' sf h, sf.fpcr = 0#32 → Q pc' vm' ct' dit' sf h → Q' pc' vm' ct' dit' sf h) :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q' :=
  AllocCtExecFor.conseq (fun _ _ _ _ h => h) h1 (fun pc' vm' ct' dit' sf _ h hinv hq => hpost pc' vm' ct' dit' sf h hinv.fpcr_eq hq)

private theorem allocCtExec_seq
    {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc pc1 : BitVec 64} {vm vm1 : AllocVmPub} {ct ct1 : List Effect} {dit dit1 : Bool}
    {P M1 M2 : State → GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h => pc' = pc1 ∧ vm' = vm1 ∧ ct' = ct1 ∧ dit' = dit1 ∧ M1 sf h))
    (hbridge : ∀ sf h, M1 sf h → M2 sf h)
    (h2 : AllocCtExecFor envM model oracle s0 h_fr pc1 vm1 ct1 dit1 M2 Q) :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q :=
  h1.bind_fixed (AllocCtExecFor.conseq (fun _ _ _ _ hm => hbridge _ _ hm) h2 (fun _ _ _ _ _ _ _ _ hq => hq))

private theorem evalPure_movz (pc : BitVec 64) (rd : Reg) (imm16 : BitVec 16) (rb : MachineRegs) :
    evalPureInstr? pc (.moveWide .W64 .MOVZ rd imm16 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (imm16.zeroExtend 64)) := by
  simp only [evalPureInstr?, evalMoveWidePure, MachineRegs.writeReg, BitVec.shiftLeft_zero]

private theorem evalPure_mov_reg (pc : BitVec 64) (rd rm : Reg) (rb : MachineRegs) :
    evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  simp only [evalPureInstr?, evalLogicalShiftPure, MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.writeReg, Arm64.shiftVal, shift64, evalLogicalPure, applyOptPState,
    Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte]

private theorem evalPure_eor_reg (pc : BitVec 64) (rd rn rm : Reg) (rb : MachineRegs) :
    evalPureInstr? pc (.logicalShift .W64 .EOR rd rn rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn ^^^ rb.readReg64 rm)) := by
  simp only [evalPureInstr?, evalLogicalShiftPure, MachineRegs.readReg,
    MachineRegs.writeReg, Arm64.shiftVal, shift64, evalLogicalPure, applyOptPState,
    Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ↓reduceIte]

private theorem evalPure_tbnz (pc : BitVec 64) (rt : Reg) (bitPos : Nat) (offset : BitVec 64)
    (rb : MachineRegs) :
    evalPureInstr? pc (.tbz .W64 true rt bitPos offset) rb =
      some (if (rb.readReg64 rt).getLsbD bitPos then pc + offset else pc + 4#64, rb) := by
  simp only [evalPureInstr?]
  cases (rb.readReg64 rt).getLsbD bitPos <;> rfl

/-- Reusable `AllocCtExec` single-instruction lift for any non-memory, non-`SVC`, non-`STXR`
    instruction proved via `ReachesEffAt`, preserving the owned `GroundHeap` identically. -/
private theorem allocCtExec_single_pure
    {model : LeakageModel} {oracle : AllocOracle} (horacle : oracle.Valid)
    (fmovPcs : List (BitVec 64))
    {s0 : State} {h_fr h_own0 : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {inst : Instr}
    {vm : AllocVmPub} {ct ctD : List Effect} {dit : Bool}
    {rb rb' : MachineRegs} {nextPc : BitVec 64}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some inst)
    (hnstxr : isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hstep : ReachesEffAt (fun _ _ => False) (testCodeBase + BitVec.ofNat 64 off)
      (codeAt (testCodeBase + BitVec.ofNat 64 off) (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn [] ∗ ditOwn .full dit) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn ctD ∗ ditOwn .full dit) ∗ regsOwn rb'))
    (hnoSvc : ∀ e ∈ ctD, match e with | .svcObs _ _ => False | .syscall _ => False | _ => True)
    (hpcOnly : ∀ p, Effect.pc p ∈ ctD → p = testCodeBase + BitVec.ofNat 64 off)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol →
      ditValidAtFmov s0.mem fmovPcs dit ctD = true ∧
      isBitwiseFmovStatic s0.mem (testCodeBase + BitVec.ofNat 64 off) =
        fmovPcs.contains (testCodeBase + BitVec.ofNat 64 off))
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    AllocCtExec model oracle s0 h_fr (testCodeBase + BitVec.ofNat 64 off) vm ct dit
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = nextPc ∧
        vm' = vm ∧
        ct' = ct ++ projectTrace model fmovPcs ctD ∧
        dit' = dit ∧
        MachineRegs.ofState sf = rb' ∧
        h_post = h_own0) := by
  let pc := testCodeBase + BitVec.ofNat 64 off
  have hrx : isRxWord s0.mem pc = true := codeBytesLoaded_isRxWord hcode hoff
  have hfetch : fetchMemStatic s0.mem pc = some inst :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans hdec
  refine AllocCtExec.conseq_shrink (fun _ _ _ _ h => h)
      (AllocCtExec.of_reachesEff model horacle fmovPcs (h_rest := h_own0)
      (frozenDom := addrRangeDom pc 4)
      (ctx := codeAt pc (leBytes32 word))
      (P_pre := fun _ => emp)
      (P_reg := fun pc' rb0 => pc' = nextPc ∧ rb0 = rb')
      (R_post := fun _ _ => emp)
      (ctDelta := fun _ _ => ctD)
      (dqDit := .full)
      (ditPost := fun _ _ => dit)
      (hns := fun _ _ => inferInstance)
      (P := fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (hfrozen := codeBytesLoaded_word_frozen hcode hoff)
      (hic0 := fun a ha _ => codeIcacheSynced_of_frozenDom (fun _ hm => codeBytesLoaded_word_frozen hm hoff) hic a ha)
      (hctx := fun s hkf => codeBytesLoaded_word_ctx hcode hkf hoff hword hdiv)
      (hpre_split := fun _ h_own ⟨_, hown_eq⟩ =>
        ⟨GroundHeap.empty, gh_disjoint_empty_left h_own0,
         hown_eq.trans (gh_union_empty_left h_own0).symm, GroundHoldsExactBupd.emp⟩)
      (hreaches := fun s _ ⟨hrb, _⟩ => by
        rw [hrb]
        have hf := hstep.frame (syscallTraceIgnored ∗ memCreditsUnbounded)
        refine ReachesEff.bupd_left
          (by
            rw [emp_sepConj]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (discard_effects_syscall dit))) ?_
            exact Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)) ?_
        refine ReachesEff.conseq (by sep_perm) hf fun pc' => ?_
        refine pure_sepConj_elim_left fun hpc' => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb')
        refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
        rw [emp_sepConj]
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
        sep_perm)
      (hnoSvc := fun _ _ _ => hnoSvc)
      (hnoStxr := fun _ _ _ p hp => by
        have hp_eq := hpcOnly p hp
        subst hp_eq
        refine ⟨hrx, fun inst' hf => ?_⟩
        rw [hfetch] at hf; injection hf with hi; subst hi; exact hnstxr)
      (hfmov := fun ditPol hmod _ _ _ => by
        obtain ⟨hdv, hbw⟩ := hfmov ditPol hmod
        refine ⟨hdv, fun p hp => ?_⟩
        have hp_eq := hpcOnly p hp
        subst hp_eq
        exact ⟨hrx, hbw⟩))
    (fun pc' vm' ct' dit' sf _ h_post _ ⟨hvm', ⟨hpc', hrb'⟩, hdit', hct', h_out, hd_or, hpost_eq, _⟩ => by
      have hsub : h_own0.Sub h_post := by
        rw [hpost_eq, ← gh_union_empty_left h_own0]
        exact GroundHeap.sub_union (GroundHeap.empty_sub h_out) (GroundHeap.sub_refl h_own0) hd_or
      exact ⟨h_own0, hsub, hpc', hvm', hct', hdit', hrb', rfl⟩)

/-- Helper lifting `step_pure_ct` (for `DIT = 1` ALU/branch instructions) into `AllocCtExec`. -/
private theorem allocCtExec_pure_dit
    {model : LeakageModel} {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr h_own0 : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {inst : Instr}
    {vm : AllocVmPub} {ct : List Effect}
    {rb rb' : MachineRegs} {nextPc : BitVec 64}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? (testCodeBase + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hnstxr : isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by decide)
    (hnfmov : isNotBitwiseFmov inst = true := by decide)
    (hdit_nf : isNotMsrDitReg inst = true := by decide)
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption)
    (hcpu : instrSupportedBy CpuProfile.baseline inst = true := by decide) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    AllocCtExec model oracle s0 h_fr pc vm ct true
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = nextPc ∧ vm' = vm ∧ ct' = ct ++ [.pc pc] ∧ dit' = true ∧
        MachineRegs.ofState sf = rb' ∧ h_post = h_own0) := by
  intro pc
  have hstep := step_pure_ct (onExit := fun _ _ => False) (dq := .full) (ct0 := [])
    halign hdec heval hpure hdit_pres (hcpu := hcpu)
  rw [List.nil_append] at hstep
  have hfetch : fetchMemStatic s0.mem (testCodeBase + BitVec.ofNat 64 off) = some inst :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans hdec
  have hproj : projectTrace model [] [.pc (testCodeBase + BitVec.ofNat 64 off)] =
      [.pc (testCodeBase + BitVec.ofNat 64 off)] := by cases model <;> rfl
  have hres := allocCtExec_single_pure (model := model) horacle [] (h_fr := h_fr) (h_own0 := h_own0)
    (vm := vm) (ct := ct) hcode hoff halign hword hdec hnstxr hstep
    (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; trivial)
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; cases hp; rfl)
    (fun ditPol _ => by
      refine ⟨?_, ?_⟩
      · simp only [ditValidAtFmov, List.contains_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hfetch]
        cases inst with
        | sysReg isRead sysRegCode _ =>
          cases isRead
          · by_cases hcode_eq : sysRegCode = 0x5a15#15
            · subst hcode_eq; simp [isNotMsrDitReg] at hdit_nf
            · simp [hcode_eq]
          · rfl
        | _ => rfl
      · simp only [isBitwiseFmovStatic, hfetch, Option.elim, List.contains_nil]
        cases inst with
        | fmovGprVec sf ftype rmode opcode _ _ =>
          simpa [isBitwiseFmovInstr, isNotBitwiseFmov] using hnfmov
        | _ => rfl)
    hdiv hic
  rw [hproj] at hres
  exact hres

/-- Helper lifting `step_pure_anyDit_ct` into `AllocCtExec` under `.classicCt` (arbitrary `dit`). -/
private theorem allocCtExec_pure_classic
    {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr h_own0 : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {inst : Instr}
    {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {rb rb' : MachineRegs} {nextPc : BitVec 64} {vals : List (BitVec 64)}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? (testCodeBase + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hnstxr : isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by decide)
    (hvals : ∀ s : State, MachineRegs.ofState s = rb →
      nonDitDataVals s (execInstPure inst s) inst [] = vals)
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    AllocCtExec .classicCt oracle s0 h_fr pc vm ct dit
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = nextPc ∧ vm' = vm ∧ ct' = ct ++ [.pc pc] ∧ dit' = dit ∧
        MachineRegs.ofState sf = rb' ∧ h_post = h_own0) := by
  intro pc
  let ctRaw : List Effect :=
    .pc (testCodeBase + BitVec.ofNat 64 off) ::
      if dit then [] else match vals with | [] => [] | vs => [.nonDit vs]
  have hproj : projectTrace .classicCt [] ctRaw = [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
    dsimp only [ctRaw]
    cases dit
    · cases vals <;> rfl
    · rfl
  have hstep := step_pure_anyDit_ct (onExit := fun _ _ => False) (dq := .full) (dit := dit)
    (ct0 := []) halign hdec heval hpure hdit_pres hvals
  dsimp only [] at hstep
  rw [List.nil_append] at hstep
  change ReachesEffAt (fun _ _ => False) (testCodeBase + BitVec.ofNat 64 off)
    (codeAt (testCodeBase + BitVec.ofNat 64 off) (leBytes32 word) ∗
      (effectsIgnored ∗ ctTraceOwn [] ∗ ditOwn .full dit) ∗ regsOwn rb)
    nextPc
    ((effectsIgnored ∗ ctTraceOwn ctRaw ∗ ditOwn .full dit) ∗ regsOwn rb') at hstep
  have hres := allocCtExec_single_pure (model := .classicCt) horacle [] (h_fr := h_fr) (h_own0 := h_own0)
    (vm := vm) (ct := ct) hcode hoff halign hword hdec hnstxr hstep
    (fun e he => by
      dsimp only [ctRaw] at he
      cases dit <;> cases vals <;>
        simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he <;>
        (rcases he with rfl | rfl <;> trivial))
    (fun p hp => by
      dsimp only [ctRaw] at hp
      cases dit <;> cases vals <;>
        simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          reduceCtorEq] at hp <;>
        (cases hp; rfl))
    (fun _ h => by cases h)
    hdiv hic
  rw [hproj] at hres
  exact hres

/-- Helper lifting `STR Xt, [Xn, #0]` writing to the head 8 bytes of `rwGroundHeap base (old8 ++ tail)`. -/
private theorem allocCtExec_str64_head
    {model : LeakageModel} {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {rt rn : Reg}
    {vm : AllocVmPub} {ct : List Effect}
    {rb : MachineRegs} {base : BitVec 64} {old8 tail : List (BitVec 8)} {h_prev : GroundHeap}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some (.str .X64 rt (.Offset rn 0#64)))
    (hrn : rn ≠ .sp)
    (hrn_val : rb.readReg64 rn = base)
    (hold8_len : old8.length = 8)
    (hlen_tot : 8 + tail.length ≤ 2 ^ 64)
    (hd_op : (rwGroundHeap base (old8 ++ tail)).Disjoint h_prev)
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    let new8 := leBytes64 (rb.readReg64 rt)
    let ctD : List Effect := [.pc pc, .memWrite base 8]
    AllocCtExec model oracle s0 h_fr pc vm ct true
      (fun s h_own =>
        MachineRegs.ofState s = rb ∧
        h_own = (rwGroundHeap base (old8 ++ tail)).union h_prev)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc + 4#64 ∧
        vm' = vm ∧
        ct' = ct ++ ctD ∧
        dit' = true ∧
        MachineRegs.ofState sf = rb ∧
        (rwGroundHeap base (new8 ++ tail)).Disjoint h_prev ∧
        h_post = (rwGroundHeap base (new8 ++ tail)).union h_prev) := by
  intro pc new8 ctD
  have hrx : isRxWord s0.mem pc = true := codeBytesLoaded_isRxWord hcode hoff
  have hfetch : fetchMemStatic s0.mem pc = some (.str .X64 rt (.Offset rn 0#64)) :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans hdec
  have hnew8_len : new8.length = 8 := by simp [new8, leBytes64]
  have hsplit_old := rwGroundHeap_append base old8 tail (by omega)
  have hsplit_new := rwGroundHeap_append base new8 tail (by omega)
  have hsp : checkMemSPAligned (.str .X64 rt (.Offset rn 0#64)) rb = true := by
    cases rn <;> first | exact absurd rfl hrn | rfl
  have haddr : rb.readReg64 rn + 0#64 = base := by rw [hrn_val, BitVec.add_zero]
  have heval : evalMemWrite? pc (.str .X64 rt (.Offset rn 0#64)) rb = some (base, new8, pc + 4#64, rb) := by
    simp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure, haddr, new8]
  have heff : evalMemWriteEff? (.str .X64 rt (.Offset rn 0#64)) rb = some [.memWrite base 8] := by
    simp only [evalMemWriteEff?, evalAddrModePure, MemWidth.bytes, haddr]
  have hstep := step_mem_write_ct_spend (onExit := fun _ _ => False) (dqDit := .full)
    (ct0 := []) halign hdec hsp heval (by rw [hold8_len, hnew8_len]) heff
  rw [List.nil_append] at hstep
  have hct_proj : projectTrace model [] ctD = ctD := by cases model <;> rfl
  let h_tail := rwGroundHeap (base + 8#64) tail
  have hsplit_old_eq : (rwGroundHeap base old8).Disjoint h_tail ∧
      (rwGroundHeap base old8).union h_tail = rwGroundHeap base (old8 ++ tail) := by
    simpa [h_tail, hold8_len] using hsplit_old
  have hsplit_new_eq : (rwGroundHeap base new8).Disjoint h_tail ∧
      (rwGroundHeap base new8).union h_tail = rwGroundHeap base (new8 ++ tail) := by
    simpa [h_tail, hnew8_len] using hsplit_new
  have hd_tail_prev : h_tail.Disjoint h_prev :=
    gh_disjoint_of_union_right hsplit_old_eq.1 (hsplit_old_eq.2 ▸ hd_op)
  have hd_old_tp : (rwGroundHeap base old8).Disjoint (h_tail.union h_prev) :=
    GroundHeap.disjoint_symm
      (gh_disjoint_union_left (GroundHeap.disjoint_symm hsplit_old_eq.1)
        (GroundHeap.disjoint_symm (gh_disjoint_of_union_left (hsplit_old_eq.2 ▸ hd_op))))
  refine AllocCtExec.conseq_shrink (fun _ _ _ _ h => h)
      (AllocCtExec.of_reachesEff model horacle [] (h_rest := h_tail.union h_prev)
      (frozenDom := addrRangeDom pc 4)
      (ctx := codeAt pc (leBytes32 word))
      (P_pre := fun _ => ptsTo base .full old8)
      (P_reg := fun pc' rb0 => pc' = pc + 4#64 ∧ rb0 = rb)
      (R_post := fun _ _ => ptsTo base .full new8)
      (ctDelta := fun _ _ => ctD)
      (dqDit := .full)
      (ditPost := fun _ _ => true)
      (hns := fun _ _ => inferInstance)
      (P := fun s h_own =>
        MachineRegs.ofState s = rb ∧
        h_own = (rwGroundHeap base (old8 ++ tail)).union h_prev)
      (hfrozen := codeBytesLoaded_word_frozen hcode hoff)
      (hic0 := fun a ha _ => codeIcacheSynced_of_frozenDom (fun _ hm => codeBytesLoaded_word_frozen hm hoff) hic a ha)
      (hctx := fun st hkf => codeBytesLoaded_word_ctx hcode hkf hoff hword hdiv)
      (hpre_split := fun _ _ ⟨_, h_eq⟩ =>
        ⟨rwGroundHeap base old8, hd_old_tp, by rw [h_eq, ← hsplit_old_eq.2, gh_union_assoc],
          GroundHoldsExactBupd.of_exact (rwGroundHeap_holdsExact_ptsTo base old8 (by omega))⟩)
      (hreaches := fun st _ ⟨hrb, _⟩ => by
        rw [hrb]
        have hf := hstep.frame (syscallTraceIgnored ∗ memCreditsUnbounded)
        refine ReachesEff.bupd_left
          (by
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (discard_effects_syscall true)))) ?_
            exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
              (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) ?_
        refine ReachesEff.conseq (by
            have hsp : memCreditsUnbounded ⊢ memCredits new8.length ∗ memCreditsUnbounded := by
              have h1 := memCreditsUnbounded_split new8.length
              exact Entails.trans (by rw [h1]; exact Entails.rfl) (by sep_perm)
            exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hsp))))))) (by sep_perm))
          hf fun pc' => ?_
        refine pure_sepConj_elim_left fun hpc' => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb)
        refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_elim_left _ _))) ?_
        sep_perm)
      (hnoSvc := fun _ _ _ e he => by
        simp only [ctD, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> trivial)
      (hnoStxr := fun _ _ _ p hp => by
        simp only [ctD, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hp
        cases hp
        refine ⟨hrx, fun inst' hf => ?_⟩
        rw [hfetch] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩)
      (hfmov := fun ditPol _ _ _ _ => by
        refine ⟨by dsimp only [ctD, ditValidAtFmov]; rw [hfetch]; rfl, fun p hp => ?_⟩
        simp only [ctD, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hp
        cases hp
        refine ⟨hrx, ?_⟩
        simp [isBitwiseFmovStatic, hfetch, isBitwiseFmovInstr]))
    (fun pc' vm' ct' dit' sf _ h_post _ ⟨hvm', ⟨hpc', hrb'⟩, hdit', hct', h_out, hd_or, hpost_eq, hR⟩ => by
      obtain ⟨_, _, _, hsub12, _⟩ := GroundHoldsAt.peel_ptsTo_full (by rwa [sepConj_emp])
      have hsub_new : (rwGroundHeap base new8).Sub h_out :=
        GroundHeap.sub_trans (gh_sub_union_left _ _) hsub12
      have hd_new_tp : (rwGroundHeap base new8).Disjoint (h_tail.union h_prev) :=
        GroundHeap.sub_disjoint_left hsub_new hd_or
      have hd_new_prev : (rwGroundHeap base new8).Disjoint h_prev :=
        gh_disjoint_of_right_union_right hd_tail_prev hd_new_tp
      have hd_new_tail_prev : (rwGroundHeap base (new8 ++ tail)).Disjoint h_prev :=
        hsplit_new_eq.2 ▸ gh_disjoint_union_left hd_new_prev hd_tail_prev
      have hsub_post : ((rwGroundHeap base (new8 ++ tail)).union h_prev).Sub h_post := by
        rw [hpost_eq, ← hsplit_new_eq.2, gh_union_assoc]
        exact GroundHeap.sub_union hsub_new (GroundHeap.sub_refl _) hd_or
      rw [hct_proj] at hct'
      exact ⟨(rwGroundHeap base (new8 ++ tail)).union h_prev, hsub_post,
        hpc', hvm', hct', hdit', hrb', hd_new_tail_prev, rfl⟩)

/-- Helper lifting `LDR Xt, [Xn, #disp]` reading an 8-byte slice `chunk8` at byte offset `disp`
    (`disp = 0` or `disp = 4096`) inside `rwGroundHeap base (pfx ++ chunk8 ++ suf)` under arbitrary
    `dit : Bool` (supporting `.armFeatDit`, `.armFeatDitPlusFmov`, and `.classicCt`), preserving
    `h_own` identically. -/
private theorem allocCtExec_ldr64_slice
    {model : LeakageModel} {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {rt rn : Reg} {disp : BitVec 64}
    {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {rb : MachineRegs} {base : BitVec 64} {pfx chunk8 suf : List (BitVec 8)} {h_prev : GroundHeap}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some (.ldr .W64 .X64 false rt (.Offset rn disp)))
    (hrn : rn ≠ .sp)
    (hrn_val : rb.readReg64 rn = base)
    (hdisp : pfx.length = disp.toNat)
    (hchunk_len : chunk8.length = 8)
    (hlen_tot : pfx.length + 8 + suf.length ≤ 2 ^ 64)
    (hdit_or_classic : dit = true ∨ model = .classicCt)
    (hd_own_prev : (rwGroundHeap base (pfx ++ (chunk8 ++ suf))).Disjoint h_prev)
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    let ea := base + disp
    let val := AsmCore.word64OfBytesLE chunk8 0
    let ctD : List Effect := [.pc pc, .memRead ea 8]
    AllocCtExec model oracle s0 h_fr pc vm ct dit
      (fun s h_own =>
        MachineRegs.ofState s = rb ∧
        h_own = (rwGroundHeap base (pfx ++ (chunk8 ++ suf))).union h_prev)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc + 4#64 ∧
        vm' = vm ∧
        ct' = ct ++ ctD ∧
        dit' = dit ∧
        MachineRegs.ofState sf = rb.writeReg64 rt val ∧
        (rwGroundHeap base (pfx ++ (chunk8 ++ suf))).Disjoint h_prev ∧
        h_post = (rwGroundHeap base (pfx ++ (chunk8 ++ suf))).union h_prev) := by
  intro pc ea val ctD
  have hrx : isRxWord s0.mem pc = true := codeBytesLoaded_isRxWord hcode hoff
  have hfetch : fetchMemStatic s0.mem pc = some (.ldr .W64 .X64 false rt (.Offset rn disp)) :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans hdec
  have hsp : checkMemSPAligned (.ldr .W64 .X64 false rt (.Offset rn disp)) rb = true := by
    cases rn <;> first | exact absurd rfl hrn | rfl
  have haddr : rb.readReg64 rn + disp = ea := by rw [hrn_val]
  have had : evalMemReadAddr? pc (.ldr .W64 .X64 false rt (.Offset rn disp)) rb = some (ea, 8) := by
    simp only [evalMemReadAddr?, evalAddrModePure, MemWidth.bytes, haddr]
  have hfin : evalMemReadFinish? pc (.ldr .W64 .X64 false rt (.Offset rn disp)) rb chunk8 =
      some (pc + 4#64, rb.writeReg64 rt val) := rfl
  have heff : evalMemReadEff? pc (.ldr .W64 .X64 false rt (.Offset rn disp)) rb = some [.memRead ea 8] := by
    simp only [evalMemReadEff?, evalAddrModePure, MemWidth.bytes, haddr]
  have hdisp_bv : BitVec.ofNat 64 pfx.length = disp := by
    rw [hdisp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsp1 := rwGroundHeap_append base pfx (chunk8 ++ suf) (by simp only [List.length_append]; omega)
  have hsp2 := rwGroundHeap_append (base + BitVec.ofNat 64 pfx.length) chunk8 suf (by omega)
  rw [hdisp_bv] at hsp1 hsp2
  have hvals : ∀ st : State, MachineRegs.ofState st = rb →
      (∀ i (hi : i < chunk8.length), st.mem.read8 (ea + BitVec.ofNat 64 i) = chunk8[i]'hi) →
      nonDitDataVals st (execInstPure (.ldr .W64 .X64 false rt (.Offset rn disp)) st)
        (.ldr .W64 .X64 false rt (.Offset rn disp)) [.memRead ea 8] =
        base :: packBytesLE chunk8 := by
    intro st hrb_st hr8
    have hrb8 : st.mem.readBytes ea 8 = chunk8 := by
      have haux : ∀ (off len : Nat) (l : List (BitVec 8)) (hl : l.length = len),
          (∀ j (hj : j < len), st.mem.read8 ((ea + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = l[j]'(hl.symm ▸ hj)) →
          st.mem.readBytes (ea + BitVec.ofNat 64 off) len = l := by
        intro off len; induction len generalizing off with
        | zero => intro l hl _; cases l with | nil => rfl | cons _ _ => simp at hl
        | succ k ih =>
          intro l hl hall
          cases l with
          | nil => simp at hl
          | cons b bs =>
            simp only [Mem.readBytes]
            have h0 := hall 0 (by omega)
            simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
            rw [h0]; congr 1
            have hadd : (ea + BitVec.ofNat 64 off) + 1#64 = ea + BitVec.ofNat 64 (off + 1) := by
              rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 1).symm
            rw [hadd]
            exact ih (off + 1) bs (by simp at hl; omega) fun j hj => by
              have h1 := hall (j + 1) (by omega)
              have ha' : (ea + BitVec.ofNat 64 (off + 1)) + BitVec.ofNat 64 j =
                  (ea + BitVec.ofNat 64 off) + BitVec.ofNat 64 (j + 1) := by
                have hgen : ∀ x : BitVec 64,
                    (x + BitVec.ofNat 64 (off + 1)) + BitVec.ofNat 64 j =
                    (x + BitVec.ofNat 64 off) + BitVec.ofNat 64 (j + 1) := fun x => by
                  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
                  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
                exact hgen ea
              rw [ha']; simpa [List.getElem_cons_succ] using h1
      simpa using haux 0 8 chunk8 hchunk_len (fun j hj => by simpa using hr8 j (hchunk_len.symm ▸ hj))
    have hrn_st : st.readReg64 rn = base := by
      rw [← MachineRegs.readReg64_ofState, hrb_st, hrn_val]
    simp only [nonDitDataVals, addrModeDataVals, memDataWords, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hrb8, hrn_st]
    rfl
  let nonDitTail : List Effect := if dit then [] else [.nonDit (base :: packBytesLE chunk8)]
  let ctRaw : List Effect := .pc pc :: ([.memRead ea 8] ++ nonDitTail)
  have hproj : projectTrace model [] ctRaw = ctD := by
    dsimp only [ctRaw, nonDitTail, ctD]
    rcases hdit_or_classic with rfl | rfl
    · cases model <;> rfl
    · cases dit <;> rfl
  have hstep := AllocCtExec.step_mem_read_anyDit_ct_spend (onExit := fun _ _ => False) (dq := .full)
    (dqDit := .full) (dit := dit) (ct0 := []) (vals := base :: packBytesLE chunk8)
    halign hdec hsp had hchunk_len hfin heff rfl hvals
  dsimp only [] at hstep
  rw [List.nil_append] at hstep
  change ReachesEffAt (fun _ _ => False) pc
    (codeAt pc (leBytes32 word) ∗
      (effectsIgnored ∗ ctTraceOwn [] ∗ ditOwn .full dit ∗ memCredits 8) ∗
      regsOwn rb ∗ ptsTo ea .full chunk8)
    (pc + 4#64)
    ((effectsIgnored ∗ ctTraceOwn ctRaw ∗ ditOwn .full dit ∗ memSpent 8) ∗
      regsOwn (rb.writeReg64 rt val) ∗ ptsTo ea .full chunk8) at hstep
  let h_pfx := rwGroundHeap base pfx
  let h_chunk := rwGroundHeap ea chunk8
  let h_suf := rwGroundHeap (ea + BitVec.ofNat 64 chunk8.length) suf
  let h_rest := h_pfx.union (h_suf.union h_prev)
  have hd_pfx_cs : h_pfx.Disjoint (h_chunk.union h_suf) := by rw [hsp2.2]; exact hsp1.1
  have hd_chunk_suf : h_chunk.Disjoint h_suf := hsp2.1
  have hd_pfx_chunk : h_pfx.Disjoint h_chunk := gh_disjoint_of_right_union_left hd_pfx_cs
  have hd_pfx_suf : h_pfx.Disjoint h_suf := gh_disjoint_of_right_union_right hd_chunk_suf hd_pfx_cs
  have hd_pfx_prev : h_pfx.Disjoint h_prev := gh_disjoint_of_union_left (hsp1.2 ▸ hd_own_prev)
  have hd_cs_prev : (h_chunk.union h_suf).Disjoint h_prev := by
    have h1 := gh_disjoint_of_union_right hsp1.1 (hsp1.2 ▸ hd_own_prev)
    rw [← hsp2.2] at h1
    exact h1
  have hd_chunk_prev : h_chunk.Disjoint h_prev := gh_disjoint_of_union_left hd_cs_prev
  have hd_suf_prev : h_suf.Disjoint h_prev := gh_disjoint_of_union_right hd_chunk_suf hd_cs_prev
  have hd_chunk_rest : h_chunk.Disjoint h_rest :=
    GroundHeap.disjoint_symm (gh_disjoint_union_left hd_pfx_chunk
      (gh_disjoint_union_left (GroundHeap.disjoint_symm hd_chunk_suf) (GroundHeap.disjoint_symm hd_chunk_prev)))
  have hown_reassoc : (rwGroundHeap base (pfx ++ (chunk8 ++ suf))).union h_prev = h_chunk.union h_rest := by
    rw [← hsp1.2, ← hsp2.2]
    dsimp only [h_rest]
    rw [gh_union_assoc, gh_union_assoc, ← gh_union_assoc (a := h_pfx) (b := h_chunk),
      gh_union_comm_of_disjoint hd_pfx_chunk, gh_union_assoc]
  refine AllocCtExec.conseq_shrink (fun _ _ _ _ h => h)
      (AllocCtExec.of_reachesEff model horacle [] (h_rest := h_rest)
      (frozenDom := addrRangeDom pc 4)
      (ctx := codeAt pc (leBytes32 word))
      (P_pre := fun _ => ptsTo ea .full chunk8)
      (P_reg := fun pc' rb0 => pc' = pc + 4#64 ∧ rb0 = rb.writeReg64 rt val)
      (R_post := fun _ _ => ptsTo ea .full chunk8)
      (ctDelta := fun _ _ => ctRaw)
      (dqDit := .full)
      (ditPost := fun _ _ => dit)
      (hns := fun _ _ => inferInstance)
      (P := fun s h_own =>
        MachineRegs.ofState s = rb ∧
        h_own = (rwGroundHeap base (pfx ++ (chunk8 ++ suf))).union h_prev)
      (hfrozen := codeBytesLoaded_word_frozen hcode hoff)
      (hic0 := fun a ha _ => codeIcacheSynced_of_frozenDom (fun _ hm => codeBytesLoaded_word_frozen hm hoff) hic a ha)
      (hctx := fun st hkf => codeBytesLoaded_word_ctx hcode hkf hoff hword hdiv)
      (hpre_split := fun _ _ ⟨_, h_eq⟩ =>
        ⟨h_chunk, hd_chunk_rest, h_eq.trans hown_reassoc,
          GroundHoldsExactBupd.of_exact (rwGroundHeap_holdsExact_ptsTo ea chunk8 (by omega))⟩)
      (hreaches := fun st _ ⟨hrb, _⟩ => by
        rw [hrb]
        have hf := hstep.frame (syscallTraceIgnored ∗ memCreditsUnbounded)
        refine ReachesEff.bupd_left
          (by
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (discard_effects_syscall dit)))) ?_
            exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
              (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) ?_
        refine ReachesEff.conseq (by
            have hsp : memCreditsUnbounded ⊢ memCredits 8 ∗ memCreditsUnbounded := by
              have h1 := memCreditsUnbounded_split 8
              exact Entails.trans (by rw [h1]; exact Entails.rfl) (by sep_perm)
            exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hsp))))))) (by sep_perm))
          hf fun pc' => ?_
        refine pure_sepConj_elim_left fun hpc' => ?_
        refine Entails.trans ?_ (sepExists_intro _ (rb.writeReg64 rt val))
        refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_elim_left _ _))) ?_
        sep_perm)
      (hnoSvc := fun _ _ _ e he => by
        cases dit
        · simp only [ctRaw, nonDitTail, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> trivial
        · simp only [ctRaw, nonDitTail, ↓reduceIte, List.append_nil, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> trivial)
      (hnoStxr := fun _ _ _ p hp => by
        cases dit
        · simp only [ctRaw, nonDitTail, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
            reduceCtorEq] at hp
          injection hp with hp; subst hp
          refine ⟨hrx, fun inst' hf => ?_⟩
          rw [hfetch] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩
        · simp only [ctRaw, nonDitTail, ↓reduceIte, List.append_nil, List.mem_cons,
            List.not_mem_nil, or_false, reduceCtorEq] at hp
          injection hp with hp; subst hp
          refine ⟨hrx, fun inst' hf => ?_⟩
          rw [hfetch] at hf; injection hf with hi; subst hi; exact ⟨rfl, rfl⟩)
      (hfmov := fun ditPol hmod _ _ _ => by
        rcases hdit_or_classic with rfl | hc
        · refine ⟨by dsimp only [ctRaw, nonDitTail, ditValidAtFmov]; rw [hfetch]; rfl, fun p hp => ?_⟩
          simp only [ctRaw, nonDitTail, ↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false, reduceCtorEq] at hp
          cases hp
          refine ⟨hrx, ?_⟩
          simp [isBitwiseFmovStatic, hfetch, isBitwiseFmovInstr]
        · rw [hc] at hmod; cases hmod))
    (fun pc' vm' ct' dit' sf _ h_post _ ⟨hvm', ⟨hpc', hrb'⟩, hdit', hct', h_out, hd_or, hpost_eq, hR⟩ => by
      obtain ⟨_, _, _, hsub12, _⟩ := GroundHoldsAt.peel_ptsTo_full (by rwa [sepConj_emp])
      have hsub_chunk : h_chunk.Sub h_out := GroundHeap.sub_trans (gh_sub_union_left _ _) hsub12
      have hsub_post : ((rwGroundHeap base (pfx ++ (chunk8 ++ suf))).union h_prev).Sub h_post := by
        rw [hown_reassoc, hpost_eq]
        exact GroundHeap.sub_union hsub_chunk (GroundHeap.sub_refl h_rest) hd_or
      rw [hproj] at hct'
      exact ⟨(rwGroundHeap base (pfx ++ (chunk8 ++ suf))).union h_prev, hsub_post,
        hpc', hvm', hct', hdit', hrb', hd_own_prev, rfl⟩)

/-- Helper lifting `step_condBr_ct` into `AllocCtExec` under `DIT = true`. -/
private theorem allocCtExec_condBr_dit
    {model : LeakageModel} {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr h_own0 : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {inst : Instr}
    {vm : AllocVmPub} {ct : List Effect}
    {rb rb' : MachineRegs} {nextPc : BitVec 64} {taken : Bool}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? (testCodeBase + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (htaken : condBrTaken? inst rb = some taken)
    (hnstxr : isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by decide)
    (hnfmov : isNotBitwiseFmov inst = true := by decide)
    (hdit_nf : isNotMsrDitReg inst = true := by decide)
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    AllocCtExec model oracle s0 h_fr pc vm ct true
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = nextPc ∧ vm' = vm ∧ ct' = ct ++ [.pc pc, .branch taken] ∧ dit' = true ∧
        MachineRegs.ofState sf = rb' ∧ h_post = h_own0) := by
  intro pc
  have hstep := step_condBr_ct (onExit := fun _ _ => False) (dq := .full) (ct0 := [])
    halign hdec heval htaken
  rw [List.nil_append] at hstep
  have hfetch : fetchMemStatic s0.mem (testCodeBase + BitVec.ofNat 64 off) = some inst :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans hdec
  have hproj : projectTrace model [] [.pc (testCodeBase + BitVec.ofNat 64 off), .branch taken] =
      [.pc (testCodeBase + BitVec.ofNat 64 off), .branch taken] := by
    cases model <;> rfl
  have hres := allocCtExec_single_pure (model := model) horacle [] (h_fr := h_fr) (h_own0 := h_own0)
    (vm := vm) (ct := ct) hcode hoff halign hword hdec hnstxr hstep
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hp
      cases hp; rfl)
    (fun ditPol _ => by
      refine ⟨?_, ?_⟩
      · simp only [ditValidAtFmov, List.contains_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hfetch]
        cases inst with
        | sysReg isRead sysRegCode _ =>
          cases isRead
          · by_cases hcode_eq : sysRegCode = 0x5a15#15
            · subst hcode_eq; simp [isNotMsrDitReg] at hdit_nf
            · simp [hcode_eq]
          · rfl
        | _ => rfl
      · simp only [isBitwiseFmovStatic, hfetch, Option.elim, List.contains_nil]
        cases inst with
        | fmovGprVec sf ftype rmode opcode _ _ =>
          simpa [isBitwiseFmovInstr, isNotBitwiseFmov] using hnfmov
        | _ => rfl)
    hdiv hic
  rw [hproj] at hres
  exact hres

/-- Helper lifting `step_ret_anyDit_ct` into `AllocCtExec` (works for `.classicCt` under any
    `dit : Bool`, and for `.armFeatDit`/`.armFeatDitPlusFmov` under `dit = true`). -/
private theorem allocCtExec_ret_anyDit
    {model : LeakageModel} {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr h_own0 : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {vm : AllocVmPub} {ct : List Effect} {dit : Bool} {rb : MachineRegs}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some wordRet)
    (hdit_or_classic : dit = true ∨ model = .classicCt)
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    AllocCtExec model oracle s0 h_fr pc vm ct dit
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = rb.readReg64 .lr ∧ vm' = vm ∧ ct' = ct ++ [.pc pc] ∧ dit' = dit ∧
        MachineRegs.ofState sf = rb ∧ h_post = h_own0) := by
  intro pc
  have hstep := step_ret_anyDit_ct (onExit := fun _ _ => False) (dq := .full) (dit := dit)
    (ct0 := []) (rb := rb) halign dec_ret
  dsimp only [] at hstep
  rw [List.nil_append] at hstep
  have hfetch : fetchMemStatic s0.mem (testCodeBase + BitVec.ofNat 64 off) = some (.ret .lr) :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans dec_ret
  have hproj : projectTrace model []
      (.pc (testCodeBase + BitVec.ofNat 64 off) :: if dit then [] else [.nonDit [rb.readReg64 .lr]]) =
      [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
    rcases hdit_or_classic with rfl | rfl
    · cases model <;> rfl
    · cases dit <;> rfl
  have hres := allocCtExec_single_pure (model := model) horacle [] (h_fr := h_fr) (h_own0 := h_own0)
    (vm := vm) (ct := ct) hcode hoff halign hword dec_ret ⟨rfl, rfl⟩ hstep
    (fun e he => by
      cases dit <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he <;>
        (rcases he with rfl | rfl <;> trivial))
    (fun p hp => by
      cases dit <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false,
        reduceCtorEq] at hp <;>
        (cases hp; rfl))
    (fun ditPol hmod => by
      rcases hdit_or_classic with rfl | hc
      · refine ⟨by dsimp only [ditValidAtFmov]; rw [hfetch]; rfl, ?_⟩
        simp [isBitwiseFmovStatic, hfetch, isBitwiseFmovInstr]
      · rw [hc] at hmod; cases hmod)
    hdiv hic
  rw [hproj] at hres
  exact hres

/-- Helper lifting `step_bitwise_fmov_ct` into `AllocCtExec (.armFeatDitPlusFmov ditPol)`. -/
private theorem allocCtExec_fmov_plusFmov
    {ditPol : DitPolicy} {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr h_own0 : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32}
    {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : VReg}
    {vm : AllocVmPub} {ct : List Effect}
    {rb rb' : MachineRegs} {nextPc : BitVec 64} {vals : List (BitVec 64)}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some (.fmovGprVec sf ftype rmode opcode rn rd))
    (hbw : fmovGprVecIsBitwise sf ftype rmode opcode = true)
    (heval : evalPureInstr? (testCodeBase + BitVec.ofNat 64 off)
      (.fmovGprVec sf ftype rmode opcode rn rd) rb = some (nextPc, rb'))
    (hvals : ∀ s : State, MachineRegs.ofState s = rb →
      nonDitDataVals s (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s)
        (.fmovGprVec sf ftype rmode opcode rn rd) [] = vals)
    (hne : vals ≠ [])
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    AllocCtExec (.armFeatDitPlusFmov ditPol) oracle s0 h_fr pc vm ct true
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (fun pc' vm' ct' dit' stf h_post =>
        pc' = nextPc ∧ vm' = vm ∧ ct' = ct ++ [.pc pc] ∧ dit' = true ∧
        MachineRegs.ofState stf = rb' ∧ h_post = h_own0) := by
  intro pc
  have hstep := step_bitwise_fmov_ct (onExit := fun _ _ => False) (dq := .full) (ct0 := [])
    halign hdec hbw heval hvals hne
  rw [List.nil_append] at hstep
  have hfetch : fetchMemStatic s0.mem (testCodeBase + BitVec.ofNat 64 off) =
      some (.fmovGprVec sf ftype rmode opcode rn rd) :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans hdec
  have hproj : projectTrace (.armFeatDitPlusFmov ditPol) [testCodeBase + BitVec.ofNat 64 off]
      [.pc (testCodeBase + BitVec.ofNat 64 off), .nonDit vals] =
      [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
    simp [projectTrace, stripNonDitAfter]
  have hres := allocCtExec_single_pure (model := .armFeatDitPlusFmov ditPol) horacle
    [testCodeBase + BitVec.ofNat 64 off] (h_fr := h_fr) (h_own0 := h_own0) (vm := vm) (ct := ct)
    hcode hoff halign hword hdec
    ⟨rfl, by
      simp only [isFpsrWriteInstr]
      simp only [fmovGprVecIsBitwise, Bool.and_eq_true, Bool.or_eq_true] at hbw
      rcases hbw.1 with h | h <;> simp [bne, h]⟩ hstep
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hp
      cases hp; rfl)
    (fun _ _ => by
      refine ⟨by simp [ditValidAtFmov, hfetch], ?_⟩
      simp [isBitwiseFmovStatic, hfetch, isBitwiseFmovInstr, hbw])
    hdiv hic
  rw [hproj] at hres
  exact hres

/-- Helper lifting `step_mrs_nzcv_ct` into `AllocCtExec .classicCt` under arbitrary `dit : Bool`. -/
private theorem allocCtExec_mrs_nzcv_classic
    {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr h_own0 : GroundHeap} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {rt : Reg}
    {vm : AllocVmPub} {ct : List Effect} {dit : Bool} {rb : MachineRegs}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some (.sysReg true 0x5a10#15 rt))
    (hdiv : off % 4 = 0 := by decide)
    (hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    let nzcv : BitVec 64 := pstateBits rb.pstate <<< 28
    AllocCtExec .classicCt oracle s0 h_fr pc vm ct dit
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_own0)
      (fun pc' vm' ct' dit' stf h_post =>
        pc' = pc + 4#64 ∧ vm' = vm ∧ ct' = ct ++ [.pc pc] ∧ dit' = dit ∧
        MachineRegs.ofState stf = rb.writeReg64 rt nzcv ∧ h_post = h_own0) := by
  intro pc nzcv
  have hstep := step_mrs_nzcv_ct (onExit := fun _ _ => False) (dq := .full) (dit := dit)
    (ct0 := []) (rb := rb) halign hdec
  dsimp only [] at hstep
  rw [List.nil_append] at hstep
  have hproj : projectTrace .classicCt [] [.pc (testCodeBase + BitVec.ofNat 64 off), .nonDit [nzcv]] =
      [.pc (testCodeBase + BitVec.ofNat 64 off)] := rfl
  have hres := allocCtExec_single_pure (model := .classicCt) horacle [] (h_fr := h_fr) (h_own0 := h_own0)
    (vm := vm) (ct := ct) hcode hoff halign hword hdec ⟨rfl, rfl⟩ hstep
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hp
      cases hp; rfl)
    (fun _ h => by cases h)
    hdiv hic
  rw [hproj] at hres
  exact hres

/-- Helper: `rwGroundHeap base bs` satisfies the `step_munmap` coverage obligation whenever
    `bs.length = size`. -/
private theorem rwGroundHeap_munmap_cover (base : BitVec 64) (bs : List (BitVec 8))
    {size : Nat} (hlen : bs.length = size) :
    ∀ a, (a - base).toNat < size →
      (rwGroundHeap base bs).phys a ≠ none ∧ ∀ b, (rwGroundHeap base bs).phys a ≠ some (.ro b) := by
  intro a ha
  have hlt : (a - base).toNat < bs.length := hlen.symm ▸ ha
  simp only [rwGroundHeap, hlt, ↓reduceDIte]
  exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩

private theorem allPerm_of_pointwise {m : Memory} {f : Option Perm → Bool} {base : BitVec 64}
    {size : Nat} (hlen : size ≤ 2 ^ 64)
    (h : ∀ a, (a - base).toNat < size → f (m.perm a) = true) :
    m.allPerm f base size = true := by
  have haux : ∀ (off len : Nat), off + len ≤ size →
      m.allPerm f (base + BitVec.ofNat 64 off) len = true := by
    intro off len; induction len generalizing off with
    | zero => intro _; rfl
    | succ k ih =>
      intro hle
      simp only [Mem.allPerm, Bool.and_eq_true]
      have hsub : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
        have : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h1 := h (base + BitVec.ofNat 64 off) (by rw [hsub]; omega)
      have hadd : (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 1).symm
      exact ⟨h1, by rw [hadd]; exact ih (off + 1) (by omega)⟩
  simpa using haux 0 size (by omega)

private theorem allAnon_of_pointwise {m : Memory} {base : BitVec 64}
    {size : Nat} (hlen : size ≤ 2 ^ 64)
    (h : ∀ a, (a - base).toNat < size → m.isAnon a = true) :
    m.allAnon base size = true := by
  have haux : ∀ (off len : Nat), off + len ≤ size →
      m.allAnon (base + BitVec.ofNat 64 off) len = true := by
    intro off len; induction len generalizing off with
    | zero => intro _; rfl
    | succ k ih =>
      intro hle
      simp only [AsmCore.Mem.allAnon, Bool.and_eq_true]
      have hsub : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
        have : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h1 := h (base + BitVec.ofNat 64 off) (by rw [hsub]; omega)
      have hadd : (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 1).symm
      exact ⟨h1, by rw [hadd]; exact ih (off + 1) (by omega)⟩
  simpa using haux 0 size (by omega)

private theorem canMap_pointwise {m : Memory} {base : BitVec 64} {size : Nat}
    (hcm : m.canMap base size = true) :
    ∀ a, (a - base).toNat < size → m.perm a = none := by
  have haux : ∀ (addr : BitVec 64) (n : Nat), m.allPerm (fun p => !p.mapped) addr n = true →
      ∀ i, i < n → m.perm (addr + BitVec.ofNat 64 i) = none := by
    intro addr n; induction n generalizing addr with
    | zero => intro _ _ hi; omega
    | succ k ih =>
      intro hall i hi
      simp only [Mem.allPerm, Bool.and_eq_true] at hall
      cases i with
      | zero =>
        simp only [BitVec.add_zero]
        cases hp : m.perm addr with
        | none => rfl
        | some p => rw [hp] at hall; simp [Option.mapped] at hall
      | succ j =>
        have hadd : addr + BitVec.ofNat 64 (j + 1) = (addr + 1#64) + BitVec.ofNat 64 j := by
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact BitVec.ofNat_add j 1
        rw [hadd]; exact ih (addr + 1#64) hall.2 j (by omega)
  intro a ha
  have heq : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [← heq]
  exact haux base size hcm (a - base).toNat ha

private theorem afterMmapAnon_rw_props {vm : AllocVmPub} {base : BitVec 64} {size : Nat}
    (hvalid : ValidMmapAddr vm.toMem base size)
    (has : vm.rlimitAsExceeded size = false)
    (hdata : vm.rlimitDataExceeded size = false)
    (hphys : size ≤ vm.physMemAvail) :
    let vm' := vm.afterMmapAnon base size MMAP_PROT_RW
    vm'.toMem.allPerm (· == some Perm.rw) base size = true ∧
    vm'.toMem.allPerm (fun p => !p.frozen) base size = true ∧
    vm'.toMem.allAnon base size = true ∧
    vm'.rlimits = vm.rlimits ∧
    vm'.physMemAvail = vm.physMemAvail - size := by
  intro vm'
  have hsz64 : size ≤ 2 ^ 64 := by
    have h1 := hvalid.2.2.2.2.1
    have h2 : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hpos : 0 < size := hvalid.1
  have hexec : AsmCore.execMmapAt vm.toMem vm.toOs base size MMAP_PROT_RW =
      .retVal (vm.toMem.mapZero base size)
        (((vm.toOs.setPhysMemAvail (vm.physMemAvail - size)).setVmAccounting
          (vm.totalVm + size) (vm.dataVm + size)).clearStackRange base size) base := by
    unfold AsmCore.execMmapAt
    have has' : vm.toOs.rlimitAsExceeded size = false := has
    have hdata' : vm.toOs.rlimitDataExceeded size = false := hdata
    have hphys' : size ≤ vm.toOs.physMemAvail := hphys
    simp only [show (MMAP_PROT_RW == AsmCore.MMAP_PROT_NONE) = false by decide,
      show (MMAP_PROT_RW == AsmCore.MMAP_PROT_READ) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_zero, hpos, decide_true, Bool.true_and,
      has', hdata', Bool.or_self, hphys', Bool.not_true]
    rfl
  have hvm'_eq : vm' = AllocVmPub.ofMemOs (vm.toMem.mapZero base size)
      (((vm.toOs.setPhysMemAvail (vm.physMemAvail - size)).setVmAccounting
        (vm.totalVm + size) (vm.dataVm + size)).clearStackRange base size) := by
    dsimp only [vm', AllocVmPub.afterMmapAnon]; rw [hexec]; rfl
  have hpt : ∀ a, (a - base).toNat < size →
      vm'.toMem.perm a = some Perm.rw ∧ vm'.toMem.isAnon a = true := by
    intro a ha
    have hnone : vm.toMem.perm a = none := canMap_pointwise hvalid.2.2.2.2.2 a ha
    have hcell : (vm.toMem.mapZero base size).cells a =
        some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
      simp only [Mem.mapZero, ha, hnone, Option.mapped, Option.isSome_none, Bool.not_false,
        decide_true, Bool.and_true, ↓reduceIte]
    have hp : vm'.perm a = some Perm.rw := by
      rw [hvm'_eq]; simp only [AllocVmPub.ofMemOs, Mem.perm, hcell]
    have ha' : vm'.isAnon a = true := by
      rw [hvm'_eq]; simp only [AllocVmPub.ofMemOs, AsmCore.Mem.isAnon, hcell]; rfl
    refine ⟨by rw [vm'.toMem_perm, hp], ?_⟩
    simp only [AllocVmPub.toMem, AsmCore.Mem.isAnon, hp, ha']
  refine ⟨allPerm_of_pointwise hsz64 (fun a ha => by rw [(hpt a ha).1]; rfl),
    allPerm_of_pointwise hsz64 (fun a ha => by rw [(hpt a ha).1]; rfl),
    allAnon_of_pointwise hsz64 (fun a ha => (hpt a ha).2),
    by rw [hvm'_eq]; rfl, by rw [hvm'_eq]; rfl⟩

private theorem afterMmapAnon_4k_props {s0 : State} {vm0 : AllocVmPub} {base : BitVec 64}
    (hinv : allocEntryInv s0) (hvm0 : AllocVmPub.ofState s0 = vm0)
    (hvalid : ValidMmapAddr vm0.toMem base 4096) :
    let vm' := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
    vm'.toMem.allPerm (· == some Perm.rw) base 4096 = true ∧
    vm'.toMem.allPerm (fun p => !p.frozen) base 4096 = true ∧
    vm'.toMem.allAnon base 4096 = true ∧
    vm'.rlimits = vm0.rlimits ∧
    vm'.physMemAvail = vm0.physMemAvail - 4096 := by
  have hready := allocEntryInv_mmapReady hinv hvm0
  exact afterMmapAnon_rw_props hvalid hready.2.2.2.1 (hready.2.2.2.2.1 rfl).1 (hready.2.2.2.2.1 rfl).2

private theorem afterMremapMove_notFrozen {vm : AllocVmPub}
    {oldBase newBase : BitVec 64} {oldAligned newAligned : Nat}
    (hvalid : ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) newBase newAligned) :
    (vm.afterMremapMove oldBase oldAligned newBase newAligned).toMem.allPerm
      (fun p => !p.frozen) newBase newAligned = true := by
  have hsz64 : newAligned ≤ 2 ^ 64 := by
    have h1 := hvalid.2.2.2.2.1
    have h2 : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  refine allPerm_of_pointwise hsz64 fun a ha => ?_
  have hunm : (vm.toMem.unmapNonFrozen oldBase oldAligned).perm a = none :=
    canMap_pointwise hvalid.2.2.2.2.2 a ha
  have hnf : (vm.toMem.perm a).frozen = false := by
    cases hfr : (vm.toMem.perm a).frozen with
    | false => rfl
    | true =>
      have hcell_unm : (vm.toMem.unmapNonFrozen oldBase oldAligned).cells a = vm.toMem.cells a := by
        dsimp only [Mem.unmapNonFrozen]
        simp only [hfr, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hp_eq : vm.toMem.perm a = none := by
        simpa only [Mem.perm, hcell_unm] using hunm
      rw [hp_eq] at hfr; cases hfr
  have hcell : (vm.toMem.remapRw oldBase oldAligned newBase newAligned).perm a = some Perm.rw := by
    have hcell_eq : (vm.toMem.remapRw oldBase oldAligned newBase newAligned).cells a =
        some (some (Perm.rw,
          if (a - newBase).toNat < oldAligned then
            { lazyFree := vm.toMem.isLazyFree (oldBase + BitVec.ofNat 64 (a - newBase).toNat),
              anon := vm.toMem.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat) }
          else {}),
          if (a - newBase).toNat < oldAligned then
            vm.toMem.read8 (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
          else 0#8) := by
      dsimp only [Mem.remapRw]
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, ha]
    simp only [Mem.perm, hcell_eq]
  rw [AllocVmPub.toMem_perm]
  change !((vm.toMem.remapRw oldBase oldAligned newBase newAligned).perm a).frozen = true
  rw [hcell]; rfl

private theorem mremapMaymoveReady_4k_to_8k {s0 : State} {vm0 : AllocVmPub} {base : BitVec 64}
    (hinv : allocEntryInv s0) (hvm0 : AllocVmPub.ofState s0 = vm0)
    (hvalid : ValidMmapAddr vm0.toMem base 4096) :
    MremapMaymoveReady (vm0.afterMmapAnon base 4096 MMAP_PROT_RW) base 4096#64 8192#64 := by
  obtain ⟨hrw, _, hanon, hrl_eq, hphys_eq⟩ := afterMmapAnon_4k_props hinv hvm0 hvalid
  have hrl0 : vm0.rlimits = {} := by
    have hr := hinv.1.2.2.1
    have hreq : vm0.rlimits = s0.os.rlimits := by rw [← hvm0]; rfl
    rw [hreq]
    cases h : s0.os.rlimits with
    | mk a d f => rw [h] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl
  have hphys0 : 16384 ≤ vm0.physMemAvail := by
    have hp : vm0.physMemAvail = s0.os.physMemAvail := by rw [← hvm0]; rfl
    have := hinv.2.1; omega
  have hrl1 : (vm0.afterMmapAnon base 4096 MMAP_PROT_RW).rlimits = {} := hrl_eq.trans hrl0
  refine ⟨hvalid.2.2.2.1, by decide, by decide, by decide, by decide, hvalid.2.2.2.2.1,
    hrw, hanon, fun _ => ⟨?_, fun _ => ?_⟩, ?_⟩
  · unfold AllocVmPub.rlimitAsExceeded AllocVmPub.toOs LinuxOsState.rlimitAsExceeded
    rw [hrl1]
  · unfold AllocVmPub.rlimitDataExceeded AllocVmPub.toOs LinuxOsState.rlimitDataExceeded
    rw [hrl1]
  · change 8192 ≤ (vm0.afterMmapAnon base 4096 MMAP_PROT_RW).physMemAvail + 4096
    omega

private theorem ccPreserved_of_regs_eq {s0 sf : State}
    (hsp : (MachineRegs.ofState sf).sp = (MachineRegs.ofState s0).sp)
    (hx19 : (MachineRegs.ofState sf).x19 = (MachineRegs.ofState s0).x19)
    (hx20 : (MachineRegs.ofState sf).x20 = (MachineRegs.ofState s0).x20)
    (hx21 : (MachineRegs.ofState sf).x21 = (MachineRegs.ofState s0).x21)
    (hx22 : (MachineRegs.ofState sf).x22 = (MachineRegs.ofState s0).x22)
    (hx23 : (MachineRegs.ofState sf).x23 = (MachineRegs.ofState s0).x23)
    (hx24 : (MachineRegs.ofState sf).x24 = (MachineRegs.ofState s0).x24)
    (hx25 : (MachineRegs.ofState sf).x25 = (MachineRegs.ofState s0).x25)
    (hx26 : (MachineRegs.ofState sf).x26 = (MachineRegs.ofState s0).x26)
    (hx27 : (MachineRegs.ofState sf).x27 = (MachineRegs.ofState s0).x27)
    (hx28 : (MachineRegs.ofState sf).x28 = (MachineRegs.ofState s0).x28)
    (hx29 : (MachineRegs.ofState sf).x29 = (MachineRegs.ofState s0).x29)
    (hv8 : (MachineRegs.ofState sf).readVReg64 8#5 = (MachineRegs.ofState s0).readVReg64 8#5)
    (hv9 : (MachineRegs.ofState sf).readVReg64 9#5 = (MachineRegs.ofState s0).readVReg64 9#5)
    (hv10 : (MachineRegs.ofState sf).readVReg64 10#5 = (MachineRegs.ofState s0).readVReg64 10#5)
    (hv11 : (MachineRegs.ofState sf).readVReg64 11#5 = (MachineRegs.ofState s0).readVReg64 11#5)
    (hv12 : (MachineRegs.ofState sf).readVReg64 12#5 = (MachineRegs.ofState s0).readVReg64 12#5)
    (hv13 : (MachineRegs.ofState sf).readVReg64 13#5 = (MachineRegs.ofState s0).readVReg64 13#5)
    (hv14 : (MachineRegs.ofState sf).readVReg64 14#5 = (MachineRegs.ofState s0).readVReg64 14#5)
    (hv15 : (MachineRegs.ofState sf).readVReg64 15#5 = (MachineRegs.ofState s0).readVReg64 15#5)
    (hfpcr : sf.fpcr = s0.fpcr) :
    Specs.Dsl.CallingConventionPreserved s0 sf := by
  refine ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, ?_, hfpcr⟩
  simp only [Specs.Dsl.calleeSavedVRegs]
  change ((MachineRegs.ofState sf).readVReg64 8#5, (MachineRegs.ofState sf).readVReg64 9#5,
    (MachineRegs.ofState sf).readVReg64 10#5, (MachineRegs.ofState sf).readVReg64 11#5,
    (MachineRegs.ofState sf).readVReg64 12#5, (MachineRegs.ofState sf).readVReg64 13#5,
    (MachineRegs.ofState sf).readVReg64 14#5, (MachineRegs.ofState sf).readVReg64 15#5) =
    ((MachineRegs.ofState s0).readVReg64 8#5, (MachineRegs.ofState s0).readVReg64 9#5,
    (MachineRegs.ofState s0).readVReg64 10#5, (MachineRegs.ofState s0).readVReg64 11#5,
    (MachineRegs.ofState s0).readVReg64 12#5, (MachineRegs.ofState s0).readVReg64 13#5,
    (MachineRegs.ofState s0).readVReg64 14#5, (MachineRegs.ofState s0).readVReg64 15#5)
  rw [hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]

private theorem word64OfBytesLE_zero8 : AsmCore.word64OfBytesLE (List.replicate 8 0#8) 0 = 0#64 := by
  decide

/-! ## 2. Positive Test 1: `.armFeatDit .callerEnabled` + `.linuxAlloc` (Non-Fixed `mmap` + Moving `mremap`) -/

private def mmapMremapWords : List (BitVec 32) :=
  [ wordMovX10X0, wordMovX11X1,
    wordMovzX0_0, wordMovzX1_4096, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222,
    svc0InstrWord,
    wordMovX12X0, wordEorX13X10X11, wordStrX13X12_0,
    wordMovX0X12, wordMovzX1_4096, wordMovzX2_8192, wordMovzX3_1, wordMovzX8_216,
    svc0InstrWord,
    wordTbnzX0_63_44,
    -- Move-success branch (off 76..112):
    wordMovX12X0, wordLdrX14X12_0, wordLdrX15X12_4096, wordEorX14X14X15,
    wordMovX0X12, wordMovzX1_8192, wordMovzX8_215, svc0InstrWord,
    wordMovX0X14, wordRet,
    -- Refusal fallback branch (off 116..140):
    wordLdrX14X12_0, wordMovX0X12, wordMovzX1_4096, wordMovzX8_215, svc0InstrWord,
    wordMovX0X14, wordRet ]

private abbrev mmapMremapBytes : List (BitVec 8) := codeWords mmapMremapWords

/-- Exact public CT trace of `mmapMremapBytes` under `EnvModel.linuxAlloc`, computed solely from
    `(oracle, envPub)` (never depending on secret `X1`). -/
private def mmapMremapTrace (oracle : AllocOracle) (envPub : LinuxVmPub) : List Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  let ct1 : List Effect := ct0 ++
    [ .pc (testCodeBase + 32#64),
      .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
      .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
      .pc (testCodeBase + 44#64), .memWrite base 8,
      .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64),
      .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64) ]
  let ret := allocMremapRet oracle vm1 ct1 base 4096#64 8192#64
  let ct2 : List Effect := ct1 ++
    [ .pc (testCodeBase + 68#64),
      .svcObs SYS_MREMAP [base, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, ret] ]
  if ret.getLsbD 63 then
    ct2 ++
      [ .pc (testCodeBase + 72#64), .branch true,
        .pc (testCodeBase + 116#64), .memRead base 8,
        .pc (testCodeBase + 120#64), .pc (testCodeBase + 124#64), .pc (testCodeBase + 128#64),
        .pc (testCodeBase + 132#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64],
        .pc (testCodeBase + 136#64), .pc (testCodeBase + 140#64) ]
  else
    ct2 ++
      [ .pc (testCodeBase + 72#64), .branch false,
        .pc (testCodeBase + 76#64),
        .pc (testCodeBase + 80#64), .memRead ret 8,
        .pc (testCodeBase + 84#64), .memRead (ret + 4096#64) 8,
        .pc (testCodeBase + 88#64),
        .pc (testCodeBase + 92#64), .pc (testCodeBase + 96#64), .pc (testCodeBase + 100#64),
        .pc (testCodeBase + 104#64), .svcObs SYS_MUNMAP [ret, 8192#64, 0#64],
        .pc (testCodeBase + 108#64), .pc (testCodeBase + 112#64) ]

/-- Positive Test 1: An allocating ARM64 subroutine exercising non-fixed anonymous `SYS_mmap`,
    secret store, moving `SYS_mremap(MREMAP_MAYMOVE)`, public branch on oracle refusal vs move,
    reads from both the moved page (`+0`) and grown zero page (`+4096`), and `SYS_munmap` satisfies
    full `ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc` (with `TotalOnSecrets`). -/
theorem mmapMremap_computesCt :
    ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase mmapMremapBytes) testCodeBase
      (fun p s => p ^^^ s) regPairEnc .sysv allocEntryInv := by
  refine computesCt_linuxAlloc_of_allocCtExec (.armFeatDit .callerEnabled)
    (CodeBytesLoaded testCodeBase mmapMremapBytes) testCodeBase
    (fun p s => p ^^^ s) regPairEnc .sysv
    (fun _ => allocEntryInv_wf)
    (regPairEnc_total_linuxAlloc (by decide))
    (fun oracle _ envPub _ _ => mmapMremapTrace oracle envPub)
    (fun _ _ _ _ _ => true)
    (fun _ _ _ _ _ => rfl)
    ?_
  intro oracle horacle cenv envPub _ p _ s R s0 h_pre h_fr hentry hpub hpre_dsl _ _ _
  have hdit0 : cenv.dit = true := by
    have h1 := hentry.2.2.1.1; have h2 := congrArg CallEnv.dit hentry.2.1
    rw [← h2]; exact h1
  rw [hdit0]
  have hcode : CodeBytesLoaded testCodeBase mmapMremapBytes s0.mem := hentry.2.2.2.2.1
  have hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase mmapMremapBytes) s0.icache := hentry.2.2.2.2.2
  have hinv0 : allocEntryInv s0 := hentry.2.2.2.1
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hlr0 : (MachineRegs.ofState s0).readReg64 .lr = cenv.lr := by
    rw [MachineRegs.readReg64_ofState]; exact congrArg CallEnv.lr hentry.2.1
  let rb0 := MachineRegs.ofState s0
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hvm0 : AllocVmPub.ofState s0 = vm0 := by
    rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
  have hrb0_x0 : rb0.x0 = p := hx0
  have hrb0_x1 : rb0.x1 = s := hx1
  -- Register states across the prefix before `SYS_mmap`:
  let rb1 := { rb0 with x10 := p }
  let rb2 := { rb1 with x11 := s }
  let rb3 := { rb2 with x0 := 0#64 }
  let rb4 := { rb3 with x1 := 4096#64 }
  let rb5 := { rb4 with x2 := MMAP_PROT_RW }
  let rb6 := { rb5 with x3 := MMAP_FLAGS_PRIVATE_ANON }
  let rb7 := { rb6 with x5 := 0#64 }
  let rb8 := { rb7 with x8 := SYS_MMAP }
  let h0 : GroundHeap := toGroundHeap Specs.Dsl.Heap.empty
  -- Steps 0..7: pure prefix before `SYS_mmap`
  have s0_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0) (ct := [])
    (rb := rb0) (rb' := rb1) (nextPc := testCodeBase + 4#64) (off := 0)
    hcode (by decide) (by decide) (by decide) dec_movX10X0
    (by rw [evalPure_mov_reg]; change some (_, rb0.writeReg64 .x10 rb0.x0) = _; rw [hrb0_x0]; rfl)
  have s1_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64)])
    (rb := rb1) (rb' := rb2) (nextPc := testCodeBase + 8#64) (off := 4)
    hcode (by decide) (by decide) (by decide) dec_movX11X1
    (by rw [evalPure_mov_reg]; change some (_, rb1.writeReg64 .x11 rb0.x1) = _; rw [hrb0_x1]; rfl)
  have s2_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64)])
    (rb := rb2) (rb' := rb3) (nextPc := testCodeBase + 12#64) (off := 8)
    hcode (by decide) (by decide) (by decide) dec_movzX0_0
    (by rw [evalPure_movz]; rfl)
  have s3_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)])
    (rb := rb3) (rb' := rb4) (nextPc := testCodeBase + 16#64) (off := 12)
    hcode (by decide) (by decide) (by decide) dec_movzX1_4096
    (by rw [evalPure_movz]; rfl)
  have s4_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64)])
    (rb := rb4) (rb' := rb5) (nextPc := testCodeBase + 20#64) (off := 16)
    hcode (by decide) (by decide) (by decide) dec_movzX2_3
    (by rw [evalPure_movz]; rfl)
  have s5_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
    (rb := rb5) (rb' := rb6) (nextPc := testCodeBase + 24#64) (off := 20)
    hcode (by decide) (by decide) (by decide) dec_movzX3_22
    (by rw [evalPure_movz]; rfl)
  have s6_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64)])
    (rb := rb6) (rb' := rb7) (nextPc := testCodeBase + 28#64) (off := 24)
    hcode (by decide) (by decide) (by decide) dec_movzX5_0
    (by rw [evalPure_movz]; rfl)
  have s7_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64)])
    (rb := rb7) (rb' := rb8) (nextPc := testCodeBase + 32#64) (off := 28)
    hcode (by decide) (by decide) (by decide) dec_movzX8_222
    (by rw [evalPure_movz]; rfl)
  -- Step 8: non-fixed `SYS_mmap(0, 4096, RW, PRIVATE|ANON, 0)`
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  have s8_exec := AllocCtExec.step_mmap_anon_rw (.armFeatDit .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 32#64) (vm := vm0) (ct := ct0)
    (dit := true) (rb := rb8) (h_prev := GroundHeap.empty)
    ⟨codeBytesLoaded_isRxWord hcode (by decide),
      (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
    (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
    rfl rfl rfl (allocEntryInv_mmapReady hinv0 hvm0)
  rw [show AsmCore.pageAlignUp rb8.x1.toNat = 4096 from pageAlignUp_4096] at s8_exec
  -- Compose steps 0..8 and then continue from the fresh `base` and preserved `h_prev`!
  refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst], hh⟩)
    (s0_exec.bind_fixed (s1_exec.bind_fixed (s2_exec.bind_fixed (s3_exec.bind_fixed
    (s4_exec.bind_fixed (s5_exec.bind_fixed (s6_exec.bind_fixed (s7_exec.bind_fixed
    (s8_exec.bind_state fun pc8 vm8 ct8 dit8 st8 h8 ⟨hpc8, hvm8, hct8, hdit8, hvalid_base, hrb8, hd_bp, hh8⟩ => by
      let h_prev := GroundHeap.empty
      subst hpc8; subst hvm8; subst hct8; subst hdit8
      let rb9 := { rb8 with x0 := base }
      let rb10 := { rb9 with x12 := base }
      let rb11 := { rb10 with x13 := p ^^^ s }
      let zero8 := List.replicate 8 (0#8 : BitVec 8)
      let zeroTail := List.replicate 4088 (0#8 : BitVec 8)
      have hrep4096 : List.replicate 4096 (0#8 : BitVec 8) = zero8 ++ zeroTail :=
        replicate_add_eq 8 4088 0#8
      let sec8 := leBytes64 (p ^^^ s)
      let page1 : List (BitVec 8) := sec8 ++ zeroTail
      let ct_a := ct0 ++
        [ .pc (testCodeBase + 32#64),
          .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base] ]
      -- Steps 9..11: `MOV X12, X0; EOR X13, X10, X11; STR X13, [X12, #0]`
      have s9_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h8) (vm := vm1) (ct := ct_a)
        (rb := rb9) (rb' := rb10) (nextPc := testCodeBase + 40#64) (off := 36)
        hcode (by decide) (by decide) (by decide) dec_movX12X0
        (by rw [evalPure_mov_reg]; rfl)
      have s10_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h8) (vm := vm1)
        (ct := ct_a ++ [.pc (testCodeBase + 36#64)])
        (rb := rb10) (rb' := rb11) (nextPc := testCodeBase + 44#64) (off := 40)
        hcode (by decide) (by decide) (by decide) dec_eorX13X10X11
        (by rw [evalPure_eor_reg]; rfl)
      have s11_exec := allocCtExec_str64_head (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (vm := vm1)
        (ct := ct_a ++ [.pc (testCodeBase + 36#64)] ++ [.pc (testCodeBase + 40#64)])
        (rb := rb11) (base := base) (old8 := zero8) (tail := zeroTail) (h_prev := h_prev) (off := 44)
        hcode (by decide) (by decide) (by decide) dec_strX13X12_0 (by decide) rfl
        List.length_replicate (by simp only [zeroTail, List.length_replicate]; decide)
        (by rw [← hrep4096]; exact hd_bp)
      -- Steps 12..16: setup `SYS_mremap(base, 4096, 8192, MREMAP_MAYMOVE)`
      let rb12 := { rb11 with x0 := base }
      let rb13 := { rb12 with x1 := 4096#64 }
      let rb14 := { rb13 with x2 := 8192#64 }
      let rb15 := { rb14 with x3 := MREMAP_MAYMOVE }
      let rb16 := { rb15 with x8 := SYS_MREMAP }
      let h_pg1 := (rwGroundHeap base page1).union h_prev
      let ct_b := ct_a ++ [.pc (testCodeBase + 36#64)] ++ [.pc (testCodeBase + 40#64)] ++
        [.pc (testCodeBase + 44#64), .memWrite base 8]
      have s12_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_pg1) (vm := vm1) (ct := ct_b)
        (rb := rb11) (rb' := rb12) (nextPc := testCodeBase + 52#64) (off := 48)
        hcode (by decide) (by decide) (by decide) dec_movX0X12
        (by rw [evalPure_mov_reg]; rfl)
      have s13_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_pg1) (vm := vm1)
        (ct := ct_b ++ [.pc (testCodeBase + 48#64)])
        (rb := rb12) (rb' := rb13) (nextPc := testCodeBase + 56#64) (off := 52)
        hcode (by decide) (by decide) (by decide) dec_movzX1_4096
        (by rw [evalPure_movz]; rfl)
      have s14_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_pg1) (vm := vm1)
        (ct := ct_b ++ [.pc (testCodeBase + 48#64)] ++ [.pc (testCodeBase + 52#64)])
        (rb := rb13) (rb' := rb14) (nextPc := testCodeBase + 60#64) (off := 56)
        hcode (by decide) (by decide) (by decide) dec_movzX2_8192
        (by rw [evalPure_movz]; rfl)
      have s15_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_pg1) (vm := vm1)
        (ct := ct_b ++ [.pc (testCodeBase + 48#64)] ++ [.pc (testCodeBase + 52#64)] ++
          [.pc (testCodeBase + 56#64)])
        (rb := rb14) (rb' := rb15) (nextPc := testCodeBase + 64#64) (off := 60)
        hcode (by decide) (by decide) (by decide) dec_movzX3_1
        (by rw [evalPure_movz]; rfl)
      have s16_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_pg1) (vm := vm1)
        (ct := ct_b ++ [.pc (testCodeBase + 48#64)] ++ [.pc (testCodeBase + 52#64)] ++
          [.pc (testCodeBase + 56#64)] ++ [.pc (testCodeBase + 60#64)])
        (rb := rb15) (rb' := rb16) (nextPc := testCodeBase + 68#64) (off := 64)
        hcode (by decide) (by decide) (by decide) dec_movzX8_216
        (by rw [evalPure_movz]; rfl)
      -- Step 17: moving `SYS_mremap(base, 4096, 8192, MREMAP_MAYMOVE)`
      let ct1 : List Effect := ct_b ++ [.pc (testCodeBase + 48#64)] ++ [.pc (testCodeBase + 52#64)] ++
        [.pc (testCodeBase + 56#64)] ++ [.pc (testCodeBase + 60#64)] ++ [.pc (testCodeBase + 64#64)]
      have hct1_eq : ct1 = ct0 ++
          [ .pc (testCodeBase + 32#64),
            .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
            .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
            .pc (testCodeBase + 44#64), .memWrite base 8,
            .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64),
            .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64) ] := by
        simp only [ct1, ct_b, ct_a, List.append_assoc, List.cons_append, List.nil_append]
      have hpage1_len : page1.length = 4096 := by
        simp only [page1, List.length_append, sec8, leBytes64, List.length_cons, List.length_nil,
          zeroTail, List.length_replicate]
      have s17_exec := AllocCtExec.step_mremap_maymove (.armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 68#64) (vm := vm1) (ct := ct1)
        (dit := true) (rb := rb16) (oldBs := page1) (h_rest := h_prev)
        ⟨codeBytesLoaded_isRxWord hcode (by decide),
          (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
        (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
        rfl rfl (hpage1_len.trans pageAlignUp_4096.symm) (mremapMaymoveReady_4k_to_8k hinv0 hvm0 hvalid_base)
      rw [show AsmCore.pageAlignUp rb16.x1.toNat = 4096 from pageAlignUp_4096,
        show AsmCore.pageAlignUp rb16.x2.toNat = 8192 from pageAlignUp_8192] at s17_exec
      refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb8, hh⟩)
        (s9_exec.bind_fixed
        (allocCtExec_seq s10_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, by rw [hh, hh8, hrep4096]⟩)
        (s11_exec.bind_state fun pc11 vm11 ct11 dit11 st11 h11 ⟨hpc11, hvm11, hct11, hdit11, hrb11, hd11, hh11⟩ => by
          subst hpc11; subst hvm11; subst hct11; subst hdit11
          refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb11, by rw [hh]; exact hh11⟩)
            (s12_exec.bind_fixed (s13_exec.bind_fixed (s14_exec.bind_fixed (s15_exec.bind_fixed
            (allocCtExec_seq s16_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, hd11, hh⟩)
            (s17_exec.bind_state fun pc17 vm17 ct17 dit17 st17 h17 ⟨hpc17, hct17, hdit17, hrb17, hcases⟩ => by
              subst hpc17; subst hct17; subst hdit17
              let ret := allocMremapRet oracle vm1 ct1 base 4096#64 8192#64
              let rb17 := { rb16 with x0 := ret }
              let ct2 := ct1 ++ [.pc (testCodeBase + 68#64),
                .svcObs SYS_MREMAP [base, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, ret]]
              rcases hcases with ⟨hvalid_ret, hvm17, hd_new_prev, hh17⟩ | ⟨hrefuse, hvm17, hh17⟩
              · -- Branch A: Moving `mremap` SUCCEEDED (`ret` is valid user VA `< 2^48`, bit 63 = false)
                subst hvm17
                have hbit63 : ret.getLsbD 63 = false := by
                  have hlt : ret.toNat < 2 ^ 63 := by
                    have h1 : ret.toNat + 8192 ≤ USER_VA_LIMIT := hvalid_ret.2.2.2.2.1
                    have h2 : USER_VA_LIMIT < 2 ^ 63 := by decide
                    omega
                  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
                  exact Nat.testBit_lt_two_pow hlt
                let newBs := page1.take 8192 ++ List.replicate (8192 - 4096) (0#8 : BitVec 8)
                have hnewBs_eq1 : newBs = [] ++ (sec8 ++ (zeroTail ++ List.replicate 4096 0#8)) := by
                  have htake : page1.take 8192 = page1 := List.take_of_length_le (by omega)
                  dsimp only [newBs]
                  rw [htake]
                  simp only [page1, List.nil_append, List.append_assoc]
                have hnewBs_eq2 : newBs = page1 ++ (zero8 ++ zeroTail) := by
                  have htake : page1.take 8192 = page1 := List.take_of_length_le (by omega)
                  dsimp only [newBs]
                  rw [htake]
                  change page1 ++ List.replicate 4096 0#8 = page1 ++ (zero8 ++ zeroTail)
                  rw [hrep4096]
                have hnewBs_len : newBs.length = 8192 := by
                  have htake : page1.take 8192 = page1 := List.take_of_length_le (by omega)
                  simp only [newBs, List.length_append, htake, hpage1_len, List.length_replicate]
                let vm2 := vm1.afterMremapMove base 4096 ret 8192
                have s18_exec := allocCtExec_condBr_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm2) (ct := ct2)
                  (rb := rb17) (rb' := rb17) (nextPc := testCodeBase + 76#64) (taken := false) (off := 72)
                  hcode (by decide) (by decide) (by decide) dec_tbnzX0_63_44
                  (by rw [evalPure_tbnz]; change some (if ret.getLsbD 63 then _ else _, _) = _; rw [hbit63]; rfl)
                  (by change some (ret.getLsbD 63 == true) = some false; rw [hbit63]; rfl)
                let rb19 := { rb17 with x12 := ret }
                let rb20 := { rb19 with x14 := p ^^^ s }
                let rb21 := { rb20 with x15 := 0#64 }
                let rb22 := { rb21 with x14 := p ^^^ s }
                let rb23 := { rb22 with x0 := ret }
                let rb24 := { rb23 with x1 := 8192#64 }
                let rb25 := { rb24 with x8 := SYS_MUNMAP }
                let rb26 := { rb25 with x0 := 0#64 }
                let rb27 := { rb26 with x0 := p ^^^ s }
                have s19_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm2)
                  (ct := ct2 ++ [.pc (testCodeBase + 72#64), .branch false])
                  (rb := rb17) (rb' := rb19) (nextPc := testCodeBase + 80#64) (off := 76)
                  hcode (by decide) (by decide) (by decide) dec_movX12X0
                  (by rw [evalPure_mov_reg]; rfl)
                have s20_exec := allocCtExec_ldr64_slice (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (vm := vm2)
                  (ct := ct2 ++ [.pc (testCodeBase + 72#64), .branch false] ++ [.pc (testCodeBase + 76#64)])
                  (dit := true) (rb := rb19) (base := ret)
                  (pfx := []) (chunk8 := sec8) (suf := zeroTail ++ List.replicate 4096 0#8)
                  (h_prev := h_prev) (off := 80)
                  hcode (by decide) (by decide) (by decide) dec_ldrX14X12_0 (by decide) rfl
                  rfl (by simp only [sec8, leBytes64, List.length_cons, List.length_nil])
                  (by simp only [List.length_nil, List.length_append, zeroTail, List.length_replicate]; decide)
                  (Or.inl rfl) (by rw [← hnewBs_eq1]; exact hd_new_prev)
                have hrb20_eq : rb19.writeReg64 .x14 (AsmCore.word64OfBytesLE sec8 0) = rb20 := by
                  change { rb19 with x14 := AsmCore.word64OfBytesLE sec8 0 } = rb20
                  rw [AtomSep.word64OfBytesLE_leBytes64]
                have s21_exec := allocCtExec_ldr64_slice (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (vm := vm2)
                  (ct := ct2 ++ [.pc (testCodeBase + 72#64), .branch false] ++ [.pc (testCodeBase + 76#64)] ++
                    [.pc (testCodeBase + 80#64), .memRead (ret + 0#64) 8])
                  (dit := true) (rb := rb20) (base := ret)
                  (pfx := page1) (chunk8 := zero8) (suf := zeroTail)
                  (h_prev := h_prev) (off := 84)
                  hcode (by decide) (by decide) (by decide) dec_ldrX15X12_4096 (by decide) rfl
                  hpage1_len List.length_replicate
                  (by simp only [hpage1_len, zeroTail, List.length_replicate]; decide)
                  (Or.inl rfl) (by rw [← hnewBs_eq2]; exact hd_new_prev)
                have hrb21_eq : rb20.writeReg64 .x15 (AsmCore.word64OfBytesLE zero8 0) = rb21 := by
                  change { rb20 with x15 := AsmCore.word64OfBytesLE zero8 0 } = rb21
                  rw [word64OfBytesLE_zero8]
                have s22_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm2)
                  (ct := ct2 ++ [.pc (testCodeBase + 72#64), .branch false] ++ [.pc (testCodeBase + 76#64)] ++
                    [.pc (testCodeBase + 80#64), .memRead (ret + 0#64) 8] ++
                    [.pc (testCodeBase + 84#64), .memRead (ret + 4096#64) 8])
                  (rb := rb21) (rb' := rb22) (nextPc := testCodeBase + 92#64) (off := 88)
                  hcode (by decide) (by decide) (by decide) dec_eorX14X14X15
                  (by rw [evalPure_eor_reg]; change some (_, { rb21 with x14 := (p ^^^ s) ^^^ 0#64 }) = _; rw [BitVec.xor_zero]; rfl)
                let ct_m1 := ct2 ++ [.pc (testCodeBase + 72#64), .branch false] ++ [.pc (testCodeBase + 76#64)] ++
                  [.pc (testCodeBase + 80#64), .memRead (ret + 0#64) 8] ++
                  [.pc (testCodeBase + 84#64), .memRead (ret + 4096#64) 8] ++
                  [.pc (testCodeBase + 88#64)]
                have s23_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm2) (ct := ct_m1)
                  (rb := rb22) (rb' := rb23) (nextPc := testCodeBase + 96#64) (off := 92)
                  hcode (by decide) (by decide) (by decide) dec_movX0X12
                  (by rw [evalPure_mov_reg]; rfl)
                have s24_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm2)
                  (ct := ct_m1 ++ [.pc (testCodeBase + 92#64)])
                  (rb := rb23) (rb' := rb24) (nextPc := testCodeBase + 100#64) (off := 96)
                  hcode (by decide) (by decide) (by decide) dec_movzX1_8192
                  (by rw [evalPure_movz]; rfl)
                have s25_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm2)
                  (ct := ct_m1 ++ [.pc (testCodeBase + 92#64)] ++ [.pc (testCodeBase + 96#64)])
                  (rb := rb24) (rb' := rb25) (nextPc := testCodeBase + 104#64) (off := 100)
                  hcode (by decide) (by decide) (by decide) dec_movzX8_215
                  (by rw [evalPure_movz]; rfl)
                have s26_exec := AllocCtExec.step_munmap (.armFeatDit .callerEnabled) oracle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 104#64) (vm := vm2)
                  (ct := ct_m1 ++ [.pc (testCodeBase + 92#64)] ++ [.pc (testCodeBase + 96#64)] ++
                    [.pc (testCodeBase + 100#64)])
                  (dit := true) (rb := rb25) (h_free := rwGroundHeap ret newBs) (h_rest := h_prev)
                  ⟨codeBytesLoaded_isRxWord hcode (by decide),
                    (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
                  (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
                  rfl hvalid_ret.2.2.2.1 (show 0 < (8192#64 : BitVec 64).toNat by decide)
                  (by change ret.toNat + AsmCore.pageAlignUp (8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT
                      rw [pageAlignUp_8192]; exact hvalid_ret.2.2.2.2.1)
                  (by change vm2.toMem.allPerm (fun p => !p.frozen) ret (AsmCore.pageAlignUp (8192#64 : BitVec 64).toNat) = true
                      rw [pageAlignUp_8192]; exact afterMremapMove_notFrozen hvalid_ret)
                  (rwGroundHeap_munmap_cover ret newBs (hnewBs_len.trans pageAlignUp_8192.symm))
                rw [show AsmCore.pageAlignUp rb25.x1.toNat = 8192 from pageAlignUp_8192] at s26_exec
                let vm3 := vm2.afterMunmap ret 8192
                let ct_m2 := ct_m1 ++ [.pc (testCodeBase + 92#64)] ++ [.pc (testCodeBase + 96#64)] ++
                  [.pc (testCodeBase + 100#64)] ++ [.pc (testCodeBase + 104#64), .svcObs SYS_MUNMAP [ret, 8192#64, 0#64]]
                have s27_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm3) (ct := ct_m2)
                  (rb := rb26) (rb' := rb27) (nextPc := testCodeBase + 112#64) (off := 108)
                  hcode (by decide) (by decide) (by decide) dec_movX0X14
                  (by rw [evalPure_mov_reg]; rfl)
                have s28_exec := allocCtExec_ret_anyDit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm3)
                  (ct := ct_m2 ++ [.pc (testCodeBase + 108#64)]) (dit := true) (rb := rb27) (off := 112)
                  hcode (by decide) (by decide) (by decide) (Or.inl rfl)
                refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb17, hh⟩)
                  (s18_exec.bind_fixed
                  (allocCtExec_seq s19_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, by rw [hh, hh17]; change (rwGroundHeap ret newBs).union h_prev = _; rw [hnewBs_eq1]⟩)
                  (allocCtExec_seq s20_exec (fun _ _ ⟨hrb, _, hh⟩ => ⟨hrb.trans hrb20_eq, by rw [hh, ← hnewBs_eq1, hnewBs_eq2]⟩)
                  (allocCtExec_seq s21_exec (fun _ _ ⟨hrb, _, hh⟩ => ⟨hrb.trans hrb21_eq, by rw [hh, ← hnewBs_eq2]; exact hh17.symm⟩)
                  (s22_exec.bind_fixed (s23_exec.bind_fixed (s24_exec.bind_fixed
                  (allocCtExec_seq s25_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, hd_new_prev, hh.trans hh17⟩)
                  (s26_exec.bind_fixed (s27_exec.bind_fixed
                  (allocCtExec_conseq_post s28_exec fun pc' vm' ct' dit' sf h_post hfpcr_sf ⟨hpc', _, hct', hdit', hrb', _⟩ => by
                    have hret_eq : ret = allocMremapRet oracle vm1
                        (ct0 ++ [.pc (testCodeBase + 32#64),
                          .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
                          .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
                          .pc (testCodeBase + 44#64), .memWrite base 8,
                          .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64),
                          .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64)])
                        base 4096#64 8192#64 := by dsimp only [ret]; rw [hct1_eq]
                    have htr : ct' = mmapMremapTrace oracle envPub := by
                      rw [hct']
                      unfold mmapMremapTrace
                      dsimp only [ct_m2, ct_m1, ct2]
                      rw [hct1_eq, ← hret_eq]
                      simp only [hbit63, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero,
                        List.append_assoc, List.cons_append, List.nil_append]
                      rfl
                    have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
                      apply ccPreserved_of_regs_eq (hfpcr := hfpcr_sf.trans hinv0.1.2.2.2.symm) <;> (rw [hrb'] <;> rfl)
                    have hx18 : (AbiPolicy.sysv).x18.Preserved s0 sf := trivial
                    refine ⟨by rw [hpc']; exact hlr0, htr, hdit', hcc, hx18,
                      Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
                      ⟨rfl, by rw [← MachineRegs.readReg64_ofState, hrb']; rfl⟩⟩)))))))))))
              · -- Branch B: Moving `mremap` REFUSED (`ret = -ENOMEM ∨ ret = EFAULT_RET`, bit 63 = true)
                subst hvm17
                have hbit63 : ret.getLsbD 63 = true := by
                  rcases hrefuse with h | h <;> (change ret = _ at h; rw [h]; decide)
                have hpage1_eq : page1 = [] ++ (sec8 ++ zeroTail) := rfl
                have s18_exec := allocCtExec_condBr_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm1) (ct := ct2)
                  (rb := rb17) (rb' := rb17) (nextPc := testCodeBase + 116#64) (taken := true) (off := 72)
                  hcode (by decide) (by decide) (by decide) dec_tbnzX0_63_44
                  (by rw [evalPure_tbnz]; change some (if ret.getLsbD 63 then _ else _, _) = _; rw [hbit63]; rfl)
                  (by change some (ret.getLsbD 63 == true) = some true; rw [hbit63]; rfl)
                let rb29 := { rb17 with x14 := p ^^^ s }
                let rb30 := { rb29 with x0 := base }
                let rb31 := { rb30 with x1 := 4096#64 }
                let rb32 := { rb31 with x8 := SYS_MUNMAP }
                let rb33 := { rb32 with x0 := 0#64 }
                let rb34 := { rb33 with x0 := p ^^^ s }
                have s29_exec := allocCtExec_ldr64_slice (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (vm := vm1)
                  (ct := ct2 ++ [.pc (testCodeBase + 72#64), .branch true])
                  (dit := true) (rb := rb17) (base := base)
                  (pfx := []) (chunk8 := sec8) (suf := zeroTail)
                  (h_prev := h_prev) (off := 116)
                  hcode (by decide) (by decide) (by decide) dec_ldrX14X12_0 (by decide) rfl
                  rfl (by simp only [sec8, leBytes64, List.length_cons, List.length_nil])
                  (by simp only [List.length_nil, zeroTail, List.length_replicate]; decide)
                  (Or.inl rfl) (hpage1_eq ▸ hd11)
                have hrb29_eq : rb17.writeReg64 .x14 (AsmCore.word64OfBytesLE sec8 0) = rb29 := by
                  change { rb17 with x14 := AsmCore.word64OfBytesLE sec8 0 } = rb29
                  rw [AtomSep.word64OfBytesLE_leBytes64]
                let ct_r1 := ct2 ++ [.pc (testCodeBase + 72#64), .branch true] ++
                  [.pc (testCodeBase + 116#64), .memRead (base + 0#64) 8]
                have s30_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm1) (ct := ct_r1)
                  (rb := rb29) (rb' := rb30) (nextPc := testCodeBase + 124#64) (off := 120)
                  hcode (by decide) (by decide) (by decide) dec_movX0X12
                  (by rw [evalPure_mov_reg]; rfl)
                have s31_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm1)
                  (ct := ct_r1 ++ [.pc (testCodeBase + 120#64)])
                  (rb := rb30) (rb' := rb31) (nextPc := testCodeBase + 128#64) (off := 124)
                  hcode (by decide) (by decide) (by decide) dec_movzX1_4096
                  (by rw [evalPure_movz]; rfl)
                have s32_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h17) (vm := vm1)
                  (ct := ct_r1 ++ [.pc (testCodeBase + 120#64)] ++ [.pc (testCodeBase + 124#64)])
                  (rb := rb31) (rb' := rb32) (nextPc := testCodeBase + 132#64) (off := 128)
                  hcode (by decide) (by decide) (by decide) dec_movzX8_215
                  (by rw [evalPure_movz]; rfl)
                have s33_exec := AllocCtExec.step_munmap (.armFeatDit .callerEnabled) oracle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 132#64) (vm := vm1)
                  (ct := ct_r1 ++ [.pc (testCodeBase + 120#64)] ++ [.pc (testCodeBase + 124#64)] ++
                    [.pc (testCodeBase + 128#64)])
                  (dit := true) (rb := rb32) (h_free := rwGroundHeap base page1) (h_rest := h_prev)
                  ⟨codeBytesLoaded_isRxWord hcode (by decide),
                    (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
                  (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
                  rfl hvalid_base.2.2.2.1 (show 0 < (4096#64 : BitVec 64).toNat by decide)
                  (by change base.toNat + AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT
                      rw [pageAlignUp_4096]; exact hvalid_base.2.2.2.2.1)
                  (by change vm1.toMem.allPerm (fun p => !p.frozen) base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat) = true
                      rw [pageAlignUp_4096]; exact (afterMmapAnon_4k_props hinv0 hvm0 hvalid_base).2.1)
                  (rwGroundHeap_munmap_cover base page1 (hpage1_len.trans pageAlignUp_4096.symm))
                rw [show AsmCore.pageAlignUp rb32.x1.toNat = 4096 from pageAlignUp_4096] at s33_exec
                let vm3 := vm1.afterMunmap base 4096
                let ct_r2 := ct_r1 ++ [.pc (testCodeBase + 120#64)] ++ [.pc (testCodeBase + 124#64)] ++
                  [.pc (testCodeBase + 128#64)] ++ [.pc (testCodeBase + 132#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64]]
                have s34_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm3) (ct := ct_r2)
                  (rb := rb33) (rb' := rb34) (nextPc := testCodeBase + 140#64) (off := 136)
                  hcode (by decide) (by decide) (by decide) dec_movX0X14
                  (by rw [evalPure_mov_reg]; rfl)
                have s35_exec := allocCtExec_ret_anyDit (model := .armFeatDit .callerEnabled) horacle
                  (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm3)
                  (ct := ct_r2 ++ [.pc (testCodeBase + 136#64)]) (dit := true) (rb := rb34) (off := 140)
                  hcode (by decide) (by decide) (by decide) (Or.inl rfl)
                refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb17, hh⟩)
                  (allocCtExec_seq s18_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, by rw [hh, hh17, hpage1_eq]⟩)
                  (allocCtExec_seq s29_exec (fun _ _ ⟨hrb, _, hh⟩ => ⟨hrb.trans hrb29_eq, by rw [hh, ← hpage1_eq, ← hh17]⟩)
                  (s30_exec.bind_fixed (s31_exec.bind_fixed
                  (allocCtExec_seq s32_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, hd11, hh.trans hh17⟩)
                  (s33_exec.bind_fixed (s34_exec.bind_fixed
                  (allocCtExec_conseq_post s35_exec fun pc' vm' ct' dit' sf h_post hfpcr_sf ⟨hpc', _, hct', hdit', hrb', _⟩ => by
                    have hret_eq : ret = allocMremapRet oracle vm1
                        (ct0 ++ [.pc (testCodeBase + 32#64),
                          .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
                          .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
                          .pc (testCodeBase + 44#64), .memWrite base 8,
                          .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64),
                          .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64)])
                        base 4096#64 8192#64 := by dsimp only [ret]; rw [hct1_eq]
                    have htr : ct' = mmapMremapTrace oracle envPub := by
                      rw [hct']
                      unfold mmapMremapTrace
                      dsimp only [ct_r2, ct_r1, ct2]
                      rw [hct1_eq, ← hret_eq]
                      simp only [hbit63, ↓reduceIte, BitVec.add_zero,
                        List.append_assoc, List.cons_append, List.nil_append]
                      rfl
                    have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
                      apply ccPreserved_of_regs_eq (hfpcr := hfpcr_sf.trans hinv0.1.2.2.2.symm) <;> (rw [hrb'] <;> rfl)
                    have hx18 : (AbiPolicy.sysv).x18.Preserved s0 sf := trivial
                    refine ⟨by rw [hpc']; exact hlr0, htr, hdit', hcc, hx18,
                      Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
                      ⟨rfl, by rw [← MachineRegs.readReg64_ofState, hrb']; rfl⟩⟩))))))))))))))))))))))))))

private def queryMemOf (q : AllocQuery) : Memory :=
  ⟨fun a => (q.perm a).map fun p => (some (p, { anon := q.isAnon a, lazyFree := false }), 0#8)⟩

private theorem queryMemOf_perm (q : AllocQuery) (a : BitVec 64) :
    (queryMemOf q).perm a = q.perm a := by
  simp only [queryMemOf, Mem.perm]
  cases q.perm a <;> rfl

private theorem queryMemOf_isAnon (q : AllocQuery) (s : State) (tr : List Effect)
    (hq : q = AllocQuery.ofState tr s) (a : BitVec 64) :
    (queryMemOf q).isAnon a = s.mem.isAnon a := by
  subst hq
  simp only [queryMemOf, AllocQuery.ofState, AsmCore.Mem.isAnon, Mem.perm]
  cases s.mem.cells a with
  | none => rfl
  | some p =>
    rcases p with ⟨op, b⟩
    cases op with
    | none => rfl
    | some pv => rfl

private theorem allPerm_congr_test {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m1.allPerm f addr n = m2.allPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.allPerm, hp addr, allPerm_congr_test hp f (addr + 1#64) n]

private theorem allAnon_congr_test {m1 m2 : Memory} (ha : ∀ a, m1.isAnon a = m2.isAnon a)
    (addr : BitVec 64) :
    ∀ n, m1.allAnon addr n = m2.allAnon addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.allAnon, ha addr, allAnon_congr_test ha (addr + 1#64) n]

private theorem resourceLimits_beq_empty_iff (r : ResourceLimits) :
    (r == {}) = true ↔ r = {} := by
  rcases r with ⟨a, d, f⟩
  cases a <;> cases d <;> cases f <;>
    exact ⟨fun h => by cases h <;> rfl, fun h => by cases h <;> rfl⟩

private theorem unmapNonFrozen_perm_congr_test {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (addr : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m1.unmapNonFrozen addr len).perm a = (m2.unmapNonFrozen addr len).perm a := by
  have hcond : (decide ((a - addr).toNat < len) && !(m1.perm a).frozen) =
      (decide ((a - addr).toNat < len) && !(m2.perm a).frozen) := by rw [hp a]
  unfold Mem.perm Mem.unmapNonFrozen
  dsimp only []
  rw [hcond]
  by_cases hc : (decide ((a - addr).toNat < len) && !(m2.perm a).frozen) = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact hp a

private theorem validMmapAddr_congr_perm_test {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (base : BitVec 64) (size : Nat) :
    ValidMmapAddr m1 base size ↔ ValidMmapAddr m2 base size := by
  simp only [ValidMmapAddr, AsmCore.ValidMmapAddr, Mem.canMap, allPerm_congr_test hp]

private theorem allPerm_rw_not_frozen_test {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : m.allPerm (· == some Perm.rw) addr n = true) :
    m.allPerm (fun p => !p.frozen) addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨by rw [h.1]; rfl, ih h.2⟩

private theorem allPerm_rw_not_canMap_test {m : Memory} {addr : BitVec 64} {n : Nat}
    (hn : 0 < n) (h : m.allPerm (· == some Perm.rw) addr n = true) :
    m.canMap addr n = false := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at h
    simp [Mem.canMap, AsmCore.Mem.allPerm, h.1]

private theorem mmapMremap_nonvacuous_moving_oracle_aux (m0 : Memory)
    (hvalid0 : ValidMmapAddr m0 0x20000#64 4096)
    (hvalid4 : ValidMmapAddr m0 0x40000#64 8192) :
    let os0 : LinuxOsState := { physMemAvail := 65536 }
    let envPub : LinuxVmPub :=
      { perm := m0.perm, isAnon := m0.isAnon, isLazyFree := m0.isLazyFree,
        physMemAvail := os0.physMemAvail, brkStart := os0.brkStart, brk := os0.brk,
        rlimits := os0.rlimits, totalVm := os0.totalVm, dataVm := os0.dataVm,
        dataSegBytes := os0.dataSegBytes, isStackByte := os0.isStackByte }
    ∃ oracle : AllocOracle,
      oracle.Valid ∧
      let base := allocMmapBase oracle (AllocVmPub.ofLinuxVmPub envPub)
        [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
          .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
          .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
        0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
      let vm1 := (AllocVmPub.ofLinuxVmPub envPub).afterMmapAnon base 4096 MMAP_PROT_RW
      let ct1 :=
        [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
          .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
          .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64),
          .pc (testCodeBase + 32#64),
          .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
          .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
          .pc (testCodeBase + 44#64), .memWrite base 8,
          .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64),
          .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64) ]
      let newBase := allocMremapRet oracle vm1 ct1 base 4096#64 8192#64
      base = 0x20000#64 ∧
      newBase = 0x40000#64 ∧
      newBase ≠ base ∧
      Effect.svcObs SYS_MREMAP [0x20000#64, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, 0x40000#64] ∈
        mmapMremapTrace oracle envPub ∧
      Effect.memRead (0x40000#64 + 4096#64) 8 ∈ mmapMremapTrace oracle envPub ∧
      Effect.svcObs SYS_MUNMAP [0x40000#64, 8192#64, 0#64] ∈ mmapMremapTrace oracle envPub := by
  intro os0 envPub
  obtain ⟨baseOracle, hbase⟩ := ProofLib.Testing.Effects.SubroutineCt.linuxAlloc_valid_nonempty
  let isTargetMmap (q : AllocQuery) : Bool :=
    q.nr == SYS_MMAP && q.a1 == 4096#64 && q.a2 == MMAP_PROT_RW &&
    q.a3 == MMAP_FLAGS_PRIVATE_ANON && q.a5 == 0#64 &&
    decide (4096 ≤ q.physMemAvail) && q.rlimits == {} &&
    (queryMemOf q).canMap 0x20000#64 4096
  let isTargetMremap (q : AllocQuery) : Bool :=
    q.nr == SYS_MREMAP && q.a0 == 0x20000#64 && q.a1 == 4096#64 &&
    q.a2 == 8192#64 && q.a3 == MREMAP_MAYMOVE &&
    decide (4096 ≤ q.physMemAvail) && q.rlimits == {} &&
    (queryMemOf q).allPerm (· == some Perm.rw) 0x20000#64 4096 &&
    (queryMemOf q).allAnon 0x20000#64 4096 &&
    ((queryMemOf q).unmapNonFrozen 0x20000#64 4096).canMap 0x40000#64 8192
  let oracle : AllocOracle := fun q =>
    if isTargetMmap q then .ret 0x20000#64
    else if isTargetMremap q then .ret 0x40000#64
    else baseOracle q
  have horacle : oracle.Valid := by
    intro tr s hrun halloc
    have hfetch : Program.alloc.fetchState s = some (.system false 0#16) := by
      unfold isAllocSvc at halloc
      cases hf : Program.alloc.fetchState s with
      | none => rw [hf] at halloc; cases halloc
      | some inst =>
        rw [hf] at halloc
        cases inst with
        | system isBrk imm =>
          cases isBrk with
          | true => cases halloc
          | false =>
            by_cases h0 : imm = 0#16
            · subst h0; rfl
            · simp [h0] at halloc
        | _ => cases halloc
    have hmov : s.sve.pendingMovprfx = none := by
      unfold isAllocSvc at halloc
      rw [hfetch] at halloc
      cases hmp : s.sve.pendingMovprfx with
      | none => rfl
      | some _ => simp [hmp] at halloc
    let q := AllocQuery.ofState tr s
    have hperm_q : ∀ a, (queryMemOf q).perm a = s.mem.perm a := fun a => queryMemOf_perm q a
    have hanon_q : ∀ a, (queryMemOf q).isAnon a = s.mem.isAnon a := queryMemOf_isAnon q s tr rfl
    change ∃ s', Step Program.alloc s s' ∧
      (if isTargetMmap q then .ret 0x20000#64
       else if isTargetMremap q then .ret 0x40000#64
       else baseOracle q).Matches s'
    by_cases h1 : isTargetMmap q = true
    · simp only [h1, ↓reduceIte]
      simp only [isTargetMmap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨hnr, hx1⟩, hx2⟩, hx3⟩, hx5⟩, hphys⟩, hrl⟩, hcm⟩
      change s.readReg64 .x8 = SYS_MMAP at hnr
      change s.readReg64 .x1 = 4096#64 at hx1
      change s.readReg64 .x2 = MMAP_PROT_RW at hx2
      change s.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON at hx3
      have hx5' : s.readReg64 .x5 = 0#64 := by
        simpa [q, AllocQuery.ofState, hnr] using hx5
      change 4096 ≤ s.os.physMemAvail at hphys
      have hrl' : s.os.rlimits = {} := (resourceLimits_beq_empty_iff s.os.rlimits).mp hrl
      have hcm_s : s.mem.canMap 0x20000#64 4096 = true := by
        simpa only [Mem.canMap, allPerm_congr_test hperm_q] using hcm
      have hvalid_s : AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat s.mem 0x20000#64 4096 :=
        ⟨by decide, by decide, by decide, by decide, by decide, hcm_s⟩
      let r := AsmCore.execMmapAt s.mem s.os 0x20000#64 4096 MMAP_PROT_RW s.mem
      have hres_eq : r = .retVal (s.mem.mapZero 0x20000#64 4096)
          (((s.os.setPhysMemAvail (s.os.physMemAvail - 4096)).setVmAccounting
            (s.os.totalVm + 4096) (s.os.dataVm + 4096)).clearStackRange 0x20000#64 4096) 0x20000#64 := by
        dsimp only [r, AsmCore.execMmapAt, LinuxOsState.rlimitAsExceeded, LinuxOsState.rlimitDataExceeded]
        simp only [show (MMAP_PROT_RW == AsmCore.MMAP_PROT_NONE) = false by decide,
          show (MMAP_PROT_RW == AsmCore.MMAP_PROT_READ) = false by decide,
          hrl', hphys, Nat.add_zero, decide_true, Bool.not_true, Bool.false_eq_true,
          Bool.and_false, Bool.or_self, ↓reduceIte]
        rfl
      refine ⟨wrapSvcState s (applySyscallResult s r), .exec_svc hrun hfetch hmov
        ⟨applySyscallResult s r, s.sve, ?_, rfl, hmov, rfl⟩, ?_⟩
      · change Syscall.alloc s (applySyscallResult s r)
        unfold Syscall.alloc Syscall.dispatch
        rw [hnr, allocTable_find_mmap_test]
        change AsmCore.execMmapRel arm64Abi (arm64Args s) s.mem s.os
          (fun res => applySyscallResult s r = applySyscallResult s res)
        unfold AsmCore.execMmapRel
        simp only [hx1, hx2, hx3, hx5', pageAlignUp_4096,
          show ((MMAP_PROT_RW != AsmCore.MMAP_PROT_RW && MMAP_PROT_RW != AsmCore.MMAP_PROT_NONE &&
            MMAP_PROT_RW != AsmCore.MMAP_PROT_READ) || !AsmCore.mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON ||
            (0#64 : BitVec 64) != 0#64) = false by decide,
          show ((4096#64 : BitVec 64).toNat == 0) = false by decide,
          show (!decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
          show ((MMAP_FLAGS_PRIVATE_ANON &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64) = false by decide,
          show ((MMAP_FLAGS_PRIVATE_ANON &&& AsmCore.MAP_FIXED) != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact Or.inl ⟨0x20000#64, hvalid_s, rfl⟩
      · rw [hres_eq]
        exact ⟨hrun, rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : isTargetMremap q = true
      · simp only [h2, ↓reduceIte]
        simp only [isTargetMremap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnr, hx0⟩, hx1⟩, hx2⟩, hx3⟩, hphys⟩, hrl⟩, hrw⟩, hanon⟩, hcm⟩
        change s.readReg64 .x8 = SYS_MREMAP at hnr
        change s.readReg64 .x0 = 0x20000#64 at hx0
        change s.readReg64 .x1 = 4096#64 at hx1
        change s.readReg64 .x2 = 8192#64 at hx2
        change s.readReg64 .x3 = MREMAP_MAYMOVE at hx3
        change 4096 ≤ s.os.physMemAvail at hphys
        have hrl' : s.os.rlimits = {} := (resourceLimits_beq_empty_iff s.os.rlimits).mp hrl
        have hrw_s : s.mem.allPerm (· == some Perm.rw) 0x20000#64 4096 = true := by
          simpa only [allPerm_congr_test hperm_q] using hrw
        have hnf_s : s.mem.allPerm (fun p => !p.frozen) 0x20000#64 4096 = true :=
          allPerm_rw_not_frozen_test hrw_s
        have hncm_s : s.mem.canMap 0x20000#64 4096 = false :=
          allPerm_rw_not_canMap_test (by decide) hrw_s
        have hanon_s : s.mem.allAnon 0x20000#64 4096 = true := by
          simpa only [allAnon_congr_test hanon_q] using hanon
        have hcm_s : (s.mem.unmapNonFrozen 0x20000#64 4096).canMap 0x40000#64 8192 = true := by
          simpa only [Mem.canMap, allPerm_congr_test (unmapNonFrozen_perm_congr_test hperm_q _ _)] using hcm
        have hvalid_s : AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat
            (s.mem.unmapNonFrozen 0x20000#64 4096) 0x40000#64 8192 :=
          ⟨by decide, by decide, by decide, by decide, by decide, hcm_s⟩
        let newMem := s.mem.remapRw 0x20000#64 4096 0x40000#64 8192
        let isStk := s.os.isStackByte 0x20000#64
        let newData := s.os.dataVm + (if isStk then 0 else 4096)
        let newOs := ((s.os.setPhysMemAvail (s.os.physMemAvail + 4096 - 8192)).setVmAccounting
          (s.os.totalVm + 4096) newData).remapStackRange 0x20000#64 4096 0x40000#64 8192 isStk
        let r := AsmCore.SyscallResult.retVal newMem newOs 0x40000#64
        refine ⟨wrapSvcState s (applySyscallResult s r), .exec_svc hrun hfetch hmov
          ⟨applySyscallResult s r, s.sve, ?_, rfl, hmov, rfl⟩, ?_⟩
        · change Syscall.alloc s (applySyscallResult s r)
          unfold Syscall.alloc Syscall.dispatch
          rw [hnr, allocTable_find_mremap_test]
          change AsmCore.execMremapRel arm64Abi (arm64Args s) s.mem s.os
            (fun res => applySyscallResult s r = applySyscallResult s res)
          unfold AsmCore.execMremapRel
          have hpa8 : AsmCore.pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := pageAlignUp_8192
          simp only [hx0, hx1, hx2, hx3]
          change _ ∨ _
          refine Or.inr ?_
          have huntag : untaggedAddr 0x20000#64 = 0x20000#64 := rfl
          rw [huntag, pageAlignUp_4096, hpa8]
          have hcond_f1 : (!decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ arm64Abi.userVaLimit.toNat)) = false := by
            decide
          simp only [hcond_f1, hnf_s, hncm_s, hrw_s, hanon_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ?_
          have hrl_as : s.os.rlimitAsExceeded (8192 - 4096) = false := by
            simp [LinuxOsState.rlimitAsExceeded, hrl']
          have hrl_da : s.os.rlimitDataExceeded (8192 - 4096) = false := by
            simp [LinuxOsState.rlimitDataExceeded, hrl']
          have hphys2 : 8192 ≤ s.os.physMemAvail + 4096 := by omega
          simp only [hrl_as, hrl_da, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          refine Or.inl ⟨0x40000#64, hvalid_s, ?_⟩
          simp only [hphys2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rfl
        · exact ⟨hrun, rfl⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact hbase tr s hrun halloc
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hperm_vm0 : ∀ a, vm0.toMem.perm a = m0.perm a := fun a => by
    rw [vm0.toMem_perm]; rfl
  have hbase_eq : allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON = 0x20000#64 := by
    let q0 := vm0.mkQuery ct0 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    have hcm_q : (queryMemOf q0).canMap 0x20000#64 4096 = true := by
      have hp : ∀ a, (queryMemOf q0).perm a = m0.perm a := fun a => queryMemOf_perm q0 a
      simpa only [Mem.canMap, allPerm_congr_test hp] using hvalid0.2.2.2.2.2
    have h1_true : isTargetMmap q0 = true := by
      simp only [isTargetMmap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, show 4096 ≤ (65536 : Nat) by decide⟩,
        (resourceLimits_beq_empty_iff _).mpr rfl⟩, hcm_q⟩
    have hor_q0 : oracle q0 = .ret 0x20000#64 := by
      dsimp only [oracle]; rw [h1_true]; rfl
    unfold allocMmapBase
    rw [show oracle (AllocVmPub.mkQuery ct0 vm0 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64) =
      .ret 0x20000#64 from hor_q0]
  let vm1 := vm0.afterMmapAnon 0x20000#64 4096 MMAP_PROT_RW
  have hvalid0_vm0 : ValidMmapAddr vm0.toMem 0x20000#64 4096 :=
    (validMmapAddr_congr_perm_test hperm_vm0 0x20000#64 4096).mpr hvalid0
  obtain ⟨hrw1, _, hanon1, hrl1, hphys1⟩ := afterMmapAnon_rw_props hvalid0_vm0 rfl rfl
    (show 4096 ≤ (65536 : Nat) by decide)
  have hcm_unm : (vm1.toMem.unmapNonFrozen 0x20000#64 4096).canMap 0x40000#64 8192 = true := by
    refine allPerm_of_pointwise (by decide) fun a ha => ?_
    have hm0_none : m0.perm a = none := canMap_pointwise hvalid4.2.2.2.2.2 a ha
    have hout20 : ¬ (a - 0x20000#64).toNat < 4096 := by
      have hsub1 : (a - 0x40000#64).toNat < 8192 := ha
      have h1 : (0x20000#64 : BitVec 64).toNat = 0x20000 := rfl
      have h2 : (0x40000#64 : BitVec 64).toNat = 0x40000 := rfl
      have ha_lt := a.isLt
      rw [BitVec.toNat_sub] at hsub1 ⊢
      omega
    have hvm1_none : vm1.toMem.perm a = none := by
      rw [vm1.toMem_perm]
      have hexec : AsmCore.execMmapAt vm0.toMem vm0.toOs 0x20000#64 4096 MMAP_PROT_RW =
          .retVal (vm0.toMem.mapZero 0x20000#64 4096)
            (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - 4096)).setVmAccounting
              (vm0.totalVm + 4096) (vm0.dataVm + 4096)).clearStackRange 0x20000#64 4096) 0x20000#64 := by
        unfold AsmCore.execMmapAt
        simp only [show (MMAP_PROT_RW == AsmCore.MMAP_PROT_NONE) = false by decide,
          show (MMAP_PROT_RW == AsmCore.MMAP_PROT_READ) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_zero,
          show (0 < 4096) by decide, decide_true, Bool.true_and,
          show vm0.toOs.rlimitAsExceeded 4096 = false from rfl,
          show vm0.toOs.rlimitDataExceeded 4096 = false from rfl,
          show 4096 ≤ vm0.toOs.physMemAvail from (by show 4096 ≤ 65536; decide),
          Bool.or_self, Bool.not_true]
        rfl
      have hvm1_eq : vm1 = AllocVmPub.ofMemOs (vm0.toMem.mapZero 0x20000#64 4096)
          (((vm0.toOs.setPhysMemAvail (vm0.physMemAvail - 4096)).setVmAccounting
            (vm0.totalVm + 4096) (vm0.dataVm + 4096)).clearStackRange 0x20000#64 4096) := by
        dsimp only [vm1, AllocVmPub.afterMmapAnon]; rw [hexec]; rfl
      rw [hvm1_eq]
      change (vm0.toMem.mapZero 0x20000#64 4096).perm a = none
      have hmap_cell : (vm0.toMem.mapZero 0x20000#64 4096).cells a = vm0.toMem.cells a := by
        dsimp only [Mem.mapZero]
        simp only [hout20, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp only [Mem.perm, hmap_cell]
      exact (hperm_vm0 a).trans hm0_none
    have hcond : (decide ((a - 0x20000#64).toNat < 4096) && !(vm1.toMem.perm a).frozen) = false := by
      simp only [hout20, decide_false, Bool.false_and]
    have hunm_none : (vm1.toMem.unmapNonFrozen 0x20000#64 4096).perm a = none := by
      unfold Mem.perm Mem.unmapNonFrozen
      dsimp only []
      rw [hcond]
      exact hvm1_none
    rw [hunm_none]; rfl
  let ct1 := ct0 ++
    [ .pc (testCodeBase + 32#64),
      .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, 0x20000#64],
      .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
      .pc (testCodeBase + 44#64), .memWrite 0x20000#64 8,
      .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64),
      .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64) ]
  have hnew_eq : allocMremapRet oracle vm1 ct1 0x20000#64 4096#64 8192#64 = 0x40000#64 := by
    let q := vm1.mkQuery ct1 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    have hnot1 : isTargetMmap q = false := by
      simp [isTargetMmap, q, AllocVmPub.mkQuery, SYS_MREMAP, SYS_MMAP]
    have hp_q : ∀ a, (queryMemOf q).perm a = vm1.toMem.perm a := fun a => by
      rw [queryMemOf_perm, vm1.toMem_perm]; rfl
    have ha_q : ∀ a, (queryMemOf q).isAnon a = vm1.toMem.isAnon a := fun a => by
      simp only [queryMemOf, AllocVmPub.toMem, q, AllocVmPub.mkQuery, AsmCore.Mem.isAnon]
      cases vm1.perm a <;> rfl
    have h2_true : isTargetMremap q = true := by
      simp only [isTargetMremap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · change 4096 ≤ vm1.physMemAvail; rw [hphys1]; show 4096 ≤ 65536 - 4096; decide
      · exact (resourceLimits_beq_empty_iff _).mpr (by change vm1.rlimits = {}; rw [hrl1]; rfl)
      · simpa only [allPerm_congr_test hp_q] using hrw1
      · simpa only [allAnon_congr_test ha_q] using hanon1
      · simpa only [Mem.canMap, allPerm_congr_test (unmapNonFrozen_perm_congr_test hp_q _ _)] using hcm_unm
    have hor_q : oracle q = .ret 0x40000#64 := by
      dsimp only [oracle]; rw [hnot1, h2_true]; rfl
    unfold allocMremapRet
    rw [show oracle (AllocVmPub.mkQuery ct1 vm1 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64) =
      .ret 0x40000#64 from hor_q]
  have hbit63_40k : (0x40000#64 : BitVec 64).getLsbD 63 = false := by decide
  have htrace_eq : mmapMremapTrace oracle envPub =
      (ct1 ++ [.pc (testCodeBase + 68#64),
        .svcObs SYS_MREMAP [0x20000#64, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, 0x40000#64]]) ++
      [ .pc (testCodeBase + 72#64), .branch false,
        .pc (testCodeBase + 76#64),
        .pc (testCodeBase + 80#64), .memRead 0x40000#64 8,
        .pc (testCodeBase + 84#64), .memRead (0x40000#64 + 4096#64) 8,
        .pc (testCodeBase + 88#64),
        .pc (testCodeBase + 92#64), .pc (testCodeBase + 96#64), .pc (testCodeBase + 100#64),
        .pc (testCodeBase + 104#64), .svcObs SYS_MUNMAP [0x40000#64, 8192#64, 0#64],
        .pc (testCodeBase + 108#64), .pc (testCodeBase + 112#64) ] := by
    unfold mmapMremapTrace
    dsimp only []
    have hb : allocMmapBase oracle (AllocVmPub.ofLinuxVmPub envPub) ct0 0#64 4096#64 MMAP_PROT_RW
        MMAP_FLAGS_PRIVATE_ANON = 0x20000#64 := hbase_eq
    rw [show allocMmapBase oracle (AllocVmPub.ofLinuxVmPub envPub)
        [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
          .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
          .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
        0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON = 0x20000#64 from hb]
    rw [show allocMremapRet oracle ((AllocVmPub.ofLinuxVmPub envPub).afterMmapAnon 0x20000#64 4096 MMAP_PROT_RW)
        ct1 0x20000#64 4096#64 8192#64 = 0x40000#64 from hnew_eq, hbit63_40k]
    rfl
  refine ⟨oracle, horacle, hbase_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbase_eq]; exact hnew_eq
  · rw [hbase_eq]; intro h; exact absurd (hnew_eq.symm.trans h) (by decide)
  · rw [htrace_eq]
    simp [ct1, ct0]
  · rw [htrace_eq]
    simp [ct1, ct0]
  · rw [htrace_eq]
    simp [ct1, ct0]

/-- Non-vacuity witness for moving `SYS_mremap`: constructs a concrete valid `AllocOracle` that
    returns `base = 0x20000#64` for `SYS_mmap(4096)` and genuinely moves the mapping to
    `newBase = 0x40000#64 ≠ 0x20000#64` for `SYS_mremap(0x20000#64, 4096, 8192, MREMAP_MAYMOVE)`
    on the canonical entry state of `mmapMremapBytes`, causing `mmapMremapTrace` to take the
    moving-`mremap` branch (`branch false`, reading the grown page at `0x41000#64`, unmapping 8192). -/
theorem mmapMremap_nonvacuous_moving_oracle :
    let m0 := mkRxCodeMem testCodeBase mmapMremapBytes
    let os0 : LinuxOsState := { physMemAvail := 65536 }
    let envPub : LinuxVmPub :=
      { perm := m0.perm, isAnon := m0.isAnon, isLazyFree := m0.isLazyFree,
        physMemAvail := os0.physMemAvail, brkStart := os0.brkStart, brk := os0.brk,
        rlimits := os0.rlimits, totalVm := os0.totalVm, dataVm := os0.dataVm,
        dataSegBytes := os0.dataSegBytes, isStackByte := os0.isStackByte }
    ∃ oracle : AllocOracle,
      oracle.Valid ∧
      let base := allocMmapBase oracle (AllocVmPub.ofLinuxVmPub envPub)
        [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
          .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
          .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
        0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
      let vm1 := (AllocVmPub.ofLinuxVmPub envPub).afterMmapAnon base 4096 MMAP_PROT_RW
      let ct1 :=
        [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
          .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
          .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64),
          .pc (testCodeBase + 32#64),
          .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
          .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
          .pc (testCodeBase + 44#64), .memWrite base 8,
          .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64),
          .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64) ]
      let newBase := allocMremapRet oracle vm1 ct1 base 4096#64 8192#64
      base = 0x20000#64 ∧
      newBase = 0x40000#64 ∧
      newBase ≠ base ∧
      Effect.svcObs SYS_MREMAP [0x20000#64, 4096#64, 8192#64, MREMAP_MAYMOVE, 0#64, 0x40000#64] ∈
        mmapMremapTrace oracle envPub ∧
      Effect.memRead (0x40000#64 + 4096#64) 8 ∈ mmapMremapTrace oracle envPub ∧
      Effect.svcObs SYS_MUNMAP [0x40000#64, 8192#64, 0#64] ∈ mmapMremapTrace oracle envPub :=
  mmapMremap_nonvacuous_moving_oracle_aux (mkRxCodeMem testCodeBase mmapMremapBytes)
    (mkRxCodeMem_validMmapAddr_at mmapMremapWords 0x20000#64 4096 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (mkRxCodeMem_validMmapAddr_at mmapMremapWords 0x40000#64 8192 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))

/-! ## 3. Positive Test 2: `.classicCt` + `.linuxAllocRand` (`DIT = 0`, `MRS NZCV`, Non-Fixed `mmap`, Demonic `getrandom`) -/

private def classicAllocGetrandomWords : List (BitVec 32) :=
  [ wordMovX10X0, wordMovX11X1, wordMrsX9Nzcv,
    wordMovzX0_0, wordMovzX1_4096, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222,
    svc0InstrWord,
    wordMovX12X0, wordMovzX1_8, wordMovzX2_0, wordMovzX8_278, svc0InstrWord,
    wordLdrX13X12_0, wordEorX14X11X13, wordEorX14X14X13,
    wordMovX0X12, wordMovzX1_4096, wordMovzX8_215, svc0InstrWord,
    wordMovX0X14, wordRet ]

private abbrev classicAllocGetrandomBytes : List (BitVec 8) := codeWords classicAllocGetrandomWords

private def classicAllocGetrandomTrace (oracle : AllocOracle) (envPub : LinuxVmPub) : List Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64), .pc (testCodeBase + 32#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  ct0 ++
    [ .pc (testCodeBase + 36#64),
      .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
      .pc (testCodeBase + 40#64), .pc (testCodeBase + 44#64), .pc (testCodeBase + 48#64),
      .pc (testCodeBase + 52#64),
      .pc (testCodeBase + 56#64),
      .svcObs SYS_GETRANDOM [base, 8#64, 0#64], .memWrite base 8,
      .syscall (.getrandom 8 0#32 8#64),
      .pc (testCodeBase + 60#64), .memRead base 8,
      .pc (testCodeBase + 64#64), .pc (testCodeBase + 68#64),
      .pc (testCodeBase + 72#64), .pc (testCodeBase + 76#64), .pc (testCodeBase + 80#64),
      .pc (testCodeBase + 84#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64],
      .pc (testCodeBase + 88#64), .pc (testCodeBase + 92#64) ]

/-- Positive Test 2: Under `LeakageModel.classicCt` + `EnvModel.linuxAllocRand` (for ANY entry
    `PSTATE.DIT`, specifically including `DIT = 0`!), executing `MRS X9, NZCV` before non-fixed
    `SYS_mmap(4096)` (exercising `model.stepEffects` filtering `.nonDit` before `AllocQuery.ofState`),
    filling 8 bytes via strictly demonic `SYS_getrandom`, XOR-masking `(s ^^^ rand) ^^^ rand = s`,
    and unmapping satisfies full `ComputesCT .classicCt .linuxAllocRand`. -/
theorem classicAllocGetrandom_computesCt :
    ComputesCT .classicCt .linuxAllocRand
      (CodeBytesLoaded testCodeBase classicAllocGetrandomBytes) testCodeBase
      (fun _ s => s) regPairEnc .sysv allocEntryInv := by
  refine computesCt_linuxAllocRand_of_allocCtExecRand .classicCt
    (CodeBytesLoaded testCodeBase classicAllocGetrandomBytes) testCodeBase
    (fun _ s => s) regPairEnc .sysv
    (fun _ => allocEntryInv_wf)
    (regPairEnc_total_linuxAlloc (by decide))
    (fun oracle _ envPub _ _ => classicAllocGetrandomTrace oracle envPub)
    (fun _ cenv _ _ _ => cenv.dit)
    (fun _ _ _ _ _ => trivial)
    ?_
  intro oracle horacle cenv envPub _ p _ s R s0 h_pre h_fr hentry hpub hpre_dsl _ _ _
  have hcode : CodeBytesLoaded testCodeBase classicAllocGetrandomBytes s0.mem := hentry.2.2.2.2.1
  have hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase classicAllocGetrandomBytes) s0.icache := hentry.2.2.2.2.2
  have hinv0 : allocEntryInv s0 := hentry.2.2.2.1
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hlr0 : (MachineRegs.ofState s0).readReg64 .lr = cenv.lr := by
    rw [MachineRegs.readReg64_ofState]; exact congrArg CallEnv.lr hentry.2.1
  let rb0 := MachineRegs.ofState s0
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hvm0 : AllocVmPub.ofState s0 = vm0 := by
    rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
  let nzcv : BitVec 64 := pstateBits rb0.pstate <<< 28
  let rb1 := { rb0 with x10 := p }
  let rb2 := { rb1 with x11 := s }
  let rb3 := rb2.writeReg64 .x9 nzcv
  let rb4 := { rb3 with x0 := 0#64 }
  let rb5 := { rb4 with x1 := 4096#64 }
  let rb6 := { rb5 with x2 := MMAP_PROT_RW }
  let rb7 := { rb6 with x3 := MMAP_FLAGS_PRIVATE_ANON }
  let rb8 := { rb7 with x5 := 0#64 }
  let rb9 := { rb8 with x8 := SYS_MMAP }
  let h0 : GroundHeap := toGroundHeap Specs.Dsl.Heap.empty
  let dit := cenv.dit
  have hrb0_x0 : rb0.x0 = p := hx0
  have hrb0_x1 : rb0.x1 = s := hx1
  have s0_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0) (ct := []) (dit := dit)
    (rb := rb0) (rb' := rb1) (nextPc := testCodeBase + 4#64) (vals := [0#64, p]) (off := 0)
    hcode (by decide) (by decide) (by decide) dec_movX10X0
    (by rw [evalPure_mov_reg]; change some (_, rb0.writeReg64 .x10 rb0.x0) = _; rw [hrb0_x0]; rfl)
    (hvals := fun st hst => by
      simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]
      exact congrArg (fun v => [0#64, v]) hrb0_x0)
  have s1_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64)]) (dit := dit)
    (rb := rb1) (rb' := rb2) (nextPc := testCodeBase + 8#64) (vals := [0#64, s]) (off := 4)
    hcode (by decide) (by decide) (by decide) dec_movX11X1
    (by rw [evalPure_mov_reg]; change some (_, rb1.writeReg64 .x11 rb0.x1) = _; rw [hrb0_x1]; rfl)
    (hvals := fun st hst => by
      simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]
      exact congrArg (fun v => [0#64, v]) hrb0_x1)
  have s2_exec := allocCtExec_mrs_nzcv_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64)]) (dit := dit)
    (rb := rb2) (off := 8) hcode (by decide) (by decide) (by decide) dec_mrsX9Nzcv
  have s3_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)])
    (dit := dit) (rb := rb3) (rb' := rb4) (nextPc := testCodeBase + 16#64) (vals := []) (off := 12)
    hcode (by decide) (by decide) (by decide) dec_movzX0_0
    (by rw [evalPure_movz]; rfl)
    (hvals := fun _ _ => rfl)
  have s4_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64)])
    (dit := dit) (rb := rb4) (rb' := rb5) (nextPc := testCodeBase + 20#64) (vals := []) (off := 16)
    hcode (by decide) (by decide) (by decide) dec_movzX1_4096
    (by rw [evalPure_movz]; rfl)
    (hvals := fun _ _ => rfl)
  have s5_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
    (dit := dit) (rb := rb5) (rb' := rb6) (nextPc := testCodeBase + 24#64) (vals := []) (off := 20)
    hcode (by decide) (by decide) (by decide) dec_movzX2_3
    (by rw [evalPure_movz]; rfl)
    (hvals := fun _ _ => rfl)
  have s6_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64)])
    (dit := dit) (rb := rb6) (rb' := rb7) (nextPc := testCodeBase + 28#64) (vals := []) (off := 24)
    hcode (by decide) (by decide) (by decide) dec_movzX3_22
    (by rw [evalPure_movz]; rfl)
    (hvals := fun _ _ => rfl)
  have s7_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64)])
    (dit := dit) (rb := rb7) (rb' := rb8) (nextPc := testCodeBase + 32#64) (vals := []) (off := 28)
    hcode (by decide) (by decide) (by decide) dec_movzX5_0
    (by rw [evalPure_movz]; rfl)
    (hvals := fun _ _ => rfl)
  have s8_exec := allocCtExec_pure_classic horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64)])
    (dit := dit) (rb := rb8) (rb' := rb9) (nextPc := testCodeBase + 36#64) (vals := []) (off := 32)
    hcode (by decide) (by decide) (by decide) dec_movzX8_222
    (by rw [evalPure_movz]; rfl)
    (hvals := fun _ _ => rfl)
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64), .pc (testCodeBase + 32#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  have s9_exec := AllocCtExec.step_mmap_anon_rw .classicCt horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 36#64) (vm := vm0) (ct := ct0)
    (dit := dit) (rb := rb9) (h_prev := GroundHeap.empty)
    ⟨codeBytesLoaded_isRxWord hcode (by decide),
      (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
    (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
    rfl rfl rfl (allocEntryInv_mmapReady hinv0 hvm0)
  rw [show AsmCore.pageAlignUp rb9.x1.toNat = 4096 from pageAlignUp_4096] at s9_exec
  refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst], hh⟩)
    ((s0_exec.bind_fixed (s1_exec.bind_fixed (s2_exec.bind_fixed (s3_exec.bind_fixed
    (s4_exec.bind_fixed (s5_exec.bind_fixed (s6_exec.bind_fixed (s7_exec.bind_fixed (s8_exec.bind_fixed
    s9_exec))))))))).toRand.bind_state fun pc9 vm9 ct9 dit9 st9 h9 ⟨hpc9, hvm9, hct9, hdit9, hvalid_base, hrb9, hd_bp, hh9⟩ => by
      let h_prev := GroundHeap.empty
      subst hpc9; subst hvm9; subst hct9; subst hdit9
      let rb10 := { rb9 with x0 := base }
      let rb11 := { rb10 with x12 := base }
      let rb12 := { rb11 with x1 := 8#64 }
      let rb13 := { rb12 with x2 := 0#64 }
      let rb14 := { rb13 with x8 := SYS_GETRANDOM }
      let zero8 := List.replicate 8 (0#8 : BitVec 8)
      let zeroTail := List.replicate 4088 (0#8 : BitVec 8)
      have hrep4096 : List.replicate 4096 (0#8 : BitVec 8) = zero8 ++ zeroTail :=
        replicate_add_eq 8 4088 0#8
      let h_tail := rwGroundHeap (base + 8#64) zeroTail
      have hsp0 : (rwGroundHeap base zero8).Disjoint h_tail ∧
          (rwGroundHeap base zero8).union h_tail = rwGroundHeap base (List.replicate 4096 0#8) := by
        rw [hrep4096]
        have hlen_z : zero8.length + zeroTail.length ≤ 2 ^ 64 := by
          simp only [zero8, zeroTail, List.length_replicate]; decide
        have h1 := rwGroundHeap_append base zero8 zeroTail hlen_z
        rw [show zero8.length = 8 from List.length_replicate] at h1
        exact h1
      have hd_bp' : ((rwGroundHeap base zero8).union h_tail).Disjoint h_prev := by
        rw [hsp0.2]; exact hd_bp
      have hd_tail_prev : h_tail.Disjoint h_prev :=
        gh_disjoint_of_union_right hsp0.1 hd_bp'
      have hd_z8_tp : (rwGroundHeap base zero8).Disjoint (h_tail.union h_prev) :=
        GroundHeap.disjoint_symm
          (gh_disjoint_union_left (GroundHeap.disjoint_symm hsp0.1)
            (GroundHeap.disjoint_symm (gh_disjoint_of_union_left hd_bp')))
      let ct_a := ct0 ++ [.pc (testCodeBase + 36#64),
        .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
      have s10_exec := allocCtExec_pure_classic horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h9) (vm := vm1) (ct := ct_a) (dit := dit)
        (rb := rb10) (rb' := rb11) (nextPc := testCodeBase + 44#64) (vals := [0#64, base]) (off := 40)
        hcode (by decide) (by decide) (by decide) dec_movX12X0
        (by rw [evalPure_mov_reg]; rfl)
        (hvals := fun st hst => by
          simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]; rfl)
      have s11_exec := allocCtExec_pure_classic horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h9) (vm := vm1)
        (ct := ct_a ++ [.pc (testCodeBase + 40#64)]) (dit := dit)
        (rb := rb11) (rb' := rb12) (nextPc := testCodeBase + 48#64) (vals := []) (off := 44)
        hcode (by decide) (by decide) (by decide) dec_movzX1_8
        (by rw [evalPure_movz]; rfl)
        (hvals := fun _ _ => rfl)
      have s12_exec := allocCtExec_pure_classic horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h9) (vm := vm1)
        (ct := ct_a ++ [.pc (testCodeBase + 40#64)] ++ [.pc (testCodeBase + 44#64)]) (dit := dit)
        (rb := rb12) (rb' := rb13) (nextPc := testCodeBase + 52#64) (vals := []) (off := 48)
        hcode (by decide) (by decide) (by decide) dec_movzX2_0
        (by rw [evalPure_movz]; rfl)
        (hvals := fun _ _ => rfl)
      have s13_exec := allocCtExec_pure_classic horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h9) (vm := vm1)
        (ct := ct_a ++ [.pc (testCodeBase + 40#64)] ++ [.pc (testCodeBase + 44#64)] ++
          [.pc (testCodeBase + 48#64)]) (dit := dit)
        (rb := rb13) (rb' := rb14) (nextPc := testCodeBase + 56#64) (vals := []) (off := 52)
        hcode (by decide) (by decide) (by decide) dec_movzX8_278
        (by rw [evalPure_movz]; rfl)
        (hvals := fun _ _ => rfl)
      let ct_gr0 := ct_a ++ [.pc (testCodeBase + 40#64)] ++ [.pc (testCodeBase + 44#64)] ++
        [.pc (testCodeBase + 48#64)] ++ [.pc (testCodeBase + 52#64)]
      have s14_exec := AllocCtExec.step_getrandom .classicCt oracle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 56#64) (vm := vm1) (ct := ct_gr0)
        (dit := dit) (rb := rb14) (oldBs := zero8) (h_rest := h_tail.union h_prev)
        ⟨codeBytesLoaded_isRxWord hcode (by decide),
          (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
        (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
        rfl
        (show (0#64 : BitVec 64).truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32 by decide)
        (show (0#64 : BitVec 64).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠
          (GRND_RANDOM ||| GRND_INSECURE) by decide)
        (show 0 < (8#64 : BitVec 64).toNat by decide)
        (show (8#64 : BitVec 64).toNat ≤ MAX_RW_COUNT by decide)
        List.length_replicate
      refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb9, hh⟩)
        (s10_exec.toRand.bind_fixed (s11_exec.toRand.bind_fixed (s12_exec.toRand.bind_fixed
        (allocCtExec_seq s13_exec.toRand (fun _ _ ⟨hrb, hh⟩ =>
          ⟨hrb, hd_z8_tp, by rw [hh, hh9, ← hsp0.2, gh_union_assoc]⟩)
        (s14_exec.bind_state fun pc14 vm14 ct14 dit14 st14 h14
            ⟨hpc14, hvm14, hct14, hdit14, hrb14, randBytes, hrand_len, hd_rand_tp, hh14⟩ => by
          subst hpc14; subst hvm14; subst hct14; subst hdit14
          have hrand_len8 : randBytes.length = 8 := hrand_len
          let rand64 := AsmCore.word64OfBytesLE randBytes 0
          let pageRand := randBytes ++ zeroTail
          have hpageRand_len : pageRand.length = 4096 := by
            simp only [pageRand, List.length_append, hrand_len8, zeroTail, List.length_replicate]
          have hspR : (rwGroundHeap base randBytes).Disjoint h_tail ∧
              (rwGroundHeap base randBytes).union h_tail = rwGroundHeap base pageRand := by
            have hlen_r : randBytes.length + zeroTail.length ≤ 2 ^ 64 := by
              simp only [hrand_len8, zeroTail, List.length_replicate]; decide
            have h1 := rwGroundHeap_append base randBytes zeroTail hlen_r
            rw [hrand_len8] at h1
            exact h1
          have hd_rand_prev : (rwGroundHeap base randBytes).Disjoint h_prev :=
            gh_disjoint_of_right_union_right hd_tail_prev hd_rand_tp
          have hd_pgR_prev : (rwGroundHeap base pageRand).Disjoint h_prev :=
            hspR.2 ▸ gh_disjoint_union_left hd_rand_prev hd_tail_prev
          have hh14_pg : h14 = (rwGroundHeap base ([] ++ (randBytes ++ zeroTail))).union h_prev := by
            rw [hh14, List.nil_append, ← hspR.2, gh_union_assoc]
          let rb15 := { rb14 with x0 := 8#64 }
          let rb16 := rb15.writeReg64 .x13 rand64
          let rb17 := { rb16 with x14 := s ^^^ rand64 }
          let rb18 := { rb17 with x14 := s }
          let rb19 := { rb18 with x0 := base }
          let rb20 := { rb19 with x1 := 4096#64 }
          let rb21 := { rb20 with x8 := SYS_MUNMAP }
          let rb22 := { rb21 with x0 := 0#64 }
          let rb23 := { rb22 with x0 := s }
          let ct_gr1 := ct_gr0 ++
            [.pc (testCodeBase + 56#64), .svcObs SYS_GETRANDOM [base, 8#64, 0#64],
              .memWrite base 8, .syscall (.getrandom 8 0#32 8#64)]
          have s15_exec := allocCtExec_ldr64_slice (model := .classicCt) horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (vm := vm1) (ct := ct_gr1) (dit := dit)
            (rb := rb15) (base := base) (pfx := []) (chunk8 := randBytes) (suf := zeroTail)
            (h_prev := h_prev) (off := 60)
            hcode (by decide) (by decide) (by decide) dec_ldrX13X12_0 (by decide) rfl
            rfl hrand_len (by simp only [List.length_nil, zeroTail, List.length_replicate]; decide)
            (Or.inr rfl) hd_pgR_prev
          have hxor_cancel : (s ^^^ rand64) ^^^ rand64 = s := by
            rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
          let ct_l := ct_gr1 ++ [.pc (testCodeBase + 60#64), .memRead (base + 0#64) 8]
          have s16_exec := allocCtExec_pure_classic horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h14) (vm := vm1) (ct := ct_l) (dit := dit)
            (rb := rb16) (rb' := rb17) (nextPc := testCodeBase + 68#64) (vals := [s, rand64]) (off := 64)
            hcode (by decide) (by decide) (by decide) dec_eorX14X11X13
            (by rw [evalPure_eor_reg]; rfl)
            (hvals := fun st hst => by
              simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]; rfl)
          have s17_exec := allocCtExec_pure_classic horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h14) (vm := vm1)
            (ct := ct_l ++ [.pc (testCodeBase + 64#64)]) (dit := dit)
            (rb := rb17) (rb' := rb18) (nextPc := testCodeBase + 72#64) (vals := [s ^^^ rand64, rand64]) (off := 68)
            hcode (by decide) (by decide) (by decide) dec_eorX14X14X13
            (by rw [evalPure_eor_reg]; change some (_, { rb17 with x14 := (s ^^^ rand64) ^^^ rand64 }) = _; rw [hxor_cancel]; rfl)
            (hvals := fun st hst => by
              simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]; rfl)
          let ct_x := ct_l ++ [.pc (testCodeBase + 64#64)] ++ [.pc (testCodeBase + 68#64)]
          have s18_exec := allocCtExec_pure_classic horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h14) (vm := vm1) (ct := ct_x) (dit := dit)
            (rb := rb18) (rb' := rb19) (nextPc := testCodeBase + 76#64) (vals := [0#64, base]) (off := 72)
            hcode (by decide) (by decide) (by decide) dec_movX0X12
            (by rw [evalPure_mov_reg]; rfl)
            (hvals := fun st hst => by
              simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]; rfl)
          have s19_exec := allocCtExec_pure_classic horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h14) (vm := vm1)
            (ct := ct_x ++ [.pc (testCodeBase + 72#64)]) (dit := dit)
            (rb := rb19) (rb' := rb20) (nextPc := testCodeBase + 80#64) (vals := []) (off := 76)
            hcode (by decide) (by decide) (by decide) dec_movzX1_4096
            (by rw [evalPure_movz]; rfl)
            (hvals := fun _ _ => rfl)
          have s20_exec := allocCtExec_pure_classic horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h14) (vm := vm1)
            (ct := ct_x ++ [.pc (testCodeBase + 72#64)] ++ [.pc (testCodeBase + 76#64)]) (dit := dit)
            (rb := rb20) (rb' := rb21) (nextPc := testCodeBase + 84#64) (vals := []) (off := 80)
            hcode (by decide) (by decide) (by decide) dec_movzX8_215
            (by rw [evalPure_movz]; rfl)
            (hvals := fun _ _ => rfl)
          have s21_exec := AllocCtExec.step_munmap .classicCt oracle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 84#64) (vm := vm1)
            (ct := ct_x ++ [.pc (testCodeBase + 72#64)] ++ [.pc (testCodeBase + 76#64)] ++
              [.pc (testCodeBase + 80#64)])
            (dit := dit) (rb := rb21) (h_free := rwGroundHeap base pageRand) (h_rest := h_prev)
            ⟨codeBytesLoaded_isRxWord hcode (by decide),
              (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
            (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
            rfl hvalid_base.2.2.2.1 (show 0 < (4096#64 : BitVec 64).toNat by decide)
            (by change base.toNat + AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT
                rw [pageAlignUp_4096]; exact hvalid_base.2.2.2.2.1)
            (by change (vm1.toMem.allPerm (fun p => !p.frozen) base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat)) = true
                rw [pageAlignUp_4096]; exact (afterMmapAnon_4k_props hinv0 hvm0 hvalid_base).2.1)
            (rwGroundHeap_munmap_cover base pageRand (hpageRand_len.trans pageAlignUp_4096.symm))
          rw [show AsmCore.pageAlignUp rb21.x1.toNat = 4096 from pageAlignUp_4096] at s21_exec
          let vm2 := vm1.afterMunmap base 4096
          let ct_u := ct_x ++ [.pc (testCodeBase + 72#64)] ++ [.pc (testCodeBase + 76#64)] ++
            [.pc (testCodeBase + 80#64)] ++ [.pc (testCodeBase + 84#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64]]
          have s22_exec := allocCtExec_pure_classic horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2) (ct := ct_u) (dit := dit)
            (rb := rb22) (rb' := rb23) (nextPc := testCodeBase + 92#64) (vals := [0#64, s]) (off := 88)
            hcode (by decide) (by decide) (by decide) dec_movX0X14
            (by rw [evalPure_mov_reg]; rfl)
            (hvals := fun st hst => by
              simp only [nonDitDataVals, CpuState.readReg, ← MachineRegs.readReg64_ofState, hst]; rfl)
          have s23_exec := allocCtExec_ret_anyDit (model := .classicCt) horacle
            (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2)
            (ct := ct_u ++ [.pc (testCodeBase + 88#64)]) (dit := dit) (rb := rb23) (off := 92)
            hcode (by decide) (by decide) (by decide) (Or.inr rfl)
          refine AllocCtExec.toRand (allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb14, by rw [hh]; exact hh14_pg⟩)
            (allocCtExec_seq s15_exec (fun _ _ ⟨hrb, _, hh⟩ => ⟨hrb, hh.trans hh14_pg.symm⟩)
            (s16_exec.bind_fixed (s17_exec.bind_fixed (s18_exec.bind_fixed (s19_exec.bind_fixed
            (allocCtExec_seq s20_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, hd_pgR_prev, hh.trans hh14_pg⟩)
            (s21_exec.bind_fixed (s22_exec.bind_fixed
            (allocCtExec_conseq_post s23_exec fun pc' vm' ct' dit' sf h_post hfpcr_sf ⟨hpc', _, hct', hdit', hrb', _⟩ => by
              have htr : ct' = classicAllocGetrandomTrace oracle envPub := by
                rw [hct']
                unfold classicAllocGetrandomTrace
                dsimp only [ct_u, ct_x, ct_l, ct_gr1, ct_gr0, ct_a]
                simp only [BitVec.add_zero, List.append_assoc, List.cons_append, List.nil_append]
                rfl
              have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
                apply ccPreserved_of_regs_eq (hfpcr := hfpcr_sf.trans hinv0.1.2.2.2.symm) <;> (rw [hrb']; rfl)
              refine ⟨by rw [hpc']; exact hlr0, htr, hdit', hcc, trivial,
                Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
                ⟨rfl, by rw [← MachineRegs.readReg64_ofState, hrb']; rfl⟩⟩))))))))))))))))

/-! ## 4. Positive Test 3: `.armFeatDitPlusFmov .callerEnabled` + `.linuxAlloc` (Bitwise `FMOV` + `mmap`) -/

private def fmovAllocWords : List (BitVec 32) :=
  [ wordMovX10X0, wordFmovD0X1, wordFmovX11D0,
    wordMovzX0_0, wordMovzX1_4096, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222,
    svc0InstrWord,
    wordMovzX1_4096, wordMovzX8_215, svc0InstrWord,
    wordEorX0X10X11, wordRet ]

private abbrev fmovAllocBytes : List (BitVec 8) := codeWords fmovAllocWords

private def fmovAllocTrace (oracle : AllocOracle) (envPub : LinuxVmPub) : List Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64), .pc (testCodeBase + 32#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  ct0 ++
    [ .pc (testCodeBase + 36#64),
      .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
      .pc (testCodeBase + 40#64), .pc (testCodeBase + 44#64),
      .pc (testCodeBase + 48#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64],
      .pc (testCodeBase + 52#64), .pc (testCodeBase + 56#64) ]

/-- Positive Test 3: Under `LeakageModel.armFeatDitPlusFmov .callerEnabled` + `EnvModel.linuxAlloc`,
    routing the secret through bitwise `FMOV D0, X1; FMOV X11, D0` prior to non-fixed `SYS_mmap`
    exercises `model.stepEffects` stripping `.nonDit` on bitwise `FMOV` before `AllocQuery.ofState`,
    and proves full `ComputesCT (.armFeatDitPlusFmov .callerEnabled) .linuxAlloc`. -/
theorem fmovAlloc_computesCt :
    ComputesCT (.armFeatDitPlusFmov .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase fmovAllocBytes) testCodeBase
      (fun p s => p ^^^ s) regPairEnc .sysv allocEntryInv := by
  refine computesCt_linuxAlloc_of_allocCtExec (.armFeatDitPlusFmov .callerEnabled)
    (CodeBytesLoaded testCodeBase fmovAllocBytes) testCodeBase
    (fun p s => p ^^^ s) regPairEnc .sysv
    (fun _ => allocEntryInv_wf)
    (regPairEnc_total_linuxAlloc (by decide))
    (fun oracle _ envPub _ _ => fmovAllocTrace oracle envPub)
    (fun _ _ _ _ _ => true)
    (fun _ _ _ _ _ => rfl)
    ?_
  intro oracle horacle cenv envPub _ p _ s R s0 h_pre h_fr hentry hpub hpre_dsl _ _ _
  have hdit0 : cenv.dit = true := by
    have h1 := hentry.2.2.1.1; have h2 := congrArg CallEnv.dit hentry.2.1
    rw [← h2]; exact h1
  rw [hdit0]
  have hcode : CodeBytesLoaded testCodeBase fmovAllocBytes s0.mem := hentry.2.2.2.2.1
  have hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase fmovAllocBytes) s0.icache := hentry.2.2.2.2.2
  have hinv0 : allocEntryInv s0 := hentry.2.2.2.1
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hlr0 : (MachineRegs.ofState s0).readReg64 .lr = cenv.lr := by
    rw [MachineRegs.readReg64_ofState]; exact congrArg CallEnv.lr hentry.2.1
  let rb0 := MachineRegs.ofState s0
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hvm0 : AllocVmPub.ofState s0 = vm0 := by
    rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
  let rb1 := { rb0 with x10 := p }
  let rb2 := rb1.writeVReg128 0#5 (s.zeroExtend 128)
  let rb3 := { rb2 with x11 := s }
  let rb4 := { rb3 with x0 := 0#64 }
  let rb5 := { rb4 with x1 := 4096#64 }
  let rb6 := { rb5 with x2 := MMAP_PROT_RW }
  let rb7 := { rb6 with x3 := MMAP_FLAGS_PRIVATE_ANON }
  let rb8 := { rb7 with x5 := 0#64 }
  let rb9 := { rb8 with x8 := SYS_MMAP }
  let h0 : GroundHeap := toGroundHeap Specs.Dsl.Heap.empty
  have hrb0_x0 : rb0.x0 = p := hx0
  have hrb1_x1 : rb1.readReg64 (Reg.fromZRBits 1#5) = s := hx1
  have hrb2_d0 : rb2.readVReg64 0#5 = s := by
    change ((rb1.simd.write 0#5 (s.zeroExtend 128)).read 0#5).truncate 64 = s
    simp only [SimdRegs.read, SimdRegs.write]
    bv_omega
  have s0_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0) (ct := [])
    (rb := rb0) (rb' := rb1) (nextPc := testCodeBase + 4#64) (off := 0)
    hcode (by decide) (by decide) (by decide) dec_movX10X0
    (by rw [evalPure_mov_reg]; change some (_, rb0.writeReg64 .x10 rb0.x0) = _; rw [hrb0_x0]; rfl)
  have s1_exec := allocCtExec_fmov_plusFmov (ditPol := .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64)])
    (rb := rb1) (rb' := rb2) (nextPc := testCodeBase + 8#64) (vals := [s]) (off := 4)
    hcode (by decide) (by decide) (by decide) dec_fmovD0X1 (by decide)
    (by
      change evalFmovGprVecPure? (testCodeBase + 4#64) true 0b01#2 0b00#2 0b111#3 1#5 0#5 rb1 =
        some (testCodeBase + 8#64, rb2)
      unfold evalFmovGprVecPure?
      simp only [show (0b111#3 == 0b110#3) = false from rfl,
        show (0b111#3 == 0b111#3) = true from rfl,
        show (!true && 0b01#2 == 0b00#2 && 0b00#2 == 0b00#2) = false from rfl,
        show (true && 0b01#2 == 0b01#2 && 0b00#2 == 0b00#2) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, hrb1_x1]
      rfl)
    (fun st hst => by simp only [nonDitDataVals, ← MachineRegs.readReg64_ofState, hst, hrb1_x1]; rfl)
    (by simp)
  have s2_exec := allocCtExec_fmov_plusFmov (ditPol := .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64)])
    (rb := rb2) (rb' := rb3) (nextPc := testCodeBase + 12#64) (vals := [s]) (off := 8)
    hcode (by decide) (by decide) (by decide) dec_fmovX11D0 (by decide)
    (by
      change evalFmovGprVecPure? (testCodeBase + 8#64) true 0b01#2 0b00#2 0b110#3 0#5 11#5 rb2 =
        some (testCodeBase + 12#64, rb3)
      unfold evalFmovGprVecPure?
      simp only [show (0b110#3 == 0b110#3) = true from rfl,
        show (!true && 0b01#2 == 0b00#2 && 0b00#2 == 0b00#2) = false from rfl,
        show (true && 0b01#2 == 0b01#2 && 0b00#2 == 0b00#2) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, hrb2_d0]
      rfl)
    (fun st hst => by simp only [nonDitDataVals, ← MachineRegs.readVReg64_ofState, hst, hrb2_d0]; rfl)
    (by simp)
  have s3_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)])
    (rb := rb3) (rb' := rb4) (nextPc := testCodeBase + 16#64) (off := 12)
    hcode (by decide) (by decide) (by decide) dec_movzX0_0
    (by rw [evalPure_movz]; rfl)
  have s4_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64)])
    (rb := rb4) (rb' := rb5) (nextPc := testCodeBase + 20#64) (off := 16)
    hcode (by decide) (by decide) (by decide) dec_movzX1_4096
    (by rw [evalPure_movz]; rfl)
  have s5_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
    (rb := rb5) (rb' := rb6) (nextPc := testCodeBase + 24#64) (off := 20)
    hcode (by decide) (by decide) (by decide) dec_movzX2_3
    (by rw [evalPure_movz]; rfl)
  have s6_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64)])
    (rb := rb6) (rb' := rb7) (nextPc := testCodeBase + 28#64) (off := 24)
    hcode (by decide) (by decide) (by decide) dec_movzX3_22
    (by rw [evalPure_movz]; rfl)
  have s7_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64)])
    (rb := rb7) (rb' := rb8) (nextPc := testCodeBase + 32#64) (off := 28)
    hcode (by decide) (by decide) (by decide) dec_movzX5_0
    (by rw [evalPure_movz]; rfl)
  have s8_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
    (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64)])
    (rb := rb8) (rb' := rb9) (nextPc := testCodeBase + 36#64) (off := 32)
    hcode (by decide) (by decide) (by decide) dec_movzX8_222
    (by rw [evalPure_movz]; rfl)
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64), .pc (testCodeBase + 32#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  have s9_exec := AllocCtExec.step_mmap_anon_rw (.armFeatDitPlusFmov .callerEnabled) horacle
    (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 36#64) (vm := vm0) (ct := ct0)
    (dit := true) (rb := rb9) (h_prev := GroundHeap.empty)
    ⟨codeBytesLoaded_isRxWord hcode (by decide),
      (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
    (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
    rfl rfl rfl (allocEntryInv_mmapReady hinv0 hvm0)
  rw [show AsmCore.pageAlignUp rb9.x1.toNat = 4096 from pageAlignUp_4096] at s9_exec
  refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst], hh⟩)
    (s0_exec.bind_fixed (s1_exec.bind_fixed (s2_exec.bind_fixed (s3_exec.bind_fixed
    (s4_exec.bind_fixed (s5_exec.bind_fixed (s6_exec.bind_fixed (s7_exec.bind_fixed (s8_exec.bind_fixed
    (s9_exec.bind_state fun pc9 vm9 ct9 dit9 st9 h9 ⟨hpc9, hvm9, hct9, hdit9, hvalid_base, hrb9, hd_bp, hh9⟩ => by
      let h_prev := GroundHeap.empty
      subst hpc9; subst hvm9; subst hct9; subst hdit9
      let rb10 := { rb9 with x0 := base }
      let rb11 := { rb10 with x1 := 4096#64 }
      let rb12 := { rb11 with x8 := SYS_MUNMAP }
      let rb13 := { rb12 with x0 := 0#64 }
      let rb14 := { rb13 with x0 := p ^^^ s }
      let ct_a := ct0 ++ [.pc (testCodeBase + 36#64),
        .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
      have s10_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h9) (vm := vm1) (ct := ct_a)
        (rb := rb10) (rb' := rb11) (nextPc := testCodeBase + 44#64) (off := 40)
        hcode (by decide) (by decide) (by decide) dec_movzX1_4096
        (by rw [evalPure_movz]; rfl)
      have s11_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h9) (vm := vm1)
        (ct := ct_a ++ [.pc (testCodeBase + 40#64)])
        (rb := rb11) (rb' := rb12) (nextPc := testCodeBase + 48#64) (off := 44)
        hcode (by decide) (by decide) (by decide) dec_movzX8_215
        (by rw [evalPure_movz]; rfl)
      have s12_exec := AllocCtExec.step_munmap (.armFeatDitPlusFmov .callerEnabled) oracle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 48#64) (vm := vm1)
        (ct := ct_a ++ [.pc (testCodeBase + 40#64)] ++ [.pc (testCodeBase + 44#64)])
        (dit := true) (rb := rb12) (h_free := rwGroundHeap base (List.replicate 4096 0#8)) (h_rest := h_prev)
        ⟨codeBytesLoaded_isRxWord hcode (by decide),
          (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
        (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
        rfl hvalid_base.2.2.2.1 (show 0 < (4096#64 : BitVec 64).toNat by decide)
        (by change base.toNat + AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT
            rw [pageAlignUp_4096]; exact hvalid_base.2.2.2.2.1)
        (by change (vm1.toMem.allPerm (fun p => !p.frozen) base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat)) = true
            rw [pageAlignUp_4096]; exact (afterMmapAnon_4k_props hinv0 hvm0 hvalid_base).2.1)
        (rwGroundHeap_munmap_cover base (List.replicate 4096 0#8)
          (List.length_replicate.trans pageAlignUp_4096.symm))
      rw [show AsmCore.pageAlignUp rb12.x1.toNat = 4096 from pageAlignUp_4096] at s12_exec
      let vm2 := vm1.afterMunmap base 4096
      let ct_u := ct_a ++ [.pc (testCodeBase + 40#64)] ++ [.pc (testCodeBase + 44#64)] ++
        [.pc (testCodeBase + 48#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64]]
      have s13_exec := allocCtExec_pure_dit (model := .armFeatDitPlusFmov .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2) (ct := ct_u)
        (rb := rb13) (rb' := rb14) (nextPc := testCodeBase + 56#64) (off := 52)
        hcode (by decide) (by decide) (by decide) dec_eorX0X10X11
        (by rw [evalPure_eor_reg]; rfl)
      have s14_exec := allocCtExec_ret_anyDit (model := .armFeatDitPlusFmov .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2)
        (ct := ct_u ++ [.pc (testCodeBase + 52#64)]) (dit := true) (rb := rb14) (off := 56)
        hcode (by decide) (by decide) (by decide) (Or.inl rfl)
      refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb9, hh⟩)
        (s10_exec.bind_fixed
        (allocCtExec_seq s11_exec (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, hd_bp, hh.trans hh9⟩)
        (s12_exec.bind_fixed (s13_exec.bind_fixed
        (allocCtExec_conseq_post s14_exec fun pc' vm' ct' dit' sf h_post hfpcr_sf ⟨hpc', _, hct', hdit', hrb', _⟩ => by
          have htr : ct' = fmovAllocTrace oracle envPub := by
            rw [hct']
            unfold fmovAllocTrace
            dsimp only [ct_u, ct_a]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rfl
          have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
            apply ccPreserved_of_regs_eq (hfpcr := hfpcr_sf.trans hinv0.1.2.2.2.symm)
            all_goals first
              | (rw [hrb']; rfl)
              | (rw [hrb']; simp [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
                  rb2, rb1, MachineRegs.readVReg64, MachineRegs.readVReg128, MachineRegs.writeVReg128,
                  SimdRegs.read, SimdRegs.write])
          refine ⟨by rw [hpc']; exact hlr0, htr, hdit', hcc, trivial,
            Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
            ⟨rfl, by rw [← MachineRegs.readReg64_ofState, hrb']; rfl⟩⟩)))))))))))))))

/-! ## 5. Positive Tests 4a & 4b: Direct `ReachesEffHistInv` and `ComputesCTDeclass` under `.linuxAlloc` -/

/-- Entry invariant for direct `ReachesEffHistInv` test: `allocEntryInv` plus at least 2 free
    64 GiB virtual-address slots (`countFreeVaSlotsAt .gib64`). -/
private def histEntryInv (s0 : State) : Prop :=
  allocEntryInv s0 ∧ 2 ≤ countFreeVaSlotsAt .gib64 s0.mem

private theorem histEntryInv_wf {s0 : State} (h : histEntryInv s0) : WellFormedEntry s0 :=
  allocEntryInv_wf h.1

private theorem regPairEnc_total_histAlloc {model : LeakageModel} {ws : List (BitVec 32)}
    (hlen0 : 4 * ws.length ≤ 4096) :
    regPairEnc.TotalOnSecrets model .linuxAlloc (CodeBytesLoaded testCodeBase (codeWords ws)) testCodeBase
      histEntryInv := by
  let code := codeWords ws
  have hlen : code.length ≤ 4096 := by rw [codeWords_length]; exact hlen0
  have hva : testCodeBase.toNat + code.length ≤ USER_VA_LIMIT := by
    have h1 : testCodeBase.toNat = 0x1000 := rfl
    have h2 : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega
  have hload : CodeBytesLoaded testCodeBase code (mkRxCodeMem testCodeBase code) :=
    mkRxCodeMem_loaded testCodeBase code (by have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl; omega)
  have huva : Specs.Dsl.UserVaMapped (mkRxCodeMem testCodeBase code) :=
    mkRxCodeMem_userVa testCodeBase code hva
  have hval4 : ValidMmapAddr (mkRxCodeMem testCodeBase code) 0x20000#64 4096 :=
    mkRxCodeMem_validMmapAddr_at ws 0x20000#64 4096 hlen0
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hvaSlots : 2 ≤ countFreeVaSlotsAt .gib64 (mkRxCodeMem testCodeBase code) := by
    have hge := countFreeVaSlots_ge_3998_of_window (m := mkRxCodeMem testCodeBase code)
      (wLo := 0) (wLen := 0) (by decide) fun a ha _ => by
        have hout : ¬ (a - testCodeBase).toNat < code.length := by
          have hbase_v : testCodeBase.toNat = 0x1000 := rfl
          have ha_lt := a.isLt
          rw [BitVec.toNat_sub]; omega
        simp only [Mem.perm, mkRxCodeMem, hout, ↓reduceDIte]
    rw [countFreeVaSlotsAt_gib64]
    omega
  have hpre_mk : ∀ (s0 : State) (p s : BitVec 64),
      s0.readReg64 .x0 = p → s0.readReg64 .x1 = s →
      s0.mem ⊨ regPairEnc.pre () p s s0 ∗ Specs.Dsl.emp := by
    intro s0 p s hx0 hx1
    exact ⟨Specs.Dsl.Heap.empty,
      ⟨Specs.Dsl.Heap.empty, Specs.Dsl.Heap.empty,
        ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
         fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩,
        rfl, ⟨rfl, hx0, hx1⟩, rfl⟩,
      dslHeap_empty_matches _⟩
  refine ⟨⟨0#64⟩, fun _ => ⟨0#64⟩, linuxAlloc_valid_nonempty,
    fun _ => ⟨0x2000#64, (), by decide, trivial⟩, ?_, ?_⟩
  · intro sp loc p hsp _
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    have hcpu0 : model.entryCpu cpu0 := by
      cases model
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
      · exact (by decide : cpu0.Valid)
    let sRef : State :=
      { sp := sp, pc := testCodeBase, mem := mkRxCodeMem testCodeBase code,
        os := { physMemAvail := 65536 } }
    refine ⟨0#64, 0#32, cpu0, EnvModel.linuxAlloc.pubState sRef, fun lr dit exclFails fpsr hdit s => ?_⟩
    let cenv : CallEnv := { sp, lr, tpidrEl0 := 0#64, dit, exclFails, fpcr := 0#32, fpsr, cpu := cpu0 }
    let s0 : State :=
      { regs := ((RegFile.empty.write 30#5 lr).write 0#5 p).write 1#5 s
        sp := sp, pc := testCodeBase, tpidrEl0 := 0#64, dit := dit, exclFails := exclFails,
        fpcr := 0#32, fpsr := fpsr, cpu := cpu0
        mem := mkRxCodeMem testCodeBase code, os := { physMemAvail := 65536 } }
    refine ⟨s0, Specs.Dsl.emp,
      ⟨⟨rfl, rfl, by simp [CpuState.spAligned, s0, hsp], rfl⟩,
       by simp [CallEnv.ofState, s0, CpuState.readReg64, RegFile.read, RegFile.write],
       ⟨hdit, hcpu0⟩, ⟨⟨⟨huva, ⟨by show (0#64 &&& ~~~0#64) = 0#64; decide,
         by show (0#64 &&& ~~~SIGABRT_MASK) = 0#64; decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, by simp [s0],
         ⟨0x20000#64, hval4⟩⟩, hvaSlots⟩, hload, fun _ _ => rfl⟩,
      rfl,
      hpre_mk s0 p s (by simp [s0, CpuState.readReg64, RegFile.read, RegFile.write])
        (by simp [s0, CpuState.readReg64, RegFile.read, RegFile.write])⟩
  · intro cenv envPub loc p s₁ R₁ s0₁ _ hOk hpub hsat₁ s₂
    let s0₂ : State := { s0₁ with regs := s0₁.regs.write 1#5 s₂ }
    have hsat₂ : s0₂.mem ⊨ regPairEnc.pre loc p s₂ s0₂ ∗ R₁ := by
      rcases hsat₁ with ⟨h_all, ⟨h_p, h_r, hd, rfl, ⟨rfl, hx0, _⟩, hr⟩, hm⟩
      exact ⟨Specs.Dsl.Heap.empty.union h_r,
        ⟨Specs.Dsl.Heap.empty, h_r, hd, rfl,
          ⟨rfl, by simpa [s0₂, CpuState.readReg64, RegFile.read, RegFile.write] using hx0,
           by simp [s0₂, CpuState.readReg64, RegFile.read, RegFile.write]⟩, hr⟩, hm⟩
    have hcenv₂ : CallEnv.ofState s0₂ = cenv := by
      have h1 := hOk.2.1
      rw [← h1]
      simp [CallEnv.ofState, s0₂, CpuState.readReg64, RegFile.read, RegFile.write]
    exact ⟨s0₂, R₁,
      ⟨hOk.1, hcenv₂, hOk.2.2.1, hOk.2.2.2.1, hOk.2.2.2.2⟩, hpub, hsat₂⟩

private def histInvAllocWords : List (BitVec 32) :=
  [ wordMovX10X0, wordMovX11X1,
    wordMovzX0_0, wordMovzX1_4096, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222,
    svc0InstrWord,
    wordMovzX1_4096, wordMovzX8_215, svc0InstrWord,
    wordEorX0X10X11, wordRet ]

private abbrev histInvAllocBytes : List (BitVec 8) := codeWords histInvAllocWords

private def histInvAllocTrace (oracle : AllocOracle) (envPub : LinuxVmPub) : List Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  ct0 ++
    [ .pc (testCodeBase + 32#64),
      .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
      .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
      .pc (testCodeBase + 44#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64],
      .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64) ]

/-- Helper: single pure/RET instruction step in `ReachesEffHistInv (EnvModel.linuxAlloc.step oracle)`
    under `.armFeatDit .callerEnabled`, preserving `AllocVmPub`, `KeepsFrozen`, `tpidrEl0`, and
    `exclFails`. -/
private theorem histInv_step_pure_dit
    {oracle : AllocOracle} {s0 : State} {ws : List (BitVec 32)}
    {off : Nat} {word : BitVec 32} {inst : Instr}
    {vm : AllocVmPub} {ct0 : List Effect} {rb rb' : MachineRegs} {nextPc : BitVec 64}
    (hcode : CodeBytesLoaded testCodeBase (codeWords ws) s0.mem)
    (hoff : off + 4 ≤ 4 * ws.length)
    (halign : (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hword : ws[off / 4]? = some word)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? (testCodeBase + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hnot_stxr : isStxrInstr inst = false := by decide)
    (hdet : isDetPureInst inst = true := by decide)
    (hnm : isMovprfxInst inst = false := by decide)
    (hmov_pres : ∀ s : State, (execInstPure inst s).sve = s.sve := by intro _; rfl)
    (hdiv : off % 4 = 0 := by decide)
    (hic0 : CodeIcacheSynced (CodeBytesLoaded testCodeBase (codeWords ws)) s0.icache := by assumption)
    (hcpu : instrSupportedBy CpuProfile.baseline inst = true := by decide) :
    let pc := testCodeBase + BitVec.ofNat 64 off
    let Pst := fun (p : BitVec 64) (r : MachineRegs) (st : State) =>
      st.pc = p ∧ MachineRegs.ofState st = r ∧ AllocVmPub.ofState st = vm ∧
      KeepsFrozen s0.mem st.mem ∧
      (∀ a, (s0.mem.perm a).frozen = true → s0.icache a = .synced → st.icache a = .synced) ∧
      st.tpidrEl0 = s0.tpidrEl0 ∧ st.exclFails = s0.exclFails ∧
      st.dit = true ∧ st.fpcr = 0#32 ∧ st.sve.pendingMovprfx = none
    ReachesEffHistInv (EnvModel.linuxAlloc.step oracle)
      ((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem)
      (fun _ _ => False) (Pst pc rb) (fun _ => Pst nextPc rb') pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ ditOwn .full true ∗ memCreditsUnbounded) ∗
        regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ syscallTraceIgnored ∗ ditOwn .full true ∗ memCreditsUnbounded) ∗
        regsOwn rb') := by
  intro pc Pst
  have hrx : isRxWord s0.mem pc = true := codeBytesLoaded_isRxWord hcode hoff
  have hic_w : ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced :=
    codeIcacheSynced_word_of_isRxWord hic0 (fun _ hm => codeBytesLoaded_isRxWord hm hoff)
  have hfetch0 : fetchMemStatic s0.mem pc = some inst :=
    (codeBytesLoaded_fetchWord hcode hoff halign hword hdiv).trans hdec
  have hnot_svc : inst ≠ .system false 0#16 := fun h => by subst h; cases heval
  have heff_step : EffStep (fun d => d = [.pc pc]) (fun d => d = true) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full true ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn .full true ∗ memCreditsUnbounded) :=
    EffStep.ct_unbounded (ct0 := ct0) (ctD := [.pc pc]) (dq := .full) (dit := true)
      (Pdelta := fun d => d = [.pc pc])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl)
  have hdet_core : ∀ st : State, execInstCore inst st = .det (execInstPure inst st) := by
    intro st
    cases inst with
    | sve sv => cases sv <;> first | rfl | cases hdet
    | sysReg isRead sysreg _ =>
      cases isRead with
      | true => rfl
      | false =>
        by_cases hfp : sysreg = 0x5a20#15
        · subst hfp; simp [isDetPureInst] at hdet
        · simp [execInstCore]
    | _ => rfl
  have hbase_step :
      ReachesEffHistInv (EnvModel.linuxAlloc.step oracle)
        ((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem)
        (fun _ _ => False) (Pst pc rb) (fun _ => Pst nextPc rb') pc
        (codeAt pc (leBytes32 word) ∗
          (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full true ∗ memCreditsUnbounded) ∗
          regsOwn rb)
        (fun pc' => ⌜pc' = nextPc⌝ ∗
          (effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn .full true ∗ memCreditsUnbounded) ∗
          regsOwn rb') :=
    ReachesEffHistInv.step_pure_instr halign hdec heff_step
      (hprog := fun {eff} {st} hrun ⟨hpc, _, _, hkf, hic, _, _, _, _, hmov⟩ => by
        have hfs : Program.pureMem.fetchState st = some inst := by
          rw [fetchState_eq_of_keepsFrozen_rx_word hkf
            (fun i hi => hic _ (by rw [hpc, isRxWord_perm_at hrx i hi]; rfl) (hpc ▸ hic_w i hi))
            (hpc ▸ hrx), hpc]
          exact hfetch0
        have hfs_a : Program.alloc.fetchState st = some inst := hfs
        have hrel : (execInst inst st).Rel (execInstPure inst st) := by
          simp [execInst, hmov, hdet_core st, ExecResult.Rel]
        refine ⟨execInstPure inst st, Step.exec hrun hfs_a hnot_svc hrel, ?_⟩
        intro halloc
        unfold isAllocSvc at halloc
        rw [hfs_a] at halloc
        split at halloc
        · rename_i h; injection h with hi; exact absurd hi hnot_svc
        · cases halloc)
      (href := fun _ st _ _ _ ⟨hpc, _, _, hkf, hic, _, _, _, _, _⟩ hsr => by
        have hfs : Program.pureMem.fetchState st = some inst := by
          rw [fetchState_eq_of_keepsFrozen_rx_word hkf
            (fun i hi => hic _ (by rw [hpc, isRxWord_perm_at hrx i hi]; rfl) (hpc ▸ hic_w i hi))
            (hpc ▸ hrx), hpc]
          exact hfetch0
        exact (step_pureMem_iff_alloc (fun h => by
          rw [hfs] at h; cases h; exact absurd rfl hnot_svc)).mpr hsr.1)
      (heval := fun st hrun hpc ⟨_, _, hvm, hkf, hic, htp, hex, _, hfpcr_st, hmov_st⟩ hrb hdit => by
        have hs_eq := evalPureInstr?_sound hpc hfpcr_st (by simpa only [hrb] using heval)
          (instrSupportedBy_of_baseline hcpu st.cpu)
        have hfs : Program.pureMem.fetchState st = some inst := by
          rw [fetchState_eq_of_keepsFrozen_rx_word hkf
            (fun i hi => hic _ (by rw [hpc, isRxWord_perm_at hrx i hi]; rfl) (hpc ▸ hic_w i hi))
            (hpc ▸ hrx), hpc]
          exact hfetch0
        have hbase : instEffectsBase st (execInstPure inst st) inst = [] :=
          instEffectsBase_eq_nil_of_isCtPureNoEff hpure
        have hcov : isDitCovered inst = true := isDitCovered_of_isCtPureNoEff hpure
        have hie : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem st
            (execInstPure inst st) = [.pc pc] := by
          simp only [LeakageModel.stepEffects, Arm64.stepEffects, hfs, hpc, instEffects,
            hbase, hdit, hcov, ↓reduceIte]
        have hrb' : MachineRegs.ofState (execInstPure inst st) = rb' := by
          rw [hs_eq]; exact MachineRegs.ofState_applyToState rb' st
        refine ⟨by rw [hs_eq]; exact hrun, by rw [hs_eq]; rfl,
          ⟨by rw [hs_eq]; rfl, hrb', (execInstPure_allocVmPub inst st).trans hvm,
           by rw [hs_eq]; exact hkf, by rw [hs_eq]; exact hic, by rw [hs_eq]; exact htp,
           by rw [hs_eq]; exact hex, (hdit_pres st).trans hdit, by rw [hs_eq]; exact hfpcr_st,
           by rw [hmov_pres st]; exact hmov_st⟩,
          hrb', hie,
          by rw [hs_eq]; rfl, by rw [hs_eq]; rfl, by rw [hs_eq]; rfl, by rw [hs_eq]; rfl,
          by rw [hs_eq]; rfl, by rw [hs_eq]; rfl, by rw [hs_eq]; rfl, by rw [hs_eq]; rfl,
          by rw [hs_eq]; rfl, by rw [hs_eq]; rfl, by rw [hs_eq]; rfl, by rw [hs_eq]; rfl,
          hdit_pres st⟩)
      hnot_svc (fun rt h => by subst h; cases heval) (hdet := hdet) (hnm := hnm)
  exact ReachesEffHistInv.conseq (by sep_perm) (fun _ h => h)
    (hbase_step.frame syscallTraceIgnored)
    (fun _ => by sep_perm) (fun _ _ h => h)

/-- Positive Test 4a: Proves `ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc` directly via
    `ReachesEffHistInv.{step_pure_instr, step_sys_mmap_anon_rw_zero_at .gib64, step_sys_munmap}`,
    `GroundHoldsAt.physMem_vaSlotsAt_holdsAt .gib64`, and
    `computesCt_linuxAlloc_of_reachesEffHistInv` (bypassing `AllocCtExec`). -/
theorem histInvAlloc_computesCt :
    ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase histInvAllocBytes) testCodeBase
      (fun p s => p ^^^ s) regPairEnc .sysv histEntryInv := by
  refine computesCt_linuxAlloc_of_reachesEffHistInv (.armFeatDit .callerEnabled)
    (CodeBytesLoaded testCodeBase histInvAllocBytes) testCodeBase
    (fun p s => p ^^^ s) regPairEnc .sysv
    (fun _ => histEntryInv_wf)
    (regPairEnc_total_histAlloc (by decide))
    (fun oracle _ envPub _ _ => histInvAllocTrace oracle envPub)
    (fun _ _ _ _ _ => true)
    ?_
  intro oracle horacle cenv envPub _ p _ s s0 h_pre hentry hpub hpre_dsl _
  have hdit0 : cenv.dit = true := by
    have h1 := hentry.2.2.1.1; have h2 := congrArg CallEnv.dit hentry.2.1
    rw [← h2]; exact h1
  rw [hdit0]
  have hcode : CodeBytesLoaded testCodeBase histInvAllocBytes s0.mem := hentry.2.2.2.2.1
  have hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase histInvAllocBytes) s0.icache := hentry.2.2.2.2.2
  have hinv0 : histEntryInv s0 := hentry.2.2.2.1
  rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
  have hlr0 : (MachineRegs.ofState s0).readReg64 .lr = cenv.lr := by
    rw [MachineRegs.readReg64_ofState]; exact congrArg CallEnv.lr hentry.2.1
  let rb0 := MachineRegs.ofState s0
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  have hvm0 : AllocVmPub.ofState s0 = vm0 := by
    rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
  let rb1 := { rb0 with x10 := p }
  let rb2 := { rb1 with x11 := s }
  let rb3 := { rb2 with x0 := 0#64 }
  let rb4 := { rb3 with x1 := 4096#64 }
  let rb5 := { rb4 with x2 := MMAP_PROT_RW }
  let rb6 := { rb5 with x3 := MMAP_FLAGS_PRIVATE_ANON }
  let rb7 := { rb6 with x5 := 0#64 }
  let rb8 := { rb7 with x8 := SYS_MMAP }
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
  let rb9 := { rb8 with x0 := base }
  let rb10 := { rb9 with x1 := 4096#64 }
  let rb11 := { rb10 with x8 := SYS_MUNMAP }
  let vm2 := vm1.afterMunmap base 4096
  let rb12 := { rb11 with x0 := 0#64 }
  let rb13 := { rb12 with x0 := p ^^^ s }
  let Pst (pc : BitVec 64) (vm : AllocVmPub) (rb : MachineRegs) (st : State) : Prop :=
    st.pc = pc ∧ MachineRegs.ofState st = rb ∧ AllocVmPub.ofState st = vm ∧
    KeepsFrozen s0.mem st.mem ∧
    (∀ a, (s0.mem.perm a).frozen = true → s0.icache a = .synced → st.icache a = .synced) ∧
    st.tpidrEl0 = s0.tpidrEl0 ∧ st.exclFails = s0.exclFails ∧
    st.dit = true ∧ st.fpcr = 0#32 ∧ st.sve.pendingMovprfx = none
  have hwf0 := histEntryInv_wf hinv0
  have hsig0 : SigStateInvState s0 := by
    refine ⟨hwf0.2.1.1, hwf0.2.1.2, ?_⟩
    have hr := hwf0.2.2.1
    cases hrl : s0.os.rlimits with
    | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl
  have hres0 : GroundHoldsAt s0 (toGroundHeap Specs.Dsl.Heap.empty)
      (physMem 4096 ∗ vaSlotsAt .gib64 2) := by
    rw [toGroundHeap_empty]
    have hbase_at := GroundHoldsAt.physMem_vaSlotsAt_holdsAt .gib64 hwf0.1 hsig0 hwf0.2.2.2
      (hmov := hentry.1.2.2.2)
    have hp_ge : 4096 ≤ s0.physMemAvail := by
      have := hinv0.1.2.1; change 4096 ≤ s0.os.physMemAvail; omega
    have hv_ge : 2 ≤ countFreeVaSlotsAt .gib64 s0.mem := hinv0.2
    refine hbase_at.entails ?_
    refine sepConj_mono ?_ ?_
    · rw [show s0.physMemAvail = 4096 + (s0.physMemAvail - 4096) by omega, physMem_add]
      exact sepConj_elim_left _ _
    · rw [show countFreeVaSlotsAt .gib64 s0.mem = 2 + (countFreeVaSlotsAt .gib64 s0.mem - 2) by omega,
        vaSlotsAt_add]
      exact sepConj_elim_left _ _
  -- Helper: split `codeAt testCodeBase histInvAllocBytes` into per-word `codeAt` chunks
  have hcode_split :
      codeAt testCodeBase histInvAllocBytes ⊢
        codeAt (testCodeBase + 0#64) (leBytes32 wordMovX10X0) ∗
        codeAt (testCodeBase + 4#64) (leBytes32 wordMovX11X1) ∗
        codeAt (testCodeBase + 8#64) (leBytes32 wordMovzX0_0) ∗
        codeAt (testCodeBase + 12#64) (leBytes32 wordMovzX1_4096) ∗
        codeAt (testCodeBase + 16#64) (leBytes32 wordMovzX2_3) ∗
        codeAt (testCodeBase + 20#64) (leBytes32 wordMovzX3_22) ∗
        codeAt (testCodeBase + 24#64) (leBytes32 wordMovzX5_0) ∗
        codeAt (testCodeBase + 28#64) (leBytes32 wordMovzX8_222) ∗
        codeAt (testCodeBase + 32#64) (leBytes32 svc0InstrWord) ∗
        codeAt (testCodeBase + 36#64) (leBytes32 wordMovzX1_4096) ∗
        codeAt (testCodeBase + 40#64) (leBytes32 wordMovzX8_215) ∗
        codeAt (testCodeBase + 44#64) (leBytes32 svc0InstrWord) ∗
        codeAt (testCodeBase + 48#64) (leBytes32 wordEorX0X10X11) ∗
        codeAt (testCodeBase + 52#64) (leBytes32 wordRet) := by
    unfold histInvAllocBytes histInvAllocWords
    repeat (rw [codeAt_codeWords_cons (by decide)])
    simp only [codeWords, codeAt_nil, sepConj_emp, BitVec.add_zero, BitVec.add_assoc]
    exact Entails.rfl
  -- Individual steps in `ReachesEffHistInv`:
  have hrb0_x0 : rb0.x0 = p := hx0
  have hrb0_x1 : rb0.x1 = s := hx1
  have hs0 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0) (ct0 := [])
    (rb := rb0) (rb' := rb1) (nextPc := testCodeBase + 4#64) (off := 0)
    hcode (by decide) (by decide) (by decide) dec_movX10X0
    (by rw [evalPure_mov_reg]; change some (_, rb0.writeReg64 .x10 rb0.x0) = _; rw [hrb0_x0]; rfl)
  have hs1 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0)
    (ct0 := [.pc (testCodeBase + 0#64)])
    (rb := rb1) (rb' := rb2) (nextPc := testCodeBase + 8#64) (off := 4)
    hcode (by decide) (by decide) (by decide) dec_movX11X1
    (by rw [evalPure_mov_reg]; change some (_, rb1.writeReg64 .x11 rb0.x1) = _; rw [hrb0_x1]; rfl)
  have hs2 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0)
    (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64)])
    (rb := rb2) (rb' := rb3) (nextPc := testCodeBase + 12#64) (off := 8)
    hcode (by decide) (by decide) (by decide) dec_movzX0_0
    (by rw [evalPure_movz]; rfl)
  have hs3 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0)
    (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)])
    (rb := rb3) (rb' := rb4) (nextPc := testCodeBase + 16#64) (off := 12)
    hcode (by decide) (by decide) (by decide) dec_movzX1_4096
    (by rw [evalPure_movz]; rfl)
  have hs4 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0)
    (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64)])
    (rb := rb4) (rb' := rb5) (nextPc := testCodeBase + 20#64) (off := 16)
    hcode (by decide) (by decide) (by decide) dec_movzX2_3
    (by rw [evalPure_movz]; rfl)
  have hs5 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0)
    (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
    (rb := rb5) (rb' := rb6) (nextPc := testCodeBase + 24#64) (off := 20)
    hcode (by decide) (by decide) (by decide) dec_movzX3_22
    (by rw [evalPure_movz]; rfl)
  have hs6 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0)
    (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64)])
    (rb := rb6) (rb' := rb7) (nextPc := testCodeBase + 28#64) (off := 24)
    hcode (by decide) (by decide) (by decide) dec_movzX5_0
    (by rw [evalPure_movz]; rfl)
  have hs7 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm0)
    (ct0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64)])
    (rb := rb7) (rb' := rb8) (nextPc := testCodeBase + 32#64) (off := 28)
    hcode (by decide) (by decide) (by decide) dec_movzX8_222
    (by rw [evalPure_movz]; rfl)
  -- Step 8: `SYS_mmap` via `ReachesEffHistInv.step_sys_mmap_anon_rw_zero_at .gib64`
  have hvalid_base : ValidMmapAddr vm0.toMem base 4096 := by
    have hready := allocEntryInv_mmapReady hinv0.1 hvm0
    have hf8 : fetchMemStatic s0.mem (testCodeBase + 32#64) = some (.system false 0#16) :=
      (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0
    let stFake : State :=
      { s0 with
        pc := testCodeBase + 32#64
        regs := (((((s0.regs.write 0#5 0#64).write 1#5 4096#64).write 2#5 MMAP_PROT_RW).write 3#5
          MMAP_FLAGS_PRIVATE_ANON).write 5#5 0#64).write 8#5 SYS_MMAP
        status := .Running }
    have h0' : stFake.readReg64 .x0 = 0#64 := by
      simp [stFake, CpuState.readReg64, RegFile.read, RegFile.write]
    have h1' : stFake.readReg64 .x1 = 4096#64 := by
      simp [stFake, CpuState.readReg64, RegFile.read, RegFile.write]
    have h2' : stFake.readReg64 .x2 = MMAP_PROT_RW := by
      simp [stFake, CpuState.readReg64, RegFile.read, RegFile.write]
    have h3' : stFake.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by
      simp [stFake, CpuState.readReg64, RegFile.read, RegFile.write]
    have h5' : stFake.readReg64 .x5 = 0#64 := by
      simp [stFake, CpuState.readReg64, RegFile.read, RegFile.write]
    have h8' : stFake.readReg64 .x8 = SYS_MMAP := by
      simp [stFake, CpuState.readReg64, RegFile.read, RegFile.write]
    have hspec := allocOracle_mmap_anon_spec (.armFeatDit .callerEnabled) horacle (s := stFake)
      (tr := ct0) (ct := ct0) (vm := vm0) rfl
      (by
        rw [fetchState_eq_fetchMem_of_word_synced (s := stFake)
          (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))]
        exact hf8)
      rfl hvm0 h8' h5' (by rw [h1', h2', h3']; exact hready) (hmov := hentry.1.2.2.2)
    simpa only [h0', h1', h2', h3', pageAlignUp_4096, base] using hspec.2.1
  let ctD_mmap : List Effect :=
    [.pc (testCodeBase + 32#64),
     .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
  have hs8 := ReachesEffHistInv.step_sys_mmap_anon_rw_zero_at .gib64
    (stepRel := EnvModel.linuxAlloc.step oracle)
    (stepEffects := (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem)
    (onExit := fun _ _ => False)
    (Pstate := Pst (testCodeBase + 32#64) vm0 rb8)
    (Pstate' := fun _ => Pst (testCodeBase + 36#64) vm1 rb9)
    (pc := testCodeBase + 32#64) (rb := rb8)
    (ct0 := ct0) (ctD := ctD_mmap) (dqDit := .full) (dit := true) (base := base)
    (by decide) rfl
    (show 0 < (4096#64 : BitVec 64).toNat by decide)
    (show Arm64.pageAlignUp (4096#64 : BitVec 64).toNat ≤ VaGranularity.gib64.slotBytes by decide)
    rfl (Or.inl rfl) rfl
    (hprog := fun {eff} {st} hrun ⟨hpc, hrb, _, hkf, hic_st, _, _, _, _, hmov⟩ => by
      have hrx8 : isRxWord s0.mem (testCodeBase + 32#64) = true := codeBytesLoaded_isRxWord hcode (by decide)
      have hic_w8 := codeIcacheSynced_word_of_isRxWord hic (pc := testCodeBase + 32#64)
        (fun _ hm => codeBytesLoaded_isRxWord hm (by decide))
      have hfs : Program.pureMem.fetchState st = some (.system false 0#16) := by
        rw [fetchState_eq_of_keepsFrozen_rx_word hkf
          (fun i hi => hic_st _ (by rw [hpc, isRxWord_perm_at hrx8 i hi]; rfl) (hpc ▸ hic_w8 i hi))
          (hpc ▸ hrx8), hpc]
        exact (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0
      have hfs_a : Program.alloc.fetchState st = some (.system false 0#16) := hfs
      have hx8 : st.readReg64 .x8 = SYS_MMAP := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have halloc : isAllocSvc Program.alloc st = true := by
        unfold isAllocSvc; rw [hfs_a]; simp [hx8, hmov]
      obtain ⟨s', hstep, hm⟩ := horacle eff st hrun halloc
      exact ⟨s', hstep, fun _ => hm⟩)
    (hpin := fun eff0 st s' hrun hpc ⟨_, hrb, hvm, hkf, hic_st, htp, hex, _, hfpcr_st, hmov⟩ hdit hct0 hsr => by
      have hx8 : st.readReg64 .x8 = SYS_MMAP := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hstep_pm : Step Program.pureMem st s' :=
        (step_pureMem_iff_alloc (fun _ => by rw [hx8]; simp [isAllocSyscallNr])).mpr hsr.1
      refine ⟨hstep_pm, fun hrun' hpc' => ?_⟩
      have hrx8 : isRxWord s0.mem (testCodeBase + 32#64) = true := codeBytesLoaded_isRxWord hcode (by decide)
      have hic_w8 := codeIcacheSynced_word_of_isRxWord hic (pc := testCodeBase + 32#64)
        (fun _ hm => codeBytesLoaded_isRxWord hm (by decide))
      have hfs : Program.pureMem.fetchState st = some (.system false 0#16) := by
        rw [fetchState_eq_of_keepsFrozen_rx_word hkf
          (fun i hi => hic_st _ (by rw [hpc, isRxWord_perm_at hrx8 i hi]; rfl) (hpc ▸ hic_w8 i hi))
          (hpc ▸ hrx8), hpc]
        exact (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0
      have hx0 : st.readReg64 .x0 = 0#64 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx1 : st.readReg64 .x1 = 4096#64 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx2 : st.readReg64 .x2 = MMAP_PROT_RW := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx3 : st.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx5 : st.readReg64 .x5 = 0#64 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hspec := allocOracle_mmap_anon_spec (.armFeatDit .callerEnabled) horacle hrun hfs hct0 hvm
        hx8 hx5 (by rw [hx1, hx2, hx3]; exact allocEntryInv_mmapReady hinv0.1 hvm0) (hmov := hmov)
      simp only [hx0, hx1, hx2, hx3] at hspec
      obtain ⟨_, _, _, hnext⟩ := hspec
      obtain ⟨_, _, _, _, hregs', hdit', htp', hex', hvm', hkf', heff'⟩ := hnext s' hsr
      have hrb9' : MachineRegs.ofState s' = rb9 := by rw [hregs', hrb]
      have hfpcr' : s'.fpcr = 0#32 :=
        (AllocCtExec.step_pureMem_svc_fpcr_eq hrun hfs hstep_pm).trans hfpcr_st
      refine ⟨by rw [← MachineRegs.readReg64_ofState, hrb9']; rfl,
        ⟨hpc', hrb9', hvm', keepsFrozen_trans hkf hkf',
         fun a hfr hs0 => step_pureMem_icache_synced_frozen hstep_pm
           (by have hc := hkf a hfr; simpa [Mem.perm, hc] using hfr) (hic_st a hfr hs0),
         htp'.trans htp, hex'.trans hex, hdit'.trans hdit, hfpcr',
         step_svc_pendingMovprfx_none hstep_pm hfs hmov⟩,
        hdit'.trans hdit, by rw [heff', hpc]; rfl⟩)
  rw [show Arm64.pageAlignUp rb8.x1.toNat = 4096 from pageAlignUp_4096] at hs8
  -- Steps 9..10: `MOVZ X1, #4096; MOVZ X8, #215`
  let ct_m := ct0 ++ ctD_mmap
  have hs9 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm1) (ct0 := ct_m)
    (rb := rb9) (rb' := rb10) (nextPc := testCodeBase + 40#64) (off := 36)
    hcode (by decide) (by decide) (by decide) dec_movzX1_4096
    (by rw [evalPure_movz]; rfl)
  have hs10 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm1)
    (ct0 := ct_m ++ [.pc (testCodeBase + 36#64)])
    (rb := rb10) (rb' := rb11) (nextPc := testCodeBase + 44#64) (off := 40)
    hcode (by decide) (by decide) (by decide) dec_movzX8_215
    (by rw [evalPure_movz]; rfl)
  -- Step 11: `SYS_munmap` via `ReachesEffHistInv.step_sys_munmap`
  let ct_u0 := ct_m ++ [.pc (testCodeBase + 36#64)] ++ [.pc (testCodeBase + 40#64)]
  let ctD_munmap : List Effect := [.pc (testCodeBase + 44#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64]]
  have hs11 := ReachesEffHistInv.step_sys_munmap
    (stepRel := EnvModel.linuxAlloc.step oracle)
    (stepEffects := (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem)
    (onExit := fun _ _ => False)
    (Pstate := Pst (testCodeBase + 44#64) vm1 rb11)
    (Pstate' := fun _ => Pst (testCodeBase + 48#64) vm2 rb12)
    (pc := testCodeBase + 44#64) (rb := rb11)
    (P := ptsTo base .full (List.replicate 4096 0#8)) (refund := 4096)
    (ct0 := ct_u0) (ctD := ctD_munmap) (dqDit := .full) (dit := true)
    (by decide) rfl hvalid_base.2.2.2.1 (show 0 < (4096#64 : BitVec 64).toNat by decide)
    (by change base.toNat + AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT
        rw [pageAlignUp_4096]; exact hvalid_base.2.2.2.2.1)
    (by change MunmapRegion (ptsTo base .full (List.replicate 4096 0#8)) base
          (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat) 4096
        let z4096 : List (BitVec 8) := List.replicate 4096 0#8
        have hrep_len : z4096.length = 4096 := List.length_replicate
        have hreg : MunmapRegion (ptsTo base .full z4096) base z4096.length z4096.length :=
          MunmapRegion.ptsTo base z4096 (by rw [hrep_len]; decide)
        rw [pageAlignUp_4096]
        rwa [hrep_len] at hreg)
    (hprog := fun {eff} {st} hrun ⟨hpc, hrb, hvm, hkf, hic_st, _, _, _, _, hmov⟩ => by
      have hrx11 : isRxWord s0.mem (testCodeBase + 44#64) = true := codeBytesLoaded_isRxWord hcode (by decide)
      have hic_w11 := codeIcacheSynced_word_of_isRxWord hic (pc := testCodeBase + 44#64)
        (fun _ hm => codeBytesLoaded_isRxWord hm (by decide))
      have hfs : Program.pureMem.fetchState st = some (.system false 0#16) := by
        rw [fetchState_eq_of_keepsFrozen_rx_word hkf
          (fun i hi => hic_st _ (by rw [hpc, isRxWord_perm_at hrx11 i hi]; rfl) (hpc ▸ hic_w11 i hi))
          (hpc ▸ hrx11), hpc]
        exact (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0
      have hx0 : st.readReg64 .x0 = base := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx1 : st.readReg64 .x1 = 4096#64 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx8 : st.readReg64 .x8 = SYS_MUNMAP := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      exact (munmap_step_spec (.armFeatDit .callerEnabled) oracle (tr := eff) hrun hfs hvm hx8
        (by rw [hx0]; exact hvalid_base.2.2.2.1) (by rw [hx1]; decide)
        (by rw [hx0, hx1]; exact hvalid_base.2.2.2.2.1)
        (by rw [hx0, hx1]; exact (afterMmapAnon_4k_props hinv0.1 hvm0 hvalid_base).2.1)
        (hmov := hmov)).1)
    (href := fun eff0 st s' hrun hpc ⟨_, hrb, hvm, hkf, hic_st, htp, hex, _, hfpcr_st, hmov⟩ hdit _ hsr => by
      have hx8 : st.readReg64 .x8 = SYS_MUNMAP := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hstep_pm : Step Program.pureMem st s' :=
        (step_pureMem_iff_alloc (fun _ => by rw [hx8]; simp [isAllocSyscallNr])).mpr hsr.1
      refine ⟨hstep_pm, fun hrun' hpc' => ?_⟩
      have hrx11 : isRxWord s0.mem (testCodeBase + 44#64) = true := codeBytesLoaded_isRxWord hcode (by decide)
      have hic_w11 := codeIcacheSynced_word_of_isRxWord hic (pc := testCodeBase + 44#64)
        (fun _ hm => codeBytesLoaded_isRxWord hm (by decide))
      have hfs : Program.pureMem.fetchState st = some (.system false 0#16) := by
        rw [fetchState_eq_of_keepsFrozen_rx_word hkf
          (fun i hi => hic_st _ (by rw [hpc, isRxWord_perm_at hrx11 i hi]; rfl) (hpc ▸ hic_w11 i hi))
          (hpc ▸ hrx11), hpc]
        exact (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0
      have hx0 : st.readReg64 .x0 = base := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx1 : st.readReg64 .x1 = 4096#64 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hspec := munmap_step_spec (.armFeatDit .callerEnabled) oracle (tr := eff0) hrun hfs hvm hx8
        (by rw [hx0]; exact hvalid_base.2.2.2.1) (by rw [hx1]; decide)
        (by rw [hx0, hx1]; exact hvalid_base.2.2.2.2.1)
        (by rw [hx0, hx1]; exact (afterMmapAnon_4k_props hinv0.1 hvm0 hvalid_base).2.1)
        (hmov := hmov)
      simp only [hx0, hx1] at hspec
      obtain ⟨_, _, hregs', hdit', htp', hex', _, hvm', hkf', _, _, _, heff'⟩ := hspec.2 s' hsr
      have hfpcr' : s'.fpcr = 0#32 :=
        (AllocCtExec.step_pureMem_svc_fpcr_eq hrun hfs hstep_pm).trans hfpcr_st
      exact ⟨⟨hpc', by rw [hregs', hrb], hvm', keepsFrozen_trans hkf hkf',
        fun a hfr hs0 => step_pureMem_icache_synced_frozen hstep_pm
          (by have hc := hkf a hfr; simpa [Mem.perm, hc] using hfr) (hic_st a hfr hs0),
        htp'.trans htp, hex'.trans hex, hdit'.trans hdit, hfpcr',
        step_svc_pendingMovprfx_none hstep_pm hfs hmov⟩, hdit'.trans hdit, by rw [heff', hpc]; rfl⟩)
  -- Steps 12..13: `EOR X0, X10, X11; RET`
  let ct_u1 := ct_u0 ++ ctD_munmap
  have hs12 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm2) (ct0 := ct_u1)
    (rb := rb12) (rb' := rb13) (nextPc := testCodeBase + 52#64) (off := 48)
    hcode (by decide) (by decide) (by decide) dec_eorX0X10X11
    (by rw [evalPure_eor_reg]; rfl)
  have hs13 := histInv_step_pure_dit (oracle := oracle) (s0 := s0) (vm := vm2)
    (ct0 := ct_u1 ++ [.pc (testCodeBase + 48#64)])
    (rb := rb13) (rb' := rb13) (nextPc := cenv.lr) (off := 52)
    hcode (by decide) (by decide) (by decide) dec_ret
    (by simp only [evalPureInstr?]; change some (rb0.readReg64 .lr, rb13) = _; rw [hlr0])
    (hpure := rfl) (hdit_pres := fun _ => rfl) (hnot_stxr := rfl)
  -- Compose all 14 `ReachesEffHistInv` steps via `frame` + `bind_at`:
  let c0 := codeAt (testCodeBase + 0#64) (leBytes32 wordMovX10X0)
  let c1 := codeAt (testCodeBase + 4#64) (leBytes32 wordMovX11X1)
  let c2 := codeAt (testCodeBase + 8#64) (leBytes32 wordMovzX0_0)
  let c3 := codeAt (testCodeBase + 12#64) (leBytes32 wordMovzX1_4096)
  let c4 := codeAt (testCodeBase + 16#64) (leBytes32 wordMovzX2_3)
  let c5 := codeAt (testCodeBase + 20#64) (leBytes32 wordMovzX3_22)
  let c6 := codeAt (testCodeBase + 24#64) (leBytes32 wordMovzX5_0)
  let c7 := codeAt (testCodeBase + 28#64) (leBytes32 wordMovzX8_222)
  let c8 := codeAt (testCodeBase + 32#64) (leBytes32 svc0InstrWord)
  let c9 := codeAt (testCodeBase + 36#64) (leBytes32 wordMovzX1_4096)
  let c10 := codeAt (testCodeBase + 40#64) (leBytes32 wordMovzX8_215)
  let c11 := codeAt (testCodeBase + 44#64) (leBytes32 svc0InstrWord)
  let c12 := codeAt (testCodeBase + 48#64) (leBytes32 wordEorX0X10X11)
  let c13 := codeAt (testCodeBase + 52#64) (leBytes32 wordRet)
  have htr_eq : (ct_u1 ++ [.pc (testCodeBase + 48#64)]) ++ [.pc (testCodeBase + 52#64)] =
      histInvAllocTrace oracle envPub := by
    unfold histInvAllocTrace
    dsimp only [ct_u1, ct_u0, ct_m, ctD_mmap, ctD_munmap]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hchain :
      ReachesEffHistInv (EnvModel.linuxAlloc.step oracle)
        ((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem)
        (fun _ _ => False)
        (Pst testCodeBase vm0 rb0) (fun _ => Pst cenv.lr vm2 rb13) testCodeBase
        (codeAt testCodeBase histInvAllocBytes ∗ regsOwn rb0 ∗ (physMem 4096 ∗ vaSlotsAt .gib64 2) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full true ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb', ⌜pc' = cenv.lr ∧ rb' = rb13⌝ ∗ regsOwn rb' ∗ emp ∗
          (ctTraceOwn (histInvAllocTrace oracle envPub) ∗ ditOwn .full true)) := by
    have hrest_step13 :
        ReachesEffHistInv (EnvModel.linuxAlloc.step oracle)
          ((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem)
          (fun _ _ => False)
          (Pst (testCodeBase + 52#64) vm2 rb13) (fun _ => Pst cenv.lr vm2 rb13)
          (testCodeBase + 52#64)
          (c13 ∗ (effectsIgnored ∗ ctTraceOwn (ct_u1 ++ [.pc (testCodeBase + 48#64)]) ∗
            syscallTraceIgnored ∗ ditOwn .full true ∗ memCreditsUnbounded) ∗
            regsOwn rb13 ∗ physMem 4096 ∗ anonRange base 4096)
          (fun pc' => ∃ₛ rb', ⌜pc' = cenv.lr ∧ rb' = rb13⌝ ∗ regsOwn rb' ∗ emp ∗
            (ctTraceOwn (histInvAllocTrace oracle envPub) ∗ ditOwn .full true)) := by
      refine ReachesEffHistInv.conseq (by sep_perm) (fun _ h => h)
        (hs13.frame (physMem 4096 ∗ anonRange base 4096))
        (fun pc' => by
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hpc' => ?_
          refine Entails.trans ?_ (sepExists_intro _ rb13)
          refine pure_sepConj_intro_left ⟨hpc', rfl⟩ ?_
          rw [htr_eq, emp_sepConj]
          refine Entails.trans
            (show _ ⊢ (effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ physMem 4096 ∗ anonRange base 4096) ∗
              (regsOwn rb13 ∗ (ctTraceOwn (histInvAllocTrace oracle envPub) ∗ ditOwn .full true)) by sep_perm)
            (sepConj_elim_right _ _))
        (fun _ _ h => h)
    have hrest_step12 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs12.frame (c13 ∗ physMem 4096 ∗ anonRange base 4096))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step13
    have hrest_step11 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs11.frame (c12 ∗ c13 ∗ anonRange base 4096))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step12
    have hrest_step10 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs10.frame (c11 ∗ c12 ∗ c13 ∗ ptsTo base .full (List.replicate 4096 0#8) ∗ anonRange base 4096 ∗
          mappedPageRange (base.toNat / PAGE_SIZE) (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat / PAGE_SIZE)))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step11
    have hrest_step9 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs9.frame (c10 ∗ c11 ∗ c12 ∗ c13 ∗ ptsTo base .full (List.replicate 4096 0#8) ∗ anonRange base 4096 ∗
          mappedPageRange (base.toNat / PAGE_SIZE) (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat / PAGE_SIZE)))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step10
    have hrest_step8 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs8.frame (c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13))
        (fun pc' => by
          rw [show AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 from pageAlignUp_4096]
          exact Entails.trans
            (show (_ : AtomSep.SepProp) ⊢ ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
                base.toNat + 4096 ≤ USER_VA_LIMIT⌝ ∗ _ by sep_perm)
            (sepConj_elim_right _ _))
        (fun _ _ h => h))
      hrest_step9
    have hrest_step7 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs7.frame (c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step8
    have hrest_step6 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs6.frame (c7 ∗ c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step7
    have hrest_step5 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs5.frame (c6 ∗ c7 ∗ c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step6
    have hrest_step4 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs4.frame (c5 ∗ c6 ∗ c7 ∗ c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step5
    have hrest_step3 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs3.frame (c4 ∗ c5 ∗ c6 ∗ c7 ∗ c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step4
    have hrest_step2 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs2.frame (c3 ∗ c4 ∗ c5 ∗ c6 ∗ c7 ∗ c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step3
    have hrest_step1 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs1.frame (c2 ∗ c3 ∗ c4 ∗ c5 ∗ c6 ∗ c7 ∗ c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step2
    have hrest_step0 := ReachesEffHistInv.bind_at
      (ReachesEffHistInv.conseq Entails.rfl (fun _ h => h)
        (hs0.frame (c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ c6 ∗ c7 ∗ c8 ∗ c9 ∗ c10 ∗ c11 ∗ c12 ∗ c13 ∗ physMem 4096 ∗ vaSlotsAt .gib64 2))
        (fun _ => by sep_perm) (fun _ _ h => h))
      hrest_step1
    refine ReachesEffHistInv.bupd_left
      (by
        refine Entails.trans (sepConj_mono hcode_split (sepConj_mono_right _ (sepConj_mono_right _ (discard_effects_syscall true)))) ?_
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
          (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) ?_
    exact ReachesEffHistInv.conseq (by sep_perm) (fun _ h => h) hrest_step0 (fun _ => Entails.rfl) (fun _ _ h => h)
  refine ⟨addrRangeDom testCodeBase histInvAllocBytes.length,
    codeAt testCodeBase histInvAllocBytes,
    physMem 4096 ∗ vaSlotsAt .gib64 2,
    Pst testCodeBase vm0 rb0,
    fun _ => Pst cenv.lr vm2 rb13,
    fun pc' rb' => pc' = cenv.lr ∧ rb' = rb13,
    fun _ _ => emp,
    .full,
    fun _ _ => inferInstance,
    fun _ hm => codeBytesLoaded_frozen hm,
    codeBytesLoaded_to_codeAt (by rw [codeWords_length]; decide) hcode,
    ⟨hentry.1.1, rfl, hvm0, keepsFrozen_refl s0.mem, fun _ _ h => h, rfl, rfl, hentry.2.2.1.1, hwf0.2.2.2,
      hentry.1.2.2.2⟩,
    hres0,
    hchain,
    fun sf h_post ⟨hpc', hrb', _, _, _, htp', hex', hdit_sf, hfpcr_sf, _⟩ _ _ => by
      have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
        apply ccPreserved_of_regs_eq (hfpcr := hfpcr_sf.trans hwf0.2.2.2.symm) <;> (rw [hrb']; try rfl)
      exact ⟨hpc', hcc, trivial, hdit_sf, htp', hex', congrArg MachineRegs.fpsr hrb',
        Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
        ⟨rfl, by rw [← MachineRegs.readReg64_ofState, hrb']; rfl⟩⟩⟩

/-! ### Positive Test 4b: `ComputesCTDeclass` under `.linuxAlloc` (Non-Fixed `mmap` + `.branch` Cut + `munmap`) -/

private def declassAllocWords : List (BitVec 32) :=
  [ wordMovX10X0, wordMovX11X1,
    wordMovzX0_0, wordMovzX1_4096, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222,
    svc0InstrWord,
    wordMovX12X0,
    wordCbzX11_28,
    -- Fallthrough `b = false` (`s ≠ 0`, off 44..64):
    wordMovX0X12, wordMovzX1_4096, wordMovzX8_215, svc0InstrWord,
    wordEorX0X10X11, wordRet,
    -- Taken `b = true` (`s == 0`, off 68..88):
    wordMovX0X12, wordMovzX1_4096, wordMovzX8_215, svc0InstrWord,
    wordMovzX0_1, wordRet ]

private abbrev declassAllocBytes : List (BitVec 8) := codeWords declassAllocWords

private def declassAllocT1 (oracle : AllocOracle) (envPub : LinuxVmPub) : List Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  ct0 ++
    [ .pc (testCodeBase + 32#64),
      .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
      .pc (testCodeBase + 36#64) ]

private def declassAllocVm1 (oracle : AllocOracle) (envPub : LinuxVmPub) : AllocVmPub :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  vm0.afterMmapAnon base 4096 MMAP_PROT_RW

private def declassAllocT2 (oracle : AllocOracle) (envPub : LinuxVmPub) (b : Bool) : List Effect :=
  let vm0 := AllocVmPub.ofLinuxVmPub envPub
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
  if b then
    [ .pc (testCodeBase + 68#64), .pc (testCodeBase + 72#64), .pc (testCodeBase + 76#64),
      .pc (testCodeBase + 80#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64],
      .pc (testCodeBase + 84#64), .pc (testCodeBase + 88#64) ]
  else
    [ .pc (testCodeBase + 44#64), .pc (testCodeBase + 48#64), .pc (testCodeBase + 52#64),
      .pc (testCodeBase + 56#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64],
      .pc (testCodeBase + 60#64), .pc (testCodeBase + 64#64) ]

/-- Positive Test 4b: Proves `ComputesCTDeclass (.armFeatDit .callerEnabled) .linuxAlloc` for a
    subroutine that allocates a non-fixed page via `SYS_mmap` in Phase 1, branches on declassified
    bit `s == 0#64` at `CBZ X11, +28`, and unmaps the allocated page on both branches in Phase 2,
    via `computesCtDeclass_linuxAlloc_of_single_branch_alloc`. -/
theorem declassAlloc_computesCtDeclass :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase declassAllocBytes) testCodeBase
      (fun p s => if s == 0#64 then 1#64 else p ^^^ s)
      (fun _ s => [.bit (s == 0#64)])
      regPairEnc .sysv allocEntryInv := by
  let cutPc : BitVec 64 := testCodeBase + 40#64
  let ct0 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
      .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64) ]
  let Mid : AllocOracle → CallEnv → LinuxVmPub → Unit → BitVec 64 → BitVec 64 →
      State → State → GroundHeap → Prop :=
    fun oracle _ envPub _ p s s0 s1 h1 =>
      let vm0 := AllocVmPub.ofLinuxVmPub envPub
      let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
      ValidMmapAddr vm0.toMem base 4096 ∧
      KeepsFrozen s0.mem s1.mem ∧
      MachineRegs.ofState s1 =
        { MachineRegs.ofState s0 with
          x0 := base, x1 := 4096#64, x2 := MMAP_PROT_RW, x3 := MMAP_FLAGS_PRIVATE_ANON,
          x5 := 0#64, x8 := SYS_MMAP, x10 := p, x11 := s, x12 := base } ∧
      s1.dit = true ∧
      ∃ h_prev, (rwGroundHeap base (List.replicate 4096 0#8)).Disjoint h_prev ∧
        h1 = (rwGroundHeap base (List.replicate 4096 0#8)).union h_prev
  refine computesCtDeclass_linuxAlloc_of_single_branch_alloc (.armFeatDit .callerEnabled)
    (CodeBytesLoaded testCodeBase declassAllocBytes) testCodeBase
    (fun p s => if s == 0#64 then 1#64 else p ^^^ s)
    (fun _ s => s == 0#64) regPairEnc cutPc false .sysv
    (fun _ => allocEntryInv_wf)
    (fun _ hm => codeBytesLoaded_isRxWord hm (by decide))
    (regPairEnc_total_linuxAlloc (by decide))
    (fun oracle _ envPub _ _ => declassAllocT1 oracle envPub)
    (fun oracle _ envPub _ _ => declassAllocVm1 oracle envPub)
    (fun _ _ _ _ _ => true)
    (fun _ _ _ _ _ b => [.pc cutPc, .branch b])
    (fun oracle _ envPub _ _ b => declassAllocT2 oracle envPub b)
    (fun _ _ _ _ _ _ => true)
    (fun _ _ _ _ _ _ => rfl)
    Mid
    (fun oracle _ envPub _ _ => (traceAvoidsSites_iff_bool _ _).mpr (by
      unfold declassAllocT1
      simp only [traceAvoidsSitesB, effectAvoidsSitesB, List.cons_append,
        List.nil_append, List.all_cons, List.all_nil, Bool.and_true]
      rfl))
    (fun oracle _ envPub _ _ b => (traceAvoidsSites_iff_bool _ _).mpr (by
      unfold declassAllocT2
      cases b <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, traceAvoidsSitesB, effectAvoidsSitesB,
          List.all_cons, List.all_nil, Bool.and_true]; rfl)))
    ?_ ?_
  · -- Phase 1: entry -> `cutPc` (`testCodeBase + 40#64`) with non-fixed `SYS_mmap(4096)`
    intro oracle horacle cenv envPub _ p _ s R s0 h_pre h_fr hentry hpub hpre_dsl _ _ _
    have hdit0 : cenv.dit = true := by
      have h1 := hentry.2.2.1.1; have h2 := congrArg CallEnv.dit hentry.2.1
      rw [← h2]; exact h1
    rw [hdit0]
    have hcode : CodeBytesLoaded testCodeBase declassAllocBytes s0.mem := hentry.2.2.2.2.1
    have hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase declassAllocBytes) s0.icache := hentry.2.2.2.2.2
    have hinv0 : allocEntryInv s0 := hentry.2.2.2.1
    rcases hpre_dsl with ⟨rfl, hx0, hx1⟩
    let rb0 := MachineRegs.ofState s0
    let vm0 := AllocVmPub.ofLinuxVmPub envPub
    have hvm0 : AllocVmPub.ofState s0 = vm0 := by
      rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
    let rb1 := { rb0 with x10 := p }
    let rb2 := { rb1 with x11 := s }
    let rb3 := { rb2 with x0 := 0#64 }
    let rb4 := { rb3 with x1 := 4096#64 }
    let rb5 := { rb4 with x2 := MMAP_PROT_RW }
    let rb6 := { rb5 with x3 := MMAP_FLAGS_PRIVATE_ANON }
    let rb7 := { rb6 with x5 := 0#64 }
    let rb8 := { rb7 with x8 := SYS_MMAP }
    let h0 : GroundHeap := toGroundHeap Specs.Dsl.Heap.empty
    have hrb0_x0 : rb0.x0 = p := hx0
    have hrb0_x1 : rb0.x1 = s := hx1
    have s0_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0) (ct := [])
      (rb := rb0) (rb' := rb1) (nextPc := testCodeBase + 4#64) (off := 0)
      hcode (by decide) (by decide) (by decide) dec_movX10X0
      (by rw [evalPure_mov_reg]; change some (_, rb0.writeReg64 .x10 rb0.x0) = _; rw [hrb0_x0]; rfl)
    have s1_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64)])
      (rb := rb1) (rb' := rb2) (nextPc := testCodeBase + 8#64) (off := 4)
      hcode (by decide) (by decide) (by decide) dec_movX11X1
      (by rw [evalPure_mov_reg]; change some (_, rb1.writeReg64 .x11 rb0.x1) = _; rw [hrb0_x1]; rfl)
    have s2_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64)])
      (rb := rb2) (rb' := rb3) (nextPc := testCodeBase + 12#64) (off := 8)
      hcode (by decide) (by decide) (by decide) dec_movzX0_0
      (by rw [evalPure_movz]; rfl)
    have s3_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64)])
      (rb := rb3) (rb' := rb4) (nextPc := testCodeBase + 16#64) (off := 12)
      hcode (by decide) (by decide) (by decide) dec_movzX1_4096
      (by rw [evalPure_movz]; rfl)
    have s4_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64)])
      (rb := rb4) (rb' := rb5) (nextPc := testCodeBase + 20#64) (off := 16)
      hcode (by decide) (by decide) (by decide) dec_movzX2_3
      (by rw [evalPure_movz]; rfl)
    have s5_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
      (rb := rb5) (rb' := rb6) (nextPc := testCodeBase + 24#64) (off := 20)
      hcode (by decide) (by decide) (by decide) dec_movzX3_22
      (by rw [evalPure_movz]; rfl)
    have s6_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64)])
      (rb := rb6) (rb' := rb7) (nextPc := testCodeBase + 28#64) (off := 24)
      hcode (by decide) (by decide) (by decide) dec_movzX5_0
      (by rw [evalPure_movz]; rfl)
    have s7_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h0) (vm := vm0)
      (ct := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
        .pc (testCodeBase + 24#64)])
      (rb := rb7) (rb' := rb8) (nextPc := testCodeBase + 32#64) (off := 28)
      hcode (by decide) (by decide) (by decide) dec_movzX8_222
      (by rw [evalPure_movz]; rfl)
    let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
    let vm1 := vm0.afterMmapAnon base 4096 MMAP_PROT_RW
    have s8_exec := AllocCtExec.step_mmap_anon_rw (.armFeatDit .callerEnabled) horacle
      (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 32#64) (vm := vm0) (ct := ct0)
      (dit := true) (rb := rb8) (h_prev := GroundHeap.empty)
      ⟨codeBytesLoaded_isRxWord hcode (by decide),
        (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
      (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
      rfl rfl rfl (allocEntryInv_mmapReady hinv0 hvm0)
    rw [show AsmCore.pageAlignUp rb8.x1.toNat = 4096 from pageAlignUp_4096] at s8_exec
    refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst], hh⟩)
      (AllocCtExecFor.bind_fixed s0_exec (AllocCtExecFor.bind_fixed s1_exec (AllocCtExecFor.bind_fixed s2_exec (AllocCtExecFor.bind_fixed s3_exec
      (AllocCtExecFor.bind_fixed s4_exec (AllocCtExecFor.bind_fixed s5_exec (AllocCtExecFor.bind_fixed s6_exec (AllocCtExecFor.bind_fixed s7_exec
      (AllocCtExecFor.bind_state s8_exec fun pc8 vm8 ct8 dit8 st8 h8 ⟨hpc8, hvm8, hct8, hdit8, hvalid_base, hrb8, hd_bp, hh8⟩ => by
        let h_prev := GroundHeap.empty
        subst hpc8; subst hvm8; subst hct8; subst hdit8
        let rb9 := { rb8 with x0 := base }
        let rb10 := { rb9 with x12 := base }
        let ct_a := ct0 ++ [.pc (testCodeBase + 32#64),
          .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]]
        change AllocCtExec (.armFeatDit .callerEnabled) oracle s0 (toGroundHeap h_fr)
          (testCodeBase + 36#64) vm1 ct_a true _ _
        have s9_exec := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
          (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h8) (vm := vm1) (ct := ct_a)
          (rb := rb9) (rb' := rb10) (nextPc := cutPc) (off := 36)
          hcode (by decide) (by decide) (by decide) dec_movX12X0
          (by rw [evalPure_mov_reg]; rfl)
        refine AllocCtExec.conseq (fun st _ h _ ⟨hst_eq, hh_eq⟩ => ⟨by rw [hst_eq]; exact hrb8, hh_eq⟩)
          s9_exec fun pc' vm' ct' dit' s1 _ h1' hinv1 ⟨hpc', hvm', hct', hdit', hrb', hh1'⟩ => by
          have hrx_cut : isRxWord s0.mem cutPc = true := codeBytesLoaded_isRxWord hcode (by decide)
          have hfetch_cut : Program.pureMem.fetchMem s1.mem cutPc = some (.cbz .W64 false .x11 28#64) := by
            rw [fetchMem_eq_of_keepsFrozen_rx hinv1.keepsFrozen hrx_cut]
            exact (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_cbzX11_28
          have hx11_s1 : s1.readReg64 .x11 = s := by
            rw [← MachineRegs.readReg64_ofState, hrb']; rfl
          have hcbz_info : condBranchInfo? s1 (.cbz .W64 false .x11 28#64) = some (s == 0#64, 28#64) := by
            simp [condBranchInfo?, hinv1.pendingMovprfx_none, CpuState.readReg, hx11_s1]
          have htr1 : ct' = declassAllocT1 oracle envPub := by
            rw [hct']; unfold declassAllocT1; dsimp only [ct_a]
            simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
          refine ⟨hpc', hvm', htr1, hdit',
            ⟨.cbz .W64 false .x11 28#64, s == 0#64, 28#64, hfetch_cut, hcbz_info, by cases (s == 0#64) <;> rfl⟩,
            hvalid_base, hinv1.keepsFrozen, hrb', hinv1.dit_eq.trans hdit', h_prev, hd_bp, hh1'.trans hh8⟩)))))))))
  · -- Phase 2: post-cut (`st_after`) -> `RET` with `SYS_munmap` on both branches
    intro oracle horacle cenv envPub _ p _ b _ s R s0 s1 h1 h_fr inst actual offset
      hentry hpub _ hmid hrun1 hpc1 hfetch1 hbr1 _
    have hcode : CodeBytesLoaded testCodeBase declassAllocBytes s0.mem := hentry.2.2.2.2.1
    have hic : CodeIcacheSynced (CodeBytesLoaded testCodeBase declassAllocBytes) s0.icache := hentry.2.2.2.2.2
    have hinv0 : allocEntryInv s0 := hentry.2.2.2.1
    have hlr0 : (MachineRegs.ofState s0).readReg64 .lr = cenv.lr := by
      rw [MachineRegs.readReg64_ofState]; exact congrArg CallEnv.lr hentry.2.1
    rcases hmid with ⟨hvalid_base, hkf1, hrb1, hdit1, h_prev, hd_bp, hh1⟩
    let vm0 := AllocVmPub.ofLinuxVmPub envPub
    have hvm0 : AllocVmPub.ofState s0 = vm0 := by
      rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
    let base := allocMmapBase oracle vm0 ct0 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON
    let vm1 := declassAllocVm1 oracle envPub
    have hinst_eq : inst = .cbz .W64 false .x11 28#64 := by
      have hf1 : Program.pureMem.fetchMem s1.mem cutPc = some (.cbz .W64 false .x11 28#64) := by
        rw [fetchMem_eq_of_keepsFrozen_rx hkf1 (codeBytesLoaded_isRxWord hcode (by decide))]
        exact (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_cbzX11_28
      rw [hf1] at hfetch1; injection hfetch1 with hi; exact hi.symm
    subst hinst_eq
    have hoff_eq : offset = 28#64 := by
      unfold condBranchInfo? at hbr1
      cases hmp : s1.sve.pendingMovprfx with
      | some _ => simp [hmp] at hbr1
      | none =>
        simp only [hmp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hbr1
        exact hbr1.2.symm
    subst hoff_eq
    have htaken_eq : (b != false) = b := by cases b <;> rfl
    let st_after := if (b != false) then s1.setPC (cutPc + 28#64) else s1.advancePC
    have hct_cut : ctTrace? (forcedBranchEffects (.armFeatDit .callerEnabled) s1 st_after
        (.cbz .W64 false .x11 28#64) (b != false)) = some [.pc cutPc, .branch b] := by
      simp only [forcedBranchEffects, hpc1, hdit1, htaken_eq]; rfl
    refine ⟨hct_cut, ?_⟩
    let rb_cut :=
      { MachineRegs.ofState s0 with
        x0 := base, x1 := 4096#64, x2 := MMAP_PROT_RW, x3 := MMAP_FLAGS_PRIVATE_ANON,
        x5 := 0#64, x8 := SYS_MMAP, x10 := p, x11 := s, x12 := base }
    have hrb_after : MachineRegs.ofState st_after = rb_cut := by
      dsimp only [st_after]
      cases (b != false) <;> exact hrb1
    let ct_pre := declassAllocT1 oracle envPub ++ [.pc cutPc, .branch b]
    cases b with
    | false =>
      have hpc_after : st_after.pc = testCodeBase + 44#64 := by
        simp [st_after, CpuState.advancePC, hpc1, cutPc, BitVec.add_assoc]
      rw [hpc_after]
      let rb_f1 := { rb_cut with x0 := base }
      let rb_f2 := { rb_f1 with x1 := 4096#64 }
      let rb_f3 := { rb_f2 with x8 := SYS_MUNMAP }
      let rb_f4 := { rb_f3 with x0 := 0#64 }
      let rb_f5 := { rb_f4 with x0 := p ^^^ s }
      have sf0 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h1) (vm := vm1) (ct := ct_pre)
        (rb := rb_cut) (rb' := rb_f1) (nextPc := testCodeBase + 48#64) (off := 44)
        hcode (by decide) (by decide) (by decide) dec_movX0X12
        (by rw [evalPure_mov_reg]; rfl)
      have sf1 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h1) (vm := vm1)
        (ct := ct_pre ++ [.pc (testCodeBase + 44#64)])
        (rb := rb_f1) (rb' := rb_f2) (nextPc := testCodeBase + 52#64) (off := 48)
        hcode (by decide) (by decide) (by decide) dec_movzX1_4096
        (by rw [evalPure_movz]; rfl)
      have sf2 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h1) (vm := vm1)
        (ct := ct_pre ++ [.pc (testCodeBase + 44#64)] ++ [.pc (testCodeBase + 48#64)])
        (rb := rb_f2) (rb' := rb_f3) (nextPc := testCodeBase + 56#64) (off := 52)
        hcode (by decide) (by decide) (by decide) dec_movzX8_215
        (by rw [evalPure_movz]; rfl)
      have sf3 := AllocCtExec.step_munmap (.armFeatDit .callerEnabled) oracle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 56#64) (vm := vm1)
        (ct := ct_pre ++ [.pc (testCodeBase + 44#64)] ++ [.pc (testCodeBase + 48#64)] ++
          [.pc (testCodeBase + 52#64)])
        (dit := true) (rb := rb_f3) (h_free := rwGroundHeap base (List.replicate 4096 0#8)) (h_rest := h_prev)
        ⟨codeBytesLoaded_isRxWord hcode (by decide),
          (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
        (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
        rfl hvalid_base.2.2.2.1 (show 0 < (4096#64 : BitVec 64).toNat by decide)
        (by change base.toNat + AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT
            rw [pageAlignUp_4096]; exact hvalid_base.2.2.2.2.1)
        (by change (vm1.toMem.allPerm (fun p => !p.frozen) base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat)) = true
            rw [pageAlignUp_4096]; exact (afterMmapAnon_4k_props hinv0 hvm0 hvalid_base).2.1)
        (rwGroundHeap_munmap_cover base (List.replicate 4096 0#8)
          (List.length_replicate.trans pageAlignUp_4096.symm))
      rw [show AsmCore.pageAlignUp rb_f3.x1.toNat = 4096 from pageAlignUp_4096] at sf3
      let vm2 := vm1.afterMunmap base 4096
      let ct_u := ct_pre ++ [.pc (testCodeBase + 44#64)] ++ [.pc (testCodeBase + 48#64)] ++
        [.pc (testCodeBase + 52#64)] ++ [.pc (testCodeBase + 56#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64]]
      have sf4 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2) (ct := ct_u)
        (rb := rb_f4) (rb' := rb_f5) (nextPc := testCodeBase + 64#64) (off := 60)
        hcode (by decide) (by decide) (by decide) dec_eorX0X10X11
        (by rw [evalPure_eor_reg]; rfl)
      have sf5 := allocCtExec_ret_anyDit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2)
        (ct := ct_u ++ [.pc (testCodeBase + 60#64)]) (dit := true) (rb := rb_f5) (off := 64)
        hcode (by decide) (by decide) (by decide) (Or.inl rfl)
      refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb_after, hh⟩)
        (AllocCtExecFor.bind_fixed sf0 (AllocCtExecFor.bind_fixed sf1
        (allocCtExec_seq sf2 (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, hd_bp, hh.trans hh1⟩)
        (AllocCtExecFor.bind_fixed sf3 (AllocCtExecFor.bind_fixed sf4
        (allocCtExec_conseq_post sf5 fun pc' _ ct' dit' sf _ hfpcr_sf ⟨hpc', _, hct', hdit', hrb', _⟩ => by
          have htr : ct' = ct_pre ++ declassAllocT2 oracle envPub false := by
            rw [hct']; unfold declassAllocT2; dsimp only [ct_u]
            simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
            rfl
          have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
            apply ccPreserved_of_regs_eq (hfpcr := hfpcr_sf.trans hinv0.1.2.2.2.symm) <;> (rw [hrb'] <;> rfl)
          refine ⟨by rw [hpc']; exact hlr0, htr, hdit', hcc, trivial, fun hbeq => ?_⟩
          refine ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
            ⟨rfl, by rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, ← MachineRegs.readReg64_ofState, hrb']; rfl⟩⟩))))))
    | true =>
      have hpc_after : st_after.pc = testCodeBase + 68#64 := by
        simp [st_after, CpuState.setPC, cutPc, BitVec.add_assoc]
      rw [hpc_after]
      let rb_t1 := { rb_cut with x0 := base }
      let rb_t2 := { rb_t1 with x1 := 4096#64 }
      let rb_t3 := { rb_t2 with x8 := SYS_MUNMAP }
      let rb_t4 := { rb_t3 with x0 := 0#64 }
      let rb_t5 := { rb_t4 with x0 := 1#64 }
      have st0 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h1) (vm := vm1) (ct := ct_pre)
        (rb := rb_cut) (rb' := rb_t1) (nextPc := testCodeBase + 72#64) (off := 68)
        hcode (by decide) (by decide) (by decide) dec_movX0X12
        (by rw [evalPure_mov_reg]; rfl)
      have st1 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h1) (vm := vm1)
        (ct := ct_pre ++ [.pc (testCodeBase + 68#64)])
        (rb := rb_t1) (rb' := rb_t2) (nextPc := testCodeBase + 76#64) (off := 72)
        hcode (by decide) (by decide) (by decide) dec_movzX1_4096
        (by rw [evalPure_movz]; rfl)
      have st2 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h1) (vm := vm1)
        (ct := ct_pre ++ [.pc (testCodeBase + 68#64)] ++ [.pc (testCodeBase + 72#64)])
        (rb := rb_t2) (rb' := rb_t3) (nextPc := testCodeBase + 80#64) (off := 76)
        hcode (by decide) (by decide) (by decide) dec_movzX8_215
        (by rw [evalPure_movz]; rfl)
      have st3 := AllocCtExec.step_munmap (.armFeatDit .callerEnabled) oracle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (pc := testCodeBase + 80#64) (vm := vm1)
        (ct := ct_pre ++ [.pc (testCodeBase + 68#64)] ++ [.pc (testCodeBase + 72#64)] ++
          [.pc (testCodeBase + 76#64)])
        (dit := true) (rb := rb_t3) (h_free := rwGroundHeap base (List.replicate 4096 0#8)) (h_rest := h_prev)
        ⟨codeBytesLoaded_isRxWord hcode (by decide),
          (codeBytesLoaded_fetchWord hcode (by decide) (by decide) (by decide)).trans dec_svc0⟩
        (codeIcacheSynced_word_of_isRxWord hic (fun _ hm => codeBytesLoaded_isRxWord hm (by decide)))
        rfl hvalid_base.2.2.2.1 (show 0 < (4096#64 : BitVec 64).toNat by decide)
        (by change base.toNat + AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT
            rw [pageAlignUp_4096]; exact hvalid_base.2.2.2.2.1)
        (by change (vm1.toMem.allPerm (fun p => !p.frozen) base (AsmCore.pageAlignUp (4096#64 : BitVec 64).toNat)) = true
            rw [pageAlignUp_4096]; exact (afterMmapAnon_4k_props hinv0 hvm0 hvalid_base).2.1)
        (rwGroundHeap_munmap_cover base (List.replicate 4096 0#8)
          (List.length_replicate.trans pageAlignUp_4096.symm))
      rw [show AsmCore.pageAlignUp rb_t3.x1.toNat = 4096 from pageAlignUp_4096] at st3
      let vm2 := vm1.afterMunmap base 4096
      let ct_u := ct_pre ++ [.pc (testCodeBase + 68#64)] ++ [.pc (testCodeBase + 72#64)] ++
        [.pc (testCodeBase + 76#64)] ++ [.pc (testCodeBase + 80#64), .svcObs SYS_MUNMAP [base, 4096#64, 0#64]]
      have st4 := allocCtExec_pure_dit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2) (ct := ct_u)
        (rb := rb_t4) (rb' := rb_t5) (nextPc := testCodeBase + 88#64) (off := 84)
        hcode (by decide) (by decide) (by decide) dec_movzX0_1
        (by rw [evalPure_movz]; rfl)
      have st5 := allocCtExec_ret_anyDit (model := .armFeatDit .callerEnabled) horacle
        (s0 := s0) (h_fr := toGroundHeap h_fr) (h_own0 := h_prev) (vm := vm2)
        (ct := ct_u ++ [.pc (testCodeBase + 84#64)]) (dit := true) (rb := rb_t5) (off := 88)
        hcode (by decide) (by decide) (by decide) (Or.inl rfl)
      refine allocCtExec_conseq_pre (fun st h ⟨hst, hh⟩ => ⟨by rw [hst]; exact hrb_after, hh⟩)
        (AllocCtExecFor.bind_fixed st0 (AllocCtExecFor.bind_fixed st1
        (allocCtExec_seq st2 (fun _ _ ⟨hrb, hh⟩ => ⟨hrb, hd_bp, hh.trans hh1⟩)
        (AllocCtExecFor.bind_fixed st3 (AllocCtExecFor.bind_fixed st4
        (allocCtExec_conseq_post st5 fun pc' _ ct' dit' sf _ hfpcr_sf ⟨hpc', _, hct', hdit', hrb', _⟩ => by
          have htr : ct' = ct_pre ++ declassAllocT2 oracle envPub true := by
            rw [hct']; unfold declassAllocT2; dsimp only [ct_u]
            simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
            rfl
          have hcc : Specs.Dsl.CallingConventionPreserved s0 sf := by
            apply ccPreserved_of_regs_eq (hfpcr := hfpcr_sf.trans hinv0.1.2.2.2.symm) <;> (rw [hrb'] <;> rfl)
          refine ⟨by rw [hpc']; exact hlr0, htr, hdit', hcc, trivial, fun hbeq => ?_⟩
          refine ⟨Specs.Dsl.Heap.empty, by rw [toGroundHeap_empty]; exact GroundHeap.empty_sub _,
            ⟨rfl, by rw [hbeq]; simp only [↓reduceIte, ← MachineRegs.readReg64_ofState, hrb']; rfl⟩⟩))))))

/-! ## 6. Negative Tests Under `EnvModel.linuxAlloc` -/

/-! ### Negative Test 1: Secret-Dependent `SYS_mmap` Allocation Size (`(s + 1) * 4096`) -/

private def secretMmapSizeWords : List (BitVec 32) :=
  [ wordAddX1X1_1, wordLslX1X1_12,
    wordMovzX0_0, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222,
    svc0InstrWord, wordRet ]

private abbrev secretMmapSizeBytes : List (BitVec 8) := codeWords secretMmapSizeWords

private theorem stepsUntilTrace_pure_step {model : LeakageModel} {oracle : AllocOracle}
    {stop : State → Prop} {s s1 sf : State} {tr0 tr : List Effect}
    {inst : Instr}
    (hrun : s.status = .Running)
    (hns : ¬ stop s)
    (hf : Program.pureMem.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    (hs1 : s1 = execInstPure inst s)
    (hrest : StepsUntilTrace model .linuxAlloc oracle stop
      (tr0 ++ model.stepEffects Program.pureMem s s1) s1 sf tr)
    (hmov : s.sve.pendingMovprfx = none := by first | rfl | assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    StepsUntilTrace model .linuxAlloc oracle stop tr0 s sf
      (model.stepEffects Program.pureMem s s1 ++ tr) := by
  have hfa : Program.alloc.fetchState s = some inst := hf
  have hrel : (execInst inst s).Rel (execInstPure inst s) := by
    simp [execInst, hmov, hdet, ExecResult.Rel]
  have hstep : EnvModel.linuxAlloc.step oracle tr0 s s1 := by
    refine ⟨hs1 ▸ Step.exec hrun hfa hnsvc hrel, ?_⟩
    intro halloc
    unfold isAllocSvc at halloc
    rw [hfa] at halloc
    split at halloc
    · rename_i h; injection h with hi; exact absurd hi hnsvc
    · cases halloc
  exact StepsUntilTrace.step hns hstep hrest

private theorem mapZero_perm_zero_none {m : Memory} {base : BitVec 64} {size : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hlim : base.toNat + size ≤ USER_VA_LIMIT)
    (hm0 : m.perm 0#64 = none) :
    (m.mapZero base size).perm 0#64 = none := by
  have hout : ¬ (0#64 - base).toNat < size := by
    have h1 : MMAP_MIN_ADDR = 0x10000 := rfl
    have h2 : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hb := base.isLt
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
    omega
  simp only [Mem.perm, Mem.mapZero, hout]
  exact hm0

private theorem not_subroutineStop_of_running_pc_ne {s0 s : State}
    (hrun : s.status = .Running) (hpc : s.pc ≠ s0.readReg64 .lr) :
    ¬ SubroutineStop s0 s := by
  rintro (⟨hp, _, _⟩ | h | ⟨_, h⟩ | h)
  · exact hpc hp
  · rw [hrun] at h; cases h
  · rw [hrun] at h; cases h
  · rw [hrun] at h; cases h

private theorem mapZero_perm_in_range {m : Memory} {base a : BitVec 64} {size : Nat}
    (hin : (a - base).toNat < size) (hnone : m.perm a = none) :
    (m.mapZero base size).perm a = some Perm.rw := by
  have hcond : (decide ((a - base).toNat < size) && !(m.perm a).mapped) = true := by
    simp only [hin, decide_true, hnone, Option.mapped]; rfl
  unfold Mem.perm Mem.mapZero
  dsimp only []
  rw [hcond]
  rfl

private theorem mapZero_isLazyFree_in_range {m : Memory} {base a : BitVec 64} {size : Nat}
    (hin : (a - base).toNat < size) (hnone : m.perm a = none) :
    (m.mapZero base size).isLazyFree a = false := by
  have hcond : (decide ((a - base).toNat < size) && !(m.perm a).mapped) = true := by
    simp only [hin, decide_true, hnone, Option.mapped]; rfl
  unfold AsmCore.Mem.isLazyFree Mem.mapZero
  dsimp only []
  rw [hcond]
  rfl

private theorem mem_write8_perm (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  unfold Mem.perm Mem.write8
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte]
    cases hc : m.cells b with
    | none => rfl
    | some p =>
      rcases p with ⟨op, _⟩
      cases op with
      | none => rfl
      | some pv => rfl
  · simp only [hba, ↓reduceIte]

private theorem mem_write8_isLazyFree (m : Memory) (a b : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree b = false) : (m.write8 a v).isLazyFree b = false := by
  unfold AsmCore.Mem.isLazyFree Mem.write8
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte]
    cases hc : m.cells b with
    | none => rfl
    | some p =>
      rcases p with ⟨op, _⟩
      cases op with
      | none => rfl
      | some pv => rfl
  · simp only [hba, ↓reduceIte]
    exact h

private theorem metaReadable_of_isLazyFree_false {m : Memory} {a : BitVec 64}
    (h : m.isLazyFree a = false) : m.metaReadable a = true := by
  unfold Mem.metaReadable
  unfold AsmCore.Mem.isLazyFree at h
  cases hc : m.cells a with
  | none => rfl
  | some p =>
    rcases p with ⟨op, _⟩
    cases op with
    | none => rfl
    | some pv =>
      rcases pv with ⟨p, v⟩
      rw [hc] at h
      change v.lazyFree = false at h
      change (!v.lazyFree) = true
      rw [h]; rfl

private theorem execPure_ldr64_off0_eq (rt rn : Reg) (st : State)
    (hrn : rn ≠ .sp)
    (huntag : st.untagDataAddr (st.readReg64 rn) = st.readReg64 rn)
    (hcr : st.mem.canRead (st.readReg64 rn) 8 = true) :
    execInstPure (.ldr .W64 .X64 false rt (.Offset rn 0#64)) st =
      (st.writeReg64 rt (st.mem.read64 (st.readReg64 rn))).advancePC := by
  have hsp : checkAddrSPAligned st (.Offset rn 0#64) = true := by
    cases rn <;> first | exact absurd rfl hrn | rfl
  simp only [execInstPure, execLdr, hsp, evalAddrMode, BitVec.add_zero, huntag, MemWidth.bytes,
    hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Mem.readSized, CpuState.writeReg]

private theorem execPure_cbz64_eq (rt : Reg) (off : BitVec 64) (st : State) :
    execInstPure (.cbz .W64 false rt off) st =
      if (st.readReg64 rt == 0#64) then st.setPC (st.pc + off) else st.advancePC := by
  simp only [execInstPure, CpuState.readReg, Bool.false_eq_true, ↓reduceIte]

private theorem secretMmapSize_hasTraceDivergence_aux (m0 : Memory)
    (hcode0 : CodeBytesLoaded testCodeBase secretMmapSizeBytes m0)
    (hva0 : Specs.Dsl.UserVaMapped m0)
    (hvalid4 : ValidMmapAddr m0 0x20000#64 4096)
    (hvalid8 : ValidMmapAddr m0 0x20000#64 8192)
    (hm0_zero : m0.perm 0#64 = none) :
    HasTraceDivergence (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase secretMmapSizeBytes) testCodeBase
      regPairEnc.validLayout (fun loc p s => regPairEnc.pre loc p s) allocEntryInv := by
  obtain ⟨oracle, horacle⟩ := ProofLib.Testing.Effects.SubroutineCt.linuxAlloc_valid_nonempty
  let os0 : LinuxOsState := { physMemAvail := 65536 }
  let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
  let cenv : CallEnv :=
    { sp := 0x2000#64, lr := 0#64, tpidrEl0 := 0#64, dit := true, exclFails := [], cpu := cpu0 }
  let mkSt (s : BitVec 64) : State :=
    ({ pc := testCodeBase, sp := cenv.sp, tpidrEl0 := 0#64, dit := true, exclFails := [],
       cpu := cpu0, mem := m0, os := os0 } : State)
      |>.writeReg64 .x0 0#64 |>.writeReg64 .x1 s |>.writeReg64 .lr cenv.lr
  have hnoZero : ∀ m : Memory, m.perm 0#64 = none →
      Program.pureMem.fetchMem m 0#64 = none := by
    intro m hp
    unfold Program.pureMem CpuProgram.fetchMem
    simp [Mem.canExec, Mem.allPerm, hp]
  have runFor : ∀ (s lenVal : BitVec 64),
      ((s = 0#64 ∧ lenVal = 4096#64) ∨ (s = 1#64 ∧ lenVal = 8192#64)) →
      ∃ sf tr base,
        StepsUntilTrace (.armFeatDit .callerEnabled) .linuxAlloc oracle (SubroutineStop (mkSt s))
          [] (mkSt s) sf tr ∧
        (Returned (mkSt s) sf → EnvModel.linuxAlloc.prog.fetchState sf = none) ∧
        ctTrace? tr = some
          [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
            .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
            .pc (testCodeBase + 24#64), .pc (testCodeBase + 28#64),
            .svcObs SYS_MMAP [0#64, lenVal, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
            .pc (testCodeBase + 32#64) ] := by
    intro s lenVal hcases
    let s0 := mkSt s
    have hf : ∀ off w inst, off + 4 ≤ 4 * secretMmapSizeWords.length →
        (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0 →
        secretMmapSizeWords[off / 4]? = some w →
        Arm64.decode w = some inst →
        (hdiv : off % 4 = 0 := by decide) →
        Program.pureMem.fetchMem m0 (testCodeBase + BitVec.ofNat 64 off) = some inst :=
      fun off w inst hoff halign hword hdec hdiv =>
        (codeBytesLoaded_fetchWord hcode0 hoff halign hword hdiv).trans hdec
    let i0 := Instr.addSubImm .W64 .ADD .x1 .x1 1#12 false
    let i1 := Instr.bitfield .W64 .UBFM .x1 .x1 52 51
    let i2 := Instr.moveWide .W64 .MOVZ .x0 0#16 0
    let i3 := Instr.moveWide .W64 .MOVZ .x2 3#16 0
    let i4 := Instr.moveWide .W64 .MOVZ .x3 0x22#16 0
    let i5 := Instr.moveWide .W64 .MOVZ .x5 0#16 0
    let i6 := Instr.moveWide .W64 .MOVZ .x8 222#16 0
    obtain ⟨s1, hs1_def⟩ : ∃ st, st = execInstPure i0 s0 := ⟨_, rfl⟩
    obtain ⟨s2, hs2_def⟩ : ∃ st, st = execInstPure i1 s1 := ⟨_, rfl⟩
    obtain ⟨s3, hs3_def⟩ : ∃ st, st = execInstPure i2 s2 := ⟨_, rfl⟩
    obtain ⟨s4, hs4_def⟩ : ∃ st, st = execInstPure i3 s3 := ⟨_, rfl⟩
    obtain ⟨s5, hs5_def⟩ : ∃ st, st = execInstPure i4 s4 := ⟨_, rfl⟩
    obtain ⟨s6, hs6_def⟩ : ∃ st, st = execInstPure i5 s5 := ⟨_, rfl⟩
    obtain ⟨s7, hs7_def⟩ : ∃ st, st = execInstPure i6 s6 := ⟨_, rfl⟩
    have hs1_eq : s1 = (s0.writeReg64 .x1 (s0.readReg64 .x1 + (1#12).zeroExtend 64)).advancePC :=
      hs1_def.trans (execPure_add_imm_eq .x1 .x1 1#12 s0)
    have hs2_eq : s2 = (s1.writeReg64 .x1 (evalBitfield .W64 .UBFM (s1.readReg64 .x1) (s1.readReg64 .x1) 52 51)).advancePC :=
      hs2_def.trans (execPure_ubfm_eq .x1 .x1 52 51 s1)
    have hs3_eq : s3 = (s2.writeReg64 .x0 ((0#16).zeroExtend 64)).advancePC := hs3_def.trans (execPure_movz_eq .x0 0#16 s2)
    have hs4_eq : s4 = (s3.writeReg64 .x2 ((3#16).zeroExtend 64)).advancePC := hs4_def.trans (execPure_movz_eq .x2 3#16 s3)
    have hs5_eq : s5 = (s4.writeReg64 .x3 ((0x22#16).zeroExtend 64)).advancePC := hs5_def.trans (execPure_movz_eq .x3 0x22#16 s4)
    have hs6_eq : s6 = (s5.writeReg64 .x5 ((0#16).zeroExtend 64)).advancePC := hs6_def.trans (execPure_movz_eq .x5 0#16 s5)
    have hs7_eq : s7 = (s6.writeReg64 .x8 ((222#16).zeroExtend 64)).advancePC := hs7_def.trans (execPure_movz_eq .x8 222#16 s6)
    have hs0_pc : s0.pc = testCodeBase + 0#64 := by simp [s0, mkSt, CpuState.writeReg64]
    have hs1_pc : s1.pc = testCodeBase + 4#64 := by rw [hs1_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs0_pc]
    have hs2_pc : s2.pc = testCodeBase + 8#64 := by rw [hs2_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs1_pc]; decide
    have hs3_pc : s3.pc = testCodeBase + 12#64 := by rw [hs3_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs2_pc]; decide
    have hs4_pc : s4.pc = testCodeBase + 16#64 := by rw [hs4_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs3_pc]; decide
    have hs5_pc : s5.pc = testCodeBase + 20#64 := by rw [hs5_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs4_pc]; decide
    have hs6_pc : s6.pc = testCodeBase + 24#64 := by rw [hs6_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs5_pc]; decide
    have hs7_pc : s7.pc = testCodeBase + 28#64 := by rw [hs7_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs6_pc]; decide
    have hs7_mem : s7.mem = m0 := by rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs7_os : s7.os = os0 := by rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs7_run : s7.status = .Running := by rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs7_dit : s7.dit = true := by rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs7_x0 : s7.readReg64 .x0 = 0#64 := by
      rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq]
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
    have hs7_x1 : s7.readReg64 .x1 = lenVal := by
      have hs0_x1 : s0.readReg64 .x1 = s := by
        simp [s0, mkSt, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
      have hs1_x1 : s1.readReg64 .x1 = s + 1#64 := by
        rw [hs1_eq, hs0_x1]
        simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
      have hreg : s7.readReg64 .x1 = evalBitfield .W64 .UBFM (s1.readReg64 .x1) (s1.readReg64 .x1) 52 51 := by
        rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq]
        simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
      rw [hreg, hs1_x1]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hs7_x2 : s7.readReg64 .x2 = MMAP_PROT_RW := by
      rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq]
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read, MMAP_PROT_RW]
    have hs7_x3 : s7.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by
      rw [hs7_eq, hs6_eq, hs5_eq]
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read,
        MMAP_FLAGS_PRIVATE_ANON]
    have hs7_x5 : s7.readReg64 .x5 = 0#64 := by
      rw [hs7_eq, hs6_eq]
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
    have hs7_x8 : s7.readReg64 .x8 = SYS_MMAP := by
      rw [hs7_eq]
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read, SYS_MMAP]
    let tr7 : List Effect :=
      [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
        .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64),
        .pc (testCodeBase + 24#64) ]
    have hs7_phys : (AllocVmPub.ofState s7).physMemAvail = 65536 := by
      change s7.os.physMemAvail = 65536; rw [hs7_os]
    have hs7_rl : (AllocVmPub.ofState s7).rlimits = {} := by
      change s7.os.rlimits = {}; rw [hs7_os]
    have hready : MmapAnonReady (AllocVmPub.ofState s7) lenVal MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON := by
      rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · refine ⟨by decide, Or.inl rfl, Or.inl rfl,
          by simp [AllocVmPub.rlimitAsExceeded, LinuxOsState.rlimitAsExceeded, AllocVmPub.toOs, hs7_rl],
          fun _ => ⟨by simp [AllocVmPub.rlimitDataExceeded, LinuxOsState.rlimitDataExceeded, AllocVmPub.toOs, hs7_rl],
                    by rw [hs7_phys, pageAlignUp_4096]; decide⟩,
          ⟨0x20000#64, by rw [pageAlignUp_4096]; exact (validMmapAddr_toMem_iff rfl).mpr (hs7_mem.symm ▸ hvalid4)⟩⟩
      · refine ⟨by decide, Or.inl rfl, Or.inl rfl,
          by simp [AllocVmPub.rlimitAsExceeded, LinuxOsState.rlimitAsExceeded, AllocVmPub.toOs, hs7_rl],
          fun _ => ⟨by simp [AllocVmPub.rlimitDataExceeded, LinuxOsState.rlimitDataExceeded, AllocVmPub.toOs, hs7_rl],
                    by rw [hs7_phys, pageAlignUp_8192]; decide⟩,
          ⟨0x20000#64, by rw [pageAlignUp_8192]; exact (validMmapAddr_toMem_iff rfl).mpr (hs7_mem.symm ▸ hvalid8)⟩⟩
    have hs7_ic : ∀ a, s7.icache a = .synced := fun _ => by
      rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs1_mov : s1.sve.pendingMovprfx = none := by rw [hs1_eq]; rfl
    have hs2_mov : s2.sve.pendingMovprfx = none := by rw [hs2_eq, hs1_eq]; rfl
    have hs3_mov : s3.sve.pendingMovprfx = none := by rw [hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs4_mov : s4.sve.pendingMovprfx = none := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs5_mov : s5.sve.pendingMovprfx = none := by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs6_mov : s6.sve.pendingMovprfx = none := by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hs7_mov : s7.sve.pendingMovprfx = none := by rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have hf7 : Program.pureMem.fetchState s7 = some (.system false 0#16) := by
      rw [fetchState_eq_fetchMem_test hs7_ic, hs7_mem, hs7_pc]
      exact hf 28 svc0InstrWord (.system false 0#16) (by decide) (by decide) (by decide) dec_svc0
    have hspec := allocOracle_mmap_anon_spec (.armFeatDit .callerEnabled) horacle hs7_run hf7
      (tr := tr7) (ct := tr7) rfl rfl hs7_x8 hs7_x5 (by rw [hs7_x1, hs7_x2, hs7_x3]; exact hready)
      (hmov := hs7_mov)
    obtain ⟨_, hbase_valid, ⟨s8, hs8_step⟩, hs8_next⟩ := hspec
    obtain ⟨hs8_mem, _, hs8_run, hs8_pc, hs8_regs, hs8_dit, _, _, _, hs8_kf, hs8_eff⟩ := hs8_next s8 hs8_step
    have hs8_mov : s8.sve.pendingMovprfx = none :=
      step_svc_pendingMovprfx_none hs8_step.1 hf7 hs7_mov
    let base := allocMmapBase oracle (AllocVmPub.ofState s7) tr7 (s7.readReg64 .x0) (s7.readReg64 .x1) (s7.readReg64 .x2) (s7.readReg64 .x3)
    have hbase_def : allocMmapBase oracle (AllocVmPub.ofState s7) tr7 (s7.readReg64 .x0) (s7.readReg64 .x1) (s7.readReg64 .x2) (s7.readReg64 .x3) = base := rfl
    rw [hbase_def] at hbase_valid hs8_mem hs8_eff
    have hs8_pc_eq : s8.pc = testCodeBase + 32#64 := by rw [hs8_pc, hs7_pc]; decide
    have hs8_ic : ∀ a, (m0.perm a).frozen = true → s8.icache a = .synced :=
      step_svc_keepsFrozen_icache hs8_step.1 hf7 (hs7_mem ▸ keepsFrozen_refl m0) (fun a _ => hs7_ic a)
    have hf8 : Program.pureMem.fetchState s8 = some (.ret .lr) := by
      rw [fetchState_eq_of_keepsFrozen_rx (hs7_mem ▸ hs8_kf) hs8_ic
        (hs8_pc_eq ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hs8_pc_eq]
      exact hf 32 wordRet (.ret .lr) (by decide) (by decide) (by decide) dec_ret
    obtain ⟨sf, hsf_def⟩ : ∃ st, st = execInstPure (.ret .lr) s8 := ⟨_, rfl⟩
    have hsf_eq : sf = s8.setPC (s8.readReg64 .lr) := hsf_def
    have hlr0 : s0.readReg64 .lr = 0#64 := by
      simp [s0, mkSt, cenv, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
    have hsf_pc : sf.pc = 0#64 := by
      have hlr7 : s7.readReg64 .lr = 0#64 := by
        rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
        simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read] using hlr0
      have hlr8 : s8.readReg64 .lr = 0#64 := (congrArg MachineRegs.x30 hs8_regs).trans hlr7
      rw [hsf_eq]; exact hlr8
    have hsf_sp : sf.sp = s0.sp := by
      have hsp7 : s7.sp = s0.sp := by rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
      have hsp8 : s8.sp = s7.sp := congrArg MachineRegs.sp hs8_regs
      rw [hsf_eq]; exact hsp8.trans hsp7
    have hsf_mem_eq : sf.mem = s8.mem := by rw [hsf_eq]; rfl
    have hsf_mem_zero : sf.mem.perm 0#64 = none := by
      rw [hsf_mem_eq]
      have hbase_s : ValidMmapAddr s7.mem base (AsmCore.pageAlignUp (s7.readReg64 .x1).toNat) :=
        (validMmapAddr_toMem_iff rfl).mp hbase_valid
      have hmem_map : s8.mem = s7.mem.mapZero base (AsmCore.pageAlignUp (s7.readReg64 .x1).toNat) := by
        rw [hs8_mem]
        have has : s7.os.rlimitAsExceeded (AsmCore.pageAlignUp (s7.readReg64 .x1).toNat) = false := by
          simp [LinuxOsState.rlimitAsExceeded, hs7_os, os0]
        have hd : s7.os.rlimitDataExceeded (AsmCore.pageAlignUp (s7.readReg64 .x1).toNat) = false := by
          simp [LinuxOsState.rlimitDataExceeded, hs7_os, os0]
        have hp : AsmCore.pageAlignUp (s7.readReg64 .x1).toNat ≤ s7.os.physMemAvail := by
          rw [hs7_x1, hs7_os]
          rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rw [pageAlignUp_4096]; show 4096 ≤ 65536; decide
          · rw [pageAlignUp_8192]; show 8192 ≤ 65536; decide
        have hprot_ne : (MMAP_PROT_RW == AsmCore.MMAP_PROT_NONE) = false := by decide
        have hprot_ne_r : (MMAP_PROT_RW == AsmCore.MMAP_PROT_READ) = false := by decide
        have hpos_sz : (0 < AsmCore.pageAlignUp (s7.readReg64 .x1).toNat) := hbase_s.1
        dsimp only [AsmCore.execMmapAt]
        rw [hs7_x2]
        simp only [hprot_ne, hprot_ne_r, hpos_sz, has, hd, hp, Nat.add_zero, Nat.sub_zero,
          decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte,
          AsmCore.SyscallResult.retVal]
      rw [hmem_map]
      exact mapZero_perm_zero_none hbase_s.2.2.1 hbase_s.2.2.2.2.1 (hs7_mem.symm ▸ hm0_zero)
    have hret_eff : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s8 sf =
        [.pc (testCodeBase + 32#64)] := by
      simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf8, hs8_pc_eq, instEffects,
        instEffectsBase, isDitCovered, hs8_dit, hs7_dit, ↓reduceIte]
    have hsvc_eff : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s7 s8 =
        [.pc (testCodeBase + 28#64),
         .svcObs SYS_MMAP [0#64, lenVal, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]] := by
      rw [hs8_eff, hs7_pc, hs7_x0, hs7_x1, hs7_x2, hs7_x3]
    have hstep_eff : ∀ (off : Nat) (w : BitVec 32) (inst : Instr) (st st' : State),
        st.pc = testCodeBase + BitVec.ofNat 64 off → st.mem = m0 → st.dit = true →
        (∀ a, st.icache a = .synced) →
        off + 4 ≤ 4 * secretMmapSizeWords.length →
        (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0 →
        secretMmapSizeWords[off / 4]? = some w →
        Arm64.decode w = some inst →
        isCtPureNoEff inst = true →
        (hdiv : off % 4 = 0 := by decide) →
        (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem st st' =
          [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
      intro off w inst st st' hpc hm hdit hic hoff hal hby hd hp hdiv
      have hfm : Program.pureMem.fetchState st = some inst := by
        rw [fetchState_eq_fetchMem_test hic, hm, hpc]; exact hf off w inst hoff hal hby hd hdiv
      simp only [LeakageModel.stepEffects, Arm64.stepEffects, hfm, hpc, instEffects,
        instEffectsBase_eq_nil_of_isCtPureNoEff hp, isDitCovered_of_isCtPureNoEff hp, hdit, ↓reduceIte]
    have hrun8 : StepsUntilTrace (.armFeatDit .callerEnabled) .linuxAlloc oracle (SubroutineStop s0)
        (tr7 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s7 s8) s8 sf
        [.pc (testCodeBase + 32#64)] := by
      have h1 := stepsUntilTrace_pure_step (model := .armFeatDit .callerEnabled) (oracle := oracle)
        (stop := SubroutineStop s0)
        (tr0 := tr7 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s7 s8)
        hs8_run (not_subroutineStop_of_running_pc_ne hs8_run (by rw [hs8_pc_eq, hlr0]; decide))
        hf8 (by intro h; cases h) hsf_def
        (StepsUntilTrace.done (Or.inl ⟨by rw [hsf_pc, hlr0], hsf_sp, by rw [hsf_eq]; exact hs8_run⟩))
      rwa [hret_eff, List.append_nil] at h1
    have hrun7 : StepsUntilTrace (.armFeatDit .callerEnabled) .linuxAlloc oracle (SubroutineStop s0)
        tr7 s7 sf ((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s7 s8 ++
          [.pc (testCodeBase + 32#64)]) :=
      StepsUntilTrace.step (not_subroutineStop_of_running_pc_ne hs7_run (by rw [hs7_pc, hlr0]; decide))
        hs8_step hrun8
    have he0 := hstep_eff 0 wordAddX1X1_1 i0 s0 s1 hs0_pc rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) dec_addX1X1_1 (by decide)
    have he1 := hstep_eff 4 wordLslX1X1_12 i1 s1 s2 hs1_pc (by rw [hs1_eq]; rfl) (by rw [hs1_eq]; rfl) (fun _ => by rw [hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_lslX1X1_12 (by decide)
    have he2 := hstep_eff 8 wordMovzX0_0 i2 s2 s3 hs2_pc (by rw [hs2_eq, hs1_eq]; rfl) (by rw [hs2_eq, hs1_eq]; rfl) (fun _ => by rw [hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX0_0 (by decide)
    have he3 := hstep_eff 12 wordMovzX2_3 i3 s3 s4 hs3_pc (by rw [hs3_eq, hs2_eq, hs1_eq]; rfl) (by rw [hs3_eq, hs2_eq, hs1_eq]; rfl) (fun _ => by rw [hs3_eq, hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX2_3 (by decide)
    have he4 := hstep_eff 16 wordMovzX3_22 i4 s4 s5 hs4_pc (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (fun _ => by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX3_22 (by decide)
    have he5 := hstep_eff 20 wordMovzX5_0 i5 s5 s6 hs5_pc (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (fun _ => by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX5_0 (by decide)
    have he6 := hstep_eff 24 wordMovzX8_222 i6 s6 s7 hs6_pc (by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (fun _ => by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX8_222 (by decide)
    have hrun6 := stepsUntilTrace_pure_step (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64),
        .pc (testCodeBase + 20#64)])
      (by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
        (by rw [hs6_pc, hlr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl),
            hs6_pc, show s6.mem = m0 by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl]
          exact hf 24 wordMovzX8_222 i6 (by decide) (by decide) (by decide) dec_movzX8_222)
      (by decide) hs7_def (by rw [he6]; exact hrun7)
    have hrun5 := stepsUntilTrace_pure_step (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
      (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
        (by rw [hs5_pc, hlr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl),
            hs5_pc, show s5.mem = m0 by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl]
          exact hf 20 wordMovzX5_0 i5 (by decide) (by decide) (by decide) dec_movzX5_0)
      (by decide) hs6_def (by rw [he5]; exact hrun6)
    have hrun4 := stepsUntilTrace_pure_step (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 12#64)])
      (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
        (by rw [hs4_pc, hlr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl),
            hs4_pc, show s4.mem = m0 by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl]
          exact hf 16 wordMovzX3_22 i4 (by decide) (by decide) (by decide) dec_movzX3_22)
      (by decide) hs5_def (by rw [he4]; exact hrun5)
    have hrun3 := stepsUntilTrace_pure_step (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64),
        .pc (testCodeBase + 8#64)])
      (by rw [hs3_eq, hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs3_eq, hs2_eq, hs1_eq]; rfl)
        (by rw [hs3_pc, hlr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs3_eq, hs2_eq, hs1_eq]; rfl),
            hs3_pc, show s3.mem = m0 by rw [hs3_eq, hs2_eq, hs1_eq]; rfl]
          exact hf 12 wordMovzX2_3 i3 (by decide) (by decide) (by decide) dec_movzX2_3)
      (by decide) hs4_def (by rw [he3]; exact hrun4)
    have hrun2 := stepsUntilTrace_pure_step (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64)])
      (by rw [hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs2_eq, hs1_eq]; rfl)
        (by rw [hs2_pc, hlr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs2_eq, hs1_eq]; rfl),
            hs2_pc, show s2.mem = m0 by rw [hs2_eq, hs1_eq]; rfl]
          exact hf 8 wordMovzX0_0 i2 (by decide) (by decide) (by decide) dec_movzX0_0)
      (by decide) hs3_def (by rw [he2]; exact hrun3)
    have hrun1 := stepsUntilTrace_pure_step (tr0 := [.pc (testCodeBase + 0#64)])
      (by rw [hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs1_eq]; rfl)
        (by rw [hs1_pc, hlr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs1_eq]; rfl),
            hs1_pc, show s1.mem = m0 by rw [hs1_eq]; rfl]
          exact hf 4 wordLslX1X1_12 i1 (by decide) (by decide) (by decide) dec_lslX1X1_12)
      (by decide) hs2_def (by rw [he1]; exact hrun2)
    have hrun0 := stepsUntilTrace_pure_step (tr0 := [])
      rfl (not_subroutineStop_of_running_pc_ne rfl (by rw [hs0_pc, hlr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => rfl), hs0_pc]
          exact hf 0 wordAddX1X1_1 i0 (by decide) (by decide) (by decide) dec_addX1X1_1)
      (by decide) hs1_def (by rw [he0]; exact hrun1)
    refine ⟨sf, _, base, hrun0, fun _ => by
      have hfm : Program.pureMem.fetchMem sf.mem sf.pc = none := by
        rw [hsf_pc]; exact hnoZero sf.mem hsf_mem_zero
      change Program.pureMem.fetchState sf = none
      unfold CpuProgram.fetchState
      cases sf.allIcacheSynced sf.pc 4 <;> simp [hfm], ?_⟩
    rw [he0, he1, he2, he3, he4, he5, he6, hsvc_eff]; rfl
  obtain ⟨sf1, tr1, base1, hU1, hNF1, ht1⟩ := runFor 0#64 4096#64 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sf2, tr2, base2, hU2, hNF2, ht2⟩ := runFor 1#64 8192#64 (Or.inr ⟨rfl, rfl⟩)
  have hEntryOk : ∀ s : BitVec 64,
      CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded testCodeBase secretMmapSizeBytes)
        testCodeBase allocEntryInv cenv (mkSt s) := by
    intro s
    refine ⟨⟨rfl, rfl, by simp [CpuState.spAligned, mkSt, cenv, CpuState.writeReg64], rfl⟩, ?_,
      ⟨rfl, (by decide : cpu0.Valid), rfl⟩,
      ⟨⟨hva0, ⟨((by decide) : (0#64 &&& ~~~0#64) = 0#64),
        ((by decide) : (0#64 &&& ~~~SIGABRT_MASK) = 0#64)⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
       ((by decide) : 65536 ≥ 16384), ⟨0x20000#64, hvalid4⟩⟩, hcode0, fun _ _ => rfl⟩
    simp [CallEnv.ofState, mkSt, cenv, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hPreSat : ∀ s : BitVec 64,
      (mkSt s).mem ⊨ regPairEnc.pre () 0#64 s (mkSt s) ∗ Specs.Dsl.emp := by
    intro s
    refine ⟨Specs.Dsl.Heap.empty, ⟨Specs.Dsl.Heap.empty, Specs.Dsl.Heap.empty,
      ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
       fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩,
      rfl, ⟨rfl, ?_, ?_⟩, rfl⟩, dslHeap_empty_matches _⟩
    · simp [mkSt, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
    · simp [mkSt, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  refine ⟨oracle, cenv, EnvModel.linuxAlloc.pubState (mkSt 0#64), (), 0#64, 0#64, 1#64,
    Specs.Dsl.emp, Specs.Dsl.emp, mkSt 0#64, mkSt 1#64, sf1, sf2, tr1, tr2, _, _,
    horacle, trivial, hEntryOk 0#64, rfl, hPreSat 0#64, hEntryOk 1#64, rfl, hPreSat 1#64,
    hU1, hU2, hNF1, hNF2, ht1, ht2, ?_⟩
  intro heq
  have h8 : (4096#64 : BitVec 64) = 8192#64 := by
    have := congrArg (fun l => l[8]?) heq
    simp at this
  exact absurd h8 (by decide)

/-- Negative Test 1a: Secret-dependent `SYS_mmap` size (`(s + 1) * 4096`) exhibits a concrete
    `HasTraceDivergence` witness under `.armFeatDit .callerEnabled` + `.linuxAlloc` (`s₁ = 0` vs
    `s₂ = 1`, diverging on `svcObs SYS_MMAP` length `4096` vs `8192`). -/
theorem secretMmapSize_hasTraceDivergence :
    HasTraceDivergence (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded testCodeBase secretMmapSizeBytes) testCodeBase
      regPairEnc.validLayout (fun loc p s => regPairEnc.pre loc p s) allocEntryInv :=
  secretMmapSize_hasTraceDivergence_aux (mkRxCodeMem testCodeBase secretMmapSizeBytes)
    (mkRxCodeMem_loaded testCodeBase secretMmapSizeBytes (by rw [codeWords_length]; decide))
    (mkRxCodeMem_userVa testCodeBase secretMmapSizeBytes (by rw [codeWords_length]; decide))
    (mkRxCodeMem_validMmapAddr_at secretMmapSizeWords 0x20000#64 4096 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (mkRxCodeMem_validMmapAddr_at secretMmapSizeWords 0x20000#64 8192 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (by
      have hout : ¬ (0#64 - testCodeBase).toNat < secretMmapSizeBytes.length := by
        rw [codeWords_length]; decide
      simp only [Mem.perm, mkRxCodeMem, hout, ↓reduceDIte])

/-- Negative Test 1b: Secret-dependent `SYS_mmap` size fails `ComputesCT` under `.linuxAlloc` for
    every functional spec `f`. -/
theorem secretMmapSize_not_computesCt (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCT (.armFeatDit .callerEnabled) .linuxAlloc
        (CodeBytesLoaded testCodeBase secretMmapSizeBytes) testCodeBase
        f regPairEnc .sysv allocEntryInv :=
  fun hct =>
    ProofLib.Testing.Effects.SubroutineCt.not_subroutine_ct_of_traceDivergence
      ProofLib.Testing.Effects.SubroutineCt.linuxAlloc_standardNonSvc
      secretMmapSize_hasTraceDivergence hct.2

private theorem stepsUntilTrace_pure_step_rand {model : LeakageModel} {oracle : AllocOracle}
    {stop : State → Prop} {s s1 sf : State} {tr0 tr : List Effect}
    {inst : Instr}
    (hrun : s.status = .Running)
    (hns : ¬ stop s)
    (hf : Program.pureMem.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    (hs1 : s1 = execInstPure inst s)
    (hrest : StepsUntilTrace model .linuxAllocRand oracle stop
      (tr0 ++ model.stepEffects Program.pureMem s s1) s1 sf tr)
    (hmov : s.sve.pendingMovprfx = none := by first | rfl | assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    StepsUntilTrace model .linuxAllocRand oracle stop tr0 s sf
      (model.stepEffects Program.pureMem s s1 ++ tr) := by
  have hfr : Program.allocRand.fetchState s = some inst := hf
  have hrel : (execInst inst s).Rel (execInstPure inst s) := by
    simp [execInst, hmov, hdet, ExecResult.Rel]
  have hstep : EnvModel.linuxAllocRand.step oracle tr0 s s1 := by
    refine ⟨hs1 ▸ Step.exec hrun hfr hnsvc hrel, ?_⟩
    intro halloc
    unfold isAllocSvc at halloc
    rw [hfr] at halloc
    split at halloc
    · rename_i h; injection h with hi; exact absurd hi hnsvc
    · cases halloc
  exact StepsUntilTrace.step hns hstep hrest

/-! ### Negative Test 2: `SYS_getrandom`-Dependent Branching Fails CT Under `.linuxAllocRand` -/

private def getrandomBranchWords : List (BitVec 32) :=
  [ wordMovzX0_0, wordMovzX1_4096, wordMovzX2_3, wordMovzX3_22, wordMovzX5_0, wordMovzX8_222,
    svc0InstrWord,
    wordMovX12X0, wordMovzX1_8, wordMovzX2_0, wordMovzX8_278, svc0InstrWord,
    wordLdrX9X12_0, wordCbzX9_12,
    wordMovzX0_1, wordRet,
    wordMovzX0_0, wordRet ]

private abbrev getrandomBranchBytes : List (BitVec 8) := codeWords getrandomBranchWords

private theorem getrandomBranch_not_subroutineCt_aux (f : BitVec 64 → BitVec 64 → BitVec 64)
    (m0 : Memory)
    (hcode0 : CodeBytesLoaded testCodeBase getrandomBranchBytes m0)
    (hva0 : Specs.Dsl.UserVaMapped m0)
    (hvalid4 : ValidMmapAddr m0 0x20000#64 4096)
    (hm0_zero : m0.perm 0#64 = none) :
    ¬ subroutine_ct_with (.armFeatDit .callerEnabled) .linuxAllocRand .sysv
        (CodeBytesLoaded testCodeBase getrandomBranchBytes) testCodeBase
        regPairEnc.validLayout (regPairEnc.toSpec f) allocEntryInv := by
  intro hct
  obtain ⟨oracle, horacle⟩ := ProofLib.Testing.Effects.SubroutineCt.linuxAlloc_valid_nonempty
  let os0 : LinuxOsState := { physMemAvail := 65536 }
  let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
  let cenv : CallEnv :=
    { sp := 0x2000#64, lr := 0#64, tpidrEl0 := 0#64, dit := true, exclFails := [], cpu := cpu0 }
  let s0 : State :=
    ({ pc := testCodeBase, sp := cenv.sp, tpidrEl0 := 0#64, dit := true, exclFails := [],
       cpu := cpu0, mem := m0, os := os0 } : State)
      |>.writeReg64 .x0 0#64 |>.writeReg64 .x1 0#64 |>.writeReg64 .lr cenv.lr
  have hf : ∀ off w inst, off + 4 ≤ 4 * getrandomBranchWords.length →
      (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0 →
      getrandomBranchWords[off / 4]? = some w →
      Arm64.decode w = some inst →
      (hdiv : off % 4 = 0 := by decide) →
      Program.pureMem.fetchMem m0 (testCodeBase + BitVec.ofNat 64 off) = some inst :=
    fun off w inst hoff halign hword hdec hdiv =>
      (codeBytesLoaded_fetchWord hcode0 hoff halign hword hdiv).trans hdec
  -- Execute deterministic prefix up to `SYS_mmap` (off 0..24):
  let i0 := Instr.moveWide .W64 .MOVZ .x0 0#16 0
  let i1 := Instr.moveWide .W64 .MOVZ .x1 4096#16 0
  let i2 := Instr.moveWide .W64 .MOVZ .x2 3#16 0
  let i3 := Instr.moveWide .W64 .MOVZ .x3 0x22#16 0
  let i4 := Instr.moveWide .W64 .MOVZ .x5 0#16 0
  let i5 := Instr.moveWide .W64 .MOVZ .x8 222#16 0
  obtain ⟨s1, hs1_def⟩ : ∃ st, st = execInstPure i0 s0 := ⟨_, rfl⟩
  obtain ⟨s2, hs2_def⟩ : ∃ st, st = execInstPure i1 s1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3_def⟩ : ∃ st, st = execInstPure i2 s2 := ⟨_, rfl⟩
  obtain ⟨s4, hs4_def⟩ : ∃ st, st = execInstPure i3 s3 := ⟨_, rfl⟩
  obtain ⟨s5, hs5_def⟩ : ∃ st, st = execInstPure i4 s4 := ⟨_, rfl⟩
  obtain ⟨s6, hs6_def⟩ : ∃ st, st = execInstPure i5 s5 := ⟨_, rfl⟩
  have hs1_eq : s1 = (s0.writeReg64 .x0 ((0#16).zeroExtend 64)).advancePC := hs1_def.trans (execPure_movz_eq .x0 0#16 s0)
  have hs2_eq : s2 = (s1.writeReg64 .x1 ((4096#16).zeroExtend 64)).advancePC := hs2_def.trans (execPure_movz_eq .x1 4096#16 s1)
  have hs3_eq : s3 = (s2.writeReg64 .x2 ((3#16).zeroExtend 64)).advancePC := hs3_def.trans (execPure_movz_eq .x2 3#16 s2)
  have hs4_eq : s4 = (s3.writeReg64 .x3 ((0x22#16).zeroExtend 64)).advancePC := hs4_def.trans (execPure_movz_eq .x3 0x22#16 s3)
  have hs5_eq : s5 = (s4.writeReg64 .x5 ((0#16).zeroExtend 64)).advancePC := hs5_def.trans (execPure_movz_eq .x5 0#16 s4)
  have hs6_eq : s6 = (s5.writeReg64 .x8 ((222#16).zeroExtend 64)).advancePC := hs6_def.trans (execPure_movz_eq .x8 222#16 s5)
  have hs0_pc : s0.pc = testCodeBase + 0#64 := by simp [s0, CpuState.writeReg64]
  have hs1_pc : s1.pc = testCodeBase + 4#64 := by rw [hs1_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs0_pc]
  have hs2_pc : s2.pc = testCodeBase + 8#64 := by rw [hs2_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs1_pc]; decide
  have hs3_pc : s3.pc = testCodeBase + 12#64 := by rw [hs3_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs2_pc]; decide
  have hs4_pc : s4.pc = testCodeBase + 16#64 := by rw [hs4_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs3_pc]; decide
  have hs5_pc : s5.pc = testCodeBase + 20#64 := by rw [hs5_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs4_pc]; decide
  have hs6_pc : s6.pc = testCodeBase + 24#64 := by rw [hs6_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs5_pc]; decide
  have hs6_mem : s6.mem = m0 := by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs6_os : s6.os = os0 := by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs6_x0 : s6.readReg64 .x0 = 0#64 := by
    rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hs6_x1 : s6.readReg64 .x1 = 4096#64 := by
    rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hs6_x2 : s6.readReg64 .x2 = MMAP_PROT_RW := by
    rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read, MMAP_PROT_RW]
  have hs6_x3 : s6.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by
    rw [hs6_eq, hs5_eq, hs4_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read,
      MMAP_FLAGS_PRIVATE_ANON]
  have hs6_x5 : s6.readReg64 .x5 = 0#64 := by
    rw [hs6_eq, hs5_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hs6_x8 : s6.readReg64 .x8 = SYS_MMAP := by
    rw [hs6_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read, SYS_MMAP]
  let tr6 : List Effect :=
    [ .pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64), .pc (testCodeBase + 8#64),
      .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64), .pc (testCodeBase + 20#64) ]
  have hs6_phys : (AllocVmPub.ofState s6).physMemAvail = 65536 := by
    change s6.os.physMemAvail = 65536; rw [hs6_os]
  have hs6_rl : (AllocVmPub.ofState s6).rlimits = {} := by
    change s6.os.rlimits = {}; rw [hs6_os]
  have hready : MmapAnonReady (AllocVmPub.ofState s6) 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON :=
    ⟨by decide, Or.inl rfl, Or.inl rfl,
      by simp [AllocVmPub.rlimitAsExceeded, LinuxOsState.rlimitAsExceeded, AllocVmPub.toOs, hs6_rl],
      fun _ => ⟨by simp [AllocVmPub.rlimitDataExceeded, LinuxOsState.rlimitDataExceeded, AllocVmPub.toOs, hs6_rl],
                by rw [hs6_phys, pageAlignUp_4096]; decide⟩,
      ⟨0x20000#64, by rw [pageAlignUp_4096]; exact (validMmapAddr_toMem_iff rfl).mpr (hs6_mem.symm ▸ hvalid4)⟩⟩
  have hs6_ic : ∀ a, s6.icache a = .synced := fun _ => by
    rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs1_mov : s1.sve.pendingMovprfx = none := by rw [hs1_eq]; rfl
  have hs2_mov : s2.sve.pendingMovprfx = none := by rw [hs2_eq, hs1_eq]; rfl
  have hs3_mov : s3.sve.pendingMovprfx = none := by rw [hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs4_mov : s4.sve.pendingMovprfx = none := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs5_mov : s5.sve.pendingMovprfx = none := by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs6_mov : s6.sve.pendingMovprfx = none := by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hf6 : Program.pureMem.fetchState s6 = some (.system false 0#16) := by
    rw [fetchState_eq_fetchMem_test hs6_ic, hs6_mem, hs6_pc]
    exact hf 24 svc0InstrWord (.system false 0#16) (by decide) (by decide) (by decide) dec_svc0
  have hspec := allocOracle_mmap_anon_spec (.armFeatDit .callerEnabled) horacle hs6_run hf6
    (tr := tr6) (ct := tr6) rfl rfl hs6_x8 hs6_x5 (by rw [hs6_x1, hs6_x2, hs6_x3]; exact hready)
    (hmov := hs6_mov)
  obtain ⟨_, hbase_valid, ⟨s7, hs7_step⟩, hs7_next⟩ := hspec
  obtain ⟨hs7_mem, _, hs7_run, hs7_pc, hs7_regs, hs7_dit, _, _, _, hs7_kf, hs7_eff⟩ := hs7_next s7 hs7_step
  have hs7_mov : s7.sve.pendingMovprfx = none :=
    step_svc_pendingMovprfx_none hs7_step.1 hf6 hs6_mov
  have hs7_ic : ∀ a, (m0.perm a).frozen = true → s7.icache a = .synced :=
    step_svc_keepsFrozen_icache hs7_step.1 hf6 (hs6_mem ▸ keepsFrozen_refl m0) (fun a _ => hs6_ic a)
  let base := allocMmapBase oracle (AllocVmPub.ofState s6) tr6 (s6.readReg64 .x0) (s6.readReg64 .x1) (s6.readReg64 .x2) (s6.readReg64 .x3)
  have hbase_def : allocMmapBase oracle (AllocVmPub.ofState s6) tr6 (s6.readReg64 .x0) (s6.readReg64 .x1) (s6.readReg64 .x2) (s6.readReg64 .x3) = base := rfl
  rw [hbase_def] at hbase_valid hs7_mem hs7_eff
  have hbase_s : ValidMmapAddr m0 base 4096 := by
    have h1 := (validMmapAddr_toMem_iff (s := s6) rfl).mp hbase_valid
    rw [hs6_mem, hs6_x1, pageAlignUp_4096] at h1
    exact h1
  have hs7_mem_eq : s7.mem = m0.mapZero base 4096 := by
    rw [hs7_mem, hs6_mem, hs6_x1, pageAlignUp_4096, hs6_x2, hs6_os]
    have hprot_ne : (MMAP_PROT_RW == AsmCore.MMAP_PROT_NONE) = false := by decide
    have hprot_ne_r : (MMAP_PROT_RW == AsmCore.MMAP_PROT_READ) = false := by decide
    have hpos : (0 < 4096) := by decide
    have hphys : 4096 ≤ os0.physMemAvail := by show 4096 ≤ 65536; decide
    have has : os0.rlimitAsExceeded 4096 = false := rfl
    have hd : os0.rlimitDataExceeded 4096 = false := rfl
    dsimp only [AsmCore.execMmapAt]
    simp only [hprot_ne, hprot_ne_r, hpos, hphys, has, hd, Nat.add_zero, Nat.sub_zero,
      decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte,
      AsmCore.SyscallResult.retVal]
  -- Execute steps 7..10 (`MOV X12, X0; MOVZ X1, #8; MOVZ X2, #0; MOVZ X8, #278`):
  let i7 := Instr.logicalShift .W64 .ORR .x12 .xzr .x0 .LSL 0
  let i8 := Instr.moveWide .W64 .MOVZ .x1 8#16 0
  let i9 := Instr.moveWide .W64 .MOVZ .x2 0#16 0
  let i10 := Instr.moveWide .W64 .MOVZ .x8 278#16 0
  obtain ⟨s8, hs8_def⟩ : ∃ st, st = execInstPure i7 s7 := ⟨_, rfl⟩
  obtain ⟨s9, hs9_def⟩ : ∃ st, st = execInstPure i8 s8 := ⟨_, rfl⟩
  obtain ⟨s10, hs10_def⟩ : ∃ st, st = execInstPure i9 s9 := ⟨_, rfl⟩
  obtain ⟨s11, hs11_def⟩ : ∃ st, st = execInstPure i10 s10 := ⟨_, rfl⟩
  have hs8_eq : s8 = (s7.writeReg64 .x12 (s7.readReg64 .x0)).advancePC := hs8_def.trans (execPure_mov_reg_eq .x12 .x0 s7)
  have hs9_eq : s9 = (s8.writeReg64 .x1 ((8#16).zeroExtend 64)).advancePC := hs9_def.trans (execPure_movz_eq .x1 8#16 s8)
  have hs10_eq : s10 = (s9.writeReg64 .x2 ((0#16).zeroExtend 64)).advancePC := hs10_def.trans (execPure_movz_eq .x2 0#16 s9)
  have hs11_eq : s11 = (s10.writeReg64 .x8 ((278#16).zeroExtend 64)).advancePC := hs11_def.trans (execPure_movz_eq .x8 278#16 s10)
  have hs7_pc_eq : s7.pc = testCodeBase + 28#64 := by rw [hs7_pc, hs6_pc]; decide
  have hs8_pc : s8.pc = testCodeBase + 32#64 := by rw [hs8_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs7_pc_eq]; decide
  have hs9_pc : s9.pc = testCodeBase + 36#64 := by rw [hs9_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs8_pc]; decide
  have hs10_pc : s10.pc = testCodeBase + 40#64 := by rw [hs10_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs9_pc]; decide
  have hs11_pc : s11.pc = testCodeBase + 44#64 := by rw [hs11_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs10_pc]; decide
  have hs11_mem : s11.mem = s7.mem := by rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]; rfl
  have hs11_run : s11.status = .Running := by rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]; exact hs7_run
  have hs8_mov : s8.sve.pendingMovprfx = none := by rw [hs8_eq]; exact hs7_mov
  have hs9_mov : s9.sve.pendingMovprfx = none := by rw [hs9_eq, hs8_eq]; exact hs7_mov
  have hs10_mov : s10.sve.pendingMovprfx = none := by rw [hs10_eq, hs9_eq, hs8_eq]; exact hs7_mov
  have hs11_mov : s11.sve.pendingMovprfx = none := by rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]; exact hs7_mov
  have hs7_dit_true : s7.dit = true := by rw [hs7_dit, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  have hs11_dit : s11.dit = true := by rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]; exact hs7_dit_true
  have hs7_x0 : s7.readReg64 .x0 = base := congrArg MachineRegs.x0 hs7_regs
  have hs11_x0 : s11.readReg64 .x0 = base := by
    rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]
    simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read] using hs7_x0
  have hs11_x12 : s11.readReg64 .x12 = base := by
    rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq, hs7_x0]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hs11_x1 : s11.readReg64 .x1 = 8#64 := by
    rw [hs11_eq, hs10_eq, hs9_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hs11_x2 : s11.readReg64 .x2 = 0#64 := by
    rw [hs11_eq, hs10_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hs11_x8 : s11.readReg64 .x8 = SYS_GETRANDOM := by
    rw [hs11_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read, SYS_GETRANDOM]
  have hs11_lr0 : s0.readReg64 .lr = 0#64 := by
    simp [s0, cenv, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  have hs11_lr : s11.readReg64 .lr = 0#64 := by
    have h6 : s6.readReg64 .lr = 0#64 := by
      rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
      simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read] using hs11_lr0
    have h7 : s7.readReg64 .lr = 0#64 := (congrArg MachineRegs.x30 hs7_regs).trans h6
    rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]
    simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read] using h7
  have hs11_sp : s11.sp = s0.sp := by
    have h6 : s6.sp = s0.sp := by rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
    have h7 : s7.sp = s6.sp := congrArg MachineRegs.sp hs7_regs
    rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]; exact h7.trans h6
  have hcw8 : s11.mem.canWrite base 8 = true := by
    rw [hs11_mem, hs7_mem_eq]
    refine allPerm_of_pointwise (by decide) fun a ha => ?_
    have ha4k : (a - base).toNat < 4096 := by omega
    have hnone : m0.perm a = none := canMap_pointwise hbase_s.2.2.2.2.2 a ha4k
    rw [mapZero_perm_in_range ha4k hnone]; rfl
  -- Helper: construct a complete valid run from `s0` for ANY demonic 8-byte `randBytes`!
  have mkRun : ∀ (b0 : BitVec 8),
      let randBytes : List (BitVec 8) := [b0, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
      ∃ sf tr tail_ct,
        StepsUntilTrace (.armFeatDit .callerEnabled) .linuxAllocRand oracle (SubroutineStop s0)
          [] s0 sf tr ∧
        (Returned s0 sf → Program.allocRand.fetchMem sf.mem sf.pc = none) ∧
        ctTrace? tr =
          some ((tr6 ++ [.pc (testCodeBase + 24#64),
            .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base],
            .pc (testCodeBase + 28#64), .pc (testCodeBase + 32#64),
            .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64),
            .pc (testCodeBase + 44#64), .svcObs SYS_GETRANDOM [base, 8#64, 0#64],
            .memWrite base 8, .syscall (.getrandom 8 0#32 8#64),
            .pc (testCodeBase + 48#64), .memRead base 8,
            .pc (testCodeBase + 52#64), .branch (b0 == 0#8)]) ++ tail_ct) := by
    intro b0 randBytes
    let tr11 := (tr6 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s6 s7) ++
      [.pc (testCodeBase + 28#64), .pc (testCodeBase + 32#64),
       .pc (testCodeBase + 36#64), .pc (testCodeBase + 40#64)]
    have hs11_ic : ∀ a, (m0.perm a).frozen = true → s11.icache a = .synced := by
      rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]; exact hs7_ic
    have hf11 : Program.allocRand.fetchState s11 = some (.system false 0#16) := by
      rw [fetchState_eq_of_keepsFrozen_rx (by rw [hs11_mem]; exact hs6_mem ▸ hs7_kf) hs11_ic
        (hs11_pc ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hs11_pc]
      exact hf 44 svc0InstrWord (.system false 0#16) (by decide) (by decide) (by decide) dec_svc0
    let mem12 := s11.mem.writeBytes base randBytes
    let res12 := AsmCore.SyscallResult.retVal mem12 s11.os 8#64
    obtain ⟨s12, hs12_def⟩ : ∃ st, st = wrapSvcState s11 (applySyscallResult s11 res12) := ⟨_, rfl⟩
    have hgr_step : EnvModel.linuxAllocRand.step oracle tr11 s11 s12 := by
      refine ⟨.exec_svc hs11_run hf11 hs11_mov ⟨applySyscallResult s11 res12, s11.sve, ?_, rfl, hs11_mov, hs12_def⟩, ?_⟩
      · change Syscall.allocRand s11 (applySyscallResult s11 res12)
        unfold Syscall.allocRand Syscall.dispatch
        rw [hs11_x8, allocRandTable_find_getrandom_test]
        change AsmCore.execGetrandomRel arm64Abi (arm64Args s11) s11.mem s11.os
          (fun r => applySyscallResult s11 res12 = applySyscallResult s11 r)
        unfold AsmCore.execGetrandomRel
        have hcw8' : s11.mem.canWrite base (8#64).toNat = true := hcw8
        have hf1 : (((0#64 : BitVec 64).truncate 32 &&& ~~~AsmCore.GRND_KNOWN_MASK) != 0#32 ||
            ((0#64 : BitVec 64).truncate 32 &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) ==
              (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) = false := by decide
        have hf2 : ¬ ((8#64 : BitVec 64).toNat > AsmCore.MAX_RW_COUNT) := by decide
        have hf3 : ((8#64 : BitVec 64) == 0#64) = false := by decide
        simp only [hs11_x0, hs11_x1, hs11_x2, hcw8', hf1, hf2, hf3,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨randBytes, rfl, rfl⟩
      · unfold isAllocSvc; rw [hf11]; simp [hs11_x8, SYS_GETRANDOM, SYS_MMAP, SYS_MREMAP]
    have hs12_kf : KeepsFrozen m0 s12.mem := by
      refine keepsFrozen_trans (hs6_mem ▸ hs7_kf) ?_
      intro a hfr
      have hout : ¬ (a - base).toNat < 8 := by
        intro hlt
        have hlt4k : (a - base).toNat < 4096 := by omega
        have hnone := canMap_pointwise hbase_s.2.2.2.2.2 a hlt4k
        have hp_s7 : s7.mem.perm a = some Perm.rw := by
          rw [hs7_mem_eq]; exact mapZero_perm_in_range hlt4k hnone
        rw [hp_s7] at hfr; cases hfr
      have hfr11 : (s11.mem.perm a).frozen = true := hs11_mem.symm ▸ hfr
      rw [hs12_def, ← hs11_mem]
      change (if (s11.mem.perm a).frozen then s11.mem.cells a else mem12.cells a) = s11.mem.cells a
      rw [hfr11]; rfl
    have hs12_ic : ∀ a, (m0.perm a).frozen = true → s12.icache a = .synced :=
      step_svc_keepsFrozen_icache hgr_step.1 hf11 (by rw [hs11_mem]; exact hs6_mem ▸ hs7_kf) hs11_ic
    have hs12_run : s12.status = .Running := by rw [hs12_def]; exact hs11_run
    have hs12_mov : s12.sve.pendingMovprfx = none := by rw [hs12_def]; exact hs11_mov
    have hs12_dit : s12.dit = true := by rw [hs12_def]; exact hs11_dit
    have hs12_pc : s12.pc = testCodeBase + 48#64 := by
      rw [hs12_def]
      simp [wrapSvcState, res12, AsmCore.SyscallResult.retVal,
        hs11_pc, BitVec.add_assoc]
    have hs12_x12 : s12.readReg64 .x12 = base := by
      rw [hs12_def]
      simpa [wrapSvcState, applySyscallResult, res12, AsmCore.SyscallResult.retVal,
        CpuState.readReg64, RegFile.write, RegFile.read] using hs11_x12
    have hs12_lr : s12.readReg64 .lr = 0#64 := by
      rw [hs12_def]
      simpa [wrapSvcState, applySyscallResult, res12, AsmCore.SyscallResult.retVal,
        CpuState.readReg64, RegFile.write, RegFile.read] using hs11_lr
    have hs12_sp : s12.sp = s0.sp := by rw [hs12_def]; exact hs11_sp
    have hread64 : s12.mem.read64 base = b0.zeroExtend 64 := by
      have hp_rw : ∀ k < 8, s11.mem.perm (base + BitVec.ofNat 64 k) = some Perm.rw := by
        intro k hk
        rw [hs11_mem, hs7_mem_eq]
        have hsub : ((base + BitVec.ofNat 64 k) - base).toNat = k := by
          have : (base + BitVec.ofNat 64 k) - base = BitVec.ofNat 64 k := by bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hnone := canMap_pointwise hbase_s.2.2.2.2.2 (base + BitVec.ofNat 64 k) (by omega)
        exact mapZero_perm_in_range (by omega) hnone
      have hs12_cells : ∀ k < 8, s12.mem.cells (base + BitVec.ofNat 64 k) =
          (s11.mem.writeBytes base randBytes).cells (base + BitVec.ofNat 64 k) := by
        intro k hk
        rw [hs12_def]
        change (if (s11.mem.perm (base + BitVec.ofNat 64 k)).frozen then _ else _) = _
        rw [hp_rw k hk]; rfl
      have hr : ∀ (b : BitVec 64) (bs : List (BitVec 8)) (m : Memory) (hlen : bs.length = 8),
          (∀ k < 8, m.perm (b + BitVec.ofNat 64 k) = some Perm.rw) →
          ∀ k (hk : k < 8), (m.writeBytes b bs).read8 (b + BitVec.ofNat 64 k) = bs[k]'(hlen.symm ▸ hk) := by
        intro b bs m hlen hp k hk
        have haux : ∀ (i : Nat) (b0 : BitVec 64) (l : List (BitVec 8)) (m0 : Memory),
            l.length ≤ 8 → (∀ j < l.length, m0.perm (b0 + BitVec.ofNat 64 j) = some Perm.rw) →
            (hi : i < l.length) →
            (m0.writeBytes b0 l).read8 (b0 + BitVec.ofNat 64 i) = l[i]'hi := by
          intro i; induction i with
          | zero =>
            intro b0 l m0 hle hpm hi
            cases l with
            | nil => simp at hi
            | cons x xs =>
              have hne : ∀ j < xs.length, b0 ≠ (b0 + 1#64) + BitVec.ofNat 64 j := by
                intro j hj heq
                have hdiff : ((b0 + 1#64) + BitVec.ofNat 64 j) - b0 = BitVec.ofNat 64 (j + 1) := by
                  rw [BitVec.add_assoc, BitVec.add_comm 1#64, ← BitVec.ofNat_add]; bv_omega
                rw [← heq, BitVec.sub_self] at hdiff
                have := congrArg BitVec.toNat hdiff
                simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
                simp only [List.length_cons] at hle
                rw [Nat.mod_eq_of_lt (by omega)] at this; omega
              have hnot : ∀ (c : BitVec 64) (ys : List (BitVec 8)) (m1 : Memory),
                  (∀ j < ys.length, b0 ≠ c + BitVec.ofNat 64 j) →
                  (m1.writeBytes c ys).cells b0 = m1.cells b0 := by
                intro c ys; induction ys generalizing c with
                | nil => intro _ _; rfl
                | cons y ys' ih =>
                  intro m1 hall
                  rw [Mem.writeBytes, ih (c + 1#64) _ (fun j hj => by
                    have hadd : (c + 1#64) + BitVec.ofNat 64 j = c + BitVec.ofNat 64 (j + 1) := by
                      rw [BitVec.add_assoc, BitVec.add_comm 1#64, ← BitVec.ofNat_add]
                    rw [hadd]; exact hall (j + 1) (by simp; omega))]
                  have hne0 : b0 ≠ c := by simpa using hall 0 (by simp)
                  simp [Mem.write8, hne0]
              simp only [Mem.writeBytes, BitVec.add_zero, Mem.read8, hnot (b0 + 1#64) xs _ hne]
              have hp0 := hpm 0 (by simp)
              simp only [BitVec.add_zero, Mem.perm] at hp0
              cases hc : m0.cells b0 with
              | none => rw [hc] at hp0; cases hp0
              | some p =>
                rcases p with ⟨op, old⟩
                cases op with
                | none => rw [hc] at hp0; cases hp0
                | some pv => simp [Mem.write8, hc]
          | succ i ih =>
            intro b0 l m0 hle hpm hi
            cases l with
            | nil => simp at hi
            | cons x xs =>
              have hadd : b0 + BitVec.ofNat 64 (i + 1) = (b0 + 1#64) + BitVec.ofNat 64 i := by
                rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i) 1#64, BitVec.add_assoc]
              rw [Mem.writeBytes, hadd]
              exact ih (b0 + 1#64) xs (m0.write8 b0 x) (by simp at hle; omega)
                (fun j hj => by
                  rw [mem_write8_perm]
                  have hadd' : (b0 + 1#64) + BitVec.ofNat 64 j = b0 + BitVec.ofNat 64 (j + 1) := by
                    rw [BitVec.add_assoc, BitVec.add_comm 1#64, ← BitVec.ofNat_add]
                  rw [hadd']; exact hpm (j + 1) (by simp; omega))
                (by simp at hi; omega)
        exact haux k b bs m (by omega) (by simpa [hlen] using hp) (by omega)
      have hr12 : ∀ k (hk : k < 8), s12.mem.read8 (base + BitVec.ofNat 64 k) = randBytes[k]'(by omega) := by
        intro k hk
        unfold Mem.read8
        rw [hs12_cells k hk]
        exact hr base randBytes s11.mem rfl hp_rw k hk
      have r0 := hr12 0 (by omega)
      have r1 := hr12 1 (by omega)
      have r2 := hr12 2 (by omega)
      have r3 := hr12 3 (by omega)
      have r4 := hr12 4 (by omega)
      have r5 := hr12 5 (by omega)
      have r6 := hr12 6 (by omega)
      have r7 := hr12 7 (by omega)
      unfold Mem.read64
      rw [r0, r1, r2, r3, r4, r5, r6, r7]
      simp only [randBytes, List.getElem_cons_zero, List.getElem_cons_succ]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or, Nat.reducePow]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans b0.isLt (by decide : 2 ^ 8 < 2 ^ 64))).symm
    have hcr8 : s12.mem.canRead base 8 = true := by
      have haux : ∀ k < 8, s12.mem.perm (base + BitVec.ofNat 64 k) = some Perm.rw ∧
          s12.mem.isLazyFree (base + BitVec.ofNat 64 k) = false := by
        intro k hk
        have hperm_w : ∀ (b : BitVec 64) (l : List (BitVec 8)) (m : Memory) (x : BitVec 64),
            (m.writeBytes b l).perm x = m.perm x := by
          intro b l; induction l generalizing b with
          | nil => intro _ _; rfl
          | cons y ys ih => intro m x; rw [Mem.writeBytes, ih, mem_write8_perm]
        have hlf_w : ∀ (b : BitVec 64) (l : List (BitVec 8)) (m : Memory) (x : BitVec 64),
            m.isLazyFree x = false → (m.writeBytes b l).isLazyFree x = false := by
          intro b l; induction l generalizing b with
          | nil => intro _ _ h; exact h
          | cons y ys ih =>
            intro m x h
            rw [Mem.writeBytes]; exact ih _ _ _ (mem_write8_isLazyFree m b x y h)
        have hsub : ((base + BitVec.ofNat 64 k) - base).toNat = k := by
          have : (base + BitVec.ofNat 64 k) - base = BitVec.ofNat 64 k := by bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hnone := canMap_pointwise hbase_s.2.2.2.2.2 (base + BitVec.ofNat 64 k) (by omega)
        have hp11 : s11.mem.perm (base + BitVec.ofNat 64 k) = some Perm.rw := by
          rw [hs11_mem, hs7_mem_eq]; exact mapZero_perm_in_range (by omega) hnone
        have hs12_c : s12.mem.cells (base + BitVec.ofNat 64 k) =
            (s11.mem.writeBytes base randBytes).cells (base + BitVec.ofNat 64 k) := by
          rw [hs12_def]
          change (if (s11.mem.perm (base + BitVec.ofNat 64 k)).frozen then _ else _) = _
          rw [hp11]; rfl
        refine ⟨?_, ?_⟩
        · unfold Mem.perm; rw [hs12_c]
          change (s11.mem.writeBytes base randBytes).perm _ = _
          rw [hperm_w]; exact hp11
        · unfold AsmCore.Mem.isLazyFree; rw [hs12_c]
          change (s11.mem.writeBytes base randBytes).isLazyFree _ = false
          apply hlf_w; rw [hs11_mem, hs7_mem_eq]
          exact mapZero_isLazyFree_in_range (by omega) hnone
      simp only [Mem.canRead, Bool.and_eq_true]
      refine ⟨allPerm_of_pointwise (by decide) fun a ha => ?_, ?_⟩
      · have heq : base + BitVec.ofNat 64 (a - base).toNat = a := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
        rw [← heq, (haux (a - base).toNat ha).1]; rfl
      · have hmeta : ∀ (off len : Nat), off + len ≤ 8 →
            s12.mem.allMetaReadable (base + BitVec.ofNat 64 off) len = true := by
          intro off len; induction len generalizing off with
          | zero => intro _; rfl
          | succ k ih =>
            intro hle
            simp only [Mem.allMetaReadable, Bool.and_eq_true]
            have h1 := (haux off (by omega)).2
            have hadd : (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
              rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 1).symm
            exact ⟨metaReadable_of_isLazyFree_false h1, by rw [hadd]; exact ih (off + 1) (by omega)⟩
        simpa using hmeta 0 8 (by omega)
    have hmem12_zero : s12.mem.perm 0#64 = none := by
      have hperm_w : ∀ (b : BitVec 64) (l : List (BitVec 8)) (m : Memory) (x : BitVec 64),
          (m.writeBytes b l).perm x = m.perm x := by
        intro b l; induction l generalizing b with
        | nil => intro _ _; rfl
        | cons y ys ih => intro m x; rw [Mem.writeBytes, ih, mem_write8_perm]
      have hp11_0 : s11.mem.perm 0#64 = none := by
        rw [hs11_mem, hs7_mem_eq]
        exact mapZero_perm_zero_none hbase_s.2.2.1 hbase_s.2.2.2.2.1 hm0_zero
      have hs12_c0 : s12.mem.cells 0#64 = (s11.mem.writeBytes base randBytes).cells 0#64 := by
        rw [hs12_def]
        change (if (s11.mem.perm 0#64).frozen then s11.mem.cells 0#64
          else (applySyscallResult s11 res12).mem.cells 0#64) = _
        rw [hp11_0]; rfl
      unfold Mem.perm
      rw [hs12_c0]
      change (s11.mem.writeBytes base randBytes).perm 0#64 = none
      rw [hperm_w]; exact hp11_0
    -- Step 12: `LDR X9, [X12, #0]`
    let i12 := Instr.ldr .W64 .X64 false .x9 (.Offset .x12 0#64)
    obtain ⟨s13, hs13_def⟩ : ∃ st, st = execInstPure i12 s12 := ⟨_, rfl⟩
    have hbase_untag : s12.untagDataAddr base = base := by
      have h56 : base.toNat < 2 ^ 56 := by
        have := hbase_s.2.2.2.2.1
        have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
        omega
      unfold CpuState.untagDataAddr
      split
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h56]
      · rfl
    have hs13_eq : s13 = (s12.writeReg64 .x9 (s12.mem.read64 (s12.readReg64 .x12))).advancePC :=
      hs13_def.trans (execPure_ldr64_off0_eq .x9 .x12 s12 (by decide)
        (by rw [hs12_x12]; exact hbase_untag) (hs12_x12.symm ▸ hcr8))
    have hf12 : Program.pureMem.fetchState s12 = some i12 := by
      rw [fetchState_eq_of_keepsFrozen_rx hs12_kf hs12_ic
        (hs12_pc ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hs12_pc]
      exact hf 48 wordLdrX9X12_0 i12 (by decide) (by decide) (by decide) dec_ldrX9X12_0
    have hs13_pc : s13.pc = testCodeBase + 52#64 := by
      rw [hs13_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs12_pc]; decide
    have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
    have hs13_mov : s13.sve.pendingMovprfx = none := by rw [hs13_eq]; exact hs12_mov
    have hs13_dit : s13.dit = true := by rw [hs13_eq]; exact hs12_dit
    have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq]; rfl
    have hs13_ic : ∀ a, (m0.perm a).frozen = true → s13.icache a = .synced := by
      rw [hs13_eq]; exact hs12_ic
    have hs13_x9 : s13.readReg64 .x9 = b0.zeroExtend 64 := by
      rw [hs13_eq, hs12_x12, hread64]
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
    have hs13_lr : s13.readReg64 .lr = 0#64 := by
      rw [hs13_eq]
      simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read] using hs12_lr
    have hs13_sp : s13.sp = s0.sp := by rw [hs13_eq]; exact hs12_sp
    -- Step 13: `CBZ X9, +12`
    let i13 := Instr.cbz .W64 false .x9 12#64
    obtain ⟨s14, hs14_def⟩ : ∃ st, st = execInstPure i13 s13 := ⟨_, rfl⟩
    have hs14_eq_raw : s14 = if (s13.readReg64 .x9 == 0#64) then s13.setPC (s13.pc + 12#64) else s13.advancePC :=
      hs14_def.trans (execPure_cbz64_eq .x9 12#64 s13)
    have hf13 : Program.pureMem.fetchState s13 = some i13 := by
      rw [fetchState_eq_of_keepsFrozen_rx (hs13_mem.symm ▸ hs12_kf) hs13_ic
        (hs13_pc ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hs13_pc]
      exact hf 52 wordCbzX9_12 i13 (by decide) (by decide) (by decide) dec_cbzX9_12
    have hzero_iff : (b0.zeroExtend 64 == 0#64) = (b0 == 0#8) := by
      cases h : (b0 == 0#8)
      · have hne : b0 ≠ 0#8 := by simpa using h
        have : b0.zeroExtend 64 ≠ 0#64 := fun heq => hne (by
          have := congrArg (BitVec.truncate 8) heq; simpa using this)
        simp [this]
      · have heq : b0 = 0#8 := by simpa using h
        subst heq; rfl
    have heff13 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s13 s14 =
        [.pc (testCodeBase + 52#64), .branch (b0 == 0#8)] := by
      simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf13, hs13_pc, i13, instEffects,
        instEffectsBase, isDitCovered, hs13_dit, CpuState.readReg, hs13_x9, hzero_iff,
        Bool.false_eq_true, ↓reduceIte]
    have hgr_eff : ctTrace? ((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s11 s12) =
        some [.pc (testCodeBase + 44#64), .svcObs SYS_GETRANDOM [base, 8#64, 0#64],
          .memWrite base 8, .syscall (.getrandom 8 0#32 8#64)] := by
      have hst_e := getrandom_step_spec (.armFeatDit .callerEnabled) oracle (tr := tr11) hs11_run hf11 rfl
        hs11_x8 (by rw [hs11_x2]; decide) (by rw [hs11_x2]; decide)
        (by rw [hs11_x1]; decide) (by rw [hs11_x1]; decide) (by rw [hs11_x0, hs11_x1]; exact hcw8)
        (hmov := hs11_mov)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heff⟩ := hst_e.2 s12 hgr_step
      rw [heff, hs11_pc, hs11_x0, hs11_x1, hs11_x2]; rfl
    have hldr_eff : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s12 s13 =
        [.pc (testCodeBase + 48#64), .memRead base 8] := by
      have hsp12 : checkAddrSPAligned s12 (.Offset .x12 0#64) = true := by
        simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
      simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf12, hs12_pc, i12, instEffects,
        instEffectsBase, isDitCovered, hs12_dit, hsp12, evalAddrMode, hs12_x12, BitVec.add_zero,
        hbase_untag, MemWidth.bytes, hcr8, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Finish branch-specific tail (`MOVZ X0, #0/#1; RET`)
    have htail : ∃ sf tr_tail,
        StepsUntilTrace (.armFeatDit .callerEnabled) .linuxAllocRand oracle (SubroutineStop s0)
          ((tr11 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s11 s12) ++
            [.pc (testCodeBase + 48#64), .memRead base 8] ++
            [.pc (testCodeBase + 52#64), .branch (b0 == 0#8)]) s14 sf tr_tail ∧
        (Returned s0 sf → Program.allocRand.fetchMem sf.mem sf.pc = none) ∧
        ∃ tail_ct, ctTrace? tr_tail = some tail_ct := by
      cases hb : (b0 == 0#8) with
      | false =>
        have hs14_eq : s14 = s13.advancePC := by
          rw [hs14_eq_raw, hs13_x9, hzero_iff, hb]; rfl
        have hs14_pc : s14.pc = testCodeBase + 56#64 := by
          rw [hs14_eq]; simp [CpuState.advancePC, hs13_pc]; decide
        have hs14_mem : s14.mem = s12.mem := by rw [hs14_eq]; exact hs13_mem
        have hs14_run : s14.status = .Running := by rw [hs14_eq]; exact hs13_run
        have hs14_mov : s14.sve.pendingMovprfx = none := by rw [hs14_eq]; exact hs13_mov
        have hs14_dit : s14.dit = true := by rw [hs14_eq]; exact hs13_dit
        have hs14_lr : s14.readReg64 .lr = 0#64 := by rw [hs14_eq]; exact hs13_lr
        have hs14_sp : s14.sp = s0.sp := by rw [hs14_eq]; exact hs13_sp
        obtain ⟨s15, hs15_def⟩ : ∃ st, st = execInstPure (.moveWide .W64 .MOVZ .x0 1#16 0) s14 := ⟨_, rfl⟩
        obtain ⟨sf, hsf_def⟩ : ∃ st, st = execInstPure (.ret .lr) s15 := ⟨_, rfl⟩
        have hs15_eq : s15 = (s14.writeReg64 .x0 ((1#16).zeroExtend 64)).advancePC :=
          hs15_def.trans (execPure_movz_eq .x0 1#16 s14)
        have hs15_mov : s15.sve.pendingMovprfx = none := by rw [hs15_eq]; exact hs14_mov
        have hsf_eq : sf = s15.setPC (s15.readReg64 .lr) := hsf_def
        have hpc15 : s15.pc = testCodeBase + 60#64 := by
          rw [hs15_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs14_pc]; decide
        have hmem15 : s15.mem = s12.mem := by rw [hs15_eq]; exact hs14_mem
        have hs14_ic : ∀ a, (m0.perm a).frozen = true → s14.icache a = .synced := by
          rw [hs14_eq]; exact hs13_ic
        have hic15 : ∀ a, (m0.perm a).frozen = true → s15.icache a = .synced := by
          rw [hs15_eq]; exact hs14_ic
        have hf14 : Program.pureMem.fetchState s14 = some (.moveWide .W64 .MOVZ .x0 1#16 0) := by
          rw [fetchState_eq_of_keepsFrozen_rx (hs14_mem.symm ▸ hs12_kf) hs14_ic
            (hs14_pc ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hs14_pc]
          exact hf 56 wordMovzX0_1 _ (by decide) (by decide) (by decide) dec_movzX0_1
        have hf15 : Program.pureMem.fetchState s15 = some (.ret .lr) := by
          rw [fetchState_eq_of_keepsFrozen_rx (hmem15.symm ▸ hs12_kf) hic15
            (hpc15 ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hpc15]
          exact hf 60 wordRet _ (by decide) (by decide) (by decide) dec_ret
        have hlr15 : s15.readReg64 .lr = 0#64 := by
          rw [hs15_eq]; simpa [CpuState.writeReg64, CpuState.readReg64, CpuState.advancePC,
            RegFile.write, RegFile.read] using hs14_lr
        have hpc_sf : sf.pc = 0#64 := by rw [hsf_eq]; exact hlr15
        have hmem_sf : sf.mem = s12.mem := by rw [hsf_eq]; exact hmem15
        have hrun15 := stepsUntilTrace_pure_step_rand (model := .armFeatDit .callerEnabled) (oracle := oracle)
          (stop := SubroutineStop s0)
          (tr0 := ((tr11 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s11 s12) ++
            [.pc (testCodeBase + 48#64), .memRead base 8] ++
            [.pc (testCodeBase + 52#64), .branch (b0 == 0#8)]) ++
            (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s14 s15)
          (by rw [hs15_eq]; exact hs14_run)
          (not_subroutineStop_of_running_pc_ne (by rw [hs15_eq]; exact hs14_run) (by rw [hpc15, hs11_lr0]; decide))
          hf15 (by intro h; cases h) hsf_def
          (StepsUntilTrace.done (Or.inl ⟨by rw [hpc_sf, hs11_lr0],
            by rw [hsf_eq, hs15_eq]; exact hs14_sp,
            by rw [hsf_eq, hs15_eq]; exact hs14_run⟩))
        have hrun14 := stepsUntilTrace_pure_step_rand hs14_run
          (not_subroutineStop_of_running_pc_ne hs14_run (by rw [hs14_pc, hs11_lr0]; decide))
          hf14 (by intro h; cases h) hs15_def hrun15
        have he14 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s14 s15 =
            [.pc (testCodeBase + 56#64)] := by
          simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf14, hs14_pc, instEffects,
            instEffectsBase, isDitCovered, hs14_dit, ↓reduceIte]
        have he15 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s15 sf =
            [.pc (testCodeBase + 60#64)] := by
          have hdit15 : s15.dit = true := by rw [hs15_eq]; exact hs14_dit
          simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf15, hpc15, instEffects,
            instEffectsBase, isDitCovered, hdit15, ↓reduceIte]
        refine ⟨sf, _, hb ▸ hrun14, fun _ => by
            rw [hpc_sf, hmem_sf]
            unfold Program.allocRand Program.pureWithSvc CpuProgram.fetchMem; simp [Mem.canExec, Mem.allPerm, hmem12_zero],
          [.pc (testCodeBase + 56#64), .pc (testCodeBase + 60#64)], by rw [he14, he15]; rfl⟩
      | true =>
        have hs14_eq : s14 = s13.setPC (s13.pc + 12#64) := by
          rw [hs14_eq_raw, hs13_x9, hzero_iff, hb]; rfl
        have hs14_pc : s14.pc = testCodeBase + 64#64 := by
          rw [hs14_eq]; simp [CpuState.setPC, hs13_pc]; decide
        have hs14_mem : s14.mem = s12.mem := by rw [hs14_eq]; exact hs13_mem
        have hs14_run : s14.status = .Running := by rw [hs14_eq]; exact hs13_run
        have hs14_mov : s14.sve.pendingMovprfx = none := by rw [hs14_eq]; exact hs13_mov
        have hs14_dit : s14.dit = true := by rw [hs14_eq]; exact hs13_dit
        have hs14_lr : s14.readReg64 .lr = 0#64 := by rw [hs14_eq]; exact hs13_lr
        have hs14_sp : s14.sp = s0.sp := by rw [hs14_eq]; exact hs13_sp
        obtain ⟨s15, hs15_def⟩ : ∃ st, st = execInstPure (.moveWide .W64 .MOVZ .x0 0#16 0) s14 := ⟨_, rfl⟩
        obtain ⟨sf, hsf_def⟩ : ∃ st, st = execInstPure (.ret .lr) s15 := ⟨_, rfl⟩
        have hs15_eq : s15 = (s14.writeReg64 .x0 ((0#16).zeroExtend 64)).advancePC :=
          hs15_def.trans (execPure_movz_eq .x0 0#16 s14)
        have hs15_mov : s15.sve.pendingMovprfx = none := by rw [hs15_eq]; exact hs14_mov
        have hsf_eq : sf = s15.setPC (s15.readReg64 .lr) := hsf_def
        have hpc15 : s15.pc = testCodeBase + 68#64 := by
          rw [hs15_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs14_pc]; decide
        have hmem15 : s15.mem = s12.mem := by rw [hs15_eq]; exact hs14_mem
        have hs14_ic : ∀ a, (m0.perm a).frozen = true → s14.icache a = .synced := by
          rw [hs14_eq]; exact hs13_ic
        have hic15 : ∀ a, (m0.perm a).frozen = true → s15.icache a = .synced := by
          rw [hs15_eq]; exact hs14_ic
        have hf14 : Program.pureMem.fetchState s14 = some (.moveWide .W64 .MOVZ .x0 0#16 0) := by
          rw [fetchState_eq_of_keepsFrozen_rx (hs14_mem.symm ▸ hs12_kf) hs14_ic
            (hs14_pc ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hs14_pc]
          exact hf 64 wordMovzX0_0 _ (by decide) (by decide) (by decide) dec_movzX0_0
        have hf15 : Program.pureMem.fetchState s15 = some (.ret .lr) := by
          rw [fetchState_eq_of_keepsFrozen_rx (hmem15.symm ▸ hs12_kf) hic15
            (hpc15 ▸ codeBytesLoaded_isRxWord hcode0 (by decide)), hpc15]
          exact hf 68 wordRet _ (by decide) (by decide) (by decide) dec_ret
        have hlr15 : s15.readReg64 .lr = 0#64 := by
          rw [hs15_eq]; simpa [CpuState.writeReg64, CpuState.readReg64, CpuState.advancePC,
            RegFile.write, RegFile.read] using hs14_lr
        have hpc_sf : sf.pc = 0#64 := by rw [hsf_eq]; exact hlr15
        have hmem_sf : sf.mem = s12.mem := by rw [hsf_eq]; exact hmem15
        have hrun15 := stepsUntilTrace_pure_step_rand (model := .armFeatDit .callerEnabled) (oracle := oracle)
          (stop := SubroutineStop s0)
          (tr0 := ((tr11 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s11 s12) ++
            [.pc (testCodeBase + 48#64), .memRead base 8] ++
            [.pc (testCodeBase + 52#64), .branch (b0 == 0#8)]) ++
            (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s14 s15)
          (by rw [hs15_eq]; exact hs14_run)
          (not_subroutineStop_of_running_pc_ne (by rw [hs15_eq]; exact hs14_run) (by rw [hpc15, hs11_lr0]; decide))
          hf15 (by intro h; cases h) hsf_def
          (StepsUntilTrace.done (Or.inl ⟨by rw [hpc_sf, hs11_lr0],
            by rw [hsf_eq, hs15_eq]; exact hs14_sp,
            by rw [hsf_eq, hs15_eq]; exact hs14_run⟩))
        have hrun14 := stepsUntilTrace_pure_step_rand hs14_run
          (not_subroutineStop_of_running_pc_ne hs14_run (by rw [hs14_pc, hs11_lr0]; decide))
          hf14 (by intro h; cases h) hs15_def hrun15
        have he14 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s14 s15 =
            [.pc (testCodeBase + 64#64)] := by
          simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf14, hs14_pc, instEffects,
            instEffectsBase, isDitCovered, hs14_dit, ↓reduceIte]
        have he15 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s15 sf =
            [.pc (testCodeBase + 68#64)] := by
          have hdit15 : s15.dit = true := by rw [hs15_eq]; exact hs14_dit
          simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf15, hpc15, instEffects,
            instEffectsBase, isDitCovered, hdit15, ↓reduceIte]
        refine ⟨sf, _, hb ▸ hrun14, fun _ => by
            rw [hpc_sf, hmem_sf]
            unfold Program.allocRand Program.pureWithSvc CpuProgram.fetchMem; simp [Mem.canExec, Mem.allPerm, hmem12_zero],
          [.pc (testCodeBase + 64#64), .pc (testCodeBase + 68#64)], by rw [he14, he15]; rfl⟩
    obtain ⟨sf, tr_tail, hU_tail, hNF_tail, tail_ct, hct_tail⟩ := htail
    -- Chain steps 0..13 onto `hU_tail`:
    have hstep_eff_m0 : ∀ (off : Nat) (w : BitVec 32) (inst : Instr) (st st' : State),
        st.pc = testCodeBase + BitVec.ofNat 64 off → KeepsFrozen m0 st.mem → st.dit = true →
        (∀ a, (m0.perm a).frozen = true → st.icache a = .synced) →
        off + 4 ≤ 4 * getrandomBranchWords.length →
        (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0 →
        getrandomBranchWords[off / 4]? = some w →
        Arm64.decode w = some inst → isCtPureNoEff inst = true →
        (hdiv : off % 4 = 0 := by decide) →
        (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem st st' =
          [.pc (testCodeBase + BitVec.ofNat 64 off)] := by
      intro off w inst st st' hpc hkf hdit hic hoff hal hby hd hp hdiv
      have hfm : Program.pureMem.fetchState st = some inst := by
        rw [fetchState_eq_of_keepsFrozen_rx hkf hic
          (hpc ▸ codeBytesLoaded_isRxWord hcode0 (codeWords_hoff hoff)), hpc]
        exact hf off w inst hoff hal hby hd hdiv
      simp only [LeakageModel.stepEffects, Arm64.stepEffects, hfm, hpc, instEffects,
        instEffectsBase_eq_nil_of_isCtPureNoEff hp, isDitCovered_of_isCtPureNoEff hp, hdit, ↓reduceIte]
    have hU13 := stepsUntilTrace_pure_step_rand hs13_run
      (not_subroutineStop_of_running_pc_ne hs13_run (by rw [hs13_pc, hs11_lr0]; decide))
      hf13 (by decide) hs14_def (by rw [heff13]; exact hU_tail)
    have hU12 := stepsUntilTrace_pure_step_rand hs12_run
      (not_subroutineStop_of_running_pc_ne hs12_run (by rw [hs12_pc, hs11_lr0]; decide))
      hf12 (by decide) hs13_def (by rw [hldr_eff]; exact hU13)
    have hU11 := StepsUntilTrace.step
      (not_subroutineStop_of_running_pc_ne hs11_run (by rw [hs11_pc, hs11_lr0]; decide))
      hgr_step hU12
    have hkf7 : KeepsFrozen m0 s7.mem := hs6_mem ▸ hs7_kf
    have hf_s7 : ∀ off w inst (st : State),
        st.pc = testCodeBase + BitVec.ofNat 64 off → st.mem = s7.mem →
        (∀ a, (m0.perm a).frozen = true → st.icache a = .synced) →
        off + 4 ≤ 4 * getrandomBranchWords.length →
        (testCodeBase + BitVec.ofNat 64 off).toNat % 4 = 0 →
        getrandomBranchWords[off / 4]? = some w →
        Arm64.decode w = some inst →
        (hdiv : off % 4 = 0 := by decide) →
        Program.pureMem.fetchState st = some inst := by
      intro off w inst st hpc hmem hic hoff hal hby hd hdiv
      rw [fetchState_eq_of_keepsFrozen_rx (hmem.symm ▸ hkf7) hic
        (hpc ▸ codeBytesLoaded_isRxWord hcode0 (codeWords_hoff hoff)), hpc]
      exact hf off w inst hoff hal hby hd hdiv
    have he7 := hstep_eff_m0 28 wordMovX12X0 i7 s7 s8 hs7_pc_eq hkf7 hs7_dit_true hs7_ic (by decide) (by decide) (by decide) dec_movX12X0 (by decide)
    have he8 := hstep_eff_m0 32 wordMovzX1_8 i8 s8 s9 hs8_pc (by rw [hs8_eq]; exact hkf7) (by rw [hs8_eq]; exact hs7_dit_true) (by rw [hs8_eq]; exact hs7_ic) (by decide) (by decide) (by decide) dec_movzX1_8 (by decide)
    have he9 := hstep_eff_m0 36 wordMovzX2_0 i9 s9 s10 hs9_pc (by rw [hs9_eq, hs8_eq]; exact hkf7) (by rw [hs9_eq, hs8_eq]; exact hs7_dit_true) (by rw [hs9_eq, hs8_eq]; exact hs7_ic) (by decide) (by decide) (by decide) dec_movzX2_0 (by decide)
    have he10 := hstep_eff_m0 40 wordMovzX8_278 i10 s10 s11 hs10_pc (by rw [hs10_eq, hs9_eq, hs8_eq]; exact hkf7) (by rw [hs10_eq, hs9_eq, hs8_eq]; exact hs7_dit_true) (by rw [hs10_eq, hs9_eq, hs8_eq]; exact hs7_ic) (by decide) (by decide) (by decide) dec_movzX8_278 (by decide)
    have hU10 := stepsUntilTrace_pure_step_rand
      (tr0 := (tr6 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s6 s7) ++
        [.pc (testCodeBase + 28#64)] ++ [.pc (testCodeBase + 32#64)] ++ [.pc (testCodeBase + 36#64)])
      (by rw [hs10_eq, hs9_eq, hs8_eq]; exact hs7_run)
      (not_subroutineStop_of_running_pc_ne (by rw [hs10_eq, hs9_eq, hs8_eq]; exact hs7_run) (by rw [hs10_pc, hs11_lr0]; decide))
      (hf_s7 40 wordMovzX8_278 i10 s10 hs10_pc (by rw [hs10_eq, hs9_eq, hs8_eq]; rfl)
        (by rw [hs10_eq, hs9_eq, hs8_eq]; exact hs7_ic) (by decide) (by decide) (by decide) dec_movzX8_278)
      (by decide) hs11_def (by rw [he10]; simpa only [tr11, List.append_assoc, List.cons_append, List.nil_append] using hU11)
    have hU9 := stepsUntilTrace_pure_step_rand
      (tr0 := (tr6 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s6 s7) ++
        [.pc (testCodeBase + 28#64)] ++ [.pc (testCodeBase + 32#64)])
      (by rw [hs9_eq, hs8_eq]; exact hs7_run)
      (not_subroutineStop_of_running_pc_ne (by rw [hs9_eq, hs8_eq]; exact hs7_run) (by rw [hs9_pc, hs11_lr0]; decide))
      (hf_s7 36 wordMovzX2_0 i9 s9 hs9_pc (by rw [hs9_eq, hs8_eq]; rfl)
        (by rw [hs9_eq, hs8_eq]; exact hs7_ic) (by decide) (by decide) (by decide) dec_movzX2_0)
      (by decide) hs10_def (by rw [he9]; exact hU10)
    have hU8 := stepsUntilTrace_pure_step_rand
      (tr0 := (tr6 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s6 s7) ++
        [.pc (testCodeBase + 28#64)])
      (by rw [hs8_eq]; exact hs7_run)
      (not_subroutineStop_of_running_pc_ne (by rw [hs8_eq]; exact hs7_run) (by rw [hs8_pc, hs11_lr0]; decide))
      (hf_s7 32 wordMovzX1_8 i8 s8 hs8_pc (by rw [hs8_eq]; rfl)
        (by rw [hs8_eq]; exact hs7_ic) (by decide) (by decide) (by decide) dec_movzX1_8)
      (by decide) hs9_def (by rw [he8]; exact hU9)
    have hU7 := stepsUntilTrace_pure_step_rand
      (tr0 := tr6 ++ (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s6 s7)
      hs7_run (not_subroutineStop_of_running_pc_ne hs7_run (by rw [hs7_pc_eq, hs11_lr0]; decide))
      (hf_s7 28 wordMovX12X0 i7 s7 hs7_pc_eq rfl hs7_ic (by decide) (by decide) (by decide) dec_movX12X0)
      (by decide) hs8_def (by rw [he7]; exact hU8)
    have hs7_step_rand : EnvModel.linuxAllocRand.step oracle tr6 s6 s7 := by
      refine ⟨?_, hs7_step.2⟩
      cases hs7_step.1 with
      | exec hr hf' hns hrel => exact .exec hr hf' hns hrel
      | halt_unmapped hr hf' => exact .halt_unmapped hr hf'
      | exec_svc_movprfx hr hf' hmp => exact .exec_svc_movprfx hr hf' hmp
      | exec_svc hr hf' hmp hsvc =>
        rcases hsvc with ⟨sRaw, sve', hall, hsve, hmp', rfl⟩
        refine .exec_svc hr hf' hmp ⟨sRaw, sve', ?_, hsve, hmp', rfl⟩
        unfold Program.allocRand Program.pureWithSvc Syscall.allocRand Syscall.dispatch
        unfold Program.alloc Program.pureWithSvc Syscall.alloc Syscall.dispatch at hall
        dsimp only at hall ⊢
        rw [hs6_x8] at hall ⊢
        have hfind : Syscall.allocRandTable.find? (fun x => x.1 == SYS_MMAP) =
            Syscall.allocTable.find? (fun x => x.1 == SYS_MMAP) := rfl
        rw [hfind]
        exact hall
    have hU6 := StepsUntilTrace.step (not_subroutineStop_of_running_pc_ne hs6_run (by rw [hs6_pc, hs11_lr0]; decide))
      hs7_step_rand hU7
    have he0 := hstep_eff_m0 0 wordMovzX0_0 i0 s0 s1 hs0_pc (keepsFrozen_refl m0) rfl (fun _ _ => rfl) (by decide) (by decide) (by decide) dec_movzX0_0 (by decide)
    have he1 := hstep_eff_m0 4 wordMovzX1_4096 i1 s1 s2 hs1_pc (by rw [hs1_eq]; exact keepsFrozen_refl m0) (by rw [hs1_eq]; rfl) (fun _ _ => by rw [hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX1_4096 (by decide)
    have he2 := hstep_eff_m0 8 wordMovzX2_3 i2 s2 s3 hs2_pc (by rw [hs2_eq, hs1_eq]; exact keepsFrozen_refl m0) (by rw [hs2_eq, hs1_eq]; rfl) (fun _ _ => by rw [hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX2_3 (by decide)
    have he3 := hstep_eff_m0 12 wordMovzX3_22 i3 s3 s4 hs3_pc (by rw [hs3_eq, hs2_eq, hs1_eq]; exact keepsFrozen_refl m0) (by rw [hs3_eq, hs2_eq, hs1_eq]; rfl) (fun _ _ => by rw [hs3_eq, hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX3_22 (by decide)
    have he4 := hstep_eff_m0 16 wordMovzX5_0 i4 s4 s5 hs4_pc (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact keepsFrozen_refl m0) (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (fun _ _ => by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX5_0 (by decide)
    have he5 := hstep_eff_m0 20 wordMovzX8_222 i5 s5 s6 hs5_pc (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact keepsFrozen_refl m0) (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (fun _ _ => by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by decide) (by decide) (by decide) dec_movzX8_222 (by decide)
    have hU5 := stepsUntilTrace_pure_step_rand (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 12#64), .pc (testCodeBase + 16#64)])
      (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by rw [hs5_pc, hs11_lr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl),
            hs5_pc, show s5.mem = m0 by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl]
          exact hf 20 wordMovzX8_222 i5 (by decide) (by decide) (by decide) dec_movzX8_222)
      (by decide) hs6_def (by rw [he5]; exact hU6)
    have hU4 := stepsUntilTrace_pure_step_rand (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64),
        .pc (testCodeBase + 8#64), .pc (testCodeBase + 12#64)])
      (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl) (by rw [hs4_pc, hs11_lr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl),
            hs4_pc, show s4.mem = m0 by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl]
          exact hf 16 wordMovzX5_0 i4 (by decide) (by decide) (by decide) dec_movzX5_0)
      (by decide) hs5_def (by rw [he4]; exact hU5)
    have hU3 := stepsUntilTrace_pure_step_rand (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64),
        .pc (testCodeBase + 8#64)])
      (by rw [hs3_eq, hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs3_eq, hs2_eq, hs1_eq]; rfl) (by rw [hs3_pc, hs11_lr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs3_eq, hs2_eq, hs1_eq]; rfl),
            hs3_pc, show s3.mem = m0 by rw [hs3_eq, hs2_eq, hs1_eq]; rfl]
          exact hf 12 wordMovzX3_22 i3 (by decide) (by decide) (by decide) dec_movzX3_22)
      (by decide) hs4_def (by rw [he3]; exact hU4)
    have hU2 := stepsUntilTrace_pure_step_rand (tr0 := [.pc (testCodeBase + 0#64), .pc (testCodeBase + 4#64)])
      (by rw [hs2_eq, hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs2_eq, hs1_eq]; rfl) (by rw [hs2_pc, hs11_lr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs2_eq, hs1_eq]; rfl),
            hs2_pc, show s2.mem = m0 by rw [hs2_eq, hs1_eq]; rfl]
          exact hf 8 wordMovzX2_3 i2 (by decide) (by decide) (by decide) dec_movzX2_3)
      (by decide) hs3_def (by rw [he2]; exact hU3)
    have hU1 := stepsUntilTrace_pure_step_rand (tr0 := [.pc (testCodeBase + 0#64)])
      (by rw [hs1_eq]; rfl)
      (not_subroutineStop_of_running_pc_ne (by rw [hs1_eq]; rfl) (by rw [hs1_pc, hs11_lr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => by rw [hs1_eq]; rfl),
            hs1_pc, show s1.mem = m0 by rw [hs1_eq]; rfl]
          exact hf 4 wordMovzX1_4096 i1 (by decide) (by decide) (by decide) dec_movzX1_4096)
      (by decide) hs2_def (by rw [he1]; exact hU2)
    have hU0 := stepsUntilTrace_pure_step_rand (tr0 := [])
      rfl (not_subroutineStop_of_running_pc_ne rfl (by rw [hs0_pc, hs11_lr0]; decide))
      (by rw [fetchState_eq_fetchMem_test (fun _ => rfl), hs0_pc]
          exact hf 0 wordMovzX0_0 i0 (by decide) (by decide) (by decide) dec_movzX0_0)
      (by decide) hs1_def (by rw [he0]; exact hU1)
    refine ⟨sf, _, tail_ct, hU0, hNF_tail, ?_⟩
    have he6 : (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s6 s7 =
        [.pc (testCodeBase + 24#64),
         .svcObs SYS_MMAP [0#64, 4096#64, MMAP_PROT_RW, MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, base]] := by
      rw [hs7_eff, hs6_pc, hs6_x0, hs6_x1, hs6_x2, hs6_x3]
    have hprog_eff : ∀ a b,
        (LeakageModel.armFeatDit .callerEnabled).stepEffects EnvModel.linuxAllocRand.prog a b =
          (LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem a b := fun _ _ => rfl
    change ctTrace? (((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s0 s1 ++ _) ) = _
    rw [hprog_eff s6 s7, hprog_eff s11 s12, he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, hldr_eff, heff13]
    have hct_gr : ctTrace? ((LeakageModel.armFeatDit .callerEnabled).stepEffects Program.pureMem s11 s12 ++
        ([.pc (testCodeBase + 48#64), .memRead base 8] ++
         ([.pc (testCodeBase + 52#64), .branch (b0 == 0#8)] ++ tr_tail))) =
        some ([.pc (testCodeBase + 44#64), .svcObs SYS_GETRANDOM [base, 8#64, 0#64],
          .memWrite base 8, .syscall (.getrandom 8 0#32 8#64),
          .pc (testCodeBase + 48#64), .memRead base 8,
          .pc (testCodeBase + 52#64), .branch (b0 == 0#8)] ++ tail_ct) := by
      rw [ctTrace?_append_some hgr_eff (ctTrace?_append_some rfl (ctTrace?_append_some rfl hct_tail))]
      rfl
    rw [ctTrace?_append_some (by rfl) (ctTrace?_append_some (by rfl) (ctTrace?_append_some (by rfl)
      (ctTrace?_append_some (by rfl) (ctTrace?_append_some (by rfl) (ctTrace?_append_some (by rfl)
      (ctTrace?_append_some (by rfl) (ctTrace?_append_some (by rfl) (ctTrace?_append_some (by rfl)
      (ctTrace?_append_some (by rfl) (ctTrace?_append_some (by rfl) hct_gr))))))))))]
    simp only [tr6, List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append]
  obtain ⟨sf0, tr0, tail0, hU0, hNF0, hct0⟩ := mkRun 0#8
  obtain ⟨sf1, tr1, tail1, hU1, hNF1, hct1⟩ := mkRun 1#8
  have hEntryOk : CtEntryOk (.armFeatDit .callerEnabled)
      (CodeBytesLoaded testCodeBase getrandomBranchBytes) testCodeBase allocEntryInv cenv s0 :=
    ⟨⟨rfl, rfl, by simp [CpuState.spAligned, s0, cenv, CpuState.writeReg64], rfl⟩,
     by simp [CallEnv.ofState, s0, cenv, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read],
     ⟨rfl, (by decide : cpu0.Valid), rfl⟩, ⟨⟨hva0, ⟨((by decide) : (0#64 &&& ~~~0#64) = 0#64),
       ((by decide) : (0#64 &&& ~~~SIGABRT_MASK) = 0#64)⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
      ((by decide) : 65536 ≥ 16384), ⟨0x20000#64, hvalid4⟩⟩, hcode0, fun _ _ => rfl⟩
  have hPreSat : s0.mem ⊨ (regPairEnc.toSpec f).pre ((), ⟨0#64, 0#64⟩) s0 ∗ Specs.Dsl.emp :=
    ⟨Specs.Dsl.Heap.empty, ⟨Specs.Dsl.Heap.empty, Specs.Dsl.Heap.empty,
      ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
       fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩,
      rfl, ⟨rfl,
        by simp [s0, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read],
        by simp [s0, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]⟩, rfl⟩,
      dslHeap_empty_matches _⟩
  -- Both runs start from the EXACT same `(oracle, cenv, envPub, s0)` yet emit distinct branches!
  have heq := ProofLib.Testing.Effects.SubroutineCt.subroutine_ct_declass_relational
    ProofLib.Testing.Effects.SubroutineCt.linuxAllocRand_standardNonSvc
    ((ProofLib.Testing.Effects.SubroutineCt.subroutine_ct_iff_declass_nil
      ProofLib.Testing.Effects.SubroutineCt.linuxAllocRand_standardNonSvc).mp hct)
    horacle trivial rfl hEntryOk rfl hPreSat hEntryOk rfl hPreSat hU0 hU1
    (fun hr => by change CpuProgram.fetchState Program.allocRand sf0 = none; unfold CpuProgram.fetchState; rw [hNF0 hr]; split <;> rfl)
    (fun hr => by change CpuProgram.fetchState Program.allocRand sf1 = none; unfold CpuProgram.fetchState; rw [hNF1 hr]; split <;> rfl)
  rcases heq with ⟨t, ht0, ht1⟩
  have hsame : ctTrace? tr0 = ctTrace? tr1 := ht0.trans ht1.symm
  rw [hct0, hct1, Option.some.injEq] at hsame
  have h19 := congrArg (fun l => l[19]?) hsame
  simp [tr6] at h19

/-- Negative Test 2: Branching on bytes returned by `SYS_getrandom` fails `subroutine_ct_with`
    (and `ComputesCT`) under `.armFeatDit .callerEnabled` + `.linuxAllocRand` from a SINGLE entry
    state and SINGLE valid `AllocOracle`, proving that `SYS_getrandom` remains strictly demonic
    under `EnvModel.linuxAllocRand` and is never coupled to `AllocOracle`. -/
theorem getrandomBranch_not_subroutineCt (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ subroutine_ct_with (.armFeatDit .callerEnabled) .linuxAllocRand .sysv
        (CodeBytesLoaded testCodeBase getrandomBranchBytes) testCodeBase
        regPairEnc.validLayout (regPairEnc.toSpec f) allocEntryInv :=
  getrandomBranch_not_subroutineCt_aux f (mkRxCodeMem testCodeBase getrandomBranchBytes)
    (mkRxCodeMem_loaded testCodeBase getrandomBranchBytes (by rw [codeWords_length]; decide))
    (mkRxCodeMem_userVa testCodeBase getrandomBranchBytes (by rw [codeWords_length]; decide))
    (mkRxCodeMem_validMmapAddr_at getrandomBranchWords 0x20000#64 4096 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (by
      have hout : ¬ (0#64 - testCodeBase).toNat < getrandomBranchBytes.length := by
        rw [codeWords_length]; decide
      simp only [Mem.perm, mkRxCodeMem, hout, ↓reduceDIte])

/-- Negative Test 2b: `SYS_getrandom`-dependent branching fails `ComputesCT` under
    `.linuxAllocRand`. -/
theorem getrandomBranch_not_computesCt (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCT (.armFeatDit .callerEnabled) .linuxAllocRand
        (CodeBytesLoaded testCodeBase getrandomBranchBytes) testCodeBase
        f regPairEnc .sysv allocEntryInv :=
  fun hct => getrandomBranch_not_subroutineCt f hct.2

/-! ### Negative Test 3: Syscall Isolation (`SYS_write` / `SYS_getrandom` Trap under `.linuxAlloc`) -/

/-- `SYS_write` (`64`) fails closed with `.Exception "unmodeled syscall (svc)"` under
    `EnvModel.linuxAlloc` (`Program.alloc`). -/
theorem linuxAlloc_write_traps {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (hfetch : Program.alloc.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none)
    (hnr : s.readReg64 .x8 = SYS_WRITE)
    (hstep : EnvModel.linuxAlloc.step oracle tr s s') :
    s'.status = .Exception "unmodeled syscall (svc)" := by
  cases hstep.1 with
  | exec _ hf hns _ => rw [hfetch] at hf; cases hf; exact absurd rfl hns
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hall, _, _, rfl⟩
    unfold Program.alloc Program.pureWithSvc Syscall.alloc Syscall.dispatch at hall
    dsimp only at hall
    rw [hnr] at hall
    have hnone : Syscall.allocTable.find? (fun p => p.1 == SYS_WRITE) = none := rfl
    rw [hnone] at hall
    rw [hall]; rfl

/-- `SYS_getrandom` (`278`) fails closed with `.Exception "unmodeled syscall (svc)"` under
    `EnvModel.linuxAlloc` (`Program.alloc`), requiring opt-in `EnvModel.linuxAllocRand`. -/
theorem linuxAlloc_getrandom_traps {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (hfetch : Program.alloc.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none)
    (hnr : s.readReg64 .x8 = SYS_GETRANDOM)
    (hstep : EnvModel.linuxAlloc.step oracle tr s s') :
    s'.status = .Exception "unmodeled syscall (svc)" := by
  cases hstep.1 with
  | exec _ hf hns _ => rw [hfetch] at hf; cases hf; exact absurd rfl hns
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hall, _, _, rfl⟩
    unfold Program.alloc Program.pureWithSvc Syscall.alloc Syscall.dispatch at hall
    dsimp only at hall
    rw [hnr] at hall
    have hnone : Syscall.allocTable.find? (fun p => p.1 == SYS_GETRANDOM) = none := rfl
    rw [hnone] at hall
    rw [hall]; rfl

/-- `SYS_write` (`64`) also fails closed with `.Exception "unmodeled syscall (svc)"` under
    `EnvModel.linuxAllocRand` (`Program.allocRand`). -/
theorem linuxAllocRand_write_traps {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (hfetch : Program.allocRand.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none)
    (hnr : s.readReg64 .x8 = SYS_WRITE)
    (hstep : EnvModel.linuxAllocRand.step oracle tr s s') :
    s'.status = .Exception "unmodeled syscall (svc)" := by
  cases hstep.1 with
  | exec _ hf hns _ => rw [hfetch] at hf; cases hf; exact absurd rfl hns
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hall, _, _, rfl⟩
    unfold Program.allocRand Program.pureWithSvc Syscall.allocRand Syscall.dispatch at hall
    dsimp only at hall
    rw [hnr] at hall
    have hnone : Syscall.allocRandTable.find? (fun p => p.1 == SYS_WRITE) = none := rfl
    rw [hnone] at hall
    rw [hall]; rfl

end ProofLib.Testing.Effects.SubroutineCtAllocTests
