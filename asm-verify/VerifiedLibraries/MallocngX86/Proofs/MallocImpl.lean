/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.AlignedAlloc
public import VerifiedLibraries.MallocngX86.Proofs.HeapP

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Generated.X86.MallocImplCert

/-!
# ProofLib V5 Verification of `__libc_malloc_impl` (`VerifiedLibraries.MallocngX86.Proofs.MallocImpl`)

Proves `mallocng_malloc_libc_malloc_implAtom` (`277` x86-64 instructions, `57` L2 blocks) over
arbitrary `pl : LinkPlacement` from `mallocng_malloc_libc_malloc_implCert`:
1. **Large individual-`mmap` path (`MMAP_THRESHOLD ≤ req ≤ maxReq`)**: allocates zero-filled
   `pageAlignUp (req + 20)` bytes via `__mmap`, bumps `ctx.seq` (clearing `ctx.unmap_seq[0..31]`
   on `0xff` wraparound), allocates a `struct meta` via `__malloc_alloc_meta`, initializes the
   `sc = 63` descriptor, and commits via the shared `enframe` tail;
2. **Slotted path (`0 ≤ req < MMAP_THRESHOLD`)**: computes `sc = Pure.sizeToClass req` via
   `debruijn32` + `__malloc_size_classes`, tries the active-group fast path (including musl's
   coarse-class `sc | 1` promotion), falls back to `alloc_slot(sc, req)`, and commits via `enframe`;
3. Exports `libc_malloc_impl_open_fnSpecAt` (matching `AlignedAlloc.mallocOpenResFnSpec`) and
   `libc_malloc_impl_zero_open_fnSpecAt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.MallocImplCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Cert Metadata Lemmas -/

private theorem mallocImplCert_stackNeed_eq :
    mallocng_malloc_libc_malloc_implCert.stackNeed = 64 := rfl

private theorem mallocImplCert_frameSize_eq :
    mallocng_malloc_libc_malloc_implCert.frameSize = 56 := rfl

private theorem mallocImplCert_no_ind :
    mallocng_malloc_libc_malloc_implCert.hasCallInd = false := rfl

private theorem mallocImplCert_no_switch :
    mallocng_malloc_libc_malloc_implCert.switchSites = [] := rfl

private theorem mallocImplCert_callees_mem :
    ∀ c ∈ mallocng_malloc_libc_malloc_implCert.callees,
      (c.symId = 7 ∧ c.target = .sym "__unlock" false ∧
        (c.ccId = ccSysv6 ∨ c.ccId = ccSysv6Ret2) ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 8 ∧ c.target = .sym "___errno_location" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 9 ∧ c.target = .sym "__mmap" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 11 ∧ c.target = .sym "__malloc_alloc_meta" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 12 ∧ c.target = .sym "__lock" false ∧
        c.ccId = ccSysv6Ret2 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 14 ∧ c.target = .sym "munmap" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 15 ∧ c.target = .atom { unit := "mallocng_malloc", idx := 5 } 0 ∧
        c.ccId = ccSysv6Ret2 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) := by
  decide

private theorem mallocImplCert_dataRefs_targets :
    (mallocng_malloc_libc_malloc_implCert.dataRefs.all fun d =>
      !d.isGot &&
      ((d.target == .atom { unit := "mallocng_malloc", idx := 8 } 0 && d.effAddend == 0) ||
       (d.target == .sym "__malloc_size_classes" false && d.effAddend == 0) ||
       (d.target == .sym "__libc" false && d.effAddend == 3) ||
       (d.target == .sym "__malloc_context" false &&
         (d.effAddend == 0 || d.effAddend == 12 || d.effAddend == 848 || d.effAddend == 912)) ||
       (d.target == .sym "__malloc_lock" false && d.effAddend == 0))) = true := by
  decide

private theorem mallocImplCert_dataRefs_unique :
    (mallocng_malloc_libc_malloc_implCert.dataRefs.all fun d =>
      match mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
      | some d' => d'.target == d.target && d'.effAddend == d.effAddend
      | none => false) = true := by
  decide

private theorem mallocImplCert_dataRefs_ne :
    (mallocng_malloc_libc_malloc_implCert.dataRefs.all fun d =>
      d.symId != 0 && d.symId != 7 && d.symId != 8 && d.symId != 9 &&
      d.symId != 11 && d.symId != 12 && d.symId != 14 && d.symId != 15) = true := by
  decide

/-! ## 2. Shared Enframe Tail (`B21 -> B22/B40 -> B41..B55 -> B54`) -/

private def optU8 (a : BitVec 64) : Option (BitVec 8) → X86.SepProp
  | none => X86.ptsToUninit a 1
  | some b => X86.ptsTo a .full [b]

private def optU16 (a : BitVec 64) : Option (BitVec 16) → X86.SepProp
  | none => X86.ptsToUninit a 2
  | some v => X86.ptsTo a .full (AsmCore.leBytes16 v)

private def optU64 (a : BitVec 64) : Option (BitVec 64) → X86.SepProp
  | none => X86.ptsToUninit a 8
  | some v => X86.ptsToU64 a .full v

private theorem wpOps_store_optU8 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {old : Option (BitVec 8)} {b : BitVec 8}
    {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w8 b)
    (hCont : (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (optU8 a old ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w8 addrVar valVar :: rest) env k := by
  cases old with
  | none => exact wpOps_store_u8_uninit hAddr hVal hCont
  | some _ => exact wpOps_store_u8_full hAddr hVal hCont

private theorem wpOps_store_optU16 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {old : Option (BitVec 16)} {v : BitVec 16}
    {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w16 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (optU16 a old ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w16 addrVar valVar :: rest) env k := by
  cases old with
  | none => exact wpOps_store_u16_uninit hAddr hVal hCont
  | some _ => exact wpOps_store_u16_full hAddr (by simp [AsmCore.leBytes16]) hVal hCont

private theorem wpOps_store_optU64 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {old : Option (BitVec 64)} {v : BitVec 64}
    {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (optU64 a old ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  cases old with
  | none => exact wpOps_store_u64_uninit hAddr hVal hCont
  | some _ =>
    unfold optU64 X86.ptsToU64
    exact wpOps_store_u64_full hAddr (by simp [AsmCore.leBytes64]) hVal hCont

private theorem enf_ibByte_rem0 {idx : Nat} (hidx : idx < 32) :
    BitVec.truncate 8 ((BitVec.ofNat 32 idx &&& 31#32) + 0#32) = Pure.ibHdrByte idx 0 := by
  have hfin : ∀ k : Fin 32,
      BitVec.truncate 8 ((BitVec.ofNat 32 k.val &&& 31#32) + 0#32) = Pure.ibHdrByte k.val 0 := by decide
  exact hfin ⟨idx, hidx⟩

private theorem enf_ibByte_le4 {idx remSlack : Nat} (hidx : idx < 32) (h1 : 1 ≤ remSlack)
    (h4 : remSlack ≤ 4) :
    BitVec.truncate 8
      ((BitVec.zeroExtend 32 (BitVec.ofNat 8 idx) &&& 31#32) +
        (BitVec.ofNat 32 remSlack <<< 5)) = Pure.ibHdrByte idx remSlack := by
  have hfin : ∀ (k : Fin 32) (r : Fin 5), 1 ≤ r.val →
      BitVec.truncate 8
        ((BitVec.zeroExtend 32 (BitVec.ofNat 8 k.val) &&& 31#32) +
          (BitVec.ofNat 32 r.val <<< 5)) = Pure.ibHdrByte k.val r.val := by decide
  exact hfin ⟨idx, hidx⟩ ⟨remSlack, by omega⟩ h1

private theorem enf_ibByte_ge5 {idx remSlack : Nat} (hidx : idx < 32) (h5 : 5 ≤ remSlack) :
    BitVec.truncate 8
      ((BitVec.zeroExtend 32 (BitVec.ofNat 8 idx) &&& 31#32) +
        BitVec.truncate 32 0x00000000ffffffa0#64) = Pure.ibHdrByte idx remSlack := by
  have hEq : Pure.ibHdrByte idx remSlack = Pure.ibHdrByte idx 5 := by
    unfold Pure.ibHdrByte Pure.ibHdrTag5
    have hne : (remSlack == 0) = false := by simp; omega
    have hnot : ¬ remSlack ≤ 4 := by omega
    simp [hne, hnot]
  rw [hEq]
  have hfin : ∀ k : Fin 32,
      BitVec.truncate 8
        ((BitVec.zeroExtend 32 (BitVec.ofNat 8 k.val) &&& 31#32) +
          BitVec.truncate 32 0x00000000ffffffa0#64) = Pure.ibHdrByte k.val 5 := by decide
  exact hfin ⟨idx, hidx⟩

private theorem enf_slotEnd_sub_sext_neg_rem (slotEnd p : BitVec 64) (req remSlack : Nat)
    (hEnd : p + BitVec.ofNat 64 req + BitVec.ofNat 64 remSlack = slotEnd)
    (hRemLt31 : remSlack < 2 ^ 31) :
    slotEnd + BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 remSlack) =
      p + BitVec.ofNat 64 req := by
  have hSext : BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 remSlack) =
      0#64 - BitVec.ofNat 64 remSlack := by
    by_cases h0 : remSlack = 0
    · subst h0; decide
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_signExtend]
      have hNeg32 : (0#32 - BitVec.ofNat 32 remSlack).toNat = 2 ^ 32 - remSlack := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)]; omega
      have hMsb : (0#32 - BitVec.ofNat 32 remSlack).msb = true := by
        rw [BitVec.msb_eq_true_iff_two_mul_ge, hNeg32]; omega
      simp only [hMsb, ↓reduceIte, BitVec.toNat_setWidth, hNeg32, BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - remSlack < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega
  rw [hSext, ← hEnd]
  generalize p + BitVec.ofNat 64 req = x
  generalize BitVec.ofNat 64 remSlack = y
  bv_omega

private theorem sle4_ofNat32 {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).sle 4#32 = decide (n ≤ 4) := by
  rw [BitVec.sle_eq_decide]
  have h1 : (BitVec.ofNat 32 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
    simp [show 2 * n < 2 ^ 32 by omega]
  have h2 : (4#32 : BitVec 32).toInt = 4 := by decide
  rw [h1, h2]; by_cases h : n ≤ 4 <;> simp [h] <;> omega

private theorem trunc8_ofNat64 (n : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

/-- Shared `B50 -> B51/B52/B55 -> B53 -> B54` IB framing and slack-footer proof. -/
private theorem enframe_b50_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp} {F : X86.SepProp}
    {gMeta gMem p slotEnd : BitVec 64} {idx req remSlack offset16 : Nat}
    {old3 : Option (BitVec 8)} {old2 : Option (BitVec 16)}
    (hIdx : idx < 32)
    (hRemLt31 : remSlack < 2 ^ 31)
    (hReqLt : req < 2 ^ 64)
    (hOffEq : ((p - gMem - 16#64) >>> 4).truncate 16 = BitVec.ofNat 16 offset16)
    (hEnd : p + BitVec.ofNat 64 req + BitVec.ofNat 64 remSlack = slotEnd)
    (hPost :
      (X86.ptsToU64 (gMeta + 16#64) .full gMem ∗
       X86.ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ F) ⊢
      post [.int .w64 p]) :
    (X86.ptsToU64 (gMeta + 16#64) .full gMem ∗
     X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
     optU8 (p + 0xfffffffffffffffd#64) old3 ∗
     optU16 (p + 0xfffffffffffffffe#64) old2 ∗
     X86.ptsToUninit (p + BitVec.ofNat 64 req) remSlack ∗ F) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 50
      [.int .w64 slotEnd, .int .w64 (BitVec.ofNat 64 req), .int .w64 p,
       .int .w64 (BitVec.ofNat 64 idx), .int .w64 gMeta] := by
  prog_steps_block 1
  repeat prog_pure
  -- Load `g->mem` at `gMeta + 16#64`
  unfold X86.ptsToU64
  refine wpOps_load_u64_w64 (by simp [envGet]) ?_
  repeat prog_pure
  -- Store `idx` at `p - 3#64`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (optU8 (p + 0xfffffffffffffffd#64) old3 ∗ _)) ?_
  refine wpOps_store_optU8 (b := BitVec.ofNat 8 idx) (by simp [envGet]) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.int.injEq, true_and]; exact heq_of_eq (trunc8_ofNat64 idx)) ?_
  repeat prog_pure
  -- Store `offset16` at `p - 2#64`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (optU16 (p + 0xfffffffffffffffe#64) old2 ∗ _)) ?_
  refine wpOps_store_optU16 (v := BitVec.ofNat 16 offset16) (by simp [envGet]) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.int.injEq, true_and, evalBinOp, Bool.false_eq_true, ↓reduceIte, W.bits, BitVec.toNat_ofNat]
    simpa [W.bits] using hOffEq) ?_
  repeat prog_pure
  have hRemSub : (slotEnd - p).truncate 32 - (BitVec.ofNat 64 req).truncate 32 = BitVec.ofNat 32 remSlack := by
    have hDiff : slotEnd - p = BitVec.ofNat 64 req + BitVec.ofNat 64 remSlack := by
      rw [← hEnd]; bv_omega
    rw [hDiff]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (req % 2 ^ 64 + remSlack % 2 ^ 64) % 2 ^ 64 % 2 ^ 32 = (req + remSlack) % 2 ^ 32 := by
      rw [Nat.mod_eq_of_lt hReqLt, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
      exact Nat.mod_mod_of_dvd _ (by decide)
    have h2 : req % 2 ^ 64 % 2 ^ 32 = req % 2 ^ 32 := by
      rw [Nat.mod_eq_of_lt hReqLt]
    rw [h1, h2, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)]
    omega
  have hCmpEq : ((slotEnd - p).truncate 32 == (BitVec.ofNat 64 req).truncate 32) = decide (remSlack = 0) := by
    by_cases h0 : remSlack = 0
    · subst h0; simp only [decide_true, beq_iff_eq]
      have : (slotEnd - p).truncate 32 - (BitVec.ofNat 64 req).truncate 32 = 0#32 := hRemSub
      bv_omega
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro hEq
      have hZ : BitVec.ofNat 32 remSlack = 0#32 := by rw [← hRemSub, hEq]; bv_omega
      have hn := congrArg BitVec.toNat hZ
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)] at hn; omega
  prog_steps
  simp only [hCmpEq]
  by_cases hRem0 : remSlack = 0
  · subst hRem0
    simp only [decide_true, ↓reduceIte]
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [BitVec.ofNat 8 idx] ∗ _)) ?_
    refine wpOps_store_u8_full (b := Pure.ibHdrByte idx 0) (by simp [envGet]) (by
      simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, Option.getD_some,
        ↓reduceDIte, Val.int.injEq, true_and]
      have hTr32 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        exact Nat.mod_mod_of_dvd idx (by decide)
      exact heq_of_eq (by
        have h := enf_ibByte_rem0 hIdx
        rw [BitVec.add_zero] at h
        simpa [hTr32] using h)) ?_
    prog_steps
    refine X86.Entails.trans ?_ hPost
    unfold activeSlotSuffixSep X86.ptsToU64
    simp only [beq_self_eq_true, ↓reduceIte, X86.ptsToUninit_zero]
    rw [← enframe_pack_ibHeader p idx 0 offset16]
    sep_perm
  · simp only [hRem0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hRemSub]
    prog_steps_block 1; repeat prog_pure
    -- `B51`: store `0#8` at `slotEnd + sext(-remSlack) = p + req`
    have hPReqAddr : slotEnd + BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 remSlack) =
        p + BitVec.ofNat 64 req := enf_slotEnd_sub_sext_neg_rem slotEnd p req remSlack hEnd hRemLt31
    have hZextTr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) =
        BitVec.ofNat 32 remSlack := by
      apply BitVec.eq_of_toNat_eq; simp
    by_cases hLe4 : remSlack ≤ 4
    · -- `1 ≤ remSlack ≤ 4`: split `ptsToUninit (p + req) remSlack` into 1 + (remSlack - 1)
      have hSplit1 : X86.ptsToUninit (p + BitVec.ofNat 64 req) remSlack =
          (X86.ptsToUninit (p + BitVec.ofNat 64 req) 1 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 1)) := by
        have hS : 1 + (remSlack - 1) = remSlack := by omega
        have h0 := X86.ptsToUninit_add (addr := p + BitVec.ofNat 64 req) (n := 1) (m := remSlack - 1) (by omega)
        rw [hS] at h0; exact h0
      rw [hSplit1]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (p + BitVec.ofNat 64 req) 1 ∗ _)) ?_
      refine wpOps_store_u8_uninit (b := 0#8) (by
        simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, Val.as64, W.bits, hZextTr32, hPReqAddr]) (by simp [envGet]) ?_
      prog_steps
      have hSle4 : (BitVec.ofNat 32 remSlack).sle 4#32 = true := by
        rw [sle4_ofNat32 hRemLt31]; exact decide_eq_true hLe4
      have hTr4 : BitVec.truncate 32 (4#64 : BitVec 64) = 4#32 := rfl
      simp only [
        
        hTr4, hSle4, ↓reduceIte]
      -- `B55 -> B53 -> B54`
      prog_steps_block 1; repeat prog_pure
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [BitVec.ofNat 8 idx] ∗ _)) ?_
      refine wpOps_load_u8_w8 (by simp [envGet]) ?_
      prog_steps_block 2; prog_steps_block 1; repeat prog_pure
      refine wpOps_store_u8_full (b := Pure.ibHdrByte idx remSlack) (by simp [envGet]) (by
        simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, Val.int.injEq, true_and, W.bits, hZextTr32]
        exact heq_of_eq (by simpa [W.bits] using enf_ibByte_le4 hIdx (by omega) hLe4)) ?_
      prog_steps
      refine X86.Entails.trans ?_ hPost
      unfold activeSlotSuffixSep X86.ptsToU64 X86.ptsToU8
      have hNe0' : (remSlack == 0) = false := by simp [hRem0]
      simp only [hNe0', Bool.false_eq_true, ↓reduceIte, hLe4]
      rw [← enframe_pack_ibHeader p idx remSlack offset16]
      sep_perm
    · -- `5 ≤ remSlack`: `B51 -> B52 -> B53 -> B54`
      have hNotSle4 : (BitVec.ofNat 32 remSlack).sle 4#32 = false := by
        rw [sle4_ofNat32 hRemLt31]; exact decide_eq_false hLe4
      by_cases hEq5 : remSlack = 5
      · subst hEq5
        rw [enframe_split_suffix_eq5 (p + BitVec.ofNat 64 req) slotEnd hEnd]
        have hPReq5 : p + BitVec.ofNat 64 req = slotEnd + 0xfffffffffffffffb#64 := by
          rw [← hEnd, ← add_neg5]; bv_omega
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (slotEnd + 0xfffffffffffffffb#64) 1 ∗ _)) ?_
        refine wpOps_store_u8_uninit (b := 0#8) (by
          simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, Val.as64, W.bits, hZextTr32, hPReqAddr, hPReq5]) (by simp [envGet]) ?_
        prog_steps
        have hTr4 : BitVec.truncate 32 (4#64 : BitVec 64) = 4#32 := rfl
        simp only [
          
          hTr4, hNotSle4, Bool.false_eq_true, ↓reduceIte]
        -- `B52`: stores `u32 5` at `slotEnd - 4`, stores `u8 0` at `slotEnd - 5` (already full `[0#8]`), loads `p - 3`
        prog_steps_block 1; repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4 ∗ _)) ?_
        refine wpOps_store_u32_uninit (v := 5#32) (by simp [envGet]) (by
          simp only [envGet, 
            List.getD, List.getElem?_cons_zero, Option.getD_some,
            ]) ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗ _)) ?_
        refine wpOps_store_u8_full (b := 0#8) (by simp [envGet]) (by simp [envGet]) ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [BitVec.ofNat 8 idx] ∗ _)) ?_
        refine wpOps_load_u8_w8 (by simp [envGet]) ?_
        prog_steps_block 2; prog_steps_block 1; repeat prog_pure
        refine wpOps_store_u8_full (b := Pure.ibHdrByte idx 5) (by simp [envGet]) (by
          simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, Option.getD_some,
            ↓reduceDIte, Val.int.injEq, true_and]
          exact heq_of_eq (by simpa [W.bits] using enf_ibByte_ge5 hIdx (by omega))) ?_
        prog_steps
        refine X86.Entails.trans ?_ hPost
        unfold activeSlotSuffixSep X86.ptsToU64
        simp only [show ((5 : Nat) == 0) = false by decide, show ¬ (5 ≤ 4) by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        rw [← enframe_pack_ibHeader p idx 5 offset16, ← enframe_pack_footer5 slotEnd 5]
        sep_perm
      · -- `6 ≤ remSlack`
        have hGe6 : 6 ≤ remSlack := by omega
        rw [enframe_split_suffix_ge6 (p + BitVec.ofNat 64 req) slotEnd remSlack hGe6 hEnd (by omega)]
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (p + BitVec.ofNat 64 req) 1 ∗ _)) ?_
        refine wpOps_store_u8_uninit (b := 0#8) (by
          simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, Val.as64, W.bits, hZextTr32, hPReqAddr]) (by simp [envGet]) ?_
        prog_steps
        have hTr4 : BitVec.truncate 32 (4#64 : BitVec 64) = 4#32 := rfl
        simp only [
          
          hTr4, hNotSle4, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block 1; repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4 ∗ _)) ?_
        refine wpOps_store_u32_uninit (v := BitVec.ofNat 32 remSlack) (by simp [envGet]) (by
          simp only [envGet, 
            List.getD, List.getElem?_cons_zero, Option.getD_some,
            ]) ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (slotEnd + 0xfffffffffffffffb#64) 1 ∗ _)) ?_
        refine wpOps_store_u8_uninit (b := 0#8) (by simp [envGet]) (by simp [envGet]) ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [BitVec.ofNat 8 idx] ∗ _)) ?_
        refine wpOps_load_u8_w8 (by simp [envGet]) ?_
        prog_steps_block 2; prog_steps_block 1; repeat prog_pure
        refine wpOps_store_u8_full (b := Pure.ibHdrByte idx remSlack) (by simp [envGet]) (by
          simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, Option.getD_some,
            ↓reduceDIte, Val.int.injEq, true_and]
          exact heq_of_eq (by simpa [W.bits] using enf_ibByte_ge5 hIdx (by omega))) ?_
        prog_steps
        refine X86.Entails.trans ?_ hPost
        unfold activeSlotSuffixSep X86.ptsToU64 X86.ptsToU8
        have hNe0' : (remSlack == 0) = false := by simp [hRem0]
        have hNe5' : (remSlack == 5) = false := by simp [hEq5]
        simp only [hNe0', hNe5', Bool.false_eq_true, ↓reduceIte, show ¬ (remSlack ≤ 4) by omega]
        rw [← enframe_pack_ibHeader p idx remSlack offset16, ← enframe_pack_footer5 slotEnd remSlack]
        sep_perm

private theorem mi_mul16_lt_pow64 {x : Nat} (h : x < 2 ^ 60) : 16 * x < 2 ^ 64 := by omega

private theorem mi_bv64_add_sub_cancel (a b x : BitVec 64) : (a + (b + x)) - a - b = x := by
  bv_omega

private theorem mi_bv64_add_sub4 (a x : BitVec 64) : a + x = a + (x + 4#64) - 4#64 := by
  bv_omega

private theorem mi_bv32_trunc_zext_add1 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x + 1#64) = x + 1#32 := by
  bv_omega

private theorem mi_bv64_neg4_eq (x : BitVec 64) :
    x + 18446744073709551612#64 = x - 4#64 := by bv_omega

private theorem mi_bv64_neg3_eq (x : BitVec 64) :
    x + 18446744073709551613#64 = (x - 4#64) + 1#64 := by bv_omega

private theorem mi_bv64_neg2_eq (x : BitVec 64) :
    x + 18446744073709551614#64 = (x - 4#64) + 2#64 := by bv_omega

private theorem mi_enframe_sum4 {off req stride : Nat} (hFit : 16 * off + req + 4 ≤ stride) :
    16 * off + (req + (stride - 4 - (16 * off + req))) + 4 = stride := by omega

private theorem mi_mmap_g0_bounds {req baseNat : Nat}
    (hReqLo : Pure.MMAP_THRESHOLD ≤ req)
    (hBaseLim : baseNat + AsmCore.pageAlignUp (req + 20) ≤ X86_USER_VA_LIMIT.toNat) :
    let mapPages := AsmCore.pageAlignUp (req + 20) / 4096
    mapPages * 4096 < 2 ^ 64 ∧
    (mapPages * 4096 - 16) - 4 - req < 2 ^ 31 ∧
    req + 4 ≤ mapPages * 4096 - 16 ∧
    (mapPages * 4096 - 16) % 16 = 0 ∧
    mapPages * 4096 - 16 < Pure.PURE_USER_VA_LIMIT := by
  have hXLim : X86_USER_VA_LIMIT.toNat = 0x00007ffffffff000 := by decide
  rw [hXLim] at hBaseLim
  dsimp only [AsmCore.pageAlignUp, AsmCore.PAGE_SIZE, Pure.MMAP_THRESHOLD,
    Pure.PURE_USER_VA_LIMIT] at hReqLo hBaseLim ⊢
  omega

/-- `B48 -> B49? -> B50 -> ... -> B54`: handles cycling offset `off = 0` or `1 ≤ off ≤ 255`
    and turns `[slot - 4 .. slot + stride - 4)` into `activeSlotPrefixSep`, `activeSlotSuffixSep`,
    and caller payload `X86.ptsToUninit (slot + 16 * off) req`. -/
private theorem enframe_b48_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp} {F : X86.SepProp}
    {gMeta gMem slot slotEnd : BitVec 64} {idx stride req off : Nat}
    {b3 : BitVec 8} {old2 : Option (BitVec 16)}
    (hIdx : idx < 32)
    (hOffLe : off ≤ 255)
    (hFit : 16 * off + req + 4 ≤ stride)
    (hStrMod16 : stride % 16 = 0)
    (hStrLt : stride < Pure.PURE_USER_VA_LIMIT)
    (hRemLt31 : stride - 4 - (16 * off + req) < 2 ^ 31)
    (hSlotEq : slot = gMem + BitVec.ofNat 64 (16 + idx * stride))
    (hEndEq : slotEnd = slot + BitVec.ofNat 64 stride - 4#64)
    (hBaseOffBound : idx * (stride / 16) + off < 2 ^ 60)
    (hPost :
      let p := slot + BitVec.ofNat 64 (Pure.UNIT * off)
      let remSlack := stride - Pure.IB - (Pure.UNIT * off + req)
      let baseOffUnits := idx * (stride / 16)
      (X86.ptsToU64 (gMeta + 16#64) .full gMem ∗
       activeSlotPrefixSep slot idx remSlack baseOffUnits off ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       X86.ptsToUninit p req ∗ F) ⊢
      post [.int .w64 p]) :
    (X86.ptsToU64 (gMeta + 16#64) .full gMem ∗
     X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo (slot + 0xfffffffffffffffd#64) .full [b3] ∗
     optU16 (slot + 0xfffffffffffffffe#64) old2 ∗
     X86.ptsToUninit slot (stride - 4) ∗ F) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 48
      [.int .w64 slotEnd, .int .w64 (BitVec.ofNat 64 off), .int .w64 (BitVec.ofNat 64 req),
       .int .w64 slot, .int .w64 (BitVec.ofNat 64 idx), .int .w64 gMeta] := by
  have hLimLt : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  have hReqLt : req < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt (by omega : req ≤ stride) hStrLt) hLimLt
  have hStrDiv : 16 * (stride / 16) = stride :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hStrMod16)
  have hOffEq : ∀ (p : BitVec 64), p = slot + BitVec.ofNat 64 (16 * off) →
      ((p - gMem - 16#64) >>> 4).truncate 16 = BitVec.ofNat 16 (idx * (stride / 16) + off) := by
    intro p hp
    have hDiff : p - gMem - 16#64 = BitVec.ofNat 64 (16 * (idx * (stride / 16) + off)) := by
      rw [hp, hSlotEq]
      have hMul : 16 * (idx * (stride / 16) + off) = idx * stride + 16 * off := by
        rw [Nat.mul_add, Nat.mul_left_comm, hStrDiv]
      rw [hMul, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_assoc 16 (idx * stride) (16 * off),
          BitVec.ofNat_add, show BitVec.ofNat 64 16 = 16#64 from rfl]
      exact mi_bv64_add_sub_cancel gMem 16#64 (BitVec.ofNat 64 (idx * stride + 16 * off))
    rw [hDiff]
    apply BitVec.eq_of_toNat_eq
    have hProdLt : 16 * (idx * (stride / 16) + off) < 2 ^ 64 := mi_mul16_lt_pow64 hBaseOffBound
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hProdLt, Nat.shiftRight_eq_div_pow]
    rw [show (2 ^ 4 : Nat) = 16 from rfl, Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
  have hEndSum : ∀ (p : BitVec 64), p = slot + BitVec.ofNat 64 (16 * off) →
      p + BitVec.ofNat 64 req + BitVec.ofNat 64 (stride - 4 - (16 * off + req)) = slotEnd := by
    intro p hp
    rw [hp, hEndEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hAdd : BitVec.ofNat 64 (16 * off + (req + (stride - 4 - (16 * off + req)))) + 4#64 =
        BitVec.ofNat 64 stride := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        mi_enframe_sum4 hFit]
    rw [← hAdd]
    exact mi_bv64_add_sub4 slot _
  prog_steps_block 1; repeat prog_pure; prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, BitVec.and_self]
  have hTrOff : BitVec.truncate 32 (BitVec.ofNat 64 off) = BitVec.ofNat 32 off := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd off (by decide)
  rw [hTrOff]
  by_cases hOff0 : off = 0
  · subst hOff0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [enframe_split_uninit_zero slot stride req (by omega) (by omega)]
    refine X86.Entails.trans (by dsimp only [optU8]; sep_perm :
      _ ⊢ (X86.ptsToU64 (gMeta + 16#64) .full gMem ∗
           X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗
           optU8 (slot + 0xfffffffffffffffd#64) (some b3) ∗
           optU16 (slot + 0xfffffffffffffffe#64) old2 ∗
           X86.ptsToUninit (slot + BitVec.ofNat 64 req) (stride - 4 - req) ∗
           (X86.ptsToUninit slot req ∗ F))) ?_
    refine enframe_b50_wp (remSlack := stride - 4 - req) (offset16 := idx * (stride / 16))
      hIdx (by omega) hReqLt (by simpa using hOffEq slot (by simp))
      (by simpa using hEndSum slot (by simp)) ?_
    have hPost0 :
        (X86.ptsToU64 (gMeta + 16#64) .full gMem ∗
         activeSlotPrefixSep slot idx (stride - 4 - req) (idx * (stride / 16)) 0 ∗
         activeSlotSuffixSep (slot + BitVec.ofNat 64 req) slotEnd (stride - 4 - req) ∗
         X86.ptsToUninit slot req ∗ F) ⊢
        post [.int .w64 slot] := by
      simpa only [Pure.UNIT, Pure.IB, Nat.mul_zero, Nat.zero_add,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hPost
    refine X86.Entails.trans ?_ hPost0
    unfold activeSlotPrefixSep
    simp only [Nat.add_zero, beq_self_eq_true, ↓reduceIte]
    sep_perm
  · have hNe0 : (BitVec.ofNat 32 off == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)] at hn; omega
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    -- `B49`: store `off` at `slot - 2`, `0xe0` at `slot - 3`, advance `p = slot + 16 * off`, store `0` at `p - 4`
    have hOff1 : 1 ≤ off := by omega
    rw [enframe_split_uninit_pos slot stride off req hOff1 hFit (by omega)]
    let p := slot + BitVec.ofNat 64 (16 * off)
    have hPShift : slot + BitVec.signExtend 64 (BitVec.ofNat 32 off <<< 4) = p := by
      dsimp only [p]; congr 1
      have h1 : (BitVec.ofNat 32 off <<< 4) = BitVec.ofNat 32 (16 * off) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 32)]; omega
      rw [h1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_signExtend]
      have hMsb : (BitVec.ofNat 32 (16 * off)).msb = false := by
        rw [BitVec.msb_eq_decide]
        exact decide_eq_false (by simp [Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 32)]; omega)
      simp [hMsb, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64)]
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ (optU16 (slot + 0xfffffffffffffffe#64) old2 ∗ _)) ?_
    refine wpOps_store_optU16 (v := BitVec.ofNat 16 off) (by simp [envGet]) (by
      simp only [envGet, 
        List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.int.injEq, true_and]
      apply heq_of_eq; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      exact Nat.mod_mod_of_dvd off (by decide)) ?_
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (slot + 0xfffffffffffffffd#64) .full [b3] ∗ _)) ?_
    refine wpOps_store_u8_full (b := 0xe0#8) (by simp [envGet]) (by simp [envGet]) ?_
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (p + 0xfffffffffffffffc#64) 1 ∗ _)) ?_
    refine wpOps_store_u8_uninit (b := 0#8) (by
      simp only [envGet, 
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Val.as64, hTrOff, hPShift])
      (by simp [envGet]) ?_
    prog_steps_block 2
    simp only [
      
      hTrOff, hPShift]
    refine X86.Entails.trans (by dsimp only [optU8, optU16]; sep_perm :
      _ ⊢ (X86.ptsToU64 (gMeta + 16#64) .full gMem ∗
           X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
           optU8 (p + 0xfffffffffffffffd#64) none ∗
           optU16 (p + 0xfffffffffffffffe#64) none ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req) (stride - 4 - (16 * off + req)) ∗
           (X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo (slot + 0xfffffffffffffffd#64) .full [0xe0#8] ∗
            X86.ptsTo (slot + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off)) ∗
            X86.ptsToUninit slot (16 * off - 4) ∗
            X86.ptsToUninit p req ∗ F))) ?_
    refine enframe_b50_wp (remSlack := stride - 4 - (16 * off + req))
      (offset16 := idx * (stride / 16) + off) hIdx hRemLt31 hReqLt
      (hOffEq p rfl) (hEndSum p rfl) ?_
    refine X86.Entails.trans ?_ hPost
    unfold activeSlotPrefixSep Pure.UNIT Pure.IB
    have hOffNe0 : (off == 0) = false := by simp [hOff0]
    simp only [hOffNe0, Bool.false_eq_true, ↓reduceIte]
    rw [← enframe_pack_outerHeader slot off]
    sep_perm

private theorem wpOps_load_optU8 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {old : Option (BitVec 8)} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ b : BitVec 8, (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w8 b :: env) k) :
    (optU8 a old ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  cases old with
  | none =>
    refine wpOps_load_uninit_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
      (w := .w8) hAddr fun bs hLen => ?_
    rcases bs with _ | ⟨b, _ | _⟩ <;> simp [MemW.bytes] at hLen
    rw [ProofLib.V4.Tactics.val_decodeLE_w8]
    exact hCont b
  | some b => exact wpOps_load_u8_w8 hAddr (hCont b)

private theorem leBytes16_of_pair (b0 b1 : BitVec 8) :
    let v : BitVec 16 := b0.zeroExtend 16 ||| (b1.zeroExtend 16 <<< 8)
    AsmCore.leBytes16 v = [b0, b1] ∧ Val.decodeLE .w16 [b0, b1] = .int .w16 v := by
  intro v
  have h1 : AsmCore.leBytes16 v = [b0, b1] := by
    simp only [AsmCore.leBytes16, List.cons.injEq, and_true]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [v, hi, show i < 16 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [v, hi, show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega]
  refine ⟨h1, ?_⟩
  rw [← h1, ProofLib.V4.Tactics.val_decodeLE_w16]

private theorem wpOps_load_optU16 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {old : Option (BitVec 16)} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ v : BitVec 16, (X86.ptsTo a .full (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w16 v :: env) k) :
    (optU16 a old ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  cases old with
  | none =>
    refine wpOps_load_uninit_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
      (w := .w16) hAddr fun bs hLen => ?_
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp [MemW.bytes] at hLen
    have ⟨hLe, hDec⟩ := leBytes16_of_pair b0 b1
    rw [hDec, ← hLe]
    exact hCont _
  | some v => exact wpOps_load_u16_w16 hAddr (hCont v)

private theorem slot_free_split (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16))
    (hStrGe4 : 4 ≤ g.stride) (hStrLt : g.stride < 2 ^ 64) :
    SlotAt g idx (.free hdr3) =
      (X86.ptsTo (g.slotAddr idx + 0xfffffffffffffffc#64) .full [0#8] ∗
       optU8 (g.slotAddr idx + 0xfffffffffffffffd#64) (hdr3.map Prod.fst) ∗
       optU16 (g.slotAddr idx + 0xfffffffffffffffe#64) (hdr3.map Prod.snd) ∗
       X86.ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  unfold SlotAt optU8 optU16
  cases hdr3 with
  | none =>
    simp only [Option.map_none, X86.ptsToU8, add_neg4, add_neg3]
    have hS : 1 + (2 + (g.stride - 4)) = g.stride - 1 := by omega
    have h0 := X86.ptsToUninit_add (addr := g.slotAddr idx + 0xfffffffffffffffd#64)
      (n := 1) (m := 2 + (g.stride - 4)) (by omega)
    rw [hS] at h0
    rw [h0, show g.slotAddr idx + 0xfffffffffffffffd#64 + BitVec.ofNat 64 1 =
        g.slotAddr idx + 0xfffffffffffffffe#64 by bv_omega,
        X86.ptsToUninit_add (by omega),
        show g.slotAddr idx + 0xfffffffffffffffe#64 + BitVec.ofNat 64 2 = g.slotAddr idx by bv_omega]
  | some pair =>
    rcases pair with ⟨b3, off16⟩
    simp only [Option.map_some]
    rw [← add_neg4, ← add_neg3, ← add_neg2]
    have h1 : (g.slotAddr idx - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length =
        g.slotAddr idx - 3#64 := by simp; bv_omega
    have h2 : (g.slotAddr idx - 4#64) + BitVec.ofNat 64 ([0#8, b3] : List (BitVec 8)).length =
        g.slotAddr idx - 2#64 := by simp; bv_omega
    rw [X86.ptsTo_append (by simp [AsmCore.leBytes16]), h2]
    have hPair : [0#8, b3] = [0#8] ++ [b3] := rfl
    rw [hPair, X86.ptsTo_append (by simp), h1]
    sep_perm

/-- `B41 -> B42? -> B43 -> B45 -> B46? -> B48 -> ... -> B54`: computes `slot`, `slotEnd`,
    cycling offset `off ≤ maxSlack / 16` (`off ≤ 255`), and commits `SlotAt g idx (.free hdr3)`
    into `SlotAt g' idx (.userAlloc aid req off) ∗ X86.ptsToUninit p req`. -/
private theorem enframe_b41_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp} {F : X86.SepProp}
    {g : Pure.GroupDesc} {idx req : Nat} {ctr : BitVec 64}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hIdx : idx < 32)
    (hFit0 : req + 4 ≤ g.stride)
    (hStrMod16 : g.stride % 16 = 0)
    (hStrLt : g.stride < Pure.PURE_USER_VA_LIMIT)
    (hSlackLt31 : g.stride - 4 - req < 2 ^ 31)
    (hBaseOffBound : idx * (g.stride / 16) + 255 < 2 ^ 60)
    (hPost : ∀ (off : Nat),
      off ≤ 255 → 16 * off + req + 4 ≤ g.stride →
      let p := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off)
      let _g' := { g with slots := g.slots.set idx (.userAlloc 0 req off) }
      (X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       SlotAt g idx (.userAlloc 0 req off) ∗
       X86.ptsToUninit p req ∗ F) ⊢
      post [.int .w64 p]) :
    (X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     SlotAt g idx (.free hdr3) ∗ F) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 41
      [.int .w64 (BitVec.ofNat 64 g.stride), .int .w64 ctr,
       .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)] := by
  have hLimLt : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [slot_free_split g idx hdr3 (by omega) (by omega)]
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  have hSlotEq : g.groupAddr + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride + 16#64 = slot := by
    dsimp only [slot]; unfold Pure.GroupDesc.slotAddr
    rw [← BitVec.ofNat_mul, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have hSlotEq2 : slot = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride) := rfl
  have hEndEq : slot + BitVec.ofNat 64 g.stride + 0xfffffffffffffffc#64 = slotEnd := by
    dsimp only [slot, slotEnd]; unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr
    rw [← add_neg4, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul]
    have hS : 16 + idx * g.stride + g.stride = (12 + (idx * g.stride + g.stride)) + 4 := by omega
    rw [hS, BitVec.ofNat_add, show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.add_assoc]
    generalize g.groupAddr + BitVec.ofNat 64 (12 + (idx * g.stride + g.stride)) = x
    bv_omega
  have hEndEq2 : slotEnd = slot + BitVec.ofNat 64 g.stride - 4#64 := by
    rw [← hEndEq, ← add_neg4]
  have hMaxSlack : BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req - 4#64 =
      BitVec.ofNat 64 (g.stride - req - 4) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : g.stride < 2 ^ 64 := by omega
    have h2 : req < 2 ^ 64 := by omega
    have h3 : g.stride - req < 2 ^ 64 := by omega
    have hSub1 : (BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req).toNat = g.stride - req := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega))]
      simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hSub1]; simp; omega)), hSub1]
    simp [Nat.mod_eq_of_lt (by omega : g.stride - req - 4 < 2 ^ 64)]
  have hMaxOff : (BitVec.ofNat 64 (g.stride - req - 4) >>> 4) =
      BitVec.ofNat 64 ((g.stride - req - 4) / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : g.stride - req - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (g.stride - req - 4) / 16 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  -- Helper for `B43 -> B45 -> B46? -> B48 -> ... -> B54` given any `off0 : BitVec 8`
  have hB43 : ∀ (b3 : BitVec 8) (old2 : Option (BitVec 16)) (off0 : BitVec 8),
      (X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (slot + 0xfffffffffffffffd#64) .full [b3] ∗
       optU16 (slot + 0xfffffffffffffffe#64) old2 ∗
       X86.ptsToUninit slot (g.stride - 4) ∗ F) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
        mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 43
        [.int .w64 (BitVec.ofNat 64 (g.stride - req - 4)), .int .w64 slotEnd,
         .int .w64 (BitVec.zeroExtend 64 off0), .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 ((g.stride - req - 4) / 16)), .int .w64 slot,
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr] := by
    intro b3 old2 off0
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗ _)) ?_
    refine wpOps_load_u8_w8 (by simp [envGet]) ?_
    prog_steps
    -- `B45`: branch on `(off0 ≤ maxOff)`
    have hOffZext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 off0)) =
        BitVec.ofNat 64 off0.toNat := by
      revert off0; decide
    have hUleOff : (BitVec.ofNat 64 off0.toNat).ule (BitVec.ofNat 64 ((g.stride - req - 4) / 16)) =
        decide (off0.toNat ≤ (g.stride - req - 4) / 16) := by
      have hLt : off0.toNat < 256 := off0.isLt
      rw [BitVec.ule_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : (g.stride - req - 4) / 16 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : off0.toNat < 2 ^ 64)]
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, evalCmpPred, L2.cmpPredInvert, W.bits, hOffZext, hUleOff]
    by_cases hLe : off0.toNat ≤ (g.stride - req - 4) / 16
    · simp only [hLe, decide_true, ↓reduceIte]
      have hZextEq : BitVec.zeroExtend 64 off0 = BitVec.ofNat 64 off0.toNat := by
        apply BitVec.eq_of_toNat_eq; have := off0.isLt
        simp [Nat.mod_eq_of_lt (by omega : off0.toNat < 2 ^ 64)]
      rw [hZextEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
             X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗
             X86.ptsTo (slot + 0xfffffffffffffffd#64) .full [b3] ∗
             optU16 (slot + 0xfffffffffffffffe#64) old2 ∗
             X86.ptsToUninit slot (g.stride - 4) ∗ F)) ?_
      have hOffLe255 : off0.toNat ≤ 255 := by have := off0.isLt; omega
      refine enframe_b48_wp hIdx hOffLe255 (by omega) hStrMod16 hStrLt (by omega)
        hSlotEq2 hEndEq2 (by omega) ?_
      refine X86.Entails.trans ?_ (hPost off0.toNat hOffLe255 (by omega))
      dsimp only [SlotAt, Pure.UNIT, Pure.IB, slot, slotEnd]
      have hPEq : g.slotAddr idx + BitVec.ofNat 64 (16 * off0.toNat) + BitVec.ofNat 64 req =
          g.slotAddr idx + BitVec.ofNat 64 (16 * off0.toNat + req) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hPEq]; sep_perm
    · have hGt : (g.stride - req - 4) / 16 < off0.toNat := by omega
      simp only [hLe, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `B46`: bit-smear cycling offset reduction!
      prog_steps_block 1
      prog_pure; prog_pure; prog_pure
      generalize hm1 : (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
        (BitVec.ofNat 64 (g.stride - req - 4)) (BitVec.ofNat 64 (5#8).toNat) |||
        BitVec.ofNat 64 ((g.stride - req - 4) / 16)) = m1
      prog_pure; prog_pure; prog_pure
      generalize hm2 : (m1 |||
        evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64 m1
          (BitVec.ofNat 64 (2#8).toNat)) = m2
      prog_pure; prog_pure; prog_pure
      generalize hm3 : (m2 |||
        evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64 m2
          (BitVec.ofNat 64 (4#8).toNat)) = m3
      prog_pure; prog_pure; prog_pure
      generalize hd1 : (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 off0) &&&
        BitVec.truncate W.w32.bits m3) = d1
      repeat prog_pure
      prog_steps
      have hOffTr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 off0) = BitVec.zeroExtend 32 off0 := by
        apply BitVec.eq_of_toNat_eq; have := off0.isLt
        simp [
              Nat.mod_eq_of_lt (by omega : off0.toNat < 2 ^ 32)]
      have hm1' : m1 = (BitVec.ofNat 64 (g.stride - req - 4) >>> 5) |||
          BitVec.ofNat 64 ((g.stride - req - 4) / 16) := by
        rw [← hm1]; rfl
      have hm2' : m2 = (m1 >>> 2) ||| m1 := by
        rw [← hm2, BitVec.or_comm]; rfl
      have hm3' : m3 = (m2 >>> 4) ||| m2 := by
        rw [← hm3, BitVec.or_comm]; rfl
      have hd1' : d1 = BitVec.zeroExtend 32 off0 &&& m3.truncate 32 := by
        rw [← hd1]; dsimp only [W.bits]; rw [hOffTr32]
      have ⟨hResNat, hResLe, hResSext⟩ :=
        enframe_cycling_reduce_bv (g.stride - req - 4) off0 (by omega) hGt
      have hResEq :
          (if (BitVec.ofNat 64 ((g.stride - req - 4) / 16)).ult (BitVec.zeroExtend 64 d1) = true
           then ~~~BitVec.truncate 32 (BitVec.ofNat 64 ((g.stride - req - 4) / 16)) + d1
           else d1) =
          (let rsi := BitVec.ofNat 64 ((g.stride - req - 4) / 16)
           let rax1 := (BitVec.ofNat 64 (g.stride - req - 4) >>> 5) ||| rsi
           let rax2 := (rax1 >>> 2) ||| rax1
           let rax3 := (rax2 >>> 4) ||| rax2
           let edx1 := BitVec.zeroExtend 32 off0 &&& rax3.truncate 32
           if rsi.ult (BitVec.zeroExtend 64 edx1) then edx1 + ~~~rsi.truncate 32 else edx1) := by
        rw [hd1', hm3', hm2', hm1', BitVec.add_comm (~~~BitVec.truncate 32 _)]
      simp only [
        
        evalCmpPred, L2.cmpPredInvert, W.bits]
      generalize hRed :
        (if (BitVec.ofNat 64 ((g.stride - req - 4) / 16)).ult (BitVec.zeroExtend 64 d1) = true
         then ~~~BitVec.truncate 32 (BitVec.ofNat 64 ((g.stride - req - 4) / 16)) + d1
         else d1) = red32
      have hRedSext : BitVec.signExtend 64 red32 =
          BitVec.ofNat 64 (Pure.reduceCyclingOff (g.stride - req - 4) off0) := by
        rw [← hRed, hResEq]; exact hResSext
      have hRedZext : BitVec.zeroExtend 64 red32 =
          BitVec.ofNat 64 (Pure.reduceCyclingOff (g.stride - req - 4) off0) := by
        have hNat : red32.toNat = Pure.reduceCyclingOff (g.stride - req - 4) off0 := by
          rw [← hRed, hResEq]; exact hResNat
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : Pure.reduceCyclingOff (g.stride - req - 4) off0 < 2 ^ 64)]
      have hUleRed : (BitVec.ofNat 64 (Pure.reduceCyclingOff (g.stride - req - 4) off0)).ule
          (BitVec.ofNat 64 ((g.stride - req - 4) / 16)) = true := by
        rw [BitVec.ule_eq_decide, decide_eq_true_iff]
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (g.stride - req - 4) / 16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : Pure.reduceCyclingOff (g.stride - req - 4) off0 < 2 ^ 64)]
        omega
      rw [hRedSext, hRedZext, hUleRed]
      simp only [↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
             X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗
             X86.ptsTo (slot + 0xfffffffffffffffd#64) .full [b3] ∗
             optU16 (slot + 0xfffffffffffffffe#64) old2 ∗
             X86.ptsToUninit slot (g.stride - 4) ∗ F)) ?_
      have hOffLe255 : Pure.reduceCyclingOff (g.stride - req - 4) off0 ≤ 255 := by
        have := off0.isLt; omega
      refine enframe_b48_wp hIdx hOffLe255 (by omega) hStrMod16 hStrLt (by omega)
        hSlotEq2 hEndEq2 (by omega) ?_
      refine X86.Entails.trans ?_ (hPost (Pure.reduceCyclingOff (g.stride - req - 4) off0) hOffLe255 (by omega))
      dsimp only [SlotAt, Pure.UNIT, Pure.IB, slot, slotEnd]
      have hPEq : g.slotAddr idx + BitVec.ofNat 64 (16 * Pure.reduceCyclingOff (g.stride - req - 4) off0) +
            BitVec.ofNat 64 req =
          g.slotAddr idx + BitVec.ofNat 64 (16 * Pure.reduceCyclingOff (g.stride - req - 4) off0 + req) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hPEq]; sep_perm
  -- Enter `B41`: load `g->mem`, compute `slot`, `slotEnd`, `maxSlack`, `maxOff`, load `slot[-3]`
  prog_steps_block 1; repeat prog_pure
  unfold X86.ptsToU64
  refine wpOps_load_u64_w64 (by simp [envGet]) ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ (optU8 (slot + 0xfffffffffffffffd#64) (hdr3.map Prod.fst) ∗ _)) ?_
  refine wpOps_load_optU8 (by
    simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, Val.as64]
    rw [← hSlotEq]; bv_omega) fun b3 => ?_
  prog_steps
  have hSlotEq' : g.groupAddr + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride + 16#64 = slot := hSlotEq
  have hSlotComm : BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride + g.groupAddr + 16#64 = slot := by
    rw [BitVec.add_comm _ g.groupAddr]; exact hSlotEq
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, evalBinOp, W.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, hSlotEq', hEndEq, hMaxSlack, hMaxOff]
  by_cases hb3 : b3 = 0#8
  · subst hb3
    simp only [beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ (hB43 0#8 (hdr3.map Prod.snd) (ctr.truncate 8))
    unfold X86.ptsToU64; sep_perm
  · have hNe : (b3 == 0#8) = false := beq_false_of_ne hb3
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    -- `B42`: load `*(u16*)(slot - 2)`, add 1, truncate to `u8`, jump to `B43`
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ (optU16 (slot + 0xfffffffffffffffe#64) (hdr3.map Prod.snd) ∗ _)) ?_
    refine wpOps_load_optU16 (by simp [envGet]) fun off16 => ?_
    prog_steps_block 2
    have hOffNext : BitVec.zeroExtend 64
        (BitVec.truncate 8 (BitVec.zeroExtend 32 off16 + 1#32)) =
        BitVec.zeroExtend 64 ((off16 + 1#16).truncate 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : off16.toNat < 2 ^ 16 := off16.isLt
      have h2 : off16.toNat % 2 ^ 32 = off16.toNat := Nat.mod_eq_of_lt (by omega)
      rw [h2]; omega
    simp only [
      
      hOffNext]
    refine X86.Entails.trans ?_ (hB43 b3 (some off16) ((off16 + 1#16).truncate 8))
    dsimp only [X86.ptsToU64, optU16, slot]; sep_perm

private theorem packMetaFlags_lastIdx_ne0 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hLastLt : lastIdx < 32) :
    ((Pure.packMetaFlags lastIdx freeable sc mapPages).truncate 8 &&& 31#8 != 0#8) =
      decide (lastIdx ≠ 0) := by
  have hL : (Pure.packMetaFlags lastIdx freeable sc mapPages).truncate 8 &&& 31#8 =
      BitVec.ofNat 8 lastIdx := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold Pure.packMetaFlags
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, show i < 64 by omega,
      decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · have h31 : (31 : Nat).testBit i = true := by revert i h5; decide
      have hLastMod : (lastIdx % 32) = lastIdx := Nat.mod_eq_of_lt hLastLt
      have hFree : (if freeable = true then 32#64 else 0#64).getLsbD i = false := by
        cases freeable
        · simp
        · simp only [↓reduceIte, BitVec.getLsbD_ofNat, show i < 64 by omega, decide_true, Bool.true_and]
          revert i h5; decide
      simp [h31, hFree, show i < 6 by omega, show i < 12 by omega, hLastMod]
    · have h31 : (31 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hLastBit : lastIdx.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega)
          (Nat.pow_le_pow_right (by omega) (show 5 ≤ i by omega)))
      simp [h31, hLastBit]
  rw [hL]
  by_cases h0 : lastIdx = 0
  · subst h0; decide
  · rw [decide_eq_true h0, bne_iff_ne]
    intro hEq
    have hn := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lastIdx < 256)] at hn; omega

private theorem packMetaFlags_mapPages_mask {lastIdx sc mapPages : Nat} {freeable : Bool}
    (_hLastLt : lastIdx < 32) (_hSc64 : sc < 64) (_hMpLt : mapPages * 4096 < 2 ^ 64) :
    (Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64) =
      BitVec.ofNat 64 (mapPages * 4096) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold Pure.packMetaFlags
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hMask : (0xfffffffffffff000 : Nat).testBit i = decide (12 ≤ i) := by
    by_cases h12 : 12 ≤ i
    · simp only [h12, decide_true]
      have : (0xfffffffffffff000 : Nat) = (2 ^ 52 - 1) * 2 ^ 12 := by decide
      rw [this, Nat.testBit_mul_two_pow, decide_eq_true h12, Bool.true_and,
          Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
    · simp only [h12, decide_false]
      have : (0xfffffffffffff000 : Nat) = (2 ^ 52 - 1) * 2 ^ 12 := by decide
      rw [this, Nat.testBit_mul_two_pow, decide_eq_false h12, Bool.false_and]
  rw [hMask]
  by_cases h12 : 12 ≤ i
  · simp only [h12, decide_true, Bool.and_true]
    have hL : (lastIdx % 32).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : lastIdx % 32 < 2 ^ 12)
        (Nat.pow_le_pow_right (by omega) h12))
    have hF : (if freeable = true then 32#64 else 0#64).getLsbD i = false := by
      cases freeable
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12)
          (Nat.pow_le_pow_right (by omega) h12))
    have hS : (sc % 64).testBit (i - 6) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : sc % 64 < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hMul : (mapPages * 4096).testBit i = mapPages.testBit (i - 12) := by
      have : mapPages * 4096 = mapPages * 2 ^ 12 := rfl
      rw [this, Nat.testBit_mul_two_pow, decide_eq_true h12, Bool.true_and]
    simp [show ¬ (i < 6) by omega, show ¬ (i < 12) by omega, show i - 12 < 64 by omega,
          hL, hF, hS, hMul]
  · simp only [h12, decide_false, Bool.and_false]
    have : mapPages * 4096 = mapPages * 2 ^ 12 := rfl
    rw [this, Nat.testBit_mul_two_pow, decide_eq_false h12, Bool.false_and]

/-- `B21 -> B22/B23 / B40 -> B41 -> ... -> B54`: calls `__unlock(&__malloc_lock)`, computes
    `g.stride` (either individual/trimmed `mapPages * 4096 - 16` or slotted `sizeClassStride g.sc`),
    and runs `enframe` to commit slot `idx` into `.userAlloc`. -/
private theorem enframe_b21_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp} {F : X86.SepProp}
    {pl : LinkPlacement} {g : Pure.GroupDesc} {idx req : Nat} {ctr : BitVec 64}
    {u0 u1 u2 u3 u4 : Val} {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hNone7 : P.fns 7 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hIdx : idx < 32)
    (hLastLt : g.lastIdx < 32)
    (hSc64 : g.sc < 64)
    (hSlottedSc : (g.lastIdx ≠ 0 ∨ g.mapPages = 0) → g.sc < 48)
    (hFit0 : req + 4 ≤ g.stride)
    (hStrMod16 : g.stride % 16 = 0)
    (hStrLt : g.stride < Pure.PURE_USER_VA_LIMIT)
    (hMpLt : g.mapPages * 4096 < 2 ^ 64)
    (hSlackLt31 : g.stride - 4 - req < 2 ^ 31)
    (hBaseOffBound : idx * (g.stride / 16) + 255 < 2 ^ 60)
    (hPost : ∀ (off : Nat),
      off ≤ 255 → 16 * off + req + 4 ≤ g.stride →
      let p := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off)
      (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
       X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       X86.ptsToU64 (g.metaAddr + 32#64) .full
         (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
       SlotAt g idx (.userAlloc 0 req off) ∗
       X86.ptsToUninit p req ∗ F) ⊢
      post [.int .w64 p]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     X86.ptsToU64 (g.metaAddr + 32#64) .full
       (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
     SlotAt g idx (.free hdr3) ∗ F) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 21
      [u4, u3, .int .w64 ctr, .int .w64 (BitVec.ofNat 64 req), u2, u1, u0,
       .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)] := by
  prog_steps_block 1; repeat prog_pure
  -- 5 `Op.undef`s cleared by `repeat prog_pure`, then `Op.call 7 ccSysv6` (`__unlock(&__malloc_lock)`)
  refine wpProgOps_call_ext (A := x86V4Arch) (P := P) hNone7 hCallUnlock
    (F := RODataAtomLoaded malloc_size_classesAtom pl ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsToU64 (g.metaAddr + 32#64) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          SlotAt g idx (.free hdr3) ∗ F)
    (by
      simp only [unlockNoopSysv6FnSpec, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗ _)) ?_
      refine X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hSymLock X86.Entails.rfl))
    fun rets => ?_
  dsimp only [unlockNoopSysv6FnSpec]
  rcases rets with _ | ⟨r0, _ | _⟩
  · exact X86.pure_sepConj_elim_left False.elim
  · dsimp only
    change (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗ _) ⊢ _
    repeat prog_pure
    -- Load `flags.truncate 8` at `g.metaAddr + 32#64`
    refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full
            (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗ _)) ?_
    refine wpOps_load_u64_lo8 (by simp [envGet]) ?_
    prog_steps_block 2
    have hLastNe0 := packMetaFlags_lastIdx_ne0 (lastIdx := g.lastIdx) (freeable := g.freeable)
      (sc := g.sc) (mapPages := g.mapPages) hLastLt
    simp only [
      
      evalCmpPred, L2.cmpPredInvert, W.bits, hLastNe0]
    -- Helper for `B40 -> B41` (slotted `sizeClassStride g.sc`)
    have hB40 : (g.lastIdx ≠ 0 ∨ g.mapPages = 0) →
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
         X86.ptsTo (g.metaAddr + 32#64) .full
            (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
         X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
         X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
         SlotAt g idx (.free hdr3) ∗ F) ⊢
        wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
          mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 40
          [.int .w64 ctr, .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx)] := fun hSlotCase => by
      have hSc48 : g.sc < 48 := hSlottedSc hSlotCase
      have hStrEq : g.stride = Pure.sizeClassStride g.sc := by
        unfold Pure.GroupDesc.stride Pure.groupStride
        rcases hSlotCase with hL | hM
        · simp [hSc48, show (g.lastIdx == 0) = false from beq_false_of_ne hL]
        · simp [hSc48, hM]
      prog_steps_block 1; repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full
              (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗ _)) ?_
      refine wpOps_load_u64_lo16 (by simp [envGet]) ?_
      repeat prog_pure
      -- Extract persistent `__malloc_size_classes[g.sc]`
      refine X86.Entails.trans (by sep_perm : _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono
        (rodata_size_classes_u16 pl hSc48) (X86.Entails.refl _)) ?_
      have hScIdx := packMetaFlags_sc_insert16 (lastIdx := g.lastIdx) (freeable := g.freeable)
        (sc := g.sc) (mapPages := g.mapPages) hLastLt hSc64
      have hScShl1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 g.sc) <<< 1 = BitVec.ofNat 64 (2 * g.sc) := by
        bv_omega
      unfold X86.ptsToU16
      refine wpOps_load_u16_w16 (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith,
          
          
          hSymSc, hScIdx, hScShl1]) ?_
      prog_steps_block 2
      have hUnitsLe : Pure.sizeClassUnits g.sc ≤ 0xffff := by
        have hfin : ∀ s : Fin 48, Pure.sizeClassUnits s.val ≤ 0xffff := by decide
        exact hfin ⟨g.sc, hSc48⟩
      have hStrideBv : ((BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)).zeroExtend 32 <<< 4).signExtend 64 =
          BitVec.ofNat 64 g.stride := by
        rw [shl4_sext64_eq_mul16' hUnitsLe, hStrEq]
        unfold Pure.sizeClassStride Pure.UNIT; rw [Nat.mul_comm]
      simp only [
        
        hStrideBv]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
             SlotAt g idx (.free hdr3) ∗
             (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F ∗
              X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
                .discarded (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))))) ?_
      refine enframe_b41_wp hIdx hFit0 hStrMod16 hStrLt hSlackLt31 hBaseOffBound fun off hOffLe hFit => ?_
      refine X86.Entails.trans ?_ (hPost off hOffLe hFit)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
              SlotAt g idx (.userAlloc 0 req off) ∗
              X86.ptsToUninit (g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off)) req ∗ F) ∗
             X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
               .discarded (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))))
        (X86.sepConj_elim_left _ _)
    by_cases hL0 : g.lastIdx = 0
    · simp only [hL0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `B22`: load full `u64` flags at `gMeta + 32`, test `flags &&& ~0xfff == 0`
      prog_steps_block 1; repeat prog_pure
      refine wpOps_load_u64_w64 (by simp [envGet]) ?_
      prog_steps_block 2
      have hMask := packMetaFlags_mapPages_mask (lastIdx := 0) (freeable := g.freeable)
        (sc := g.sc) (mapPages := g.mapPages) (by omega) hSc64 hMpLt
      rw [hMask]
      by_cases hMp0 : g.mapPages = 0
      · simp only [hMp0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
        have hB40' := hB40 (Or.inr hMp0)
        rw [hL0, hMp0] at hB40'
        refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm) hB40'
      · have hMpNe : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have hn := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMpLt] at hn; omega
        simp only [hMpNe, Bool.false_eq_true, ↓reduceIte]
        -- `B23`: `stride = (flags &&& ~0xfff) - 16 = mapPages * 4096 - 16 = g.stride` -> `B41`
        prog_steps_block 1; repeat prog_pure; prog_steps_block 2
        have hStrMp : (Pure.packMetaFlags 0 g.freeable g.sc g.mapPages &&& 0xfffffffffffff000#64) - 16#64 =
            BitVec.ofNat 64 g.stride := by
          rw [hMask]
          have hStrEq : g.stride = g.mapPages * 4096 - 16 := by
            unfold Pure.GroupDesc.stride Pure.groupStride
            by_cases hsc : g.sc < 48 <;> simp [hsc, hL0, show 0 < g.mapPages by omega]
          rw [hStrEq]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [Nat.mod_eq_of_lt hMpLt]; omega))]
          simp [Nat.mod_eq_of_lt hMpLt, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
        simp only [
          
          hStrMp]
        refine X86.Entails.trans (by rw [← hL0]; unfold X86.ptsToU64; sep_perm :
          _ ⊢ (X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
               SlotAt g idx (.free hdr3) ∗
               (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                X86.ptsToU64 (g.metaAddr + 32#64) .full
                  (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F ∗
                RODataAtomLoaded malloc_size_classesAtom pl))) ?_
        refine enframe_b41_wp hIdx hFit0 hStrMod16 hStrLt hSlackLt31 hBaseOffBound fun off hOffLe hFit => ?_
        refine X86.Entails.trans ?_ (hPost off hOffLe hFit)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
                X86.ptsToU64 (g.metaAddr + 32#64) .full
                  (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
                SlotAt g idx (.userAlloc 0 req off) ∗
                X86.ptsToUninit (g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off)) req ∗ F) ∗
               RODataAtomLoaded malloc_size_classesAtom pl))
          (X86.sepConj_elim_left _ _)
    · simp only [hL0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm) (hB40 (Or.inl hL0))
  · exact X86.pure_sepConj_elim_left False.elim

/-! ## 3. Large Individual-`mmap` Path (`B25..B34 -> B21 -> ... -> B54`) -/

private theorem mmap63_flags_eq (req : Nat) (_hReq : req ≤ Pure.MAX_MALLOC_REQ) :
    let size := AsmCore.pageAlignUp (req + 20)
    let mapPages := size / 4096
    ((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64 =
      Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages := by
  intro size mapPages
  have hLim : Pure.MAX_MALLOC_REQ < 2 ^ 60 := by decide
  have hSizeEq : size = mapPages * 4096 := by
    dsimp only [size, mapPages, AsmCore.pageAlignUp, AsmCore.PAGE_SIZE]; omega
  have hAlign : ((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) =
      BitVec.ofNat 64 (mapPages * 4096) := by
    have hSum : BitVec.ofNat 64 req + 0x1013#64 = BitVec.ofNat 64 (req + 0x1013) := by
      rw [show (0x1013#64 : BitVec 64) = BitVec.ofNat 64 0x1013 from rfl, ← BitVec.ofNat_add]
    rw [hSum]
    have hEq : (req + 0x1013) / 4096 = mapPages := by
      dsimp only [mapPages, size, AsmCore.pageAlignUp, AsmCore.PAGE_SIZE]; omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hMask : (0xfffffffffffff000 : Nat).testBit i = decide (12 ≤ i) := by
      have : (0xfffffffffffff000 : Nat) = (2 ^ 52 - 1) * 2 ^ 12 := by decide
      rw [this, Nat.testBit_mul_two_pow]
      by_cases h12 : 12 ≤ i
      · simp only [h12, decide_true, Bool.true_and]
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      · simp [h12]
    rw [hMask]
    by_cases h12 : 12 ≤ i
    · simp only [h12, decide_true, Bool.and_true]
      have hMul : (mapPages * 4096).testBit i = mapPages.testBit (i - 12) := by
        have : mapPages * 4096 = mapPages * 2 ^ 12 := rfl
        rw [this, Nat.testBit_mul_two_pow, decide_eq_true h12, Bool.true_and]
      rw [hMul, ← hEq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, show (4096 : Nat) * 2 ^ (i - 12) = 2 ^ i by
            rw [show (4096 : Nat) = 2 ^ 12 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' h12]]
    · simp only [h12, decide_false, Bool.and_false]
      have : mapPages * 4096 = mapPages * 2 ^ 12 := rfl
      rw [this, Nat.testBit_mul_two_pow, decide_eq_false h12, Bool.false_and]
  rw [hAlign]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold Pure.packMetaFlags Pure.MMAP_SC
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, ↓reduceIte]
  by_cases h12 : 12 ≤ i
  · have hNotLt12 : ¬ (i < 12) := by omega
    have hNotLt6 : ¬ (i < 6) := by omega
    have hMul : (mapPages * 4096).testBit i = mapPages.testBit (i - 12) := by
      have : mapPages * 4096 = mapPages * 2 ^ 12 := rfl
      rw [this, Nat.testBit_mul_two_pow, decide_eq_true h12, Bool.true_and]
    have hFe0 : (0xfe0 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xfe0 < 2 ^ 12)
        (Nat.pow_le_pow_right (by omega) h12))
    have h32 : (32 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12)
        (Nat.pow_le_pow_right (by omega) h12))
    have h63 : (63 : Nat).testBit (i - 6) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hNotLt12, hNotLt6, show i - 12 < 64 by omega, hMul, hFe0, h32, h63]
  · have hMul : (mapPages * 4096).testBit i = false := by
      have : mapPages * 4096 = mapPages * 2 ^ 12 := rfl
      rw [this, Nat.testBit_mul_two_pow, decide_eq_false h12, Bool.false_and]
    have hLt12 : i < 12 := by omega
    simp only [hMul, hLt12, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
      Bool.false_or, Nat.zero_mod, Nat.zero_testBit]
    have hFin : ∀ j : Fin 12,
        Nat.testBit 0xfe0 j.val =
          (Nat.testBit 32 j.val || !decide (j.val < 6) && (decide (j.val - 6 < 64) && (63 % 64).testBit (j.val - 6))) := by
      decide
    exact hFin ⟨i, hLt12⟩

/-- Helper for `B33` 32-byte zeroing loop over `ctx.unmap_seq[0..31]`. -/
private theorem b33_zero_unmapSeq_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp} {F : X86.SepProp}
    {v2 v3 v4 : Val} (base : BitVec 64) :
    ∀ (k : Nat) (bs : List (BitVec 8)),
      bs.length = k → 0 < k → k ≤ 32 →
      ((X86.ptsTo base .full (List.replicate k 0#8) ∗ F) ⊢
        wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
          mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 34
          [.int .w64 (base + BitVec.ofNat 64 k), v2, v3, v4]) →
      (X86.ptsTo base .full bs ∗ F) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
        mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 33
        [.int .w64 base, .int .w64 (base + BitVec.ofNat 64 k), v2, v3, v4] := by
  intro k
  induction k generalizing base F with
  | zero => intro _ _ hPos; omega
  | succ n ih =>
    intro bs hLen _ hLe32 hCont
    rcases bs with _ | ⟨b0, rest⟩
    · simp at hLen
    have hRestLen : rest.length = n := by simpa using hLen
    have hSplit : X86.ptsTo base .full (b0 :: rest) =
        (X86.ptsTo base .full [b0] ∗ X86.ptsTo (base + 1#64) .full rest) := by
      have h := X86.ptsTo_append (addr := base) (q := .full) (bs1 := [b0]) (bs2 := rest)
        (by rw [List.length_singleton, hRestLen]; omega)
      simpa using h
    rw [hSplit]
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo base .full [b0] ∗ _)) ?_
    refine wpOps_store_u8_full (by simp [envGet]) rfl ?_
    prog_steps
    have hCmp : (base + BitVec.ofNat 64 (n + 1) != base + 1#64) = decide (n ≠ 0) := by
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro hEq
        have hSub : BitVec.ofNat 64 (n + 1) = 1#64 := by
          have := congrArg (fun x => x - base) hEq; bv_omega
        have hNat := congrArg BitVec.toNat hSub
        simp [Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at hNat; omega
    simp only [
      
      evalCmpPred, L2.cmpPredInvert, W.bits, hCmp]
    by_cases hn : n = 0
    · subst hn
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases rest with _ | _
      · rw [X86.ptsTo_nil, X86.emp_sepConj]
        exact X86.Entails.trans (by sep_perm) hCont
      · simp at hRestLen
    · simp only [hn, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have hEndEq : base + BitVec.ofNat 64 (n + 1) = (base + 1#64) + BitVec.ofNat 64 n := by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            ← BitVec.ofNat_add, Nat.add_comm]
      rw [hEndEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (base + 1#64) .full rest ∗ (X86.ptsTo base .full [0#8] ∗ F))) ?_
      refine ih (base + 1#64) (F := X86.ptsTo base .full [0#8] ∗ F) rest hRestLen (by omega)
        (by omega) ?_
      have hJoin : (X86.ptsTo base .full [0#8] ∗ X86.ptsTo (base + 1#64) .full (List.replicate n 0#8)) =
          X86.ptsTo base .full (List.replicate (n + 1) 0#8) := by
        have h := X86.ptsTo_append (addr := base) (q := .full) (bs1 := [0#8])
          (bs2 := List.replicate n 0#8) (by simp; omega)
        simpa [List.replicate_succ] using h.symm
      rw [← hEndEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo base .full [0#8] ∗ X86.ptsTo (base + 1#64) .full (List.replicate n 0#8)) ∗ F)) ?_
      rw [hJoin]; exact hCont

private theorem mi_allocCtx_focus_mmapCounter (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full
            (AsmCore.leBytes32 (BitVec.ofNat 32 st.mmapCounter)) ∗ F) ∧
      ∀ n : Nat,
        (X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full
            (AsmCore.leBytes32 (BitVec.ofNat 32 n)) ∗ F) =
          AllocCtx ctxAddr { st with mmapCounter := n } := by
  unfold AllocCtx
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun n => ?_⟩
  · unfold X86.ptsToU32; sep_perm
  · unfold X86.ptsToU32; sep_perm

private theorem large_mmap_ctx_eq (pl : LinkPlacement)
    {st2c : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hInv2c : Pure.MallocngStateInv st2c) :
    AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.insertMmap63GroupState st2c newG) =
      AllocCtx (pl.atomAddr malloc_contextAtomId) st2c := by
  let st' := Pure.insertMmap63GroupState st2c newG
  have hFind : ∀ s, activeRingHead st' s = activeRingHead st2c s := by
    intro s
    unfold activeRingHead
    have hAr : st'.activeRings = st2c.activeRings := rfl
    rw [hAr]
    by_cases hs : s < st2c.activeRings.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
      cases hhd : (st2c.activeRings[s]'hs).head? with
      | none => rfl
      | some gid =>
        dsimp only
        have hIn := List.mem_of_head? hhd
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, hRings2, _, _, _⟩ := hInv2c
        obtain ⟨g1, hg1Mem, hg1Id, _⟩ := (hRings2 s hs).2.1 gid hIn
        have hFindApp : (st2c.groups ++ [newG]).find? (fun x => x.groupId == gid) =
            st2c.groups.find? (fun x => x.groupId == gid) := by
          rw [List.find?_append]
          cases hF : st2c.groups.find? (fun x => x.groupId == gid) with
          | some _ => rfl
          | none =>
            exfalso
            have hNone := List.find?_eq_none.mp hF g1 hg1Mem
            simp [hg1Id] at hNone
        simp only [st', Pure.insertMmap63GroupState, hFindApp]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : st2c.activeRings.length ≤ s),
        Option.getD_none, List.head?_nil]
  have hMapEq : (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st') =
      (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st2c) := by
    apply List.map_congr_left; intro s _; exact hFind s
  unfold AllocCtx freeMetaHead
  rw [hMapEq]
  rfl

private theorem large_mmap_new_meta_slot {st2c : Pure.MallocngState}
    {m base : BitVec 64} {mapPages req off : Nat} :
    (X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToU64 (m + 16#64) .full base ∗
     X86.ptsTo (m + 24#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsTo (m + 28#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsToU64 (m + 32#64) .full (Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages)) ⊢
    MetaSlot (Pure.mkMmap63Group st2c m base mapPages req off) := by
  unfold MetaSlot X86.ptsToU32
  dsimp only [Pure.mkMmap63Group, Pure.META_OFF_PREV, Pure.META_OFF_NEXT,
    Pure.META_OFF_MEM, Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK, Pure.META_OFF_FLAGS]
  rw [show m + BitVec.ofNat 64 0 = m by simp]
  sep_perm

private theorem large_mmap_new_group_at {vg : VaGranularity} {st2c : Pure.MallocngState}
    {m base : BitVec 64} {mapPages req off : Nat} (hMpPos : 0 < mapPages) :
    (X86.ptsTo base .full (AsmCore.leBytes64 m) ∗
     X86.ptsToU8 (base + 8#64) .full 0#8 ∗
     X86.ptsToUninit (base + 9#64) 3 ∗
     SlotAt (Pure.mkMmap63Group st2c m base mapPages req 0) 0 (.userAlloc 0 req off) ∗
     X86.ptsToU8 (base + BitVec.ofNat 64 (12 + (mapPages * 4096 - 16))) .full 0#8 ∗
     X86.ptsToUninit (base + BitVec.ofNat 64 (13 + (mapPages * 4096 - 16)))
       (mapPages * 4096 - (13 + (mapPages * 4096 - 16))) ∗
     x86VmResources.anonRange base (mapPages * 4096) ∗
     X86.vmaTokenAt vg base (mapPages * 4096)) ⊢
    GroupAt x86VmResources vg (Pure.mkMmap63Group st2c m base mapPages req off) := by
  unfold GroupAt GroupActiveIdxAt Pure.GroupDesc.slotEndAddr Pure.GroupDesc.physBytes Pure.GroupDesc.stride
  dsimp only [Pure.mkMmap63Group, x86VmResources]
  simp only [hMpPos, ↓reduceIte]
  rw [Pure.groupStride_mmap]
  simp only [List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil,
    X86.sepConj_emp, Nat.zero_add, Nat.one_mul]
  have hSlEq : SlotAt (Pure.mkMmap63Group st2c m base mapPages req 0) 0 (.userAlloc 0 req off) ⊢
      SlotAt
        { groupId := st2c.nextGroupId, metaAddr := m, groupAddr := base,
          prevMeta := 0#64, nextMeta := 0#64, availMask := 0#32, freedMask := 0#32,
          lastIdx := 0, freeable := true, sc := Pure.MMAP_SC, mapPages := mapPages,
          activeIdx := 0, parentSlot := none, nestedBytes := 0, nestingDepth := 0,
          slots := [Pure.SlotStatus.userAlloc st2c.nextAllocId req off] }
        0 (.userAlloc st2c.nextAllocId req off) := by
    unfold SlotAt Pure.GroupDesc.slotAddr Pure.GroupDesc.stride
    dsimp only [Pure.mkMmap63Group]
    rw [Pure.groupStride_mmap]
    exact X86.Entails.rfl
  unfold X86.ptsToU64
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (SlotAt (Pure.mkMmap63Group st2c m base mapPages req 0) 0 (.userAlloc 0 req off) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hSlEq) ?_
  sep_perm

private theorem large_mmap_stage1_meta_group
    {lock m16 m32 slot pUninit m0 m8 m24 m28 g1 g2 g3 g5 g6 g7 g8 rest : X86.SepProp} :
    (lock ∗ m16 ∗ m32 ∗ slot ∗ pUninit ∗ m0 ∗ m8 ∗ m24 ∗ m28 ∗
     g1 ∗ g2 ∗ g3 ∗ g5 ∗ g6 ∗ g7 ∗ g8 ∗ rest) ⊢
    ((m0 ∗ m8 ∗ m16 ∗ m24 ∗ m28 ∗ m32) ∗
     (g1 ∗ g2 ∗ g3 ∗ slot ∗ g5 ∗ g6 ∗ g7 ∗ g8) ∗
     (pUninit ∗ lock ∗ rest)) := by
  have h1 : (lock ∗ m16 ∗ m32 ∗ slot ∗ pUninit ∗ m0 ∗ m8 ∗ m24 ∗ m28 ∗
      (g1 ∗ g2 ∗ g3 ∗ g5 ∗ g6 ∗ g7 ∗ g8 ∗ rest)) ⊢
      ((m0 ∗ m8 ∗ m16 ∗ m24 ∗ m28 ∗ m32) ∗
       (slot ∗ (g1 ∗ g2 ∗ g3 ∗ g5 ∗ g6 ∗ g7 ∗ g8 ∗ rest)) ∗ (pUninit ∗ lock)) := by
    generalize (g1 ∗ g2 ∗ g3 ∗ g5 ∗ g6 ∗ g7 ∗ g8 ∗ rest) = tail
    sep_perm
  have h2 : (slot ∗ (g1 ∗ g2 ∗ g3 ∗ g5 ∗ g6 ∗ g7 ∗ g8 ∗ rest)) ⊢
      ((g1 ∗ g2 ∗ g3 ∗ slot ∗ g5 ∗ g6 ∗ g7 ∗ g8) ∗ rest) := by
    sep_perm
  refine X86.Entails.trans h1 (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans (X86.sepConj_mono_left _ h2) ?_
  sep_perm

private theorem large_mmap_pg_props {req off : Nat} (hReqLo : Pure.MMAP_THRESHOLD ≤ req) :
    let pgSize := AsmCore.pageAlignUp (req + 20)
    let mapPages := pgSize / 4096
    pgSize = mapPages * 4096 ∧ 0 < mapPages ∧
    mapPages * 4096 - (16 + 16 * off + req + 4) < 4096 := by
  dsimp only [AsmCore.pageAlignUp, AsmCore.PAGE_SIZE, Pure.MMAP_THRESHOLD] at hReqLo ⊢
  omega

private theorem large_mmap_ptr_align {base : BitVec 64} {mapPages req off : Nat}
    (hBasePg : base.toNat % 4096 = 0)
    (hBaseLim : base.toNat + mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hFit : 16 * off + req + 4 ≤ mapPages * 4096 - 16) :
    let ptr := base + BitVec.ofNat 64 (16 + 16 * off)
    ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
    ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 := by
  have hXLim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
  have hSumLt : base.toNat + (16 + 16 * off) < 2 ^ 64 := by omega
  have hPToNat : (base + BitVec.ofNat 64 (16 + 16 * off)).toNat = base.toNat + (16 + 16 * off) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64), Nat.mod_eq_of_lt hSumLt]
  refine ⟨fun h0 => by rw [h0] at hPToNat; simp at hPToNat; omega,
    by rw [hPToNat]; omega, by rw [hPToNat]; omega, by rw [hPToNat]; omega⟩

private theorem mi_nat_le_add_sub {a b c d e : Nat}
    (h1 : a + b ≤ c + (d - e)) (h2 : e ≤ d) : a + e + b ≤ c + d := by omega

private theorem mi_x86_va_limit_le_pure : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by
  decide

private theorem large_mmap_b30_pure_inv
    {physAvail physMeta req off : Nat}
    {st st2 : Pure.MallocngState} {m base : BitVec 64}
    (hAmPost : Pure.AllocMetaPostPure (advanceSeqState st) st2 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysMon : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
      4096 * (advanceSeqState st).metaAreas.length +
        ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail - AsmCore.pageAlignUp (req + 20)))
    (hInv2 : Pure.MallocngStateInv st2) (hVa2 : X86VaBounds st2)
    (hReqLo : Pure.MMAP_THRESHOLD ≤ req) (hPhysPg : AsmCore.pageAlignUp (req + 20) ≤ physAvail)
    (hBaseMin : AsmCore.MMAP_MIN_ADDR ≤ base.toNat) (hBasePg : base.toNat % 4096 = 0)
    (hBaseLim : base.toNat + AsmCore.pageAlignUp (req + 20) ≤ X86_USER_VA_LIMIT.toNat)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hOffLe : off ≤ 255)
    (hFit : 16 * off + req + 4 ≤ AsmCore.pageAlignUp (req + 20) / 4096 * 4096 - 16) :
    let pgSize := AsmCore.pageAlignUp (req + 20)
    let mapPages := pgSize / 4096
    let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    let newG := Pure.mkMmap63Group st2c m base mapPages req off
    let st' := Pure.insertMmap63GroupState st2c newG
    0 < mapPages ∧
    Pure.MallocngStateInv st2c ∧
    X86VaBounds st' ∧
    Pure.MallocngStateInv st' ∧
    4096 * st2c.metaAreas.length + (st2c.groups.map Pure.GroupDesc.physBytes).sum +
      mapPages * 4096 + physMeta ≤ X86_MAX_HEAP_PHYS_INIT ∧
    base.toNat + mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat ∧
    st2c.allocTable = st.allocTable ∧
    st2c.allocTable st2c.nextAllocId = none ∧
    st'.allocTable = (fun k =>
      if k = st2c.nextAllocId then some (Pure.encodeBlockInfo
        { ptr := newG.slotAddr 0 + BitVec.ofNat 64 (16 * off),
          reqSize := req, groupId := st2c.nextGroupId,
          slotIdx := 0, offUnits := off, sc := Pure.MMAP_SC, mapPages := mapPages })
      else st2c.allocTable k) := by
  dsimp only
  let pgSize := AsmCore.pageAlignUp (req + 20)
  let mapPages := pgSize / 4096
  have ⟨hPgEq, hMpPos, hSlackPg⟩ := large_mmap_pg_props (off := off) hReqLo
  let st1 := advanceSeqState st
  have hTbl1 : st1.allocTable = st.allocTable := by
    dsimp only [st1, advanceSeqState]; cases st.seq == 0xff#8 <;> rfl
  have hMa1 : st1.metaAreas = st.metaAreas := by
    dsimp only [st1, advanceSeqState]; cases st.seq == 0xff#8 <;> rfl
  have hGrps1 : st1.groups = st.groups := by
    dsimp only [st1, advanceSeqState]; cases st.seq == 0xff#8 <;> rfl
  have ⟨_, hInit2, hGrps2, _, _, _, _, _, _, _, hNextAid2, hMetaNz, _, _, _,
    hMetaCarved, hMetaNotFree, hMetaFresh, _, _⟩ := hAmPost
  let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
  let newG := Pure.mkMmap63Group st2c m base mapPages req off
  let st' := Pure.insertMmap63GroupState st2c newG
  have hInv2c : Pure.MallocngStateInv st2c :=
    mallocngStateInv_update_seq_ctr hInv2 st2.seq st2.unmapSeq hInv2.2.2.2.2.2.1
      ((st2.mmapCounter + 1) % 2 ^ 32) (Nat.mod_lt _ (Nat.two_pow_pos 32))
  have hVa2c : X86VaBounds st2c := hVa2
  have hBaseNz : base ≠ 0#64 := by
    intro h; rw [h] at hBaseMin; simp [AsmCore.MMAP_MIN_ADDR] at hBaseMin
  have hMinP : Pure.PURE_MMAP_MIN_ADDR ≤ base.toNat := hBaseMin
  have hPhysIns : 4096 * st2c.metaAreas.length +
      (st2c.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096 +
      physMeta ≤ X86_MAX_HEAP_PHYS_INIT := by
    have hMa1' : (advanceSeqState st).metaAreas.length = st.metaAreas.length := by
      dsimp only [st1] at hMa1; rw [hMa1]
    have hGr1' : ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum =
        (st.groups.map Pure.GroupDesc.physBytes).sum := by
      dsimp only [st1] at hGrps1; rw [hGrps1]
    have hMon : 4096 * st2c.metaAreas.length + (st2c.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physAvail - pgSize) := by
      simpa only [st2c, hMa1', hGr1'] using hPhysMon
    rw [← hPgEq]
    exact Nat.le_trans (mi_nat_le_add_sub hMon hPhysPg) hCap0
  have hBaseLimPg : base.toNat + mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat := by
    rw [← hPgEq]; exact hBaseLim
  obtain ⟨hInv', hNone', hTbl'⟩ := Pure.insertMmap63Group_inv hInv2c hInit2
    hMetaNz hMetaCarved hMetaNotFree hMetaFresh
    hBaseNz hMinP hBasePg (Nat.le_trans hBaseLimPg mi_x86_va_limit_le_pure) hMpPos hOffLe
    (by rw [Pure.groupStride_mmap]; exact hFit)
    hSlackPg (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ physMeta) hPhysIns) x86MaxHeapPhysInit_le_pure)
  have hVa' : X86VaBounds st' :=
    x86VaBounds_insertMmap63 hVa2c hMetaVa hBaseLimPg hMpPos
  have hTbl2Eq : st2c.allocTable = st.allocTable := by
    have h1 : st2c.allocTable = st2.allocTable := rfl
    have h2 : st2.allocTable = st1.allocTable := by
      funext k; unfold Pure.MallocngState.allocTable; dsimp only [st1]; rw [hGrps2, hNextAid2]
    rw [h1, h2, hTbl1]
  exact ⟨hMpPos, hInv2c, hVa', hInv', hPhysIns, hBaseLimPg, hTbl2Eq, hNone', hTbl'⟩

private theorem large_mmap_ptr_def (st2c : Pure.MallocngState) (m base : BitVec 64)
    (mapPages req off : Nat) :
    (Pure.mkMmap63Group st2c m base mapPages req off).slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off) =
      base + BitVec.ofNat 64 (16 + 16 * off) := by
  unfold Pure.GroupDesc.slotAddr Pure.mkMmap63Group Pure.UNIT
  simp only [Nat.zero_mul, Nat.add_zero]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem large_mmap_phys_sum (st2c : Pure.MallocngState) (m base : BitVec 64)
    (mapPages req off : Nat) :
    ((Pure.insertMmap63GroupState st2c (Pure.mkMmap63Group st2c m base mapPages req off)).groups.map
      Pure.GroupDesc.physBytes).sum =
      (st2c.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096 := by
  change ((st2c.groups ++ [Pure.mkMmap63Group st2c m base mapPages req off]).map
    Pure.GroupDesc.physBytes).sum = _
  rw [List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Pure.mkMmap63Group, Pure.GroupDesc.physBytes]

private theorem large_mmap_b30_tail
    {st st2c : Pure.MallocngState} {m base : BitVec 64} {mapPages req off : Nat}
    (hBasePg : base.toNat % 4096 = 0)
    (hBaseLimPg : base.toNat + mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hFit : 16 * off + req + 4 ≤ mapPages * 4096 - 16)
    (hTbl2Eq : st2c.allocTable = st.allocTable)
    (hNone' : st2c.allocTable st2c.nextAllocId = none)
    (hTbl' : (Pure.insertMmap63GroupState st2c (Pure.mkMmap63Group st2c m base mapPages req off)).allocTable =
      (fun k =>
        if k = st2c.nextAllocId then some (Pure.encodeBlockInfo
          { ptr := (Pure.mkMmap63Group st2c m base mapPages req off).slotAddr 0 + BitVec.ofNat 64 (16 * off),
            reqSize := req, groupId := st2c.nextGroupId,
            slotIdx := 0, offUnits := off, sc := Pure.MMAP_SC, mapPages := mapPages })
        else st2c.allocTable k)) :
    let newG := Pure.mkMmap63Group st2c m base mapPages req off
    let st' := Pure.insertMmap63GroupState st2c newG
    let ptr := newG.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off)
    ∃ (hgPos : st2c.groups.length < st'.groups.length)
        (hidx : 0 < (st'.groups[st2c.groups.length]'hgPos).slots.length),
      let g := st'.groups[st2c.groups.length]'hgPos
      ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off) ∧
      g.slots[0]'hidx = .userAlloc st2c.nextAllocId req off ∧
      ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      st.allocTable st2c.nextAllocId = none ∧
      st'.allocTable = (fun k =>
        if k = st2c.nextAllocId then some (Pure.encodeBlockInfo
          { ptr := ptr, reqSize := req, groupId := g.groupId,
            slotIdx := 0, offUnits := off, sc := g.sc, mapPages := g.mapPages })
        else st.allocTable k) := by
  dsimp only
  let newG := Pure.mkMmap63Group st2c m base mapPages req off
  let st' := Pure.insertMmap63GroupState st2c newG
  let ptr := newG.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off)
  have hgPos' : st2c.groups.length < st'.groups.length := by
    change st2c.groups.length < (st2c.groups ++ [newG]).length
    rw [List.length_append]; exact Nat.lt_succ_self _
  have hGetNew : st'.groups[st2c.groups.length]'hgPos' = newG := by
    simp [st', Pure.insertMmap63GroupState]
  have hIdx0 : 0 < newG.slots.length := Nat.zero_lt_one
  have hPtrAlign : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 := by
    rw [show ptr = base + BitVec.ofNat 64 (16 + 16 * off) from large_mmap_ptr_def st2c m base mapPages req off]
    exact large_mmap_ptr_align hBasePg hBaseLimPg hFit
  refine ⟨hgPos', by rw [hGetNew]; exact hIdx0, ?_⟩
  have hGetNew' : (Pure.insertMmap63GroupState st2c newG).groups[st2c.groups.length]'hgPos' = newG := hGetNew
  dsimp only [newG] at hGetNew'
  have hTblFinal : st'.allocTable = (fun k =>
      if k = st2c.nextAllocId then some (Pure.encodeBlockInfo
        { ptr := ptr, reqSize := req, groupId := newG.groupId,
          slotIdx := 0, offUnits := off, sc := newG.sc, mapPages := newG.mapPages })
      else st.allocTable k) := by
    rw [hTbl', hTbl2Eq]; rfl
  refine ⟨by rw [hGetNew'], by simp only [hGetNew']; rfl,
    hPtrAlign.1, hPtrAlign.2.1, hPtrAlign.2.2.1, hPtrAlign.2.2.2,
    by rw [← hTbl2Eq]; exact hNone',
    by rw [hGetNew']; exact hTblFinal⟩

private theorem large_mmap_b30_pure
    {physAvail physMeta slotsMeta req off : Nat}
    {st st2 : Pure.MallocngState} {m base : BitVec 64}
    {MetaPost : Pure.MallocngState → Nat → Nat → Prop}
    (hAmPost : Pure.AllocMetaPostPure (advanceSeqState st) st2 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysMon : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
      4096 * (advanceSeqState st).metaAreas.length +
        ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail - AsmCore.pageAlignUp (req + 20)))
    (hMetaPostP : MetaPost st2 physMeta slotsMeta)
    (hInv2 : Pure.MallocngStateInv st2) (hVa2 : X86VaBounds st2)
    (hReqLo : Pure.MMAP_THRESHOLD ≤ req) (hPhysPg : AsmCore.pageAlignUp (req + 20) ≤ physAvail)
    (hBaseMin : AsmCore.MMAP_MIN_ADDR ≤ base.toNat) (hBasePg : base.toNat % 4096 = 0)
    (hBaseLim : base.toNat + AsmCore.pageAlignUp (req + 20) ≤ X86_USER_VA_LIMIT.toNat)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hOffLe : off ≤ 255)
    (hFit : 16 * off + req + 4 ≤ AsmCore.pageAlignUp (req + 20) / 4096 * 4096 - 16) :
    let pgSize := AsmCore.pageAlignUp (req + 20)
    let mapPages := pgSize / 4096
    let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    let newG := Pure.mkMmap63Group st2c m base mapPages req off
    let st' := Pure.insertMmap63GroupState st2c newG
    let ptr := newG.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off)
    0 < mapPages ∧
    Pure.MallocngStateInv st2c ∧
    X86VaBounds st' ∧
    (Pure.MallocngStateInv st' ∧
      4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
        X86_MAX_HEAP_PHYS_INIT ∧
      Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
      MetaPost st2 physMeta slotsMeta ∧
      newG = Pure.mkMmap63Group st2c m base (AsmCore.pageAlignUp (req + 20) / 4096) req off ∧
      st' = Pure.insertMmap63GroupState st2c newG ∧
      ∃ (hgPos : st2c.groups.length < st'.groups.length)
          (hidx : 0 < (st'.groups[st2c.groups.length]'hgPos).slots.length),
        let g := st'.groups[st2c.groups.length]'hgPos
        ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off) ∧
        g.slots[0]'hidx = .userAlloc st2c.nextAllocId req off ∧
        ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        st.allocTable st2c.nextAllocId = none ∧
        st'.allocTable = (fun k =>
          if k = st2c.nextAllocId then some (Pure.encodeBlockInfo
            { ptr := ptr, reqSize := req, groupId := g.groupId,
              slotIdx := 0, offUnits := off, sc := g.sc, mapPages := g.mapPages })
          else st.allocTable k)) := by
  dsimp only
  let pgSize := AsmCore.pageAlignUp (req + 20)
  let mapPages := pgSize / 4096
  let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
  obtain ⟨hMpPos, hInv2c, hVa', hInv', hPhysIns, hBaseLimPg, hTbl2Eq, hNone', hTbl'⟩ :=
    large_mmap_b30_pure_inv hAmPost hMetaVa hPhysMon hInv2 hVa2 hReqLo hPhysPg
      hBaseMin hBasePg hBaseLim hCap0 hOffLe hFit
  have hExtraCap :
      4096 * (Pure.insertMmap63GroupState st2c (Pure.mkMmap63Group st2c m base mapPages req off)).metaAreas.length +
      ((Pure.insertMmap63GroupState st2c (Pure.mkMmap63Group st2c m base mapPages req off)).groups.map
        Pure.GroupDesc.physBytes).sum + physMeta ≤ X86_MAX_HEAP_PHYS_INIT := by
    rw [large_mmap_phys_sum st2c m base mapPages req off, ← Nat.add_assoc]
    exact hPhysIns
  exact ⟨hMpPos, hInv2c, hVa', hInv', hExtraCap, hAmPost, hMetaPostP, rfl, rfl,
    large_mmap_b30_tail hBasePg hBaseLimPg hFit hTbl2Eq hNone' hTbl'⟩

private theorem large_mmap_b30_sep
    {vg : VaGranularity} {pl : LinkPlacement}
    {physMeta slotsMeta mapPages req off : Nat}
    {st2 : Pure.MallocngState} {m base : BitVec 64}
    (hMpPos : 0 < mapPages)
    (hInv2c : Pure.MallocngStateInv { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 })
    (hInv' : Pure.MallocngStateInv
      (Pure.insertMmap63GroupState { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
        (Pure.mkMmap63Group { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 } m base mapPages req off)))
    (hVa' : X86VaBounds
      (Pure.insertMmap63GroupState { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
        (Pure.mkMmap63Group { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 } m base mapPages req off)))
    (hExtraCap : 4096 * (Pure.insertMmap63GroupState { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
        (Pure.mkMmap63Group { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 } m base mapPages req off)).metaAreas.length +
      ((Pure.insertMmap63GroupState { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
        (Pure.mkMmap63Group { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 } m base mapPages req off)).groups.map
        Pure.GroupDesc.physBytes).sum + physMeta ≤ X86_MAX_HEAP_PHYS_INIT)
    (hAvLim2 : 0 < st2.availMetaAreas →
      st2.availMetaAreaBrk.toNat + 4096 * st2.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim2 : st2.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat) :
    let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    let g0 : Pure.GroupDesc := Pure.mkMmap63Group st2c m base mapPages req 0
    let newG := Pure.mkMmap63Group st2c m base mapPages req off
    let st' := Pure.insertMmap63GroupState st2c newG
    let p := g0.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off)
    let ptr := newG.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off)
    (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     X86.ptsToU64 (g0.metaAddr + 16#64) .full g0.groupAddr ∗
     X86.ptsToU64 (g0.metaAddr + 32#64) .full
       (Pure.packMetaFlags g0.lastIdx g0.freeable g0.sc g0.mapPages) ∗
     SlotAt g0 0 (.userAlloc 0 req off) ∗
     X86.ptsToUninit p req ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsTo (m + 24#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsTo (m + 28#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsTo base .full (AsmCore.leBytes64 m) ∗
     X86.ptsToU8 (base + 8#64) .full 0#8 ∗
     X86.ptsToUninit (base + 9#64) 3 ∗
     X86.ptsToU8 (base + BitVec.ofNat 64 (12 + (mapPages * 4096 - 16))) .full 0#8 ∗
     X86.ptsToUninit (base + BitVec.ofNat 64 (13 + (mapPages * 4096 - 16)))
       (mapPages * 4096 - (13 + (mapPages * 4096 - 16))) ∗
     x86VmResources.anonRange base (mapPages * 4096) ∗
     X86.vmaTokenAt vg base (mapPages * 4096) ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st2c ∗
     sepList MetaSlot st2.groups ∗
     sepList (GroupAt x86VmResources vg) st2.groups ∗
     sepList (MetaAreaAt x86VmResources vg st2.secret) st2.metaAreas ∗
     FreeMetaRingSep st2.freeMetaRing ∗
     X86.brkOwn st2.brkStart st2.brkCur ∗
     SlabPool x86VmResources vg physMeta slotsMeta ∗
     (if 0 < st2.availMetaAreas then
       X86.protNoneRange st2.availMetaAreaBrk (4096 * st2.availMetaAreas) else X86.emp)) ⊢
    (X86.ptsToUninit ptr req ∗
     MallocngHeapInv x86VmResources vg pl physMeta slotsMeta st' ∗
     AllocatorExtraInv physMeta st') := by
  dsimp only
  let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
  let g0 : Pure.GroupDesc := Pure.mkMmap63Group st2c m base mapPages req 0
  let newG := Pure.mkMmap63Group st2c m base mapPages req off
  let st' := Pure.insertMmap63GroupState st2c newG
  let ptr := newG.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off)
  have hPtrEqG0 : g0.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off) = ptr := rfl
  have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st' =
      AllocCtx (pl.atomAddr malloc_contextAtomId) st2c :=
    large_mmap_ctx_eq pl hInv2c
  have hNewMetaSlot := large_mmap_new_meta_slot (st2c := st2c) (m := m) (base := base)
    (mapPages := mapPages) (req := req) (off := off)
  have hNewGroupAt := large_mmap_new_group_at (vg := vg) (st2c := st2c) (m := m) (base := base)
    (req := req) (off := off) hMpPos
  have hMetaApp : sepList MetaSlot st'.groups =
      (sepList MetaSlot st2c.groups ∗ MetaSlot newG) := by
    change sepList MetaSlot (st2c.groups ++ [newG]) = _
    rw [sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
  have hGrpApp : sepList (GroupAt x86VmResources vg) st'.groups =
      (sepList (GroupAt x86VmResources vg) st2c.groups ∗ GroupAt x86VmResources vg newG) := by
    change sepList (GroupAt x86VmResources vg) (st2c.groups ++ [newG]) = _
    rw [sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
  unfold MallocngHeapInv AllocatorExtraInv
  rw [hCtxEq, hMetaApp, hGrpApp, hPtrEqG0]
  refine X86.Entails.trans large_mmap_stage1_meta_group ?_
  refine X86.Entails.trans (X86.sepConj_mono hNewMetaSlot (X86.sepConj_mono_left _ hNewGroupAt)) ?_
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _
    (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨hInv', hVa'⟩ X86.Entails.rfl)
      (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
        (X86.sepConj_mono_right _ (X86.pure_intro ⟨hExtraCap, hAvLim2, hBrkLim2⟩)))))
  dsimp only [st', Pure.insertMmap63GroupState, st2c, g0, Pure.mkMmap63Group]
  sep_perm

private theorem large_mmap_b30_reassemble
    {vg : VaGranularity} {pl : LinkPlacement} {post : List Val → X86.SepProp}
    {physAvail physMeta slotsMeta req off : Nat}
    {st st2 : Pure.MallocngState} {m base : BitVec 64}
    {MetaPost : Pure.MallocngState → Nat → Nat → Prop}
    (hAmPost : Pure.AllocMetaPostPure (advanceSeqState st) st2 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysMon : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
      4096 * (advanceSeqState st).metaAreas.length +
        ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail - AsmCore.pageAlignUp (req + 20)))
    (hMetaPostP : MetaPost st2 physMeta slotsMeta)
    (hInv2 : Pure.MallocngStateInv st2) (hVa2 : X86VaBounds st2)
    (hAvLim2 : 0 < st2.availMetaAreas →
      st2.availMetaAreaBrk.toNat + 4096 * st2.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim2 : st2.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hReqLo : Pure.MMAP_THRESHOLD ≤ req) (hPhysPg : AsmCore.pageAlignUp (req + 20) ≤ physAvail)
    (hBaseMin : AsmCore.MMAP_MIN_ADDR ≤ base.toNat) (hBasePg : base.toNat % 4096 = 0)
    (hBaseLim : base.toNat + AsmCore.pageAlignUp (req + 20) ≤ X86_USER_VA_LIMIT.toNat)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hOffLe : off ≤ 255)
    (hFit : 16 * off + req + 4 ≤ AsmCore.pageAlignUp (req + 20) / 4096 * 4096 - 16)
    (hPost : ∀ (st2' st' : Pure.MallocngState) (m' base' ptr : BitVec 64)
        (newG : Pure.GroupDesc) (gPos aid offUnits physRem slotsRem : Nat),
      (Pure.MallocngStateInv st' ∧
        4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
          X86_MAX_HEAP_PHYS_INIT ∧
        Pure.AllocMetaPostPure (advanceSeqState st) st2' m' ∧
        MetaPost st2' physRem slotsRem ∧
        let st2c : Pure.MallocngState := { st2' with mmapCounter := (st2'.mmapCounter + 1) % 2 ^ 32 }
        newG = Pure.mkMmap63Group st2c m' base' (AsmCore.pageAlignUp (req + 20) / 4096) req offUnits ∧
        st' = Pure.insertMmap63GroupState st2c newG ∧
        ∃ (hgPos : gPos < st'.groups.length)
            (hidx : 0 < (st'.groups[gPos]'hgPos).slots.length),
          let g := st'.groups[gPos]'hgPos
          ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
          g.slots[0]'hidx = .userAlloc aid req offUnits ∧
          ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          st.allocTable aid = none ∧
          st'.allocTable = (fun k =>
            if k = aid then some (Pure.encodeBlockInfo
              { ptr := ptr, reqSize := req, groupId := g.groupId,
                slotIdx := 0, offUnits := offUnits, sc := g.sc, mapPages := g.mapPages })
            else st.allocTable k)) →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st') ⊢ post [.int .w64 ptr]) :
    let pgSize := AsmCore.pageAlignUp (req + 20)
    let mapPages := pgSize / 4096
    let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    let g0 : Pure.GroupDesc := Pure.mkMmap63Group st2c m base mapPages req 0
    let p := g0.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * off)
    (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     X86.ptsToU64 (g0.metaAddr + 16#64) .full g0.groupAddr ∗
     X86.ptsToU64 (g0.metaAddr + 32#64) .full
       (Pure.packMetaFlags g0.lastIdx g0.freeable g0.sc g0.mapPages) ∗
     SlotAt g0 0 (.userAlloc 0 req off) ∗
     X86.ptsToUninit p req ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsTo (m + 24#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsTo (m + 28#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsTo base .full (AsmCore.leBytes64 m) ∗
     X86.ptsToU8 (base + 8#64) .full 0#8 ∗
     X86.ptsToUninit (base + 9#64) 3 ∗
     X86.ptsToU8 (base + BitVec.ofNat 64 (12 + (mapPages * 4096 - 16))) .full 0#8 ∗
     X86.ptsToUninit (base + BitVec.ofNat 64 (13 + (mapPages * 4096 - 16)))
       (mapPages * 4096 - (13 + (mapPages * 4096 - 16))) ∗
     x86VmResources.anonRange base (mapPages * 4096) ∗
     X86.vmaTokenAt vg base (mapPages * 4096) ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st2c ∗
     sepList MetaSlot st2.groups ∗
     sepList (GroupAt x86VmResources vg) st2.groups ∗
     sepList (MetaAreaAt x86VmResources vg st2.secret) st2.metaAreas ∗
     FreeMetaRingSep st2.freeMetaRing ∗
     X86.brkOwn st2.brkStart st2.brkCur ∗
     SlabPool x86VmResources vg physMeta slotsMeta ∗
     (if 0 < st2.availMetaAreas then
       X86.protNoneRange st2.availMetaAreaBrk (4096 * st2.availMetaAreas) else X86.emp)) ⊢
    post [.int .w64 p] := by
  dsimp only
  have ⟨hMpPos, hInv2c, hVa', hPostPure⟩ :=
    large_mmap_b30_pure hAmPost hMetaVa hPhysMon hMetaPostP hInv2 hVa2
      hReqLo hPhysPg hBaseMin hBasePg hBaseLim hCap0 hOffLe hFit
  exact X86.Entails.trans
    (large_mmap_b30_sep hMpPos hInv2c hPostPure.1 hVa' hPostPure.2.1 hAvLim2 hBrkLim2)
    (hPost st2 _ m base _ _ _ _ off physMeta slotsMeta hPostPure)

/-- `B29 -> B30 -> B21` post-`seq` continuation of `large_mmap_b25_wp`:
    calls `__malloc_alloc_meta`, initializes the `sc = 63` descriptor, and commits via `enframe_b48_wp`. -/
private theorem large_mmap_b29_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement} {physAvail slotsAvail req : Nat}
    {st : Pure.MallocngState} {base : BitVec 64} {u0 : Val}
    {MetaPost : Pure.MallocngState → Nat → Nat → Prop} {metaSpec : V4CallSpec X86.SepProp}
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hNone7 : P.fns 7 = none)
    (hNone11 : P.fns 11 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallAllocMeta : x86V4Arch.hasCall env 11 ccSysv6 metaSpec)
    (hMetaPre : ∀ args,
      (UnlockedHeapInv x86VmResources vg pl (physAvail - AsmCore.pageAlignUp (req + 20))
        (slotsAvail - 2) (advanceSeqState st) ∗
       AllocatorExtraInv (physAvail - AsmCore.pageAlignUp (req + 20)) (advanceSeqState st)) ⊢
      metaSpec.pre args)
    (hMetaPost : ∀ args rets,
      metaSpec.post args rets ⊢
        ∃ₛ (m : BitVec 64) (st2 : Pure.MallocngState) (physMeta slotsMeta : Nat)
            (oldFlags : Option (BitVec 64)),
          ⌜rets = [.int .w64 m] ∧
            Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
            m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
            4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
              4096 * (advanceSeqState st).metaAreas.length +
                ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum +
                (physAvail - AsmCore.pageAlignUp (req + 20)) ∧
            MetaPost st2 physMeta slotsMeta⌝ ∗
          X86.ptsToU64 m .full 0#64 ∗
          X86.ptsToU64 (m + 8#64) .full 0#64 ∗
          X86.ptsToUninit (m + 16#64) 16 ∗
          optU64 (m + 32#64) oldFlags ∗
          UnlockedHeapInv x86VmResources vg pl physMeta slotsMeta st2 ∗
          AllocatorExtraInv physMeta st2)
    (hReqLo : Pure.MMAP_THRESHOLD ≤ req)
    (hReqHi : req ≤ Pure.MAX_MALLOC_REQ)
    (hPhysPg : AsmCore.pageAlignUp (req + 20) ≤ physAvail)
    (hBaseMin : AsmCore.MMAP_MIN_ADDR ≤ base.toNat)
    (hBasePg : base.toNat % 4096 = 0)
    (hBaseLim : base.toNat + AsmCore.pageAlignUp (req + 20) ≤ X86_USER_VA_LIMIT.toNat)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hPost : ∀ (st2 st' : Pure.MallocngState) (m base' ptr : BitVec 64)
        (newG : Pure.GroupDesc) (gPos aid offUnits physRem slotsRem : Nat),
      (Pure.MallocngStateInv st' ∧
        4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
          X86_MAX_HEAP_PHYS_INIT ∧
        Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
        MetaPost st2 physRem slotsRem ∧
        let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
        newG = Pure.mkMmap63Group st2c m base' (AsmCore.pageAlignUp (req + 20) / 4096) req offUnits ∧
        st' = Pure.insertMmap63GroupState st2c newG ∧
        ∃ (hgPos : gPos < st'.groups.length)
            (hidx : 0 < (st'.groups[gPos]'hgPos).slots.length),
          let g := st'.groups[gPos]'hgPos
          ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
          g.slots[0]'hidx = .userAlloc aid req offUnits ∧
          ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          st.allocTable aid = none ∧
          st'.allocTable = (fun k =>
            if k = aid then some (Pure.encodeBlockInfo
              { ptr := ptr, reqSize := req, groupId := g.groupId,
                slotIdx := 0, offUnits := offUnits, sc := g.sc, mapPages := g.mapPages })
            else st.allocTable k)) →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st') ⊢ post [.int .w64 ptr]) :
    let pgSize := AsmCore.pageAlignUp (req + 20)
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     X86.ptsTo base .full (List.replicate pgSize 0#8) ∗
     x86VmResources.anonRange base pgSize ∗
     X86.vmaTokenAt vg base pgSize ∗
     UnlockedHeapInv x86VmResources vg pl (physAvail - pgSize) (slotsAvail - 2) (advanceSeqState st) ∗
     AllocatorExtraInv (physAvail - pgSize) (advanceSeqState st)) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 29
      [u0, .int .w64 (BitVec.ofNat 64 req), .int .w64 base,
       .int .w64 (BitVec.ofNat 64 req + 20#64)] := by
    dsimp only
    let pgSize := AsmCore.pageAlignUp (req + 20)
    let mapPages := pgSize / 4096
    have hPgEq : pgSize = mapPages * 4096 := by
      dsimp only [pgSize, mapPages, AsmCore.pageAlignUp, AsmCore.PAGE_SIZE]; omega
    have hMpPos : 0 < mapPages := by
      dsimp only [mapPages, pgSize, AsmCore.pageAlignUp, AsmCore.PAGE_SIZE, Pure.MMAP_THRESHOLD] at hReqLo ⊢
      omega
    let st1 := advanceSeqState st
    have hTbl1 : st1.allocTable = st.allocTable := by
      dsimp only [st1, advanceSeqState]; cases st.seq == 0xff#8 <;> rfl
    have hMa1 : st1.metaAreas = st.metaAreas := by
      dsimp only [st1, advanceSeqState]; cases st.seq == 0xff#8 <;> rfl
    have hGrps1 : st1.groups = st.groups := by
      dsimp only [st1, advanceSeqState]; cases st.seq == 0xff#8 <;> rfl
    prog_steps_block 1; repeat prog_pure
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch x86V4Arch .erased P env cfg onExit) fun _ _ => ?_
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch x86V4Arch .erased P env cfg onExit) fun _ _ => ?_
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch x86V4Arch .erased P env cfg onExit) fun _ _ => ?_
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch x86V4Arch .erased P env cfg onExit) fun _ _ => ?_
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch x86V4Arch .erased P env cfg onExit) fun _ _ => ?_
    refine wpProgOps_call_ext (A := x86V4Arch) (P := P) hNone11 hCallAllocMeta
      (F := RODataAtomLoaded malloc_size_classesAtom pl ∗
            X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
            X86.ptsTo base .full (List.replicate pgSize 0#8) ∗
            x86VmResources.anonRange base pgSize ∗
            X86.vmaTokenAt vg base pgSize)
      (by
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((UnlockedHeapInv x86VmResources vg pl (physAvail - pgSize) (slotsAvail - 2) (advanceSeqState st) ∗
                AllocatorExtraInv (physAvail - pgSize) (advanceSeqState st)) ∗ _)) ?_
        exact X86.sepConj_mono_left _ (hMetaPre _))
      fun retsM => ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hMetaPost _ retsM)) ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun m => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun st2 => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun physMeta => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun slotsMeta => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun oldFlags => ?_
    rw [X86.sepConj_assoc]
    refine X86.pure_sepConj_elim_left fun ⟨hRetsMEq, hAmPost, hMetaVa, hPhysMon, hMetaPostP⟩ => ?_
    subst hRetsMEq
    have ⟨_, hInit2, hGrps2, _, _, _, _, _, _, _, hNextAid2, hMetaNz, _, _, _,
      hMetaCarved, hMetaNotFree, hMetaFresh, _, _⟩ := hAmPost
    have hMetaNe0 : (m == 0#64) = false := beq_false_of_ne hMetaNz
    have hMetaAndEq : (m &&& m == 0#64) = false := by rw [BitVec.and_self]; exact hMetaNe0
    prog_steps
    simp only [L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
      List.length_nil, List.getD, List.getElem?_cons_zero,
      Option.getD_some, ↓reduceDIte, W.bits, hMetaAndEq,
      Bool.false_eq_true, ↓reduceIte]
    -- `B30`: initialize `m` (40 B) and `base` (`g->meta = m`), bump `ctx.mmap_counter` -> `B21`
    have hSplit16 :
        X86.ptsToUninit (m + 16#64) 16 =
          (X86.ptsToUninit (m + 16#64) 8 ∗
           X86.ptsToUninit (m + 24#64) 4 ∗
           X86.ptsToUninit (m + 28#64) 4) := by
      have h1 := X86.ptsToUninit_add (addr := m + 16#64) (n := 8) (m := 8) (by decide)
      have h2 := X86.ptsToUninit_add (addr := m + 24#64) (n := 4) (m := 4) (by decide)
      have ha1 : m + 16#64 + 8#64 = m + 24#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : m + 24#64 + 4#64 = m + 28#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1] at h1; rw [ha2] at h2
      rw [show (16 : Nat) = 8 + 8 from rfl, h1, show (8 : Nat) = 4 + 4 from rfl, h2]
    unfold UnlockedHeapInv AllocatorExtraInv
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜Pure.MallocngStateInv st2 ∧ X86VaBounds st2⌝ ∗
           ⌜4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
             physMeta ≤ X86_MAX_HEAP_PHYS_INIT ∧
            (0 < st2.availMetaAreas →
              st2.availMetaAreaBrk.toNat + 4096 * st2.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
            st2.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hInv2, hVa2⟩ => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hCap2, hAvLim2, hBrkLim2⟩ => ?_
    -- Split zero-filled `mmap` region into `g->meta` + `active_idx` + `SlotAt` + end-canary + tail
    have hXLim : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
    have hLim64 : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
    have hGroupSplit := mmap63_zero_group_split_bupd base mapPages hMpPos (by omega)
    rw [hPgEq, hSplit16]
    obtain ⟨Fmc, hMcOld, hMcNew⟩ := mi_allocCtx_focus_mmapCounter (pl.atomAddr malloc_contextAtomId) st2
    rw [hMcOld]
    prog_steps_block 1; repeat prog_pure
    -- Fire `hGroupSplit` right before `Store 1` (`ElimBupd` instance on `wpOps (.store ...)`)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo base .full (List.replicate (mapPages * 4096) 0#8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hGroupSplit) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.Entails.trans (X86.bupd_mono ?_)
      (instElimBupdWpOpsStore
        (A := progArch x86V4Arch .erased P env cfg onExit) env cfg ab onExit _ _ _ _ _ _).1
    -- Store 1: `m + 16 := base` (`u64`)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (m + 16#64) 8 ∗ _)) ?_
    refine wpOps_store_u64_uninit (v := base) (by simp [envGet]) (by simp [envGet]) ?_
    repeat prog_pure
    -- Store 2: `base := m` (`u64`)
    refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
      _ ⊢ (X86.ptsTo base .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
    refine wpOps_store_u64_full (v := m) (by simp [envGet]) rfl (by simp [envGet]) ?_
    repeat prog_pure
    -- Store 3: `m + 28 := 0#32` (`u32`)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (m + 28#64) 4 ∗ _)) ?_
    refine wpOps_store_u32_uninit (v := 0#32) (by simp [envGet]) (by simp [envGet]) ?_
    repeat prog_pure
    -- Store 4: `m + 24 := 0#32` (`u32`)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (m + 24#64) 4 ∗ _)) ?_
    refine wpOps_store_u32_uninit (v := 0#32) (by simp [envGet]) (by simp [envGet]) ?_
    repeat prog_pure
    -- Store 5: `m + 32 := packMetaFlags 0 true 63 mapPages` (`u64`)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (optU64 (m + 32#64) oldFlags ∗ _)) ?_
    refine wpOps_store_optU64 (by simp [envGet]) rfl ?_
    repeat prog_pure
    -- Load `ctx.mmap_counter` (`u32`) at `ctxAddr + 12`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
            .full (AsmCore.leBytes32 (BitVec.ofNat 32 st2.mmapCounter)) ∗ _)) ?_
    refine wpOps_load_u32_w32 (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx5]) ?_
    repeat prog_pure
    -- Store `ctx.mmap_counter + 1` (`u32`) at `ctxAddr + 12`
    refine wpOps_store_u32_full (v := BitVec.ofNat 32 ((st2.mmapCounter + 1) % 2 ^ 32)) (by
      simp only [envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx5])
      rfl (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.int.injEq, true_and]
        have hLt : st2.mmapCounter < 2 ^ 32 := hInv2.2.1
        dsimp only [W.bits]
        have hEq : BitVec.ofNat 32 ((st2.mmapCounter + 1) % 2 ^ 32) =
            BitVec.ofNat 32 st2.mmapCounter + 1#32 := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hLt]
        exact heq_of_eq (by rw [hEq, mi_bv32_trunc_zext_add1])) ?_
    prog_steps_block 6
    have hFlagsEq : ((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64 =
        Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages :=
      mmap63_flags_eq req hReqHi
    rw [hFlagsEq]
    let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    have hRefoldCtx :
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
          .full (AsmCore.leBytes32 (BitVec.ofNat 32 ((st2.mmapCounter + 1) % 2 ^ 32))) ∗ Fmc) =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st2c := hMcNew _
    let g0 : Pure.GroupDesc := Pure.mkMmap63Group st2c m base mapPages req 0
    have hStrG0 : g0.stride = mapPages * 4096 - 16 := Pure.groupStride_mmap
    obtain ⟨hMpLt, hSlackLt31', hFit0', hStrMod16', hStrLt'⟩ := mi_mmap_g0_bounds hReqLo hBaseLim
    have hSlackLt31 : g0.stride - 4 - req < 2 ^ 31 := by rw [hStrG0]; exact hSlackLt31'
    have hFit0 : req + 4 ≤ g0.stride := by rw [hStrG0]; exact hFit0'
    have hStrMod16 : g0.stride % 16 = 0 := by rw [hStrG0]; exact hStrMod16'
    have hStrLt : g0.stride < Pure.PURE_USER_VA_LIMIT := by rw [hStrG0]; exact hStrLt'
    have hSlottedSc : (g0.lastIdx ≠ 0 ∨ g0.mapPages = 0) → g0.sc < 48 := fun h => by
      dsimp only [g0, Pure.mkMmap63Group] at h; omega
    have hSlot0Eq :
        (X86.ptsTo (base + 16#64 + 18446744073709551612#64) .full [0#8] ∗
         X86.ptsTo (base + 16#64 + 18446744073709551613#64) .full [0#8] ∗
         X86.ptsTo (base + 16#64 + 18446744073709551614#64) .full (AsmCore.leBytes16 0#16) ∗
         X86.ptsToUninit (base + 16#64) (mapPages * 4096 - 16 - 4)) ⊢
        SlotAt g0 0 (.free (some (0#8, 0#16))) := by
      unfold SlotAt Pure.GroupDesc.slotAddr Pure.GroupDesc.stride
      dsimp only [g0, Pure.mkMmap63Group]
      rw [Pure.groupStride_mmap]
      have ha0 : base + BitVec.ofNat 64 (16 + 0 * (mapPages * 4096 - 16)) = base + 16#64 := by
        simp only [Nat.zero_mul, Nat.add_zero]
      rw [ha0, mi_bv64_neg4_eq, mi_bv64_neg3_eq, mi_bv64_neg2_eq]
      have hA1 : X86.ptsTo (base + 16#64 - 4#64) .full [0#8, 0#8] =
          (X86.ptsTo (base + 16#64 - 4#64) .full [0#8] ∗
           X86.ptsTo ((base + 16#64 - 4#64) + 1#64) .full [0#8]) := by
        simpa using X86.ptsTo_append (addr := base + 16#64 - 4#64) (q := .full)
          (bs1 := [0#8]) (bs2 := [0#8]) (by decide)
      have hA2 : X86.ptsTo (base + 16#64 - 4#64) .full ([0#8, 0#8] ++ AsmCore.leBytes16 0#16) =
          (X86.ptsTo (base + 16#64 - 4#64) .full [0#8, 0#8] ∗
           X86.ptsTo ((base + 16#64 - 4#64) + 2#64) .full (AsmCore.leBytes16 0#16)) := by
        simpa using X86.ptsTo_append (addr := base + 16#64 - 4#64) (q := .full)
          (bs1 := [0#8, 0#8]) (bs2 := AsmCore.leBytes16 0#16) (by decide)
      rw [hA2, hA1]
      sep_perm
    refine X86.Entails.trans (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
                .full (AsmCore.leBytes32 (BitVec.ofNat 32 ((st2.mmapCounter + 1) % 2 ^ 32))) ∗ Fmc) ∗ _)) ?_
      rw [hRefoldCtx]
      unfold X86.ptsToU64
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
             X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
             X86.ptsTo (g0.metaAddr + 16#64) .full (AsmCore.leBytes64 g0.groupAddr) ∗
             X86.ptsTo (g0.metaAddr + 32#64) .full
               (AsmCore.leBytes64 (Pure.packMetaFlags g0.lastIdx g0.freeable g0.sc g0.mapPages)) ∗
             (X86.ptsTo (base + 16#64 + 18446744073709551612#64) .full [0#8] ∗
              X86.ptsTo (base + 16#64 + 18446744073709551613#64) .full [0#8] ∗
              X86.ptsTo (base + 16#64 + 18446744073709551614#64) .full (AsmCore.leBytes16 0#16) ∗
              X86.ptsToUninit (base + 16#64) (mapPages * 4096 - 16 - 4)) ∗
             (X86.ptsTo m .full (AsmCore.leBytes64 0#64) ∗
              X86.ptsTo (m + 8#64) .full (AsmCore.leBytes64 0#64) ∗
              X86.ptsTo (m + 24#64) .full (AsmCore.leBytes32 0#32) ∗
              X86.ptsTo (m + 28#64) .full (AsmCore.leBytes32 0#32) ∗
              X86.ptsTo base .full (AsmCore.leBytes64 m) ∗
              X86.ptsToU8 (base + 8#64) .full 0#8 ∗
              X86.ptsToUninit (base + 9#64) 3 ∗
              X86.ptsToU8 (base + BitVec.ofNat 64 (12 + (mapPages * 4096 - 16))) .full 0#8 ∗
              X86.ptsToUninit (base + BitVec.ofNat 64 (13 + (mapPages * 4096 - 16)))
                (mapPages * 4096 - (13 + (mapPages * 4096 - 16))) ∗
              x86VmResources.anonRange base (mapPages * 4096) ∗
              X86.vmaTokenAt vg base (mapPages * 4096) ∗
              AllocCtx (pl.atomAddr malloc_contextAtomId) st2c ∗
              sepList MetaSlot st2.groups ∗
              sepList (GroupAt x86VmResources vg) st2.groups ∗
              sepList (MetaAreaAt x86VmResources vg st2.secret) st2.metaAreas ∗
              FreeMetaRingSep st2.freeMetaRing ∗
              X86.brkOwn st2.brkStart st2.brkCur ∗
              SlabPool x86VmResources vg physMeta slotsMeta ∗
              (if 0 < st2.availMetaAreas then
                X86.protNoneRange st2.availMetaAreaBrk (4096 * st2.availMetaAreas) else X86.emp)))) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSlot0Eq)))) :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
           X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
           X86.ptsToU64 (g0.metaAddr + 16#64) .full g0.groupAddr ∗
           X86.ptsToU64 (g0.metaAddr + 32#64) .full
             (Pure.packMetaFlags g0.lastIdx g0.freeable g0.sc g0.mapPages) ∗
           SlotAt g0 0 (.free (some (0#8, 0#16))) ∗
           (X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsTo (m + 24#64) .full (AsmCore.leBytes32 0#32) ∗
            X86.ptsTo (m + 28#64) .full (AsmCore.leBytes32 0#32) ∗
            X86.ptsTo base .full (AsmCore.leBytes64 m) ∗
            X86.ptsToU8 (base + 8#64) .full 0#8 ∗
            X86.ptsToUninit (base + 9#64) 3 ∗
            X86.ptsToU8 (base + BitVec.ofNat 64 (12 + (mapPages * 4096 - 16))) .full 0#8 ∗
            X86.ptsToUninit (base + BitVec.ofNat 64 (13 + (mapPages * 4096 - 16)))
              (mapPages * 4096 - (13 + (mapPages * 4096 - 16))) ∗
            x86VmResources.anonRange base (mapPages * 4096) ∗
            X86.vmaTokenAt vg base (mapPages * 4096) ∗
            AllocCtx (pl.atomAddr malloc_contextAtomId) st2c ∗
            sepList MetaSlot st2.groups ∗
            sepList (GroupAt x86VmResources vg) st2.groups ∗
            sepList (MetaAreaAt x86VmResources vg st2.secret) st2.metaAreas ∗
            FreeMetaRingSep st2.freeMetaRing ∗
            X86.brkOwn st2.brkStart st2.brkCur ∗
            SlabPool x86VmResources vg physMeta slotsMeta ∗
            (if 0 < st2.availMetaAreas then
              X86.protNoneRange st2.availMetaAreaBrk (4096 * st2.availMetaAreas) else X86.emp)))) ?_
    refine enframe_b21_wp hSymSc hSymLock hNone7 hCallUnlock (by omega)
      (by dsimp only [g0, Pure.mkMmap63Group]; omega)
      (by dsimp only [g0, Pure.mkMmap63Group, Pure.MMAP_SC]; omega)
      hSlottedSc hFit0 hStrMod16 hStrLt hMpLt hSlackLt31 (by omega)
      fun off hOffLe hFit =>
        large_mmap_b30_reassemble hAmPost hMetaVa hPhysMon hMetaPostP hInv2 hVa2
          hAvLim2 hBrkLim2 hReqLo hPhysPg hBaseMin hBasePg hBaseLim hCap0
          hOffLe (by rw [← hStrG0]; exact hFit) hPost

/-- Large individual-`mmap` path (`B25..B34 -> B21 -> ... -> B54`) for `MMAP_THRESHOLD ≤ req ≤ maxReq`. -/
private theorem large_mmap_b25_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement} {physAvail slotsAvail req : Nat}
    {st : Pure.MallocngState}
    {MetaPost : Pure.MallocngState → Nat → Nat → Prop} {metaSpec : V4CallSpec X86.SepProp}
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymLibc : env.symAddr 3 = pl.symAddr "__libc" + 3#64)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hSymCtx10 : env.symAddr 10 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ)
    (hSymCtx13 : env.symAddr 13 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ)
    (hNone7 : P.fns 7 = none)
    (hNone9 : P.fns 9 = none)
    (hNone11 : P.fns 11 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallMmap : x86V4Arch.hasCall env 9 ccSysv6
      (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)).spec)
    (hCallAllocMeta : x86V4Arch.hasCall env 11 ccSysv6 metaSpec)
    (hMetaPre : ∀ args,
      (UnlockedHeapInv x86VmResources vg pl (physAvail - AsmCore.pageAlignUp (req + 20))
        (slotsAvail - 2) (advanceSeqState st) ∗
       AllocatorExtraInv (physAvail - AsmCore.pageAlignUp (req + 20)) (advanceSeqState st)) ⊢
      metaSpec.pre args)
    (hMetaPost : ∀ args rets,
      metaSpec.post args rets ⊢
        ∃ₛ (m : BitVec 64) (st2 : Pure.MallocngState) (physMeta slotsMeta : Nat)
            (oldFlags : Option (BitVec 64)),
          ⌜rets = [.int .w64 m] ∧
            Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
            m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
            4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
              4096 * (advanceSeqState st).metaAreas.length +
                ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum +
                (physAvail - AsmCore.pageAlignUp (req + 20)) ∧
            MetaPost st2 physMeta slotsMeta⌝ ∗
          X86.ptsToU64 m .full 0#64 ∗
          X86.ptsToU64 (m + 8#64) .full 0#64 ∗
          X86.ptsToUninit (m + 16#64) 16 ∗
          optU64 (m + 32#64) oldFlags ∗
          UnlockedHeapInv x86VmResources vg pl physMeta slotsMeta st2 ∗
          AllocatorExtraInv physMeta st2)
    (hReqLo : Pure.MMAP_THRESHOLD ≤ req)
    (hReqHi : req ≤ Pure.MAX_MALLOC_REQ)
    (hSizeVma : AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes)
    (hPhysPg : AsmCore.pageAlignUp (req + 20) ≤ physAvail)
    (hSlots2 : 2 ≤ slotsAvail)
    (hPost : ∀ (st2 st' : Pure.MallocngState) (m base ptr : BitVec 64)
        (newG : Pure.GroupDesc) (gPos aid offUnits physRem slotsRem : Nat),
      (Pure.MallocngStateInv st' ∧
        4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
          X86_MAX_HEAP_PHYS_INIT ∧
        Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
        MetaPost st2 physRem slotsRem ∧
        let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
        newG = Pure.mkMmap63Group st2c m base (AsmCore.pageAlignUp (req + 20) / 4096) req offUnits ∧
        st' = Pure.insertMmap63GroupState st2c newG ∧
        ∃ (hgPos : gPos < st'.groups.length)
            (hidx : 0 < (st'.groups[gPos]'hgPos).slots.length),
          let g := st'.groups[gPos]'hgPos
          ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
          g.slots[0]'hidx = .userAlloc aid req offUnits ∧
          ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          st.allocTable aid = none ∧
          st'.allocTable = (fun k =>
            if k = aid then some (Pure.encodeBlockInfo
              { ptr := ptr, reqSize := req, groupId := g.groupId,
                slotIdx := 0, offUnits := offUnits, sc := g.sc, mapPages := g.mapPages })
            else st.allocTable k)) →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st') ⊢ post [.int .w64 ptr]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
     MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 25
      [.int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 req)] := by
  let pgSize := AsmCore.pageAlignUp (req + 20)
  have hPhysRem : physAvail = (physAvail - pgSize) + pgSize := by omega
  have hSlotsRem : slotsAvail = (slotsAvail - 2) + 2 := by omega
  -- Split `pgSize` phys and `2` VA slots out of `SlabPool` for `__mmap`
  rw [mallocngHeapInv_split_lock]
  unfold UnlockedHeapInv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (by
    rw [hPhysRem, hSlotsRem]
    exact X86.Entails.trans (slabPool_split_phys (vm := x86VmResources) (vg := vg))
      (X86.sepConj_mono_right _ (slabPool_split_slots (vm := x86VmResources) (vg := vg))))) ?_
  -- Enter `B25` and call `__mmap(0, req + 20, PROT_RW, MAP_PRIVATE|MAP_ANON, -1, 0)`
  prog_steps_block 1; repeat prog_pure
  refine wpProgOps_call_ext (A := x86V4Arch) (P := P) hNone9 hCallMmap
    (F := RODataAtomLoaded malloc_size_classesAtom pl ∗
          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
          sepList MetaSlot st.groups ∗
          sepList (GroupAt x86VmResources vg) st.groups ∗
          sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
          FreeMetaRingSep st.freeMetaRing ∗
          X86.brkOwn st.brkStart st.brkCur ∗
          SlabPool x86VmResources vg (physAvail - pgSize) (slotsAvail - 2) ∗
          AllocatorExtraInv physAvail st)
    (by
      have hReq20 : (BitVec.ofNat 64 req + 20#64).toNat = req + 20 := by
        have hLim : Pure.MAX_MALLOC_REQ < 2 ^ 60 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp [Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : req + 20 < 2 ^ 64)]
      simp only [mmapAnonRwZeroVmaFnSpecAt, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hPure :
          (BitVec.ofNat 64 req + 20#64).toNat = req + 20 ∧ 0 < req + 20 ∧
          AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes ∧
          BitVec.truncate 32 3#64 = BitVec.truncate 32 AsmCore.MMAP_PROT_RW ∧
          (BitVec.truncate 32 34#64 = BitVec.truncate 32 AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
           BitVec.truncate 32 34#64 = BitVec.truncate 32 AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) ∧
          True :=
        ⟨hReq20, by omega, hSizeVma, rfl, Or.inl rfl, trivial⟩
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hPure X86.Entails.rfl) ?_
      dsimp only [x86VmResources, VaSlots, pgSize]
      change (_ ∗ _) ⊢ ((_ ∗ _) ∗ _)
      sep_perm)
    fun rets => ?_
  dsimp only [mmapAnonRwZeroVmaFnSpecAt]
  change ((∃ₛ base : BitVec 64, _) ∗ _) ⊢ _
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun base => ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun ⟨hRetsEq, hBaseMin, hBasePg, hBaseLim⟩ => ?_
  subst hRetsEq
  have hBaseNeNeg1 : (base == 0xffffffffffffffff#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have hNat := congrArg BitVec.toNat h
    have hX : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
    simp at hNat; omega
  prog_steps
  simp only [hBaseNeNeg1, Bool.false_eq_true, ↓reduceIte]
  -- `B26`: load `__libc.need_locks` (`0#8`) -> `B27`
  prog_steps_block 1; repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ _)) ?_
  refine wpOps_load_u8_w8 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      progArch, midArch, x86V4Arch, x86V4ArchWith, hSymLibc]) ?_
  prog_steps
  -- `B27`: load `ctx.seq`, either increment (`B28`) or clear `ctx.unmap_seq` (`B32->B33->B34`) -> `B29`
  unfold AllocatorExtraInv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
         ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
            X86_MAX_HEAP_PHYS_INIT ∧
          (0 < st.availMetaAreas →
            st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
          st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ => ?_
  refine X86.pure_sepConj_elim_left fun ⟨hCap0, hAvLim0, hBrkLim0⟩ => ?_
  have hB29 := fun (u0 : Val) =>
    large_mmap_b29_wp (P := P) (env := env) (cfg := cfg) (onExit := onExit) (ab := ab)
      (post := post) (u0 := u0) hSymSc hSymCtx5 hSymLock hNone7 hNone11
      hCallUnlock hCallAllocMeta hMetaPre hMetaPost hReqLo hReqHi hPhysPg
      hBaseMin hBasePg hBaseLim hCap0 hPost
  -- Step `B27`: load `ctx.seq`, branch on `== 0xff#8`
  have hUnmLen : st.unmapSeq.length = 32 := hInv.2.2.2.2.2.1
  unfold AllocCtx
  refine X86.Entails.trans (by unfold X86.ptsToU8; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ)
          .full [st.seq] ∗ _)) ?_
  refine wpOps_load_u8_w8 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx10]) ?_
  prog_steps
  by_cases hSeqFF : st.seq = 0xff#8
  · rw [hSeqFF]
    simp only [beq_self_eq_true, ↓reduceIte]
    -- `B32 -> B33 (32x zero) -> B34 (seq := 1#8) -> B29`
    prog_steps_block 1; repeat prog_pure; prog_steps_block 2
    simp only [progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx13]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ)
            .full st.unmapSeq ∗ _)) ?_
    refine b33_zero_unmapSeq_wp _ 32 st.unmapSeq hUnmLen (by decide) (by decide) ?_
    -- `B34`: store `1#8` to `ctx.seq`, jump to `B29`
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ)
            .full [0xff#8] ∗ _)) ?_
    refine wpOps_store_u8_full (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx10]) rfl ?_
    prog_steps_block 2
    have hAdvEq : advanceSeqState st = { st with unmapSeq := List.replicate 32 0#8, seq := 1#8 } := by
      unfold advanceSeqState; simp [hSeqFF]
    have hInv1 : Pure.MallocngStateInv (advanceSeqState st) := by
      rw [hAdvEq]
      exact mallocngStateInv_update_seq_ctr hInv 1#8 (List.replicate 32 0#8) (by simp) st.mmapCounter hInv.2.1
    refine X86.Entails.trans ?_ (hB29 _)
    rw [hAdvEq]
    unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono
        (X86.pure_sepConj_intro_left ⟨by rw [← hAdvEq]; exact hInv1, hVa⟩ X86.Entails.rfl)
        (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
          (X86.sepConj_mono_right _ (X86.pure_intro ⟨by dsimp only [pgSize]; omega, hAvLim0, hBrkLim0⟩)))))))))
    dsimp only [pgSize, x86VmResources]; unfold X86.ptsToU8
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝) ∗ _)) (X86.sepConj_elim_right _ _)
  · have hNe : (st.seq == 0xff#8) = false := beq_false_of_ne hSeqFF
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    -- `B28`: store `st.seq + 1#8` to `ctx.seq`, jump to `B29`
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ)
            .full [st.seq] ∗ _)) ?_
    refine wpOps_store_u8_full (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx10]) rfl ?_
    prog_steps_block 2
    have hAdvEq : advanceSeqState st = { st with seq := st.seq + 1#8 } := by
      unfold advanceSeqState; simp [hNe]
    have hInv1 : Pure.MallocngStateInv (advanceSeqState st) := by
      rw [hAdvEq]
      exact mallocngStateInv_update_seq_ctr hInv (st.seq + 1#8) st.unmapSeq hUnmLen st.mmapCounter hInv.2.1
    have hSeqAdd : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 st.seq) + 1#32) = st.seq + 1#8 := by
      bv_omega
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits, hSeqAdd]
    refine X86.Entails.trans ?_ (hB29 _)
    rw [hAdvEq]
    unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono
        (X86.pure_sepConj_intro_left ⟨by rw [← hAdvEq]; exact hInv1, hVa⟩ X86.Entails.rfl)
        (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
          (X86.sepConj_mono_right _ (X86.pure_intro ⟨by dsimp only [pgSize]; omega, hAvLim0, hBrkLim0⟩)))))))))
    dsimp only [pgSize, x86VmResources]; unfold X86.ptsToU8
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝) ∗ _)) (X86.sepConj_elim_right _ _)

/-! ## 4. Shared Slotted-Path Commit (`B21 -> enframe -> postPop_commit_to_heapInv`) -/

private theorem mallocngStateInv_groupWf {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups) :
    Pure.GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hGwf, _, _, _, _, _⟩ := hInv
  exact hGwf g hg

private theorem bv32_trunc_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  bv_omega

private theorem bv64_add_active_off (a : BitVec 64) {sc : Nat} (h : sc < 48) :
    a + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE + BitVec.ofNat 64 (8 * sc) =
    a + (BitVec.ofNat 64 sc <<< 3) + 80#64 := by
  have hShift : BitVec.ofNat 64 sc <<< 3 = BitVec.ofNat 64 (8 * sc) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
          Nat.mul_comm]
  rw [hShift, show BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE = 80#64 from rfl]
  bv_omega

private theorem slotAt_userAlloc_aid_irrel (g : Pure.GroupDesc) (idx a1 a2 req off : Nat) :
    SlotAt g idx (.userAlloc a1 req off) = SlotAt g idx (.userAlloc a2 req off) := by
  unfold SlotAt; rfl

private theorem metaSlot_eq (g : Pure.GroupDesc) :
    MetaSlot g =
      (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
       X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
       X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       X86.ptsToU64 (g.metaAddr + 32#64) .full
         (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) := by
  unfold MetaSlot
  rw [show BitVec.ofNat 64 Pure.META_OFF_MEM = 16#64 from rfl,
      show BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = 24#64 from rfl,
      show BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = 28#64 from rfl,
      show BitVec.ofNat 64 Pure.META_OFF_FLAGS = 32#64 from rfl]

private def GroupAtRest (vg : VaGranularity) (g : Pure.GroupDesc) (idx : Nat) : X86.SepProp :=
  let endCanaryAddr := g.slotEndAddr g.lastIdx
  let usedBytes := 13 + (g.lastIdx + 1) * g.stride
  X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
  GroupActiveIdxAt g ∗
  X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (fun p => SlotAt g p.2 p.1) (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
  (if 0 < g.mapPages then
    X86.ptsToU8 endCanaryAddr .full 0#8 ∗
    X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 usedBytes) (g.physBytes - usedBytes) ∗
    x86VmResources.anonRange g.groupAddr g.physBytes ∗
    x86VmResources.vmaTokenAt vg g.groupAddr g.physBytes
   else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
    X86.ptsToU8 endCanaryAddr .full 0#8 ∗
    X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 usedBytes) (g.nestedBytes - usedBytes)
   else X86.emp)

private theorem groupAt_split_slot {vg : VaGranularity} {g : Pure.GroupDesc}
    {idx : Nat} (hidx : idx < g.slots.length) :
    GroupAt x86VmResources vg g ⊢ (SlotAt g idx (g.slots[idx]'hidx) ∗ GroupAtRest vg g idx) := by
  unfold GroupAt GroupAtRest
  have hZipLen : idx < g.slots.zipIdx.length := by simpa using hidx
  have hZipGet : (g.slots.zipIdx[idx]'hZipLen) = (g.slots[idx]'hidx, idx) := by
    simp [List.getElem_zipIdx]
  rw [sepList_extract (fun p => SlotAt g p.2 p.1) g.slots.zipIdx idx hZipLen, hZipGet]
  dsimp only
  sep_perm

private theorem groupAt_join_slot {vg : VaGranularity} {g g' : Pure.GroupDesc}
    {idx : Nat} {sNew : Pure.SlotStatus} (hidx : idx < g.slots.length)
    (hGa : g'.groupAddr = g.groupAddr) (hMa : g'.metaAddr = g.metaAddr)
    (hAi : g'.activeIdx = g.activeIdx) (hLi : g'.lastIdx = g.lastIdx)
    (hSc : g'.sc = g.sc) (hMp : g'.mapPages = g.mapPages) (hNb : g'.nestedBytes = g.nestedBytes)
    (hSl : g'.slots = g.slots.set idx sNew) :
    (SlotAt g idx sNew ∗ GroupAtRest vg g idx) ⊢ GroupAt x86VmResources vg g' := by
  unfold GroupAt GroupAtRest
  have hStrEq : g'.stride = g.stride := by
    unfold Pure.GroupDesc.stride; rw [hSc, hMp, hLi]
  have hPhysEq : g'.physBytes = g.physBytes := by
    unfold Pure.GroupDesc.physBytes; rw [hMp]
  have hActEq : GroupActiveIdxAt g' = GroupActiveIdxAt g := by
    unfold GroupActiveIdxAt; rw [hGa, hAi, hMp]
  have hSlotSame : ∀ (j : Nat) (s : Pure.SlotStatus), SlotAt g' j s = SlotAt g j s := by
    intro j s
    unfold SlotAt Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
    rw [hGa, hStrEq]
  have hZipLen' : idx < g'.slots.zipIdx.length := by simp [hSl, hidx]
  have hZipGet' : (g'.slots.zipIdx[idx]'hZipLen') = (sNew, idx) := by
    simp [List.getElem_zipIdx, hSl]
  have hTakeEq : (g'.slots.zipIdx.take idx) = (g.slots.zipIdx.take idx) := by
    apply List.ext_getElem (by simp [hSl])
    intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_zipIdx, hSl, Prod.mk.injEq, and_true]
    have hlt : j < idx := by
      have := hj1; simp [hSl] at this; omega
    exact List.getElem_set_ne (Nat.ne_of_lt hlt).symm _
  have hDropEq : (g'.slots.zipIdx.drop (idx + 1)) = (g.slots.zipIdx.drop (idx + 1)) := by
    apply List.ext_getElem (by simp [hSl])
    intro j hj1 hj2
    simp only [List.getElem_drop, List.getElem_zipIdx, hSl, Prod.mk.injEq, and_true]
    exact List.getElem_set_ne (by omega : idx ≠ idx + 1 + j) _
  have hMapEq : (fun p : Pure.SlotStatus × Nat => SlotAt g' p.2 p.1) =
      (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) := by
    funext p; exact hSlotSame p.2 p.1
  have hEndEq : g'.slotEndAddr g'.lastIdx = g.slotEndAddr g.lastIdx := by
    unfold Pure.GroupDesc.slotEndAddr; rw [hGa, hLi, hStrEq]
  rw [sepList_extract (fun p => SlotAt g' p.2 p.1) g'.slots.zipIdx idx hZipLen', hZipGet']
  dsimp only
  rw [hMapEq, hTakeEq, hDropEq, hEndEq, hSlotSame idx sNew, hActEq, hGa, hMa, hLi, hMp, hNb, hStrEq, hPhysEq]
  sep_perm

private theorem enframe_postPop_reassemble
    {vg : VaGranularity} {pl : LinkPlacement}
    {sc req off physRem slotsRem gPos : Nat} {st' : Pure.MallocngState}
    (hgPos : gPos < st'.groups.length) (hSc48 : sc < 48)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hReqLt : req < Pure.MMAP_THRESHOLD) (hOffLe : off ≤ 255)
    (hVa' : X86VaBounds st')
    (hidx : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < (st'.groups[gPos]'hgPos).slots.length)
    (hFit : 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride) :
    let g := st'.groups[gPos]'hgPos
    let idx := Pure.ctz32Pure g.availMask
    let gPop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
    let g' : Pure.GroupDesc := { g with
      availMask := Pure.popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
    let st'' := Pure.commitUserAllocState st' gPos g'
    (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
     X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
     X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     X86.ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
     X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
     X86.ptsToU64 (g.metaAddr + 32#64) .full
       (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
     sepList MetaSlot ((st'.groups.set gPos gPop).take gPos ++ (st'.groups.set gPos gPop).drop (gPos + 1)) ∗
     SlotAt g idx (.userAlloc 0 req off) ∗
     GroupAtRest vg g idx ∗
     sepList (GroupAt x86VmResources vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1)) ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
     FreeMetaRingSep st'.freeMetaRing ∗
     X86.brkOwn st'.brkStart st'.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st') ⊢
    (MallocngHeapInv x86VmResources vg pl physRem slotsRem st'' ∗
     AllocatorExtraInv physRem st'') := by
  intro g idx gPop g' st''
  have hgPosPop : gPos < (st'.groups.set gPos gPop).length := by simp [hgPos]
  have hGrpSet : sepList (GroupAt x86VmResources vg) (st'.groups.set gPos g') =
      (GroupAt x86VmResources vg g' ∗
       sepList (GroupAt x86VmResources vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) := by
    have hLen' : gPos < (st'.groups.set gPos g').length := by simp [hgPos]
    rw [sepList_extract (GroupAt x86VmResources vg) (st'.groups.set gPos g') gPos hLen']
    simp only [List.getElem_set_self, List.take_set_of_le (Nat.le_refl _),
      List.drop_set_of_lt (Nat.lt_succ_self _)]
  have hMetaBack : sepList MetaSlot (st'.groups.set gPos gPop) =
      (MetaSlot gPop ∗
       sepList MetaSlot ((st'.groups.set gPos gPop).take gPos ++ (st'.groups.set gPos gPop).drop (gPos + 1))) := by
    rw [sepList_extract MetaSlot (st'.groups.set gPos gPop) gPos hgPosPop]
    simp only [List.getElem_set_self]
  have hMetaPopEq : MetaSlot gPop =
      (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
       X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
       X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       X86.ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
       X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       X86.ptsToU64 (g.metaAddr + 32#64) .full
         (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) :=
    metaSlot_eq gPop
  rw [slotAt_userAlloc_aid_irrel g idx 0 st'.nextAllocId req off]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((SlotAt g idx (.userAlloc st'.nextAllocId req off) ∗ GroupAtRest vg g idx) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (groupAt_join_slot hidx (g' := g') rfl rfl rfl rfl rfl rfl rfl rfl)) ?_
  refine X86.Entails.trans ?_
    (postPop_commit_to_heapInv (vg := vg) (pl := pl) (physRem := physRem) (slotsRem := slotsRem)
      hgPos hSc48 hOk hReqLt hOffLe hFit)
  change _ ⊢ (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
    ⌜X86VaBounds st'⌝ ∗
    AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
    sepList MetaSlot (st'.groups.set gPos gPop) ∗
    sepList (GroupAt x86VmResources vg) (st'.groups.set gPos g') ∗
    sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
    FreeMetaRingSep st'.freeMetaRing ∗
    X86.brkOwn st'.brkStart st'.brkCur ∗
    SlabPool x86VmResources vg physRem slotsRem ∗
    AllocatorExtraInv physRem st')
  rw [hGrpSet, hMetaBack, hMetaPopEq]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left hVa' X86.Entails.rfl))
  sep_perm

private theorem allocSlotPostOk_span_le_phys {sc req gPos : Nat} {st' : Pure.MallocngState}
    (hSc48 : sc < 48) (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hgPos : gPos < st'.groups.length) (hMpPos : 0 < (st'.groups[gPos]'hgPos).mapPages) :
    let g := st'.groups[gPos]'hgPos
    13 + (g.lastIdx + 1) * g.stride ≤ g.physBytes := by
  intro g
  have hPbEq : g.physBytes = g.mapPages * 4096 := by
    unfold Pure.GroupDesc.physBytes; simp []
  rw [hPbEq]
  rcases hOk with ⟨hInv', _, _, _, _⟩ | ⟨st1, m, ga, mp, hdr, hw, hStEq, hgEq⟩
  · have hgw := mallocngStateInv_groupWf hInv' (List.getElem_mem hgPos)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSpan, _⟩ := hgw
    have h4 := (hSpan hMpPos).2.2.2.1
    dsimp only [g] at h4 ⊢
    omega
  · subst hStEq; subst hgEq
    have hget : (Pure.insertRootMmapGroupState st1 sc
        (Pure.mkRootMmapGroup st1 m ga sc 0 0 mp hdr)).groups[st1.groups.length]'hgPos =
        Pure.mkRootMmapGroup st1 m ga sc 0 0 mp hdr := by
      simp [Pure.insertRootMmapGroupState]
    have hgEq' : g = Pure.mkRootMmapGroup st1 m ga sc 0 0 mp hdr := by
      dsimp only [g]; rw [hget]
    rw [hget] at hMpPos
    rw [hgEq']
    dsimp only [Pure.mkRootMmapGroup, Pure.GroupDesc.stride, Pure.groupStride] at hMpPos ⊢
    simp only [hMpPos, beq_self_eq_true, decide_true, Bool.and_true, ↓reduceIte]
    split <;> omega

private theorem slot_ptr_bounds (groupAddr : BitVec 64) (stride lastIdx idx off req : Nat)
    (hGa16 : groupAddr.toNat % 16 = 0) (hStr16 : stride % 16 = 0)
    (hIdxLe : idx ≤ lastIdx) (hFit : 16 * off + req + 4 ≤ stride)
    (hEndLe : groupAddr.toNat + 12 + (lastIdx + 1) * stride ≤ X86_USER_VA_LIMIT.toNat) :
    let ptr := groupAddr + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * off)
    ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
    ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 := by
  intro ptr
  have hOffSpan : (idx + 1) * stride ≤ (lastIdx + 1) * stride :=
    Nat.mul_le_mul_right stride (by omega)
  have hIdxMul : idx * stride + stride = (idx + 1) * stride := by
    rw [Nat.add_mul, Nat.one_mul]
  have hXLim64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := X86_USER_VA_LIMIT.isLt
  have hPDef : ptr = groupAddr + BitVec.ofNat 64 (16 + idx * stride + 16 * off) := by
    dsimp only [ptr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSumLt : groupAddr.toNat + (16 + idx * stride + 16 * off) < 2 ^ 64 := by omega
  have hPToNat : ptr.toNat = groupAddr.toNat + (16 + idx * stride + 16 * off) := by
    rw [hPDef, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 + idx * stride + 16 * off < 2 ^ 64),
        Nat.mod_eq_of_lt hSumLt]
  have hMul16 : (idx * stride) % 16 = 0 := by rw [Nat.mul_mod, hStr16]; simp
  refine ⟨fun h0 => by rw [h0] at hPToNat; simp at hPToNat; omega,
    by rw [hPToNat]; omega, by rw [hPToNat]; omega, by rw [hPToNat]; omega⟩

private structure SlottedCommitWitness (SlotPost : Nat → Pure.MallocngState → Nat → Nat → Nat → Prop)
    (st : Pure.MallocngState) (req sc : Nat) (st' : Pure.MallocngState)
    (stOut : Pure.MallocngState) (gPosOut idxOut aid offUnits physOut slotsOut : Nat)
    (ptr : BitVec 64) : Prop where
  hgPos' : gPosOut < st'.groups.length
  hSc48 : sc < 48
  hChoice : SlottedSizeClassChoice req sc
  hBump : SlottedBumpUsageGuard st req sc
  hOk : Pure.AllocSlotPostOk sc req st' gPosOut
  hSlotPost : SlotPost sc st' gPosOut physOut slotsOut
  hOffLe : offUnits ≤ 255
  hFit : 16 * offUnits + req + 4 ≤ (st'.groups[gPosOut]'hgPos').stride
  hIdxEq : idxOut = Pure.ctz32Pure (st'.groups[gPosOut]'hgPos').availMask
  hAidEq : aid = st'.nextAllocId
  hStOutEq : stOut = Pure.commitUserAllocState st' gPosOut
    { st'.groups[gPosOut]'hgPos' with
      availMask := Pure.popLowestBit32 (st'.groups[gPosOut]'hgPos').availMask
      slots := (st'.groups[gPosOut]'hgPos').slots.set
        (Pure.ctz32Pure (st'.groups[gPosOut]'hgPos').availMask)
        (.userAlloc st'.nextAllocId req offUnits) }
  hInvOut : Pure.MallocngStateInv stOut
  hCapOut : 4096 * stOut.metaAreas.length + (stOut.groups.map Pure.GroupDesc.physBytes).sum +
    physOut ≤ X86_MAX_HEAP_PHYS_INIT
  hgPosOut : gPosOut < stOut.groups.length
  hidxOut : idxOut < (stOut.groups[gPosOut]'hgPosOut).slots.length
  hPtrEq : ptr = (stOut.groups[gPosOut]'hgPosOut).slotAddr idxOut + BitVec.ofNat 64 (Pure.UNIT * offUnits)
  hSlotEq : (stOut.groups[gPosOut]'hgPosOut).slots[idxOut]'hidxOut = .userAlloc aid req offUnits
  hNe0 : ptr ≠ 0#64
  hAlign : ptr.toNat % 16 = 0
  hVaLim : ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat
  hLim64 : ptr.toNat + req ≤ 2 ^ 64
  hFresh : st.allocTable aid = none
  hTblEq : stOut.allocTable = fun k =>
    if k = aid then
      some (Pure.encodeBlockInfo
        { ptr := ptr, reqSize := req, groupId := (stOut.groups[gPosOut]'hgPosOut).groupId,
          slotIdx := idxOut, offUnits := offUnits,
          sc := (stOut.groups[gPosOut]'hgPosOut).sc,
          mapPages := (stOut.groups[gPosOut]'hgPosOut).mapPages })
    else st.allocTable k

private theorem allocatorExtraInv_cap {physAvail : Nat} {st : Pure.MallocngState} :
    AllocatorExtraInv physAvail st ⊢
      (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
          X86_MAX_HEAP_PHYS_INIT⌝ ∗ AllocatorExtraInv physAvail st) := by
  refine X86.assert_pure_left ?_
  unfold AllocatorExtraInv
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.pure_elim fun ⟨hCap, _, _⟩ => X86.pure_intro hCap

private theorem enframe_postPop_post_witness
    {SlotPost : Nat → Pure.MallocngState → Nat → Nat → Nat → Prop}
    {physRem slotsRem sc req off gPos : Nat}
    {st st' : Pure.MallocngState}
    (hSc48 : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hChoice : SlottedSizeClassChoice req sc)
    (hBump : SlottedBumpUsageGuard st req sc)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hSlotPost : SlotPost sc st' gPos physRem slotsRem)
    (hgPos : gPos < st'.groups.length)
    (hVa' : X86VaBounds st')
    (hCap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physRem ≤ X86_MAX_HEAP_PHYS_INIT)
    (hTblEq : st'.allocTable = st.allocTable)
    (hOffLe : off ≤ 255)
    (hFit : 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride)
    (hStrideMod16 : (st'.groups[gPos]'hgPos).stride % 16 = 0) :
    let g := st'.groups[gPos]'hgPos
    let idx := Pure.ctz32Pure g.availMask
    let g' : Pure.GroupDesc := { g with
      availMask := Pure.popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
    let st'' := Pure.commitUserAllocState st' gPos g'
    let ptr := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off)
    SlottedCommitWitness SlotPost st req sc st' st'' gPos idx st'.nextAllocId off physRem slotsRem ptr := by
  intro g idx g' st'' ptr
  obtain ⟨_, hidx, _, _, _, _, _, _, hGa16, _, _, hIdxLast, _, _⟩ := hOk.slot_free_props hSc48
  obtain ⟨hInv'', hNone', hTbl''⟩ := Pure.commitAllocSlotUserAlloc_inv hSc48 hOk hgPos hReqLt hOffLe hFit
  have hGVa := hVa'.2.1 g (List.getElem_mem hgPos)
  have hEndLe : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ X86_USER_VA_LIMIT.toNat := by
    have h2 := hGVa.2
    by_cases hMpPos : 0 < g.mapPages
    · simp only [hMpPos, ↓reduceIte] at h2
      have hS : 13 + (g.lastIdx + 1) * g.stride ≤ g.physBytes :=
        allocSlotPostOk_span_le_phys hSc48 hOk hgPos hMpPos
      omega
    · simp only [hMpPos, ↓reduceIte] at h2
      omega
  have hPtrB := slot_ptr_bounds g.groupAddr g.stride g.lastIdx idx off req
    hGa16 hStrideMod16 hIdxLast hFit hEndLe
  have hgPos'' : gPos < st''.groups.length := by simp [st'', Pure.commitUserAllocState, hgPos]
  have hGet'' : st''.groups[gPos]'hgPos'' = g' := by simp [st'', Pure.commitUserAllocState]
  have hIdx'' : idx < g'.slots.length := by dsimp only [g', idx, g]; simp [hidx]
  have hSlotEq : g'.slotAddr idx = g.slotAddr idx := by
    unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.stride; rfl
  have hGetSlot : g'.slots[idx]'hIdx'' = .userAlloc st'.nextAllocId req off := by
    dsimp only [g', idx, g]; simp []
  have hCap'' : 4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum +
      physRem ≤ X86_MAX_HEAP_PHYS_INIT := by
    have hMapEq : st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes := by
      apply List.ext_getElem
      · simp [st'', Pure.commitUserAllocState]
      · intro i hi1 hi2
        simp only [List.getElem_map, st'', Pure.commitUserAllocState]
        by_cases hi : i = gPos
        · subst hi; simp only [List.getElem_set_self]; rfl
        · simp only [List.getElem_set_ne (Ne.symm hi)]
    have hMaEq : st''.metaAreas.length = st'.metaAreas.length := rfl
    rw [hMaEq, hMapEq]; exact hCap'
  refine
    { hgPos' := hgPos
      hSc48 := hSc48
      hChoice := hChoice
      hBump := hBump
      hOk := hOk
      hSlotPost := hSlotPost
      hOffLe := hOffLe
      hFit := hFit
      hIdxEq := rfl
      hAidEq := rfl
      hStOutEq := rfl
      hInvOut := hInv''
      hCapOut := hCap''
      hgPosOut := hgPos''
      hidxOut := by rw [hGet'']; exact hIdx''
      hPtrEq := by simp only [hGet'']; dsimp only [ptr]; rw [hSlotEq]
      hSlotEq := by simp only [hGet'']; exact hGetSlot
      hNe0 := hPtrB.1
      hAlign := hPtrB.2.1
      hVaLim := hPtrB.2.2.1
      hLim64 := hPtrB.2.2.2
      hFresh := by rw [← hTblEq]; exact hNone'
      hTblEq := by
        funext k
        have hTblK := congrFun hTbl'' k
        simp only [hGet'']
        dsimp only [st'', g', g, idx] at hTblK ⊢
        rw [hTblK, hTblEq]
        by_cases hk : k = st'.nextAllocId
        · simp only [hk, ↓reduceIte]; congr 2
        · simp only [hk, ↓reduceIte] }

/-- Shared `B21 -> enframe -> postPop_commit_to_heapInv` continuation for both `B20` (fast path)
    and `B38` (post-`alloc_slot` path). -/
private theorem enframe_postPop_b21_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement}
    {SlotPost : Nat → Pure.MallocngState → Nat → Nat → Nat → Prop}
    {physRem slotsRem sc req gPos : Nat}
    {st st' : Pure.MallocngState} {ctrBv : BitVec 64} {u0 u1 u2 u3 u4 : Val}
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hNone7 : P.fns 7 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hSc48 : sc < 48)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hChoice : SlottedSizeClassChoice req sc)
    (hBump : SlottedBumpUsageGuard st req sc)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hSlotPost : SlotPost sc st' gPos physRem slotsRem)
    (hgPos : gPos < st'.groups.length)
    (hTblEq : st'.allocTable = st.allocTable)
    (hPost : ∀ (scMid : Nat) (stMid stOut : Pure.MallocngState) (gPosOut idxOut aid offUnits physOut slotsOut : Nat)
        (ptr : BitVec 64),
      SlottedCommitWitness SlotPost st req scMid stMid stOut gPosOut idxOut aid offUnits physOut slotsOut ptr →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physOut slotsOut stOut ∗
       AllocatorExtraInv physOut stOut) ⊢ post [.int .w64 ptr]) :
    let g := st'.groups[gPos]'hgPos
    let idx := Pure.ctz32Pure g.availMask
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 21
      [u4, u3, .int .w64 ctrBv, .int .w64 (BitVec.ofNat 64 req), u2, u1, u0,
       .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g idx
  obtain ⟨_, hidx, hdr3, hSlotFree, hScG, _, hFit0, _, _, hLast32, _, _, _, _⟩ :=
    hOk.slot_free_props hSc48
  have hStrideLt31 : g.stride < 2 ^ 31 := hOk.stride_lt_2pow31 sc req st' gPos hgPos hSc48
  have hStrideMod16 : g.stride % 16 = 0 := by
    unfold Pure.GroupDesc.stride Pure.groupStride
    split
    · split
      · omega
      · rw [hScG]; dsimp only [Pure.sizeClassStride, Pure.UNIT]; omega
    · omega
  have hStrideLtVa : g.stride < Pure.PURE_USER_VA_LIMIT := by
    have hV : 2 ^ 31 < Pure.PURE_USER_VA_LIMIT := by decide
    omega
  have hSlottedSc : (g.lastIdx ≠ 0 ∨ g.mapPages = 0) → g.sc < 48 := fun _ => hScG ▸ hSc48
  dsimp only [PostPopUnlockedHeap]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜X86VaBounds st'⌝ ∗ AllocatorExtraInv physRem st' ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hVa' => ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ allocatorExtraInv_cap) ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hCap' => ?_
  have hMpLt : g.mapPages * 4096 < 2 ^ 64 := by
    have hGVa := hVa'.2.1 g (List.getElem_mem hgPos)
    have hXLim64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := X86_USER_VA_LIMIT.isLt
    have hPb := hGVa.2
    unfold Pure.GroupDesc.physBytes at hPb
    split at hPb <;> omega
  let gPop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
  have hgPosPop : gPos < (st'.groups.set gPos gPop).length := by simp [hgPos]
  rw [sepList_extract MetaSlot (st'.groups.set gPos gPop) gPos hgPosPop]
  simp only [List.getElem_set_self]
  rw [metaSlot_eq gPop]
  dsimp only [gPop]
  rw [sepList_extract (GroupAt x86VmResources vg) st'.groups gPos hgPos]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupAt x86VmResources vg g ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (groupAt_split_slot hidx)) ?_
  rw [hSlotFree]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
         X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
         X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
         X86.ptsToU64 (g.metaAddr + 32#64) .full
           (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
         SlotAt g idx (.free hdr3) ∗ _)) ?_
  have hIdx32 : idx < 32 := Pure.ctz32Pure_lt_32 g.availMask
  have hOffBound : idx * (g.stride / 16) + 255 < 2 ^ 60 := by
    have hMul : idx * (g.stride / 16) ≤ 32 * 2 ^ 31 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  refine enframe_b21_wp hSymSc hSymLock hNone7 hCallUnlock
    hIdx32 hLast32 (by dsimp only [g]; rw [hScG]; omega)
    hSlottedSc hFit0 hStrideMod16 hStrideLtVa hMpLt (by omega) hOffBound
    fun off hOffLe hFit => ?_
  let g' : Pure.GroupDesc := { g with
    availMask := Pure.popLowestBit32 g.availMask
    slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
  let st'' := Pure.commitUserAllocState st' gPos g'
  let ptr := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * off)
  refine X86.Entails.trans ?_
    (hPost sc st' st'' gPos idx st'.nextAllocId off physRem slotsRem ptr
      (enframe_postPop_post_witness hSc48 hReqLt hChoice hBump hOk hSlotPost hgPos hVa' hCap' hTblEq
        hOffLe hFit hStrideMod16))
  refine X86.Entails.trans ?_
    (X86.sepConj_mono_right _ (enframe_postPop_reassemble hgPos hSc48 hOk hReqLt hOffLe hVa' hidx hFit))
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) (X86.sepConj_elim_right _ _)

/-! ## 5. Slotted Path (`B37/B38`, `B19/B20`, `B6..B18`) -/

/-- `B37 -> B38 -> enframe_postPop_b21_wp`: calls `alloc_slot(sc, req)`, reloads
    `ctx.mmap_counter` and `ctx.active[sc]`, and commits via `enframe_postPop_b21_wp`. -/
private theorem b37_alloc_slot_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement}
    {SlotPost : Nat → Pure.MallocngState → Nat → Nat → Nat → Prop} {slotSpec : V4CallSpec X86.SepProp}
    {physAvail slotsAvail sc req : Nat} {st : Pure.MallocngState} {p0 p1 p2 vUnused : Val}
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hNone7 : P.fns 7 = none)
    (hNone15 : P.fns 15 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallAllocSlot : x86V4Arch.hasCall env 15 ccSysv6Ret2 slotSpec)
    (hSlotPre : ∀ (aSc : BitVec 64) (rest : List Val),
      aSc.truncate 32 = BitVec.ofNat 32 sc →
      (UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st) ⊢
      slotSpec.pre (.int .w64 aSc :: .int .w64 (BitVec.ofNat 64 req) :: rest))
    (hSlotPost : ∀ args rets,
      slotSpec.post args rets ⊢
        ∃ₛ (rIdx : BitVec 64) (r1 : Val) (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
          ∃ₛ (hgPos : gPos < st'.groups.length),
            let g := st'.groups[gPos]'hgPos
            let idx := Pure.ctz32Pure g.availMask
            ⌜rets = [.int .w64 rIdx, r1] ∧
              rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
              Pure.AllocSlotPostOk sc req st' gPos ∧
              activeRingHead st' sc = g.metaAddr ∧
              st'.allocTable = st.allocTable ∧
              SlotPost sc st' gPos physRem slotsRem⌝ ∗
            PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos)
    (hSc48 : sc < 48)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hChoice : SlottedSizeClassChoice req sc)
    (hBump : SlottedBumpUsageGuard st req sc)
    (hPost : ∀ (scMid : Nat) (stMid stOut : Pure.MallocngState) (gPosOut idxOut aid offUnits physOut slotsOut : Nat)
        (ptr : BitVec 64),
      SlottedCommitWitness SlotPost st req scMid stMid stOut gPosOut idxOut aid offUnits physOut slotsOut ptr →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physOut slotsOut stOut ∗
       AllocatorExtraInv physOut stOut) ⊢ post [.int .w64 ptr]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 37
      [p0, vUnused, .int .w64 (BitVec.ofNat 64 req), p1, p2,
       .int .w64 (BitVec.ofNat 64 sc), .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  prog_steps_block 1; repeat prog_pure
  refine wpProgOps_call_ext (A := x86V4Arch) (P := P) hNone15 hCallAllocSlot
    (F := RODataAtomLoaded malloc_size_classesAtom pl ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32)
    (by
      have hScTr : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc))).truncate 32 =
          BitVec.ofNat 32 sc := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
        List.length_nil, ↓reduceDIte, W.bits]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
              AllocatorExtraInv physAvail st) ∗ _)) ?_
      exact X86.sepConj_mono_left _ (hSlotPre _ _ hScTr))
    fun rets => ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hSlotPost _ rets)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rIdx => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun r1 => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun st' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun gPos => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun physRem => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun slotsRem => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun hgPos => ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left
    fun ⟨hRetsEq, hIdxTr, hOk, hHeadEq, hTblEq, hSlotPostP⟩ => ?_
  subst hRetsEq
  let g := st'.groups[gPos]'hgPos
  let idx := Pure.ctz32Pure g.availMask
  have hIdx32 : idx < 32 := Pure.ctz32Pure_lt_32 g.availMask
  have hNonNeg : (BitVec.truncate 32 rIdx &&& BitVec.truncate 32 rIdx).slt 0#32 = false := by
    rw [BitVec.and_self, hIdxTr]
    have hLt32 : idx < 32 := hIdx32
    rw [BitVec.slt_eq_decide]
    have hS : (BitVec.ofNat 32 idx).toInt = (idx : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
      omega
    dsimp only [idx, g] at hS ⊢
    simp [hS]
  prog_steps
  simp only [hNonNeg, Bool.false_eq_true, ↓reduceIte]
  -- `B38`: load `ctx.mmap_counter` (`u32`) and `ctx.active[sc]` (`u64`), jump to `B21`
  dsimp only [PostPopUnlockedHeap]
  unfold AllocCtx
  prog_steps_block 1; repeat prog_pure
  refine X86.Entails.trans (by unfold X86.ptsToU32; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
          .full (AsmCore.leBytes32 (BitVec.ofNat 32 st'.mmapCounter)) ∗ _)) ?_
  refine wpOps_load_u32_w32 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx5]) ?_
  repeat prog_pure
  have hScSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) =
      BitVec.ofNat 64 sc := by
    have hLt : sc < 48 := hSc48
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
          show 2 * sc < 2 ^ 32 by omega, show 2 * sc < 2 ^ 64 by omega]
  have hActAddr :
      pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE +
        BitVec.ofNat 64 (8 * sc) =
      pl.atomAddr malloc_contextAtomId +
        (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 3) + 80#64 := by
    rw [hScSext]; exact bv64_add_active_off _ hSc48
  let actList := (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st')
  have hScActLen : sc < actList.length := by simp [actList, Pure.NUM_SIZE_CLASSES, hSc48]
  have hActElem : actList[sc]'hScActLen = g.metaAddr := by
    simp [actList, hHeadEq, g]
  have hActFocus := u64ArrayAt_focus (base := pl.atomAddr malloc_contextAtomId +
    BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE) hScActLen
  rw [hActFocus, hActElem]
  refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE +
          BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
  refine wpOps_load_u64_w64 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
      List.length_nil, ↓reduceDIte, W.bits, ← hActAddr]) ?_
  prog_steps_block 5
  have hIdxZext : BitVec.zeroExtend 64 (BitVec.truncate 32 rIdx) = BitVec.ofNat 64 idx := by
    rw [hIdxTr]
    apply BitVec.eq_of_toNat_eq
    dsimp only [idx, g]
    have hLt : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 32 := hIdx32
    simp [Nat.mod_eq_of_lt (by omega : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 2 ^ 64)]
  have hIdxSext : BitVec.signExtend 64 (BitVec.truncate 32 rIdx) = BitVec.ofNat 64 idx := by
    rw [hIdxTr]
    apply BitVec.eq_of_toInt_eq
    dsimp only [idx, g]
    have hLt : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 32 := hIdx32
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp [Nat.mod_eq_of_lt (by omega : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 2 ^ 64),
          show 2 * Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 2 ^ 32 by omega,
          show 2 * Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 2 ^ 64 by omega]
  simp only [W.bits, hIdxZext, hIdxSext]
  refine X86.Entails.trans ?_ (enframe_postPop_b21_wp hSymSc hSymLock hNone7 hCallUnlock
    hSc48 hReqLt hChoice hBump hOk hSlotPostP hgPos hTblEq hPost
    (ctrBv := BitVec.zeroExtend 64 (BitVec.ofNat 32 st'.mmapCounter)))
  dsimp only [PostPopUnlockedHeap]
  unfold AllocCtx X86.ptsToU32
  rw [hActFocus, hActElem]
  unfold X86.ptsToU64
  sep_perm

/-- `B19 -> (B37 | B20 -> enframe_postPop_b21_wp)`: tries fast-path lowest-bit pop from the
    non-null active head `gMeta = activeRingHead st sc` (`sc < 48`); if `avail_mask = 0`,
    falls back to `b37_alloc_slot_wp`. -/
private theorem b19_try_fast_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement}
    {SlotPost : Nat → Pure.MallocngState → Nat → Nat → Nat → Prop} {slotSpec : V4CallSpec X86.SepProp}
    {physAvail slotsAvail sc req : Nat} {st : Pure.MallocngState} {p0 p1 vUnused : Val}
    (hSymDb : env.symAddr 1 = pl.atomAddr debruijn32_3108AtomId)
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hNone7 : P.fns 7 = none)
    (hNone15 : P.fns 15 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallAllocSlot : x86V4Arch.hasCall env 15 ccSysv6Ret2 slotSpec)
    (hSlotPre : ∀ (aSc : BitVec 64) (rest : List Val),
      aSc.truncate 32 = BitVec.ofNat 32 sc →
      (UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st) ⊢
      slotSpec.pre (.int .w64 aSc :: .int .w64 (BitVec.ofNat 64 req) :: rest))
    (hSlotPost : ∀ args rets,
      slotSpec.post args rets ⊢
        ∃ₛ (rIdx : BitVec 64) (r1 : Val) (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
          ∃ₛ (hgPos : gPos < st'.groups.length),
            let g := st'.groups[gPos]'hgPos
            let idx := Pure.ctz32Pure g.availMask
            ⌜rets = [.int .w64 rIdx, r1] ∧
              rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
              Pure.AllocSlotPostOk sc req st' gPos ∧
              activeRingHead st' sc = g.metaAddr ∧
              st'.allocTable = st.allocTable ∧
              SlotPost sc st' gPos physRem slotsRem⌝ ∗
            PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos)
    (hFastSlotPost : ∀ (gPos : Nat) (_hgPos : gPos < st.groups.length),
      Pure.AllocSlotPostOk sc req st gPos → SlotPost sc st gPos physAvail slotsAvail)
    (hSc48 : sc < 48)
    (hHeadNz : activeRingHead st sc ≠ 0#64)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFitSc : req + 4 ≤ Pure.sizeClassStride sc)
    (hChoice : SlottedSizeClassChoice req sc)
    (hBump : SlottedBumpUsageGuard st req sc)
    (hPost : ∀ (scMid : Nat) (stMid stOut : Pure.MallocngState) (gPosOut idxOut aid offUnits physOut slotsOut : Nat)
        (ptr : BitVec 64),
      SlottedCommitWitness SlotPost st req scMid stMid stOut gPosOut idxOut aid offUnits physOut slotsOut ptr →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physOut slotsOut stOut ∗
       AllocatorExtraInv physOut stOut) ⊢ post [.int .w64 ptr]) :
    (RODataAtomLoaded debruijn32_3108Atom pl ∗
     RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 19
      [vUnused, .int .w64 (BitVec.ofNat 64 req), p0, p1,
       .int .w64 (activeRingHead st sc), .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  unfold UnlockedHeapInv
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ => ?_
  obtain ⟨gPos, hgPos, hMetaEq, hScG⟩ := activeRingHead_ne_zero_exists_group hInv hSc48 hHeadNz
  let g := st.groups[gPos]'hgPos
  rw [sepList_extract MetaSlot st.groups gPos hgPos, metaSlot_eq g]
  -- `B19`: load `g->avail_mask` (`u32`) at `g.metaAddr + 24`, branch on `(avail & -avail) == 0`
  prog_steps_block 1; repeat prog_pure
  refine X86.Entails.trans (by unfold X86.ptsToU32; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine wpOps_load_u32_w32 (by simp [envGet, hMetaEq, g]) ?_
  prog_steps
  have hLsbZero : (((0#32 - g.availMask) &&& g.availMask) == 0#32) = decide (g.availMask = 0#32) := by
    by_cases h0 : g.availMask = 0#32
    · rw [h0]; rfl
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      exact (Pure.lsb_idempotent32 h0).1
  have hLsbComm : (g.availMask &&& (0#32 - g.availMask)) = ((0#32 - g.availMask) &&& g.availMask) :=
    BitVec.and_comm _ _
  simp only [
    
    hLsbZero]
  by_cases hMask0 : g.availMask = 0#32
  · simp only [hMask0, decide_true, ↓reduceIte]
    -- Reassemble `UnlockedHeapInv` and jump to `b37_alloc_slot_wp`
    refine X86.Entails.trans ?_
      (b37_alloc_slot_wp hSymSc hSymCtx5 hSymLock hNone7 hNone15 hCallUnlock hCallAllocSlot
        hSlotPre hSlotPost hSc48 hReqLt hChoice hBump hPost)
    unfold UnlockedHeapInv
    rw [sepList_extract MetaSlot st.groups gPos hgPos, metaSlot_eq g, hMask0]
    unfold X86.ptsToU32
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗ _)) (X86.sepConj_elim_right _ _)
  · simp only [hMask0, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- `B20`: load `ctx.mmap_counter`, store `avail - lsb` to `g.metaAddr + 24`,
    -- load `debruijn32[ctz32DebruijnIdx]`, jump to `B21` -> `enframe_postPop_b21_wp`
    let lsb := (0#32 - g.availMask) &&& g.availMask
    let dbIdx := Pure.ctz32DebruijnIdx g.availMask
    have hDbLt : dbIdx < 32 := Pure.ctz32DebruijnIdx_lt_32 g.availMask
    have hDbProps := ctz32_double_lsb_and_sub hMask0
    unfold AllocCtx
    prog_steps_block 1; repeat prog_pure
    -- Load `ctx.mmap_counter` (`u32`)
    refine X86.Entails.trans (by unfold X86.ptsToU32; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
            .full (AsmCore.leBytes32 (BitVec.ofNat 32 st.mmapCounter)) ∗ _)) ?_
    refine wpOps_load_u32_w32 (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx5,
        ]) ?_
    repeat prog_pure
    -- Store `g.availMask - lsb = popLowestBit32 g.availMask` (`u32`) at `g.metaAddr + 24`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
    refine wpOps_store_u32_full (v := Pure.popLowestBit32 g.availMask)
      (by simp [envGet, hMetaEq, g]) rfl
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.int.injEq, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
          List.length_nil, ↓reduceDIte, true_and]
        exact heq_of_eq (by
          dsimp only [W.bits]
          rw [bv32_trunc_zext64, ← hDbProps.2.1])) ?_
    repeat prog_pure
    -- Extract persistent `debruijn32[dbIdx]` byte and load it
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_debruijn32_3108_u8 pl hDbLt)) ?_
    refine wpOps_load_u8_w8 (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymDb,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, ↓reduceDIte, W.bits,
        ]
      rw [hDbProps.1]
      have hToNat : BitVec.zeroExtend 64 ((lsb * 124511785#32) >>> 27) = BitVec.ofNat 64 dbIdx := by
        dsimp only [dbIdx]
        rw [← hDbProps.2.2.1]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      dsimp only [lsb] at hToNat
      rw [hToNat]) ?_
    prog_steps_block 2
    -- Verify sign-extended `debruijn32[dbIdx]` equals `BitVec.ofNat 64 (ctz32Pure g.availMask)`
    have hIdxSext :
        BitVec.signExtend 64 (Pure.debruijn32Bytes.getD dbIdx 0#8) =
        BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) := hDbProps.2.2.2
    simp only [
      List.getD, 
      W.bits, hMetaEq]
    rw [← List.getD_eq_getElem?_getD, hIdxSext]
    -- Build `Pure.AllocSlotPostOk sc req st gPos` and finish via `enframe_postPop_b21_wp`
    have hStrideGe : Pure.sizeClassStride sc ≤ g.stride := by
      have hgw := mallocngStateInv_groupWf hInv (List.getElem_mem hgPos)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hGe, _⟩ := hgw
      rw [← hScG]; exact hGe (hScG ▸ hSc48) (Or.inl hMask0)
    have hOk : Pure.AllocSlotPostOk sc req st gPos :=
      Pure.AllocSlotPostOk.of_inv hInv hgPos hScG hMask0 (by dsimp only [g] at hStrideGe; omega)
    refine X86.Entails.trans ?_ (enframe_postPop_b21_wp hSymSc hSymLock hNone7 hCallUnlock
      hSc48 hReqLt hChoice hBump hOk (hFastSlotPost gPos hgPos hOk) hgPos rfl hPost
      (ctrBv := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.mmapCounter)))
    dsimp only [PostPopUnlockedHeap]
    let gPop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
    have hgPosPop : gPos < (st.groups.set gPos gPop).length := by simp [hgPos]
    rw [sepList_extract MetaSlot (st.groups.set gPos gPop) gPos hgPosPop]
    simp only [List.getElem_set_self, List.take_set_of_le (Nat.le_refl _),
      List.drop_set_of_lt (Nat.lt_succ_self _)]
    rw [metaSlot_eq gPop]
    dsimp only [gPop]
    unfold AllocCtx X86.ptsToU32
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left hVa X86.Entails.rfl)))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) .discarded
            [Pure.debruijn32Bytes.getD dbIdx 0#8] ∗ _)) (X86.sepConj_elim_right _ _)

private theorem sizeClassStride_le_succ {sc : Nat} (h : sc + 1 < 48) :
    Pure.sizeClassStride sc ≤ Pure.sizeClassStride (sc + 1) := by
  have hfin : ∀ j : Fin 47, Pure.sizeClassStride j.val ≤ Pure.sizeClassStride (j.val + 1) := by
    decide
  exact hfin ⟨sc, by omega⟩

private theorem bv64_add_usage_off (a : BitVec 64) {sc : Nat} (h : sc < 48) :
    a + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS + BitVec.ofNat 64 (8 * sc) =
    a + (BitVec.ofNat 64 sc <<< 3) + 464#64 := by
  have hShift : BitVec.ofNat 64 sc <<< 3 = BitVec.ofNat 64 (8 * sc) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
          Nat.mul_comm]
  rw [hShift, show BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS = 464#64 from rfl]
  bv_omega

private theorem sc_or1_eq_succ {sc : Nat} (hLo : 4 ≤ sc) (hHi : sc ≤ 31) (hEven : sc % 2 = 0) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) ||| 1#32) =
      BitVec.ofNat 64 (sc + 1) ∧
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) ||| 1#32) =
      BitVec.ofNat 64 (sc + 1) := by
  have hOr : BitVec.truncate 32 (BitVec.ofNat 64 sc) ||| 1#32 = BitVec.ofNat 32 (sc + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi,
      show i < 64 by omega, decide_true, Bool.true_and]
    have hEq1 : (sc + 1) = sc + 1 := rfl
    cases i with
    | zero =>
      have : (sc + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]; simp [show (sc + 1) % 2 = 1 by omega]
      simp [this]
    | succ k =>
      have h1 : (1 : Nat).testBit (k + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hDiv : (sc + 1) / 2 = sc / 2 := by omega
      have hTb : (sc + 1).testBit (k + 1) = sc.testBit (k + 1) := by
        rw [Nat.testBit_succ, Nat.testBit_succ, hDiv]
      simp [h1, hTb]
  rw [hOr]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : sc + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sc + 1 < 2 ^ 64)]
  · apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp [Nat.mod_eq_of_lt (by omega : sc + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sc + 1 < 2 ^ 64),
          show 2 * (sc + 1) < 2 ^ 32 by omega, show 2 * (sc + 1) < 2 ^ 64 by omega]

/-- `B6 -> (B19 | B7..B18 -> (B37 | B19))`: slotted dispatch including musl's coarse-class
    `sc | 1` promotion when `4 ≤ sc ≤ 31`, `sc ≠ 6`, `sc % 2 = 0`, `usage_by_class[sc] = 0`. -/
private theorem slotted_b6_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement}
    {SlotPost : Nat → Pure.MallocngState → Nat → Nat → Nat → Prop} {slotSpec : Nat → V4CallSpec X86.SepProp}
    {physAvail slotsAvail sc req : Nat} {st : Pure.MallocngState} {p0 p5 p6 : Val} {vUnused : BitVec 64}
    (hSymDb : env.symAddr 1 = pl.atomAddr debruijn32_3108AtomId)
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymCtx4 : env.symAddr 4 = pl.atomAddr malloc_contextAtomId)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hNone7 : P.fns 7 = none)
    (hNone15 : P.fns 15 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallAllocSlot : ∀ sc' : Nat, sc' < 48 → req + 4 ≤ Pure.sizeClassStride sc' →
      SlottedSizeClassChoice req sc' →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req →
      x86V4Arch.hasCall env 15 ccSysv6Ret2 (slotSpec sc'))
    (hSlotPre : ∀ sc' : Nat, sc' < 48 → req + 4 ≤ Pure.sizeClassStride sc' →
      SlottedSizeClassChoice req sc' →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req →
      ∀ (aSc : BitVec 64) (rest : List Val),
        aSc.truncate 32 = BitVec.ofNat 32 sc' →
        (UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
         AllocatorExtraInv physAvail st) ⊢
        (slotSpec sc').pre (.int .w64 aSc :: .int .w64 (BitVec.ofNat 64 req) :: rest))
    (hSlotPost : ∀ sc' : Nat, sc' < 48 → req + 4 ≤ Pure.sizeClassStride sc' →
      SlottedSizeClassChoice req sc' →
      ∀ args rets,
        (slotSpec sc').post args rets ⊢
          ∃ₛ (rIdx : BitVec 64) (r1 : Val) (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
            ∃ₛ (hgPos : gPos < st'.groups.length),
              let g := st'.groups[gPos]'hgPos
              let idx := Pure.ctz32Pure g.availMask
              ⌜rets = [.int .w64 rIdx, r1] ∧
                rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
                Pure.AllocSlotPostOk sc' req st' gPos ∧
                activeRingHead st' sc' = g.metaAddr ∧
                st'.allocTable = st.allocTable ∧
                SlotPost sc' st' gPos physRem slotsRem⌝ ∗
              PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos)
    (hFastSlotPost : ∀ (sc' gPos : Nat) (_hgPos : gPos < st.groups.length),
      sc' < 48 → SlottedSizeClassChoice req sc' →
      Pure.AllocSlotPostOk sc' req st gPos → SlotPost sc' st gPos physAvail slotsAvail)
    (hSc48 : sc < 48)
    (hScEq : sc = Pure.sizeToClass req)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFitSc : req + 4 ≤ Pure.sizeClassStride sc)
    (hPost : ∀ (scMid : Nat) (stMid stOut : Pure.MallocngState) (gPosOut idxOut aid offUnits physOut slotsOut : Nat)
        (ptr : BitVec 64),
      SlottedCommitWitness SlotPost st req scMid stMid stOut gPosOut idxOut aid offUnits physOut slotsOut ptr →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physOut slotsOut stOut ∗
       AllocatorExtraInv physOut stOut) ⊢ post [.int .w64 ptr]) :
    (RODataAtomLoaded debruijn32_3108Atom pl ∗
     RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 6
      [p0, .int .w64 vUnused, .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 (BitVec.ofNat 64 req), p5, p6, .int .w64 (BitVec.ofNat 64 sc)] := by
  -- Extract `hInv` without consuming `UnlockedHeapInv`
  unfold UnlockedHeapInv
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ => ?_
  have hUseLen : st.usageByClass.length = 48 := hInv.2.2.2.2.1
  have hChoice0 : SlottedSizeClassChoice req sc := Or.inl hScEq
  have hBump0 : SlottedBumpUsageGuard st req sc := SlottedBumpUsageGuard.of_eq hScEq
  -- Shared `B18` helper: `if activeRingHead st sc' == 0 then B37(sc') else B19(sc', head)`
  have hAllocPhys : ∀ sc' : Nat, sc' < 48 → (sc' = sc ∨ sc' = sc + 1) →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req := by
    intro sc' hSc' hCh
    by_cases hReq0 : req = 0
    · subst hReq0
      have hsc0 : sc = 0 := by rw [hScEq]; decide
      rcases hCh with rfl | rfl <;> rw [hsc0] <;> decide
    · exact Pure.allocSlotPhysNeed_le_mallocPhysCost (by omega) hReqLt hSc'
        (hCh.imp (fun h => h.trans hScEq) (fun h => h.trans (congrArg (· + 1) hScEq)))
  have hB18 : ∀ (q0 q1 q2 vU : Val) (sc' : Nat) (hSc' : sc' < 48) (hFit' : req + 4 ≤ Pure.sizeClassStride sc')
      (hChoice' : SlottedSizeClassChoice req sc')
      (hBump' : SlottedBumpUsageGuard st req sc')
      (hNeed' : Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req),
      (RODataAtomLoaded debruijn32_3108Atom pl ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
        mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 18
        [q0, vU, .int .w64 (BitVec.ofNat 64 req), q1, q2,
         .int .w64 (activeRingHead st sc'), .int .w64 (BitVec.ofNat 64 sc'),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro q0 q1 q2 vU sc' hSc' hFit' hChoice' hBump' hNeed'
    prog_steps_block 1; repeat prog_pure; prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits, BitVec.and_self]
    by_cases hH0 : activeRingHead st sc' = 0#64
    · rw [hH0]
      simp only [beq_self_eq_true, ↓reduceIte]
      refine X86.Entails.trans ?_
        (b37_alloc_slot_wp hSymSc hSymCtx5 hSymLock hNone7 hNone15 hCallUnlock
          (hCallAllocSlot sc' hSc' hFit' hChoice' hNeed')
          (hSlotPre sc' hSc' hFit' hChoice' hNeed')
          (hSlotPost sc' hSc' hFit' hChoice')
          hSc' hReqLt hChoice' hBump' hPost)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗ _)) (X86.sepConj_elim_right _ _)
    · have hNe : (activeRingHead st sc' == 0#64) = false := beq_false_of_ne hH0
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      exact b19_try_fast_wp hSymDb hSymSc hSymCtx5 hSymLock hNone7 hNone15 hCallUnlock
        (hCallAllocSlot sc' hSc' hFit' hChoice' hNeed')
        (hSlotPre sc' hSc' hFit' hChoice' hNeed')
        (hSlotPost sc' hSc' hFit' hChoice')
        (fun gPos hgPos hOk => hFastSlotPost sc' gPos hgPos hSc' hChoice' hOk)
        hSc' hH0 hReqLt hFit' hChoice' hBump' hPost
  -- Step `B6`: load `ctx.active[sc]` (`u64`)
  let actList := (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)
  have hScActLen : sc < actList.length := by simp [actList, Pure.NUM_SIZE_CLASSES, hSc48]
  have hActElem : actList[sc]'hScActLen = activeRingHead st sc := by simp [actList]
  have hActFocus := u64ArrayAt_focus (base := pl.atomAddr malloc_contextAtomId +
    BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE) hScActLen
  unfold AllocCtx
  rw [hActFocus, hActElem]
  prog_steps_block 1; repeat prog_pure
  refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE +
          BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 (activeRingHead st sc)) ∗ _)) ?_
  refine wpOps_load_u64_w64 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx4,
      
      ]
    exact (bv64_add_active_off _ hSc48).symm) ?_
  prog_steps
  simp only [
    
    evalCmpPred, L2.cmpPredInvert, W.bits, 
    progArch, midArch, x86V4Arch, x86V4ArchWith, hSymCtx4,
    ]
  by_cases hH0 : activeRingHead st sc = 0#64
  · rw [hH0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    -- Helper to reassemble `UnlockedHeapInv` and jump to `B37(sc)`
    have hToB37 : ∀ (q0 q1 q2 vU : Val),
        (RODataAtomLoaded debruijn32_3108Atom pl ∗
         RODataAtomLoaded malloc_size_classesAtom pl ∗
         X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
         UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
         AllocatorExtraInv physAvail st) ⊢
        wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
          mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 37
          [q0, vU, .int .w64 (BitVec.ofNat 64 req), q1, q2,
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
      intro q0 q1 q2 vU
      refine X86.Entails.trans ?_
        (b37_alloc_slot_wp hSymSc hSymCtx5 hSymLock hNone7 hNone15 hCallUnlock
          (hCallAllocSlot sc hSc48 hReqFitSc hChoice0 (hAllocPhys sc hSc48 (Or.inl rfl)))
          (hSlotPre sc hSc48 hReqFitSc hChoice0 (hAllocPhys sc hSc48 (Or.inl rfl)))
          (hSlotPost sc hSc48 hReqFitSc hChoice0)
          hSc48 hReqLt hChoice0 hBump0 hPost)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗ _)) (X86.sepConj_elim_right _ _)
    -- Reassemble `UnlockedHeapInv` cleanly before `B7`
    refine X86.Entails.trans (by
      unfold UnlockedHeapInv AllocCtx
      rw [hActFocus, hActElem, hH0]
      unfold X86.ptsToU64
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)))))
      sep_perm :
      _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗
           RODataAtomLoaded malloc_size_classesAtom pl ∗
           X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
           UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
           AllocatorExtraInv physAvail st)) ?_
    -- `B7`: `sc ≤ 3` -> `B18(sc, 0)` else `B8`
    prog_steps_block 1; repeat prog_pure; prog_steps
    have hSle3 : (BitVec.truncate 32 (BitVec.ofNat 64 sc)).sle (BitVec.truncate 32 3#64) = decide (sc ≤ 3) := by
      rw [show BitVec.truncate 32 3#64 = 3#32 from rfl, BitVec.sle_eq_decide]
      have hS : (BitVec.truncate 32 (BitVec.ofNat 64 sc)).toInt = (sc : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32),
          show 2 * sc < 2 ^ 32 by omega]
      rw [hS]; simp; omega
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits, hSle3]
    by_cases hLe3 : sc ≤ 3
    · simp only [hLe3, decide_true, ↓reduceIte]
      rw [← hH0]; exact hB18 _ _ _ _ sc hSc48 hReqFitSc hChoice0 hBump0 (hAllocPhys sc hSc48 (Or.inl rfl))
    · simp only [hLe3, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `B8`: `31 < sc` -> `B37` else `B9`
      prog_steps_block 1; repeat prog_pure; prog_steps
      have hSgt31 : (BitVec.truncate 32 31#64).slt (BitVec.truncate 32 (BitVec.ofNat 64 sc)) = decide (31 < sc) := by
        rw [show BitVec.truncate 32 31#64 = 31#32 from rfl, BitVec.slt_eq_decide]
        have hS : (BitVec.truncate 32 (BitVec.ofNat 64 sc)).toInt = (sc : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32),
            show 2 * sc < 2 ^ 32 by omega]
        rw [hS]; simp; omega
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ↓reduceDIte, evalCmpPred, L2.cmpPredInvert, W.bits, hSgt31]
      by_cases hGt31 : 31 < sc
      · simp only [hGt31, decide_true, ↓reduceIte]; exact hToB37 _ _ _ _
      · simp only [hGt31, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `B9`: `sc == 6` -> `B37` else `B10`
        prog_steps_block 1; repeat prog_pure; prog_steps
        have hEq6 : (BitVec.truncate 32 (BitVec.ofNat 64 sc) == BitVec.truncate 32 6#64) = decide (sc = 6) := by
          rw [show BitVec.truncate 32 6#64 = 6#32 from rfl]
          by_cases h : sc = 6
          · subst h; decide
          · simp only [h, decide_false, beq_eq_false_iff_ne]; intro heq
            have := congrArg BitVec.toNat heq
            simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)] at this
            omega
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, W.bits, hEq6]
        by_cases hIs6 : sc = 6
        · simp only [decide_eq_true hIs6, ↓reduceIte]; exact hToB37 _ _ _ _
        · simp only [decide_eq_false hIs6, Bool.false_eq_true, ↓reduceIte]
          -- `B10`: `(sc & 1) != 0` -> `B37` else `B11`
          prog_steps_block 1; repeat prog_pure; prog_steps
          have hOdd : ((BitVec.truncate 8 (BitVec.ofNat 64 sc) &&& 1#8) != 0#8) = decide (sc % 2 ≠ 0) := by
            by_cases ho : sc % 2 = 0
            · simp only [ho, ne_eq, not_true_eq_false, decide_false, bne_eq_false_iff_eq]
              apply BitVec.eq_of_toNat_eq
              simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 8),
                    Nat.and_one_is_mod, ho]
            · simp only [ho, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
              intro heq; have := congrArg BitVec.toNat heq
              simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 8),
                    Nat.and_one_is_mod] at this
              omega
          simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCmpPred, L2.cmpPredInvert, W.bits, hOdd]
          by_cases hIsOdd : sc % 2 ≠ 0
          · simp only [decide_eq_true hIsOdd, ↓reduceIte]; exact hToB37 _ _ _ _
          · simp only [decide_eq_false hIsOdd, Bool.false_eq_true, ↓reduceIte]
            have hEven : sc % 2 = 0 := by omega
            -- `B11`: load `ctx.usage_by_class[sc]`; if `≠ 0` -> `B37` else `B12`
            have hScUseLen : sc < st.usageByClass.length := by omega
            have hUseFocus := u64ArrayAt_focus (base := pl.atomAddr malloc_contextAtomId +
              BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) hScUseLen
            unfold UnlockedHeapInv AllocCtx
            rw [hUseFocus]
            prog_steps_block 1; repeat prog_pure
            refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
              _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS +
                    BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 (st.usageByClass[sc]'hScUseLen)) ∗ _)) ?_
            refine wpOps_load_u64_w64 (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, 
                Option.getD_some, Val.as64, 
                ]
              exact (bv64_add_usage_off _ hSc48).symm) ?_
            prog_steps
            -- Restore `u64ArrayAt usageByClass` & `UnlockedHeapInv` right away!
            refine X86.Entails.trans (by
              unfold UnlockedHeapInv AllocCtx
              rw [hUseFocus]; unfold X86.ptsToU64; sep_perm :
              _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗
                   RODataAtomLoaded malloc_size_classesAtom pl ∗
                   X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                   UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                   AllocatorExtraInv physAvail st)) ?_
            simp only [
              
              evalCmpPred, L2.cmpPredInvert, W.bits]
            by_cases hU0 : st.usageByClass[sc]'hScUseLen = 0#64
            · rw [hU0]
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              -- `B12`: coarse class `sc1 = sc + 1 < 48`
              have hSc1Lt : sc + 1 < 48 := by omega
              have hFit1 : req + 4 ≤ Pure.sizeClassStride (sc + 1) :=
                Nat.le_trans hReqFitSc (sizeClassStride_le_succ hSc1Lt)
              have hChoice1 : SlottedSizeClassChoice req (sc + 1) :=
                Or.inr ⟨by omega, by rw [← hScEq]; exact hEven, by rw [← hScEq]; exact hIs6, by rw [← hScEq]⟩
              have hSc1UseLen : sc + 1 < st.usageByClass.length := by omega
              obtain ⟨hOr1Z, hOr1S⟩ := sc_or1_eq_succ (by omega) (by omega) hEven
              -- Shared `B16 -> (B37 | B17 -> B18(sc + 1))` and `B15 -> B16`
              have hB16 : ∀ (u2' : BitVec 64),
                  (u2' = st.usageByClass[sc + 1]'hSc1UseLen ∨
                   u2' = st.usageByClass[sc + 1]'hSc1UseLen + 3#64) →
                  (RODataAtomLoaded debruijn32_3108Atom pl ∗
                   RODataAtomLoaded malloc_size_classesAtom pl ∗
                   X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                   UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                   AllocatorExtraInv physAvail st) ⊢
                  wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
                    mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 16
                    [.int .w64 (BitVec.ofNat 64 (sc + 1)), .int .w64 u2',
                     .int .w64 (BitVec.ofNat 64 req), p5, p6, .int .w64 (activeRingHead st (sc + 1)),
                     .int .w64 (BitVec.ofNat 64 sc), .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
                intro u2' hU2Rel
                prog_steps_block 1; repeat prog_pure; prog_steps
                simp only [
                  
                  evalCmpPred, L2.cmpPredInvert, W.bits]
                by_cases hGt12 : (12#64).ult u2' = true
                · simp only [hGt12, ↓reduceIte]; exact hToB37 _ _ _ _
                · simp only [hGt12, Bool.false_eq_true, ↓reduceIte]
                  -- `B17`: `mov %ecx, %r14d` -> `B18(u2', sc + 1)`
                  prog_steps_block 1; repeat prog_pure; prog_steps_block 2
                  have hZ32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (sc + 1))) =
                      BitVec.ofNat 64 (sc + 1) := by
                    apply BitVec.eq_of_toNat_eq
                    simp [Nat.mod_eq_of_lt (by omega : sc + 1 < 2 ^ 32),
                          Nat.mod_eq_of_lt (by omega : sc + 1 < 2 ^ 64)]
                  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
                    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                    ↓reduceDIte, W.bits, hZ32]
                  have hU2Le12 : u2'.toNat ≤ 12 := by
                    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hGt12
                    omega
                  have hBump1 : SlottedBumpUsageGuard st req (sc + 1) := by
                    intro _
                    have hGet0 : st.usageByClass.getD (Pure.sizeToClass req) 0#64 = 0#64 := by
                      rw [← hScEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScUseLen,
                          Option.getD_some, hU0]
                    have hGet1 : st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64 =
                        st.usageByClass[sc + 1]'hSc1UseLen := by
                      rw [← hScEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSc1UseLen,
                          Option.getD_some]
                    refine ⟨by rw [hGet0]; rfl, ?_, fun hp => ?_⟩
                    · rw [hGet1]
                      rcases hU2Rel with rfl | rfl
                      · exact Or.inl hU2Le12
                      · exact Or.inr hU2Le12
                    · rcases hU2Rel with rfl | rfl
                      · rw [hGet1]; exact hU2Le12
                      · have hAdd := Pure.usage_add_toNat_of_inv hInv (sc := sc + 1) (cnt' := 3)
                          hSc1Lt (by decide) (hp.usage_sum (sc + 1) hSc1Lt)
                        have hG1' : st.usageByClass.getD (sc + 1) 0#64 = st.usageByClass[sc + 1]'hSc1UseLen := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSc1UseLen, Option.getD_some]
                        rw [hG1'] at hAdd
                        rw [hGet1]; omega
                  exact hB18 _ _ _ _ (sc + 1) hSc1Lt hFit1 hChoice1 hBump1 (hAllocPhys (sc + 1) hSc1Lt (Or.inr rfl))
              have hB15 :
                  (RODataAtomLoaded debruijn32_3108Atom pl ∗
                   RODataAtomLoaded malloc_size_classesAtom pl ∗
                   X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                   UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                   AllocatorExtraInv physAvail st) ⊢
                  wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
                    mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 15
                    [.int .w64 (BitVec.ofNat 64 (sc + 1)),
                     .int .w64 (st.usageByClass[sc + 1]'hSc1UseLen),
                     .int .w64 (BitVec.ofNat 64 req), p5, p6, .int .w64 (activeRingHead st (sc + 1)),
                     .int .w64 (BitVec.ofNat 64 sc), .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
                prog_steps_block 1; repeat prog_pure; prog_steps_block 2
                exact hB16 (st.usageByClass[sc + 1]'hSc1UseLen + 3#64) (Or.inr rfl)
              -- Step `B12`: load `ctx.active[sc + 1]` and `ctx.usage_by_class[sc + 1]`
              have hSc1ActLen : sc + 1 < actList.length := by simp [actList, Pure.NUM_SIZE_CLASSES, hSc1Lt]
              have hAct1Elem : actList[sc + 1]'hSc1ActLen = activeRingHead st (sc + 1) := by
                simp [actList]
              have hAct1Focus := u64ArrayAt_focus (base := pl.atomAddr malloc_contextAtomId +
                BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE) hSc1ActLen
              have hUse1Focus := u64ArrayAt_focus (base := pl.atomAddr malloc_contextAtomId +
                BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) hSc1UseLen
              unfold UnlockedHeapInv AllocCtx
              rw [hAct1Focus, hAct1Elem, hUse1Focus]
              prog_steps_block 1; repeat prog_pure
              refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
                _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE +
                      BitVec.ofNat 64 (8 * (sc + 1))) .full (AsmCore.leBytes64 (activeRingHead st (sc + 1))) ∗ _)) ?_
              refine wpOps_load_u64_w64 (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, Val.as64, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
                  List.length_nil, ↓reduceDIte, W.bits, hOr1S]
                exact (bv64_add_active_off _ hSc1Lt).symm) ?_
              repeat prog_pure
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS +
                      BitVec.ofNat 64 (8 * (sc + 1))) .full (AsmCore.leBytes64 (st.usageByClass[sc + 1]'hSc1UseLen)) ∗ _)) ?_
              refine wpOps_load_u64_w64 (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, Val.as64, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
                  List.length_nil, ↓reduceDIte, W.bits, hOr1S]
                exact (bv64_add_usage_off _ hSc1Lt).symm) ?_
              prog_steps
              -- Restore `UnlockedHeapInv` cleanly after both `B12` loads
              refine X86.Entails.trans (by
                unfold UnlockedHeapInv AllocCtx
                rw [hAct1Focus, hAct1Elem, hUse1Focus]; unfold X86.ptsToU64; sep_perm :
                _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗
                     RODataAtomLoaded malloc_size_classesAtom pl ∗
                     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                     AllocatorExtraInv physAvail st)) ?_
              simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                ↓reduceDIte, W.bits, 
                hOr1Z]
              by_cases hG2Zero : activeRingHead st (sc + 1) = 0#64
              · rw [hG2Zero]
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hG2Zero]; exact hB15
              · have hG2Ne : (activeRingHead st (sc + 1) == 0#64) = false := beq_false_of_ne hG2Zero
                simp only [hG2Ne, Bool.false_eq_true, ↓reduceIte]
                -- `B13`: load `g2->avail_mask` (u32 at `+24`); `B14`: load `g2->freed_mask` (u32 at `+28`)
                obtain ⟨g2Pos, hg2Pos, hG2Addr, _⟩ :=
                  activeRingHead_ne_zero_exists_group hInv hSc1Lt hG2Zero
                let g2 := st.groups[g2Pos]'hg2Pos
                unfold UnlockedHeapInv
                rw [sepList_extract MetaSlot st.groups g2Pos hg2Pos, metaSlot_eq g2]
                prog_steps_block 1; repeat prog_pure
                refine X86.Entails.trans (by unfold X86.ptsToU32; sep_perm :
                  _ ⊢ (X86.ptsTo (g2.metaAddr + 24#64) .full (AsmCore.leBytes32 g2.availMask) ∗ _)) ?_
                refine wpOps_load_u32_w32 (by
                  simp only [envGet, List.getD, List.getElem?_cons_zero, 
                    Option.getD_some, Val.as64, 
                    hG2Addr, g2]) ?_
                prog_steps
                simp only [
                  
                  evalCmpPred, L2.cmpPredInvert, W.bits]
                by_cases hAv2 : g2.availMask = 0#32
                · rw [hAv2]
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  -- `B14`: load `g2->freed_mask` (u32 at `+28`)
                  prog_steps_block 1; repeat prog_pure
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (X86.ptsTo (g2.metaAddr + 28#64) .full (AsmCore.leBytes32 g2.freedMask) ∗ _)) ?_
                  refine wpOps_load_u32_w32 (by
                    simp only [envGet, List.getD, List.getElem?_cons_zero, 
                      Option.getD_some, Val.as64, 
                      hG2Addr, g2]) ?_
                  prog_steps
                  -- Restore `UnlockedHeapInv` right away
                  refine X86.Entails.trans (by
                    unfold UnlockedHeapInv
                    rw [sepList_extract MetaSlot st.groups g2Pos hg2Pos, metaSlot_eq g2, hAv2]
                    unfold X86.ptsToU32; sep_perm :
                    _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗
                         RODataAtomLoaded malloc_size_classesAtom pl ∗
                         X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                         UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                         AllocatorExtraInv physAvail st)) ?_
                  simp only [
                    
                    evalCmpPred, L2.cmpPredInvert, W.bits]
                  by_cases hFr2 : g2.freedMask = 0#32
                  · rw [hFr2]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    exact hB15
                  · have hFr2Ne : (g2.freedMask != 0#32) = true := bne_iff_ne.mpr hFr2
                    simp only [hFr2Ne, ↓reduceIte]
                    exact hB16 _ (Or.inl rfl)
                · have hAv2Ne : (g2.availMask != 0#32) = true := bne_iff_ne.mpr hAv2
                  simp only [hAv2Ne, ↓reduceIte]
                  refine X86.Entails.trans ?_ (hB16 _ (Or.inl rfl))
                  unfold UnlockedHeapInv
                  rw [sepList_extract MetaSlot st.groups g2Pos hg2Pos, metaSlot_eq g2]
                  unfold X86.ptsToU32; sep_perm
            · have hNe : (st.usageByClass[sc]'hScUseLen != 0#64) = true := bne_iff_ne.mpr hU0
              simp only [hNe, ↓reduceIte]; exact hToB37 _ _ _ _
  · have hNe : (activeRingHead st sc != 0#64) = true := bne_iff_ne.mpr hH0
    simp only [hNe, ↓reduceIte]
    refine X86.Entails.trans ?_
      (b19_try_fast_wp hSymDb hSymSc hSymCtx5 hSymLock hNone7 hNone15 hCallUnlock
        (hCallAllocSlot sc hSc48 hReqFitSc hChoice0 (hAllocPhys sc hSc48 (Or.inl rfl)))
        (hSlotPre sc hSc48 hReqFitSc hChoice0 (hAllocPhys sc hSc48 (Or.inl rfl)))
        (hSlotPost sc hSc48 hReqFitSc hChoice0)
        (fun gPos hgPos hOk => hFastSlotPost sc gPos hgPos hSc48 hChoice0 hOk)
        hSc48 hH0 hReqLt hReqFitSc hChoice0 hBump0 hPost)
    unfold UnlockedHeapInv AllocCtx
    rw [hActFocus, hActElem]
    unfold X86.ptsToU64
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
        (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)))))
    sep_perm

/-! ## 5. Entry Dispatch (`B0..B5`) & Public `FnSpecAt` Theorems -/

private theorem bv64_add3_shr4_eq {req : Nat} (hLt : req < Pure.MMAP_THRESHOLD) :
    ((BitVec.ofNat 64 req + 3#64) >>> 4) = BitVec.ofNat 64 ((req + 3) / 16) := by
  apply BitVec.eq_of_toNat_eq
  unfold Pure.MMAP_THRESHOLD at hLt
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_add,
        Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (req + 3) / 16 < 2 ^ 64),
        Nat.shiftRight_eq_div_pow]

private theorem bv64_sext32_ofNat {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        show 2 * n < 2 ^ 32 by omega, show 2 * n < 2 ^ 64 by omega]

private theorem bv64_sext32_of_lt {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [show BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n from by
    apply BitVec.eq_of_toNat_eq; simp [
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]]
  exact bv64_sext32_ofNat hn

private theorem b3_k_base_eq (b : BitVec 8) (hLo : 3 ≤ b.toNat) (hHi : b.toNat ≤ 12) :
    BitVec.signExtend 32 b = BitVec.ofNat 32 b.toNat ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.toNat) <<< 2 + 0xfffffffffffffffc#64) =
      BitVec.ofNat 32 ((b.toNat - 1) * 4) ∧
    BitVec.signExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b.toNat - 1) * 4)) + 1#64)) =
      BitVec.ofNat 64 ((b.toNat - 1) * 4 + 1) ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b.toNat - 1) * 4)) + 2#64) =
      BitVec.ofNat 32 ((b.toNat - 1) * 4 + 2) := by
  have hB : b = BitVec.ofNat 8 (b.toNat - 3 + 3) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : b.toNat - 3 + 3 < 2 ^ 8)]; omega
  have hAll : ∀ i : Fin 10,
      let b0 := BitVec.ofNat 8 (i.1 + 3)
      BitVec.signExtend 32 b0 = BitVec.ofNat 32 b0.toNat ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b0.toNat) <<< 2 + 0xfffffffffffffffc#64) =
        BitVec.ofNat 32 ((b0.toNat - 1) * 4) ∧
      BitVec.signExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b0.toNat - 1) * 4)) + 1#64)) =
        BitVec.ofNat 64 ((b0.toNat - 1) * 4 + 1) ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b0.toNat - 1) * 4)) + 2#64) =
        BitVec.ofNat 32 ((b0.toNat - 1) * 4 + 2) := by
    decide
  rw [hB]; exact hAll ⟨b.toNat - 3, by omega⟩

private theorem sizeClassUnits_lt_65536 {sc : Nat} (hsc : sc < 48) :
    Pure.sizeClassUnits sc < 65536 := by
  have hAll : ∀ i : Fin 48, Pure.sizeClassUnits i.1 < 65536 := by decide
  exact hAll ⟨sc, hsc⟩

private theorem bv32_trunc_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn]

private theorem bv64_zext16_ofNat {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv64_add_sc16_off (base : BitVec 64) {sc : Nat} (hsc : sc < 48) :
    base + (BitVec.ofNat 64 sc <<< 1) = base + BitVec.ofNat 64 (2 * sc) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : sc * 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * sc < 2 ^ 64)]
  omega

private theorem b3_smear_p2_eq (d : BitVec 32) :
    let a0 := d >>> 2 ||| d >>> 1
    let a1 := a0 ||| a0 >>> 2
    let a2 := a1 ||| a1 >>> 4
    let a3 := a2 ||| a2 >>> 8
    ~~~a3 &&& BitVec.truncate 32 (BitVec.zeroExtend 64 a3 + 1#64) = Pure.sizeClassBitSmearP2 d := by
  dsimp only [Pure.sizeClassBitSmearP2, Pure.sizeClassBitSmear]
  generalize (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2 |||
    (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2) >>> 4 |||
    (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2 |||
      (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2) >>> 4) >>> 8) = x
  have hAdd : BitVec.truncate 32 (BitVec.zeroExtend 64 x + 1#64) = x + 1#32 := by bv_omega
  rw [hAdd, BitVec.and_comm]

private theorem bv64_zext16_ult_ofNat {u v : Nat} (hu : u < 2 ^ 16) (hv : v < 2 ^ 64) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)).ult (BitVec.ofNat 64 v) = decide (u < v) := by
  rw [bv64_zext16_ofNat hu]
  simp only [BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide) : u < 2 ^ 64), Nat.mod_eq_of_lt hv]

private theorem bv64_ofNat_ule_zext16 {v u : Nat} (hv : v < 2 ^ 64) (hu : u < 2 ^ 16) :
    (BitVec.ofNat 64 v).ule (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)) = decide (v ≤ u) := by
  rw [bv64_zext16_ofNat hu]
  simp only [BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide) : u < 2 ^ 64), Nat.mod_eq_of_lt hv]

private theorem bv64_zext32_ofNat_lt48 {n : Nat} (hn : n < 48) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide) : n < 2 ^ 32),
        Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide) : n < 2 ^ 64)]

private theorem b4_cur_succ_bv {cur : Nat} (hLt : cur < 47) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cur) + 1#32) = BitVec.ofNat 64 (cur + 1) ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cur) + 1#32) = BitVec.ofNat 64 (cur + 1) := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 cur) + 1#32 = BitVec.ofNat 32 (cur + 1) := by
    rw [bv32_trunc_ofNat64 (Nat.lt_trans hLt (by decide))]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide) : cur < 2 ^ 32),
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hLt) (by decide) : cur + 1 < 2 ^ 32)]
  rw [h1]
  exact ⟨bv64_sext32_ofNat (Nat.lt_trans (Nat.succ_lt_succ hLt) (by decide)),
         bv64_zext32_ofNat_lt48 (Nat.succ_lt_succ hLt)⟩

/-- `B3 -> (B5 | B4 -> B5)` for `9 < (req + 3) / 16 < 8191`: computes `Pure.sizeToClass req`. -/
private theorem size_to_class_b3_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {pl : LinkPlacement} {req : Nat} {a4 a5 : Val} {F : X86.SepProp}
    (hSymDb : env.symAddr 1 = pl.atomAddr debruijn32_3108AtomId)
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hQLo : 9 < (req + 3) / 16)
    (hB5 : ∀ (p0 p4 p5 p6 : Val) (u64 : BitVec 64),
      (RODataAtomLoaded debruijn32_3108Atom pl ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗ F) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
        mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 5
        [p0, .int .w64 u64, .int .w64 (BitVec.ofNat 64 (Pure.sizeToClass req)),
         .int .w64 (BitVec.ofNat 64 req), p4, p5, p6,
         .int .w64 (BitVec.ofNat 64 (Pure.sizeToClass req))]) :
    (RODataAtomLoaded debruijn32_3108Atom pl ∗
     RODataAtomLoaded malloc_size_classesAtom pl ∗ F) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 3
      [.int .w64 (BitVec.ofNat 64 ((req + 3) / 16)), .int .w64 (BitVec.ofNat 64 req), a4, a5] := by
  let q := (req + 3) / 16
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ _ [.int .w64 (BitVec.ofNat 64 q), .int .w64 (BitVec.ofNat 64 req), a4, a5]
  have hQLt : q < 8191 := by dsimp only [q]; unfold Pure.MMAP_THRESHOLD at hReqLt; omega
  let uNeed := q + 1
  let d32 : BitVec 32 := BitVec.ofNat 32 uNeed
  let dbIdx := Pure.sizeClassDebruijnIdx d32
  have hBnds := Pure.sizeToClassFromQ_large_bounds hQLo hQLt
  have hDbIdxLt : dbIdx < 32 := hBnds.1
  have hQ1Eq : BitVec.ofNat 64 q + 1#64 = BitVec.ofNat 64 uNeed := by
    apply BitVec.eq_of_toNat_eq; simp [uNeed,
      Nat.mod_eq_of_lt (Nat.lt_trans hQLt (by decide) : q < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hQLt) (by decide) : q + 1 < 2 ^ 64)]
  have hTruncD : BitVec.truncate 32 (BitVec.ofNat 64 q + 1#64) = d32 := by
    rw [hQ1Eq]; exact bv32_trunc_ofNat64 (Nat.lt_trans (Nat.succ_lt_succ hQLt) (by decide))
  have hDup : ∀ (P : X86.SepProp) [X86.SepPersistent P], P ⊢ (P ∗ P) := fun P _ =>
    X86.Entails.trans X86.SepPersistent.persistent
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup_box P))
        (X86.sepConj_mono (X86.pers_elim P) (X86.pers_elim P)))
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hDup _)) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hDup _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.sepConj_mono_left _ (hDup _))) ?_
  -- Load 1 (`debruijn32[dbIdx]`)
  prog_steps_block 1; repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_debruijn32_3108_u8 pl hDbIdxLt)) ?_
  refine wpOps_load_u8_w8 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymDb,
      
      hTruncD]
    rw [b3_smear_p2_eq d32]
    congr 1; apply BitVec.eq_of_toNat_eq
    dsimp only [dbIdx, Pure.sizeClassDebruijnIdx]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]) ?_
  let dbB := Pure.debruijn32Bytes.getD dbIdx 0#8
  have hKLo0 : 3 ≤ dbB.toNat := hBnds.2.1
  have hKHi0 : dbB.toNat ≤ 12 := hBnds.2.2.1
  have hBase3Lt0 : (dbB.toNat - 1) * 4 + 3 < 48 := hBnds.2.2.2.1
  let k := dbB.toNat
  let base := (k - 1) * 4
  have hBase1Lt : base + 1 < 48 := by dsimp only [base, k]; omega
  repeat prog_pure
  -- Load 2 (`size_classes[base + 1]`)
  obtain ⟨hKBv, hBase32, hBase1Sext, hBase2Tr⟩ := b3_k_base_eq dbB hKLo0 hKHi0
  have hKBv' : BitVec.signExtend 32 (Pure.debruijn32Bytes[dbIdx]?.getD 0#8) = BitVec.ofNat 32 dbB.toNat := by
    rw [← List.getD_eq_getElem?_getD]; exact hKBv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hBase1Lt)) ?_
  refine X86.Entails.trans (by unfold X86.ptsToU16; exact X86.Entails.rfl) ?_
  refine wpOps_load_u16_w16 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymSc,
      
      ]
    rw [hKBv', hBase32, hBase1Sext]
    exact bv64_add_sc16_off _ hBase1Lt) ?_
  repeat prog_pure
  -- Load 3 (`size_classes[cur]`)
  let u1 := Pure.sizeClassUnits (base + 1)
  have hU1Lt16 : u1 < 2 ^ 16 := sizeClassUnits_lt_65536 hBase1Lt
  let cur := if u1 < uNeed then base + 2 else base
  have hCurLt : cur < 47 := by dsimp only [cur, base, k]; split <;> omega
  have hCur48 : cur < 48 := Nat.lt_trans hCurLt (by decide)
  have hCmp1 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))).ult
      (BitVec.ofNat 64 q + 1#64) = decide (u1 < uNeed) := by
    rw [hQ1Eq]; exact bv64_zext16_ult_ofNat hU1Lt16 (Nat.lt_trans (Nat.succ_lt_succ hQLt) (by decide))
  have hCur32 : (if decide (u1 < uNeed) = true then
      BitVec.ofNat 32 ((dbB.toNat - 1) * 4 + 2) else BitVec.ofNat 32 ((dbB.toNat - 1) * 4)) = BitVec.ofNat 32 cur := by
    by_cases hc : u1 < uNeed
    · simp only [cur, hc, ↓reduceIte, decide_true, base, k]
    · simp only [cur, hc, ↓reduceIte, decide_false, Bool.false_eq_true, base, k]
  have hCurSext : BitVec.signExtend 64 (BitVec.ofNat 32 cur) = BitVec.ofNat 64 cur :=
    bv64_sext32_ofNat (Nat.lt_trans hCur48 (by decide))
  have hCurZext : BitVec.zeroExtend 64 (BitVec.ofNat 32 cur) = BitVec.ofNat 64 cur :=
    bv64_zext32_ofNat_lt48 hCur48
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hCur48)) ?_
  refine X86.Entails.trans (by unfold X86.ptsToU16; exact X86.Entails.rfl) ?_
  refine wpOps_load_u16_w16 (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, Val.as64, progArch, midArch, x86V4Arch, x86V4ArchWith, hSymSc,
      W.bits,
      evalCmpPred, L2.cmpPredInvert,
      ]
    rw [hKBv', hBase32, hBase2Tr]
    simp only [hCmp1, hCur32, hCurSext]
    exact bv64_add_sc16_off _ hCur48) ?_
  prog_steps
  -- Branch `uNeed ≤ uCur` -> `B5(cur)` else `B4 -> B5(cur + 1)`
  let uCur := Pure.sizeClassUnits cur
  have hUCurLt16 : uCur < 2 ^ 16 := sizeClassUnits_lt_65536 hCur48
  have hCmp2 : (BitVec.ofNat 64 q + 1#64).ule
      (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))) =
      decide (uNeed ≤ uCur) := by
    rw [hQ1Eq]; exact bv64_ofNat_ule_zext16 (Nat.lt_trans (Nat.succ_lt_succ hQLt) (by decide)) hUCurLt16
  simp only [
    List.getD, 
    evalCmpPred, L2.cmpPredInvert, W.bits,
    hCmp2, hKBv', hBase32, hBase2Tr, hCmp1, hCur32, hCurSext, hCurZext]
  refine X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_))))))
  have hScDef : Pure.sizeToClass req =
      if uCur < uNeed then cur + 1 else cur := by
    unfold Pure.sizeToClass Pure.sizeToClassFromQ
    simp only [show ¬ ((req + 3) / 16 ≤ 9) by omega, ↓reduceIte]; rfl
  by_cases hLeCur : uNeed ≤ uCur
  · simp only [decide_eq_true hLeCur, ↓reduceIte]
    have hScEq : Pure.sizeToClass req = cur := by
      rw [hScDef]; simp [show ¬ uCur < uNeed by omega]
    rw [← hScEq]; exact hB5 _ _ _ _ _
  · simp only [decide_eq_false hLeCur, Bool.false_eq_true, ↓reduceIte]
    have hScEq : Pure.sizeToClass req = cur + 1 := by
      rw [hScDef]; simp [show uCur < uNeed by omega]
    prog_steps_block 1; repeat prog_pure; prog_steps_block 2
    obtain ⟨hCur1Eq, hCur1Z⟩ := b4_cur_succ_bv hCurLt
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, W.bits, hCur1Eq, hCur1Z]
    rw [← hScEq]; exact hB5 _ _ _ _ _

/-- Entry dispatch `B0 -> B1 -> B25` for large requests (`MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`). -/
private theorem entry_b0_mmap_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement}
    {physAvail slotsAvail req : Nat} {st : Pure.MallocngState}
    {MetaPost : Pure.MallocngState → Nat → Nat → Prop} {metaSpec : V4CallSpec X86.SepProp}
    {a1 a2 a3 a4 a5 : Val}
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymLibc : env.symAddr 3 = pl.symAddr "__libc" + 3#64)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hSymCtx10 : env.symAddr 10 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ)
    (hSymCtx13 : env.symAddr 13 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ)
    (hNone7 : P.fns 7 = none)
    (hNone9 : P.fns 9 = none)
    (hNone11 : P.fns 11 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallMmap : x86V4Arch.hasCall env 9 ccSysv6
      (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)).spec)
    (hCallAllocMeta : x86V4Arch.hasCall env 11 ccSysv6 metaSpec)
    (hMetaPre : ∀ args,
      (UnlockedHeapInv x86VmResources vg pl (physAvail - AsmCore.pageAlignUp (req + 20))
        (slotsAvail - 2) (advanceSeqState st) ∗
       AllocatorExtraInv (physAvail - AsmCore.pageAlignUp (req + 20)) (advanceSeqState st)) ⊢
      metaSpec.pre args)
    (hMetaPost : ∀ args rets,
      metaSpec.post args rets ⊢
        ∃ₛ (m : BitVec 64) (st2 : Pure.MallocngState) (physMeta slotsMeta : Nat)
            (oldFlags : Option (BitVec 64)),
          ⌜rets = [.int .w64 m] ∧
            Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
            m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
            4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum + physMeta ≤
              4096 * (advanceSeqState st).metaAreas.length +
                ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum +
                (physAvail - AsmCore.pageAlignUp (req + 20)) ∧
            MetaPost st2 physMeta slotsMeta⌝ ∗
          X86.ptsToU64 m .full 0#64 ∗
          X86.ptsToU64 (m + 8#64) .full 0#64 ∗
          X86.ptsToUninit (m + 16#64) 16 ∗
          optU64 (m + 32#64) oldFlags ∗
          UnlockedHeapInv x86VmResources vg pl physMeta slotsMeta st2 ∗
          AllocatorExtraInv physMeta st2)
    (hReqLo : Pure.MMAP_THRESHOLD ≤ req)
    (hReqHi : req ≤ Pure.MAX_MALLOC_REQ)
    (hSizeVma : AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes)
    (hPhysPg : AsmCore.pageAlignUp (req + 20) ≤ physAvail)
    (hSlots2 : 2 ≤ slotsAvail)
    (hPost : ∀ (st2 st' : Pure.MallocngState) (m base ptr : BitVec 64)
        (newG : Pure.GroupDesc) (gPos aid offUnits physRem slotsRem : Nat),
      (Pure.MallocngStateInv st' ∧
        4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
          X86_MAX_HEAP_PHYS_INIT ∧
        Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
        MetaPost st2 physRem slotsRem ∧
        let st2c : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
        newG = Pure.mkMmap63Group st2c m base (AsmCore.pageAlignUp (req + 20) / 4096) req offUnits ∧
        st' = Pure.insertMmap63GroupState st2c newG ∧
        ∃ (hgPos : gPos < st'.groups.length)
            (hidx : 0 < (st'.groups[gPos]'hgPos).slots.length),
          let g := st'.groups[gPos]'hgPos
          ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
          g.slots[0]'hidx = .userAlloc aid req offUnits ∧
          ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          st.allocTable aid = none ∧
          st'.allocTable = (fun k =>
            if k = aid then some (Pure.encodeBlockInfo
              { ptr := ptr, reqSize := req, groupId := g.groupId,
                slotIdx := 0, offUnits := offUnits, sc := g.sc, mapPages := g.mapPages })
            else st.allocTable k)) →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st') ⊢ post [.int .w64 ptr]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
     MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 0
      [.int .w64 (BitVec.ofNat 64 req), a1, a2, a3, a4, a5] := by
  have hReqLtMax : (0x7fffffffffffeffe#64).ult (BitVec.ofNat 64 req) = false := by
    unfold Pure.MAX_MALLOC_REQ at hReqHi
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      decide_eq_false_iff_not]
    omega
  prog_steps_block 1; repeat prog_pure; prog_steps
  simp only [evalCmpPred, L2.cmpPredInvert, W.bits, hReqLtMax, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block 1; repeat prog_pure; prog_steps
  have hThrCmp : (0x1ffeb#64).ult (BitVec.ofNat 64 req) = true := by
    unfold Pure.MAX_MALLOC_REQ at hReqHi
    unfold Pure.MMAP_THRESHOLD at hReqLo
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      decide_eq_true_eq]
    omega
  simp only [evalCmpPred, L2.cmpPredInvert, W.bits, hThrCmp, ↓reduceIte]
  exact large_mmap_b25_wp hSymSc hSymLibc hSymCtx5 hSymLock hSymCtx10 hSymCtx13
    hNone7 hNone9 hNone11 hCallUnlock hCallMmap hCallAllocMeta hMetaPre hMetaPost
    hReqLo hReqHi hSizeVma hPhysPg hSlots2 hPost

/-- Entry dispatch `B0 -> B1 -> B2 -> (B5 | B3 -> (B5 | B4 -> B5)) -> B6` for slotted requests
    (`0 ≤ req < MMAP_THRESHOLD`). -/
private theorem entry_b0_slotted_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement}
    {SlotPost : Nat → Pure.MallocngState → Nat → Nat → Nat → Prop} {slotSpec : Nat → V4CallSpec X86.SepProp}
    {physAvail slotsAvail req : Nat} {st : Pure.MallocngState}
    {a1 a2 a3 a4 a5 : Val}
    (hSymDb : env.symAddr 1 = pl.atomAddr debruijn32_3108AtomId)
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymLibc : env.symAddr 3 = pl.symAddr "__libc" + 3#64)
    (hSymCtx4 : env.symAddr 4 = pl.atomAddr malloc_contextAtomId)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hNone7 : P.fns 7 = none)
    (hNone15 : P.fns 15 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallAllocSlot : ∀ sc' : Nat, sc' < 48 → req + 4 ≤ Pure.sizeClassStride sc' →
      SlottedSizeClassChoice req sc' →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req →
      x86V4Arch.hasCall env 15 ccSysv6Ret2 (slotSpec sc'))
    (hSlotPre : ∀ sc' : Nat, sc' < 48 → req + 4 ≤ Pure.sizeClassStride sc' →
      SlottedSizeClassChoice req sc' →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req →
      ∀ (aSc : BitVec 64) (rest : List Val),
        aSc.truncate 32 = BitVec.ofNat 32 sc' →
        (UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
         AllocatorExtraInv physAvail st) ⊢
        (slotSpec sc').pre (.int .w64 aSc :: .int .w64 (BitVec.ofNat 64 req) :: rest))
    (hSlotPost : ∀ sc' : Nat, sc' < 48 → req + 4 ≤ Pure.sizeClassStride sc' →
      SlottedSizeClassChoice req sc' →
      ∀ args rets,
        (slotSpec sc').post args rets ⊢
          ∃ₛ (rIdx : BitVec 64) (r1 : Val) (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
            ∃ₛ (hgPos : gPos < st'.groups.length),
              let g := st'.groups[gPos]'hgPos
              let idx := Pure.ctz32Pure g.availMask
              ⌜rets = [.int .w64 rIdx, r1] ∧
                rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
                Pure.AllocSlotPostOk sc' req st' gPos ∧
                activeRingHead st' sc' = g.metaAddr ∧
                st'.allocTable = st.allocTable ∧
                SlotPost sc' st' gPos physRem slotsRem⌝ ∗
              PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos)
    (hFastSlotPost : ∀ (sc' gPos : Nat) (_hgPos : gPos < st.groups.length),
      sc' < 48 → SlottedSizeClassChoice req sc' →
      Pure.AllocSlotPostOk sc' req st gPos → SlotPost sc' st gPos physAvail slotsAvail)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hPost : ∀ (scMid : Nat) (stMid stOut : Pure.MallocngState) (gPosOut idxOut aid offUnits physOut slotsOut : Nat)
        (ptr : BitVec 64),
      SlottedCommitWitness SlotPost st req scMid stMid stOut gPosOut idxOut aid offUnits physOut slotsOut ptr →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physOut slotsOut stOut ∗
       AllocatorExtraInv physOut stOut) ⊢ post [.int .w64 ptr]) :
    (RODataAtomLoaded debruijn32_3108Atom pl ∗
     RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
     MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 0
      [.int .w64 (BitVec.ofNat 64 req), a1, a2, a3, a4, a5] := by
  have hReqHi : req ≤ Pure.MAX_MALLOC_REQ := by
    unfold Pure.MMAP_THRESHOLD at hReqLt; unfold Pure.MAX_MALLOC_REQ; omega
  have hReqLtMax : (0x7fffffffffffeffe#64).ult (BitVec.ofNat 64 req) = false := by
    unfold Pure.MAX_MALLOC_REQ at hReqHi
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      decide_eq_false_iff_not]
    omega
  prog_steps_block 1; repeat prog_pure; prog_steps
  simp only [evalCmpPred, L2.cmpPredInvert, W.bits, hReqLtMax, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block 1; repeat prog_pure; prog_steps
  have hThrCmp : (0x1ffeb#64).ult (BitVec.ofNat 64 req) = false := by
    unfold Pure.MMAP_THRESHOLD at hReqLt
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      decide_eq_false_iff_not]
    omega
  simp only [evalCmpPred, L2.cmpPredInvert, W.bits, hThrCmp, Bool.false_eq_true, ↓reduceIte]
  have hB5 : ∀ (p0 p4 p5 p6 : Val) (u64 : BitVec 64) (sc : Nat) (hSc48 : sc < 48)
      (hScEq : sc = Pure.sizeToClass req)
      (hFit : req + 4 ≤ Pure.sizeClassStride sc),
      (RODataAtomLoaded debruijn32_3108Atom pl ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
       MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
        mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 5
        [p0, .int .w64 u64, .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req),
         p4, p5, p6, .int .w64 (BitVec.ofNat 64 sc)] := by
    intro p0 p4 p5 p6 u64 sc hSc48 hScEq hFit
    prog_steps_block 1; repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ _)) ?_
    refine wpOps_load_u8_w8 (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        progArch, midArch, x86V4Arch, x86V4ArchWith, hSymLibc]) ?_
    prog_steps_block 2
    refine X86.Entails.trans ?_
      (slotted_b6_wp hSymDb hSymSc hSymCtx4 hSymCtx5 hSymLock hNone7 hNone15
        hCallUnlock hCallAllocSlot hSlotPre hSlotPost hFastSlotPost
        hSc48 hScEq hReqLt hFit hPost (vUnused := u64))
    rw [mallocngHeapInv_split_lock]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ∗ _))
      (X86.sepConj_elim_right _ _)
  let q := (req + 3) / 16
  have hQLt : q < 8191 := by dsimp only [q]; unfold Pure.MMAP_THRESHOLD at hReqLt; omega
  have hShr : ((BitVec.ofNat 64 req + 3#64) >>> 4) = BitVec.ofNat 64 q := bv64_add3_shr4_eq hReqLt
  have hSextQ := bv64_sext32_of_lt (n := q) (by omega)
  have hUle9f : (BitVec.ofNat 64 req + 3#64).ule 0x9f#64 = decide (q ≤ 9) := by
    unfold Pure.MMAP_THRESHOLD at hReqLt
    simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64)]
    dsimp only [q]
    by_cases h : (req + 3) / 16 ≤ 9 <;> simp [h] <;> omega
  prog_steps_block 1; repeat prog_pure; prog_steps
  simp only [evalBinOp, Bool.false_eq_true, ↓reduceIte,
    W.bits, show BitVec.ofNat 64 (4#8).toNat = 4#64 from rfl,
    show (4#64).toNat % 64 = 4 from rfl, hShr, hSextQ, hUle9f]
  by_cases hQLe9 : q ≤ 9
  · simp only [decide_eq_true hQLe9, ↓reduceIte]
    have hScEq : Pure.sizeToClass req = q := by
      unfold Pure.sizeToClass Pure.sizeToClassFromQ; simp [q, hQLe9]
    exact hB5 _ _ _ _ _ q (hScEq ▸ Pure.sizeToClass_lt_48 hReqLt) hScEq.symm
      (hScEq ▸ Pure.sizeToClass_stride_ge hReqLt)
  · simp only [decide_eq_false hQLe9, Bool.false_eq_true, ↓reduceIte]
    exact size_to_class_b3_wp hSymDb hSymSc hReqLt (by omega) fun p0 p4 p5 p6 u64 =>
      hB5 p0 p4 p5 p6 u64 (Pure.sizeToClass req) (Pure.sizeToClass_lt_48 hReqLt) rfl
        (Pure.sizeToClass_stride_ge hReqLt)

/-- Entry dispatch `B0 -> B1 -> (B25 | B2 -> (B5 | B3 -> (B5 | B4 -> B5)) -> B6)` for all
    `0 ≤ req ≤ Pure.MAX_MALLOC_REQ` (covering both positive and zero-size requests). -/
private theorem entry_b0_wp
    {P : MidProg} {env : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {vg : VaGranularity} {pl : LinkPlacement}
    {physAvail slotsAvail req : Nat} {st : Pure.MallocngState}
    {a1 a2 a3 a4 a5 : Val}
    (hSymDb : env.symAddr 1 = pl.atomAddr debruijn32_3108AtomId)
    (hSymSc : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSymLibc : env.symAddr 3 = pl.symAddr "__libc" + 3#64)
    (hSymCtx4 : env.symAddr 4 = pl.atomAddr malloc_contextAtomId)
    (hSymCtx5 : env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER)
    (hSymLock : env.symAddr 6 = pl.atomAddr malloc_lockAtomId)
    (hSymCtx10 : env.symAddr 10 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ)
    (hSymCtx13 : env.symAddr 13 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ)
    (hNone7 : P.fns 7 = none)
    (hNone9 : P.fns 9 = none)
    (hNone11 : P.fns 11 = none)
    (hNone15 : P.fns 15 = none)
    (hCallUnlock : x86V4Arch.hasCall env 7 ccSysv6
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec)
    (hCallMmap : Pure.MMAP_THRESHOLD ≤ req →
      x86V4Arch.hasCall env 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)).spec)
    (hCallAllocMeta : Pure.MMAP_THRESHOLD ≤ req → ∀ stCur,
      x86V4Arch.hasCall env 11 ccSysv6
        (allocMetaOpenFnSpec vg pl (physAvail - AsmCore.pageAlignUp (req + 20))
          (slotsAvail - 2) stCur).spec)
    (hCallAllocSlot : req < Pure.MMAP_THRESHOLD → ∀ sc' : Nat, sc' < 48 →
      req + 4 ≤ Pure.sizeClassStride sc' →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req →
      x86V4Arch.hasCall env 15 ccSysv6Ret2
        (allocSlotOpenFnSpec vg pl sc' req physAvail slotsAvail st).spec)
    (hReqHi : req ≤ Pure.MAX_MALLOC_REQ)
    (hSizeVma : Pure.MMAP_THRESHOLD ≤ req → AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes)
    (hPhys : Pure.mallocPhysCost req ≤ physAvail)
    (hSlots : Pure.mallocSlotsCost req ≤ slotsAvail)
    (hPost : ∀ (stOut : Pure.MallocngState) (gPosOut idxOut aid offUnits physOut slotsOut : Nat)
        (ptr : BitVec 64),
      (∃ (hgPosOut : gPosOut < stOut.groups.length)
          (hidxOut : idxOut < (stOut.groups[gPosOut]'hgPosOut).slots.length),
        let g := stOut.groups[gPosOut]'hgPosOut
        ptr = g.slotAddr idxOut + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
        g.slots[idxOut]'hidxOut = .userAlloc aid req offUnits ∧
        ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        physAvail - Pure.mallocPhysCost req ≤ physOut ∧
        slotsAvail - Pure.mallocSlotsCost req ≤ slotsOut ∧
        st.allocTable aid = none ∧
        stOut.allocTable = fun k =>
          if k = aid then
            some (Pure.encodeBlockInfo
              { ptr := ptr, reqSize := req, groupId := g.groupId,
                slotIdx := idxOut, offUnits := offUnits, sc := g.sc, mapPages := g.mapPages })
          else st.allocTable k) →
      (X86.ptsToUninit ptr req ∗
       MallocngHeapInv x86VmResources vg pl physOut slotsOut stOut ∗
       AllocatorExtraInv physOut stOut) ⊢ post [.int .w64 ptr]) :
    (RODataAtomLoaded debruijn32_3108Atom pl ∗
     RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
     MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P env cfg onExit) .erased env cfg
      mallocng_malloc_libc_malloc_implCert.l2Fn ab post post onExit 0
      [.int .w64 (BitVec.ofNat 64 req), a1, a2, a3, a4, a5] := by
  by_cases hLarge : Pure.MMAP_THRESHOLD ≤ req
  · have hCostPhys : Pure.mallocPhysCost req = AsmCore.pageAlignUp (req + 20) + 16384 := by
      unfold Pure.mallocPhysCost Pure.MMAP_THRESHOLD at hLarge ⊢
      simp only [show ¬ (req < 131052) by omega, ↓reduceIte]; rfl
    have hCostSlots : Pure.mallocSlotsCost req = 12 := by
      unfold Pure.mallocSlotsCost Pure.MMAP_THRESHOLD at hLarge ⊢
      simp [show ¬ (req < 131052) by omega]
    refine X86.Entails.trans ?_
      (entry_b0_mmap_wp (MetaPost := fun _ p s =>
          p = physAvail - AsmCore.pageAlignUp (req + 20) - 16384 ∧ s = slotsAvail - 2 - 10)
        hSymSc hSymLibc hSymCtx5 hSymLock hSymCtx10 hSymCtx13
        hNone7 hNone9 hNone11 hCallUnlock (hCallMmap hLarge)
        (hCallAllocMeta hLarge (advanceSeqState st))
        (fun _ => by
          dsimp only [allocMetaOpenFnSpec]
          exact X86.pure_sepConj_intro_left ⟨by omega, by omega⟩ X86.Entails.rfl)
        (fun _ rets => by
          dsimp only [allocMetaOpenFnSpec]
          rcases rets with _ | ⟨rM, _ | _⟩
          · exact X86.pure_elim False.elim
          · cases rM with
            | int wM m =>
              cases wM with
              | w64 =>
                refine X86.sepExists_elim fun st2 => ?_
                refine X86.pure_sepConj_elim_left fun ⟨hAm, hVa, hMon⟩ => ?_
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ m)
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ (physAvail - AsmCore.pageAlignUp (req + 20) - 16384))
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ (slotsAvail - 2 - 10))
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ (none : Option (BitVec 64)))
                refine X86.pure_sepConj_intro_left ⟨rfl, hAm, hVa, hMon, rfl, rfl⟩ ?_
                have hSp : X86.ptsToUninit (m + 16#64) 24 =
                    (X86.ptsToUninit (m + 16#64) 16 ∗ X86.ptsToUninit (m + 32#64) 8) := by
                  have h := X86.ptsToUninit_add (addr := m + 16#64) (n := 16) (m := 8) (by decide)
                  have ha : m + 16#64 + 16#64 = m + 32#64 := by rw [BitVec.add_assoc]; rfl
                  rw [ha] at h; rw [show (24 : Nat) = 16 + 8 from rfl, h]
                dsimp only [optU64]
                rw [hSp]
                sep_perm
              | w8 | w16 | w32 => simp only; exact X86.pure_elim False.elim
            | _ => simp only; exact X86.pure_elim False.elim
          · simp only; exact X86.pure_elim False.elim)
        hLarge hReqHi (hSizeVma hLarge) (by omega) (by omega)
        fun _ st' _ _ ptr _ gPos aid offUnits physRem slotsRem hWit => by
          obtain ⟨_, _, _, ⟨hPrEq, hSrEq⟩, _, _, hgPos, hidx, hPtrEq, hSlotEq, hNe0, hAlign,
            hVaLim, hLim64, hFresh, hTblEq⟩ := hWit
          exact hPost st' gPos 0 aid offUnits physRem slotsRem ptr
            ⟨hgPos, hidx, hPtrEq, hSlotEq, hNe0, hAlign, hVaLim, hLim64, by omega, by omega, hFresh, hTblEq⟩)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded debruijn32_3108Atom pl ∗ _)) (X86.sepConj_elim_right _ _)
  · have hReqLt : req < Pure.MMAP_THRESHOLD := by omega
    refine entry_b0_slotted_wp
      (SlotPost := fun _ _ _ p s =>
        physAvail - Pure.mallocPhysCost req ≤ p ∧ slotsAvail - Pure.mallocSlotsCost req ≤ s)
      (slotSpec := fun sc' => (allocSlotOpenFnSpec vg pl sc' req physAvail slotsAvail st).spec)
      hSymDb hSymSc hSymLibc hSymCtx4 hSymCtx5 hSymLock hNone7 hNone15 hCallUnlock
      (fun sc' hSc' hFit' _ hNeed' => hCallAllocSlot hReqLt sc' hSc' hFit' hNeed')
      (fun sc' hSc' hFit' _ _ aSc rest hScTr => by
        dsimp only [allocSlotOpenFnSpec]
        exact X86.pure_sepConj_intro_left ⟨hScTr, rfl, hSc', hReqLt, hFit', hPhys, hSlots⟩ X86.Entails.rfl)
      (fun sc' _ _ _ _ rets => by
        dsimp only [allocSlotOpenFnSpec]
        rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
        · simp only; exact X86.pure_elim False.elim
        · simp only; exact X86.pure_elim False.elim
        · cases r0 with
          | int w0 rIdx =>
            cases w0 with
            | w64 =>
              refine X86.sepExists_elim fun st' => X86.sepExists_elim fun gPos =>
                X86.sepExists_elim fun physRem => X86.sepExists_elim fun slotsRem =>
                X86.sepExists_elim fun hgPos => ?_
              refine X86.pure_sepConj_elim_left fun ⟨hIdxTr, hOk, hHeadEq, hTblEq, hPLe, hSLe⟩ => ?_
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ rIdx)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ r1)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
              exact X86.pure_sepConj_intro_left ⟨rfl, hIdxTr, hOk, hHeadEq, hTblEq, hPLe, hSLe⟩ X86.Entails.rfl
            | w8 | w16 | w32 => simp only; exact X86.pure_elim False.elim
          | _ => simp only; exact X86.pure_elim False.elim
        · simp only; exact X86.pure_elim False.elim)
      (fun _ _ _ _ _ _ => ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩)
      hReqLt
      fun _ _ stOut gPosOut idxOut aid offUnits physOut slotsOut ptr hWit =>
        hPost stOut gPosOut idxOut aid offUnits physOut slotsOut ptr
          ⟨hWit.hgPosOut, hWit.hidxOut, hWit.hPtrEq, hWit.hSlotEq, hWit.hNe0, hWit.hAlign,
            hWit.hVaLim, hWit.hLim64, hWit.hSlotPost.1, hWit.hSlotPost.2, hWit.hFresh, hWit.hTblEq⟩

private theorem pageAlignUp_mono {a b : Nat} (h : a ≤ b) :
    AsmCore.pageAlignUp a ≤ AsmCore.pageAlignUp b := by
  unfold AsmCore.pageAlignUp
  exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))

private theorem mallocImplCert_dataRef_lookup :
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 1)).map (fun d => (d.target, d.effAddend)) =
      some (.atom { unit := "mallocng_malloc", idx := 8 } 0, 0) ∧
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 2)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_size_classes" false, 0) ∧
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 3)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__libc" false, 3) ∧
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 4)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_context" false, 0) ∧
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 5)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_context" false, 12) ∧
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 6)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_lock" false, 0) ∧
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 10)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_context" false, 912) ∧
    (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == 13)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_context" false, 848) := by
  decide

private theorem mallocImplCert_dataRefs_mem :
    ∀ d ∈ mallocng_malloc_libc_malloc_implCert.dataRefs,
      d.isGot = false ∧ (
      (d.symId = 1 ∧ d.target = .atom { unit := "mallocng_malloc", idx := 8 } 0 ∧ d.effAddend = 0) ∨
      (d.symId = 2 ∧ d.target = .sym "__malloc_size_classes" false ∧ d.effAddend = 0) ∨
      (d.symId = 3 ∧ d.target = .sym "__libc" false ∧ d.effAddend = 3) ∨
      (d.symId = 4 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 0) ∨
      (d.symId = 5 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 12) ∨
      (d.symId = 6 ∧ d.target = .sym "__malloc_lock" false ∧ d.effAddend = 0) ∨
      (d.symId = 10 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 912) ∨
      (d.symId = 13 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 848)) := by
  decide

private def mallocImplSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr mallocng_malloc_libc_malloc_implAtomId
  | 1 => pl.atomAddr debruijn32_3108AtomId
  | 2 => pl.symAddr "__malloc_size_classes"
  | 3 => pl.symAddr "__libc" + 3#64
  | 4 => pl.symAddr "__malloc_context"
  | 5 => pl.symAddr "__malloc_context" + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER
  | 6 => pl.symAddr "__malloc_lock"
  | 7 => pl.symAddr "__unlock"
  | 8 => pl.symAddr "___errno_location"
  | 9 => pl.symAddr "__mmap"
  | 10 => pl.symAddr "__malloc_context" + BitVec.ofNat 64 Pure.CTX_OFF_SEQ
  | 11 => pl.symAddr "__malloc_alloc_meta"
  | 12 => pl.symAddr "__lock"
  | 13 => pl.symAddr "__malloc_context" + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ
  | 14 => pl.symAddr "munmap"
  | 15 => pl.atomAddr alloc_slotAtomId
  | _ => 0#64

private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem lookup_sysv6Ret2Cc_cert_eq :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private def mallocImplEnv (vg : VaGranularity) (pl : LinkPlacement)
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (unlockStack allocMetaStack allocSlotStack stackNeed : Nat) :
    ProofLib.X86.Program.X86EnvCtx where
  symAddr := mallocImplSymAddr pl
  calls := fun s cc sp =>
    (s = 7 ∧ cc = ccSysv6 ∧ sp = (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec) ∨
    (s = 9 ∧ cc = ccSysv6 ∧ ∃ req, Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes ∧
      sp = (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)).spec) ∨
    (s = 11 ∧ cc = ccSysv6 ∧ ∃ req stCur, Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail ∧
      sp = (allocMetaOpenFnSpec vg pl (physAvail - AsmCore.pageAlignUp (req + 20))
        (slotsAvail - 2) stCur).spec) ∨
    (s = 15 ∧ cc = ccSysv6Ret2 ∧ ∃ sc' req, sc' < 48 ∧ req < Pure.MMAP_THRESHOLD ∧
      req + 4 ≤ Pure.sizeClassStride sc' ∧
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail ∧
      sp = (allocSlotOpenFnSpec vg pl sc' req physAvail slotsAvail st).spec)
  callsInd := fun _ _ _ => False
  ctx := ctx
  ctxPers := inferInstance
  stackOf := fun s =>
    if s = 0 then stackNeed
    else if s = 7 then unlockStack
    else if s = 9 then 64
    else if s = 11 then allocMetaStack
    else if s = 15 then allocSlotStack
    else 0
  callConvs := x86CertCallConvTable
  tls := none

private theorem libc_malloc_impl_linked_core
    {runCfg : X86.RunCfg} {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {unlockStack allocMetaStack allocSlotStack stackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hMmap : ∀ req, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)))
    (hAllocMeta : ∀ req stCur, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        (allocMetaOpenFnSpec vg pl (physAvail - AsmCore.pageAlignUp (req + 20))
          (slotsAvail - 2) stCur allocMetaStack))
    (hAllocSlot : ∀ sc' req, sc' < 48 → req < Pure.MMAP_THRESHOLD →
      req + 4 ≤ Pure.sizeClassStride sc' →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (allocSlotOpenFnSpec vg pl sc' req physAvail slotsAvail st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnMmap : 128 ≤ stackNeed)
    (hSnMeta : 64 + allocMetaStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed) :
    let env := mallocImplEnv vg pl ctx physAvail slotsAvail st unlockStack allocMetaStack allocSlotStack stackNeed
    let P : MidProg := MidProg.empty.add 0 mallocng_malloc_libc_malloc_implCert.toMidFn
    X86ProgLinked runCfg .erased P env ∧
    env.symAddr 1 = pl.atomAddr debruijn32_3108AtomId ∧
    env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId ∧
    env.symAddr 3 = pl.symAddr "__libc" + 3#64 ∧
    env.symAddr 4 = pl.atomAddr malloc_contextAtomId ∧
    env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER ∧
    env.symAddr 6 = pl.atomAddr malloc_lockAtomId ∧
    env.symAddr 10 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ ∧
    env.symAddr 13 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ := by
  intro env P
  let certS : X86AtomCert := { mallocng_malloc_libc_malloc_implCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert certS .erased = true :=
    checkX86AtomCert_mono_stackNeed mallocng_malloc_libc_malloc_implCert_ok
      (by rw [mallocImplCert_stackNeed_eq]; omega)
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun sym ccId cc sp hCall hLk => ?_) lookup_sysv6Cc_cert
      (fun envCtx hSym _ hEnvCalls => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, req, hLo, hHi, hVma, rfl⟩ |
        ⟨rfl, rfl, req, stCur, hLo, hHi, hP, hS, rfl⟩ |
        ⟨rfl, rfl, sc', req, hSc, hLt, hFit, hNeed, hP, hS, rfl⟩
      · have hCc : cc = sysv6Cc := by
          dsimp only [env, mallocImplEnv] at hLk; rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
        subst hCc; exact hUnlock
      · have hCc : cc = sysv6Cc := by
          dsimp only [env, mallocImplEnv] at hLk; rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
        subst hCc; exact hMmap req hLo hHi hVma
      · have hCc : cc = sysv6Cc := by
          dsimp only [env, mallocImplEnv] at hLk; rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
        subst hCc; exact hAllocMeta req stCur hLo hHi hP hS
      · have hCc : cc = sysv6Ret2Cc := by
          dsimp only [env, mallocImplEnv] at hLk; rw [lookup_sysv6Ret2Cc_cert_eq] at hLk; exact Option.some.inj hLk.symm
        subst hCc; exact hAllocSlot sc' req hSc hLt hFit hNeed hP hS
    · have hToMid : certS.toMidFn = mallocng_malloc_libc_malloc_implCert.toMidFn := by
        dsimp only [X86AtomCert.toMidFn]; congr 1; funext ab
        simp only [X86AtomCert.abPred, show certAllocaSize certS = 0 from rfl,
          show certAllocaSize mallocng_malloc_libc_malloc_implCert = 0 from rfl, true_or]
      rw [← hToMid]
      exact x86LowerCert_of_check_ext lookup_sysv6Cc_cert hCertOk (calleeStack := env.stackOf)
        { codeLoaded := hCode
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            rcases mallocImplCert_callees_mem c hc with
              ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
              ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
              ⟨h1, h2, _, h4, _, _⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hUnlockDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hErrnoDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hMmapDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hAllocMetaDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hLockFnDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hMunmapDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hAllocSlotDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, alloc_slotAtomId, bv64_ofInt_zero, BitVec.add_zero]⟩
          calleeSound := fun c hc cc' sp hLk hC => by
            have h := hEnvCalls c.symId c.ccId cc' sp hLk hC
            rw [hSym]; exact h
          calleeGotSlots := fun c hc hGot => by
            rcases mallocImplCert_callees_mem c hc with
              ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
              ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
              ⟨_, _, _, _, _, h⟩ <;> simp [h] at hGot
          calleeStacks := fun c hc => by
            rcases mallocImplCert_callees_mem c hc with
              ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ |
              ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ |
              ⟨h1, _, _, _, h5, _⟩ <;>
            · dsimp only [certS, env, mallocImplEnv]; rw [h1, h5, mallocImplCert_frameSize_eq]; simp; omega
          dataRefAddrs := fun d hd => by
            rcases (mallocImplCert_dataRefs_mem d hd).2 with
              ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
              ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hDbDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, debruijn32_3108AtomId, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hScDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hLibcDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, Pure.CTX_OFF_MMAP_COUNTER]; rfl⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hLockDataDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, Pure.CTX_OFF_SEQ]; rfl⟩
            · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplEnv, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, Pure.CTX_OFF_UNMAP_SEQ]; rfl⟩
          dataRefGotSlots := fun d hd hGot => by
            have h := (mallocImplCert_dataRefs_mem d hd).1; rw [h] at hGot; cases hGot
          callIndSound := fun h => by simp [certS, mallocImplCert_no_ind] at h
          switchTables := fun sw hsw => by simp [certS, mallocImplCert_no_switch] at hsw }
  refine ⟨hLinked, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPl.sym_size_classes
  · exact hPl.sym_malloc_context
  · exact congrArg (· + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) hPl.sym_malloc_context
  · exact hPl.sym_malloc_lock
  · exact congrArg (· + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) hPl.sym_malloc_context
  · exact congrArg (· + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) hPl.sym_malloc_context

/-- Post-state extra invariant carried by `libc_malloc_impl_open_fnSpecAt`: preserves
    `AllocatorExtraInv physRem st'` and records the fresh `aid` allocation table update. -/
@[expose] public def mallocImplAllocExtraPost (st : Pure.MallocngState)
    (ptr : BitVec 64) (req : Nat) (st' : Pure.MallocngState)
    (gPos idx aid offUnits physRem _slotsRem : Nat) : X86.SepProp :=
  ⌜∃ (hgPos : gPos < st'.groups.length),
    st.allocTable aid = none ∧
    st'.allocTable = fun k =>
      if k = aid then
        some (Pure.encodeBlockInfo
          { ptr := ptr, reqSize := req, groupId := (st'.groups[gPos]'hgPos).groupId,
            slotIdx := idx, offUnits := offUnits,
            sc := (st'.groups[gPos]'hgPos).sc, mapPages := (st'.groups[gPos]'hgPos).mapPages })
      else st.allocTable k⌝ ∗
  AllocatorExtraInv physRem st'

/-- ProofLib V5 end-to-end open-state specification of `__libc_malloc_impl(req)` for
    `1 ≤ req ≤ maxReq` over arbitrary `pl : LinkPlacement`, matching `AlignedAlloc.mallocOpenResFnSpec`. -/
public theorem libc_malloc_impl_open_fnSpecAt
    {runCfg : X86.RunCfg} {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {unlockStack allocMetaStack allocSlotStack stackNeed maxReq : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hMmap : ∀ req, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)))
    (hAllocMeta : ∀ req stCur, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        (allocMetaOpenFnSpec vg pl (physAvail - AsmCore.pageAlignUp (req + 20))
          (slotsAvail - 2) stCur allocMetaStack))
    (hAllocSlot : ∀ sc' req, sc' < 48 → req < Pure.MMAP_THRESHOLD →
      req + 4 ≤ Pure.sizeClassStride sc' →
      Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (allocSlotOpenFnSpec vg pl sc' req physAvail slotsAvail st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hMaxReqVma : Pure.MMAP_THRESHOLD ≤ maxReq → AsmCore.pageAlignUp (maxReq + 20) ≤ vg.maxVmaBytes)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnMmap : 128 ≤ stackNeed)
    (hSnMeta : 64 + allocMetaStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
        (AllocatorExtraInv physAvail st) (mallocImplAllocExtraPost st) stackNeed maxReq) := by
  obtain ⟨hLinked, hS1, hS2, hS3, hS4, hS5, hS6, hS10, hS13⟩ :=
    libc_malloc_impl_linked_core hNoExt hPl hCode hUnlock hMmap hAllocMeta hAllocSlot
      hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
      hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnMmap hSnMeta hSnSlot
  have hCtx3 : ctx ⊢
      (RODataAtomLoaded debruijn32_3108Atom pl ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) := by
    have hDup : ctx ⊢ (ctx ∗ ctx) :=
      X86.Entails.trans X86.SepPersistent.persistent
        (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup_box ctx))
          (X86.sepConj_mono (X86.pers_elim ctx) (X86.pers_elim ctx)))
    exact X86.Entails.trans hDup (X86.sepConj_mono hDbRodata
      (X86.Entails.trans hDup (X86.sepConj_mono hScRodata hMt0)))
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc_cert fun args => ?_
  dsimp only [mallocOpenResFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w reqBv =>
    cases w with
    | w64 =>
      dsimp only
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨_, hReqMax, hPhys, hSlots⟩ => ?_
      have hReqHi : reqBv.toNat ≤ Pure.MAX_MALLOC_REQ := Nat.le_trans hReqMax hMaxReq
      have hVma : Pure.MMAP_THRESHOLD ≤ reqBv.toNat →
          AsmCore.pageAlignUp (reqBv.toNat + 20) ≤ vg.maxVmaBytes := fun hLo =>
        Nat.le_trans (pageAlignUp_mono (Nat.add_le_add_right hReqMax 20))
          (hMaxReqVma (Nat.le_trans hLo hReqMax))
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      dsimp only [X86AtomCert.toMidFn]
      have hArgEq : [Val.int .w64 reqBv, a1, a2, a3, a4, a5] =
          [Val.int .w64 (BitVec.ofNat 64 reqBv.toNat), a1, a2, a3, a4, a5] := by
        have h : reqBv = BitVec.ofNat 64 reqBv.toNat := by
          apply BitVec.eq_of_toNat_eq; simp []
        rw [← h]
      rw [hArgEq]
      refine X86.Entails.trans ?_
        (entry_b0_wp hS1 hS2 hS3 hS4 hS5 hS6 hS10 hS13
          rfl rfl rfl rfl
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (fun hLo => Or.inr (Or.inl ⟨rfl, rfl, reqBv.toNat, hLo, hReqHi, hVma hLo, rfl⟩))
          (fun hLo stCur => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, reqBv.toNat, stCur, hLo, hReqHi, hPhys, hSlots, rfl⟩)))
          (fun hLt sc' hSc hFit hNeed => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, sc', reqBv.toNat, hSc, hLt, hFit, hNeed, hPhys, hSlots, rfl⟩)))
          hReqHi hVma hPhys hSlots fun stOut gPosOut idxOut aid offUnits physOut slotsOut ptr hWit => ?_)
      · dsimp only [mallocImplEnv]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
               AllocatorExtraInv physAvail st)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hCtx3) (by sep_perm)
      · obtain ⟨hgPosOut, hidxOut, hPtrEq, hSlotEq, hNe0, hAlign, hVaLim, hLim64, hPhysOut,
          hSlotsOut, hFresh, hTblEq⟩ := hWit
        rw [← hArgEq]
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ stOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPosOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ idxOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ offUnits)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ physOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsOut)
        refine X86.pure_sepConj_intro_left
          ⟨hgPosOut, hidxOut, hPtrEq, hSlotEq, hNe0, hAlign, hVaLim, hLim64, hPhysOut, hSlotsOut⟩ ?_
        dsimp only [mallocImplAllocExtraPost]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨hgPosOut, hFresh, hTblEq⟩ X86.Entails.rfl)))
        exact X86.Entails.rfl
    | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
  | _ => exact X86.pure_sepConj_elim_left False.elim

/-- Open-state System V AMD64 contract for `__libc_malloc_impl(0)` (`req = 0#64`): returns a
    non-null 16-byte-aligned pointer `ptr` backed by a zero-size `.userAlloc aid 0 offUnits` slot
    and updated `AllocatorExtraInv`. -/
@[expose] public def mallocZeroOpenResFnSpec (vm : X86VmResources) (vg : VaGranularity)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (Rpre : X86.SepProp)
    (Rpost : BitVec 64 → Nat → Pure.MallocngState → Nat → Nat → Nat → Nat → Nat → Nat → X86.SepProp)
    (stackNeed : Nat := 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          ⌜reqBv = 0#64 ∧
            Pure.mallocPhysCost 0 ≤ physAvail ∧
            Pure.mallocSlotsCost 0 ≤ slotsAvail⌝ ∗
          MallocngHeapInv vm vg pl physAvail slotsAvail st ∗ Rpre
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 _ :: _, [.int .w64 ptr] =>
          ∃ₛ (st' : Pure.MallocngState) (gPos idx aid offUnits physRem slotsRem : Nat),
            ⌜∃ (hgPos : gPos < st'.groups.length)
                (hidx : idx < (st'.groups[gPos]'hgPos).slots.length),
              ptr = (st'.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
              (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid 0 offUnits ∧
              ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat ≤ 2 ^ 64 ∧
              physAvail - Pure.mallocPhysCost 0 ≤ physRem ∧
              slotsAvail - Pure.mallocSlotsCost 0 ≤ slotsRem⌝ ∗
            X86.ptsToUninit ptr 0 ∗
            MallocngHeapInv vm vg pl physRem slotsRem st' ∗
            Rpost ptr 0 st' gPos idx aid offUnits physRem slotsRem
        | _, _ => ⌜False⌝ }

/-- ProofLib V5 end-to-end open-state specification of `__libc_malloc_impl(0)` over arbitrary
    `pl : LinkPlacement` (only invokes slotted path, requiring neither `__mmap` nor `__malloc_alloc_meta`). -/
public theorem libc_malloc_impl_zero_open_fnSpecAt
    {runCfg : X86.RunCfg} {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {unlockStack allocSlotStack stackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hAllocSlot : ∀ sc', sc' < 48 → 4 ≤ Pure.sizeClassStride sc' →
      Pure.allocSlotPhysNeed sc' 0 ≤ Pure.mallocPhysCost 0 →
      Pure.mallocPhysCost 0 ≤ physAvail → Pure.mallocSlotsCost 0 ≤ slotsAvail →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (allocSlotOpenFnSpec vg pl sc' 0 physAvail slotsAvail st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocZeroOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
        (AllocatorExtraInv physAvail st) (mallocImplAllocExtraPost st) stackNeed) := by
  let certS : X86AtomCert := { mallocng_malloc_libc_malloc_implCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert certS .erased = true :=
    checkX86AtomCert_mono_stackNeed mallocng_malloc_libc_malloc_implCert_ok
      (by rw [mallocImplCert_stackNeed_eq]; omega)
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr mallocng_malloc_libc_malloc_implAtomId
        else if s = 7 then pl.symAddr "__unlock"
        else if s = 8 then pl.symAddr "___errno_location"
        else if s = 9 then pl.symAddr "__mmap"
        else if s = 11 then pl.symAddr "__malloc_alloc_meta"
        else if s = 12 then pl.symAddr "__lock"
        else if s = 14 then pl.symAddr "munmap"
        else if s = 15 then pl.atomAddr alloc_slotAtomId
        else match mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == s) with
          | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
          | none => 0#64
      calls := fun s cc sp =>
        (s = 7 ∧ cc = ccSysv6 ∧ sp = (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec) ∨
        (s = 15 ∧ cc = ccSysv6Ret2 ∧ ∃ sc', sc' < 48 ∧ 4 ≤ Pure.sizeClassStride sc' ∧
          Pure.allocSlotPhysNeed sc' 0 ≤ Pure.mallocPhysCost 0 ∧
          Pure.mallocPhysCost 0 ≤ physAvail ∧ Pure.mallocSlotsCost 0 ≤ slotsAvail ∧
          sp = (allocSlotOpenFnSpec vg pl sc' 0 physAvail slotsAvail st).spec)
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then stackNeed
        else if s = 7 then unlockStack
        else if s = 15 then allocSlotStack
        else 0
      callConvs := x86CertCallConvTable
      tls := none }
  let P : MidProg := MidProg.empty.add 0 mallocng_malloc_libc_malloc_implCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun sym ccId cc sp hCall hLk => ?_) lookup_sysv6Cc_cert
      (fun envCtx hSym _ hEnvCalls => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, sc', hSc, hFit, hNeed, hP, hS, rfl⟩
      · have hCc : cc = sysv6Cc := by
          rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
        subst hCc; exact hUnlock
      · have hCc : cc = sysv6Ret2Cc := by
          rw [lookup_sysv6Ret2Cc_cert_eq] at hLk; exact Option.some.inj hLk.symm
        subst hCc; exact hAllocSlot sc' hSc hFit hNeed hP hS
    · have hToMid : certS.toMidFn = mallocng_malloc_libc_malloc_implCert.toMidFn := by
        dsimp only [X86AtomCert.toMidFn]; congr 1; funext ab
        simp only [X86AtomCert.abPred, show certAllocaSize certS = 0 from rfl,
          show certAllocaSize mallocng_malloc_libc_malloc_implCert = 0 from rfl, true_or]
      rw [← hToMid]
      exact x86LowerCert_of_check_ext lookup_sysv6Cc_cert hCertOk (calleeStack := env.stackOf)
        { codeLoaded := hCode
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            rcases mallocImplCert_callees_mem c hc with
              ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
              ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
              ⟨h1, h2, _, h4, _, _⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hUnlockDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hErrnoDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hMmapDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hAllocMetaDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hLockFnDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hMunmapDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hAllocSlotDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase, alloc_slotAtomId]⟩
          calleeSound := fun c hc cc' sp hLk hC => by
            have h := hEnvCalls c.symId c.ccId cc' sp hLk hC
            rw [hSym]; exact h
          calleeGotSlots := fun c hc hGot => by
            rcases mallocImplCert_callees_mem c hc with
              ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
              ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
              ⟨_, _, _, _, _, h⟩ <;> simp [h] at hGot
          calleeStacks := fun c hc => by
            rcases mallocImplCert_callees_mem c hc with
              ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ |
              ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ |
              ⟨h1, _, _, _, h5, _⟩ <;>
            · dsimp only [certS, env]; rw [h1, h5, mallocImplCert_frameSize_eq]; simp; omega
          dataRefAddrs := fun d hd => by
            have hTgt := List.all_eq_true.mp mallocImplCert_dataRefs_targets d hd
            have hUniq := List.all_eq_true.mp mallocImplCert_dataRefs_unique d hd
            have hNe := List.all_eq_true.mp mallocImplCert_dataRefs_ne d hd
            simp only [Bool.and_eq_true, bne_iff_ne] at hNe
            refine ⟨?_, ?_⟩
            · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hTgt
              rcases hTgt.2 with (((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩
              · rw [h1]; exact hDbDef
              · rw [h1]; exact hScDef
              · rw [h1]; exact hLibcDef
              · rw [h1]; exact hCtxDef
              · rw [h1]; exact hLockDataDef
            · rw [hSym]; dsimp only [env]
              simp only [hNe.1.1.1.1.1.1.1, hNe.1.1.1.1.1.1.2, hNe.1.1.1.1.1.2, hNe.1.1.1.1.2,
                hNe.1.1.1.2, hNe.1.1.2, hNe.1.2, hNe.2, ↓reduceIte]
              cases hfind : mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
              | none => simp [hfind] at hUniq
              | some d' =>
                simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
                dsimp only; rw [hUniq.1, hUniq.2]
          dataRefGotSlots := fun d hd hGot => by
            have hTgt := List.all_eq_true.mp mallocImplCert_dataRefs_targets d hd
            simp [hGot] at hTgt
          callIndSound := fun h => by simp [certS, mallocImplCert_no_ind] at h
          switchTables := fun sw hsw => by simp [certS, mallocImplCert_no_switch] at hsw }
  have hCtx3 : ctx ⊢
      (RODataAtomLoaded debruijn32_3108Atom pl ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) := by
    have hDup : ctx ⊢ (ctx ∗ ctx) :=
      X86.Entails.trans X86.SepPersistent.persistent
        (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup_box ctx))
          (X86.sepConj_mono (X86.pers_elim ctx) (X86.pers_elim ctx)))
    exact X86.Entails.trans hDup (X86.sepConj_mono hDbRodata
      (X86.Entails.trans hDup (X86.sepConj_mono hScRodata hMt0)))
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc_cert fun args => ?_
  dsimp only [mallocZeroOpenResFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w reqBv =>
    cases w with
    | w64 =>
      dsimp only
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨hReq0, hPhys, hSlots⟩ => ?_
      subst hReq0
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      dsimp only [X86AtomCert.toMidFn]
      have h0Lo : ¬ (Pure.MMAP_THRESHOLD ≤ 0) := by unfold Pure.MMAP_THRESHOLD; omega
      obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD10, hD13⟩ := mallocImplCert_dataRef_lookup
      have hSymOf : ∀ {s : Nat} {t : AtomSep.ObjLink.TargetRef} {off : Int},
          s ≠ 0 → s ≠ 7 → s ≠ 8 → s ≠ 9 → s ≠ 11 → s ≠ 12 → s ≠ 14 → s ≠ 15 →
          (mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == s)).map
            (fun d => (d.target, d.effAddend)) = some (t, off) →
          env.toV4.symAddr s = pl.targetBase t + BitVec.ofInt 64 off := by
        intro s t off h0 h7 h8 h9 h11 h12 h14 h15 hEq
        dsimp only [ProofLib.X86.Program.X86EnvCtx.toV4, env]
        simp only [h0, h7, h8, h9, h11, h12, h14, h15, ↓reduceIte]
        cases hf : mallocng_malloc_libc_malloc_implCert.dataRefs.find? (fun d => d.symId == s) with
        | none => simp [hf] at hEq
        | some d =>
          simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
          dsimp only; rw [hEq.1, hEq.2]
      refine X86.Entails.trans ?_
        (entry_b0_wp (req := 0)
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD1]
              simp [X86.ObjLink.LinkPlacement.targetBase, debruijn32_3108AtomId])
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD2]
              simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_size_classes])
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD3]
              simp [X86.ObjLink.LinkPlacement.targetBase])
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD4]
              simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context])
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD5]
              simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context, Pure.CTX_OFF_MMAP_COUNTER])
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD6]
              simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_lock])
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD10]
              simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context, Pure.CTX_OFF_SEQ])
          (by rw [hSymOf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD13]
              simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context, Pure.CTX_OFF_UNMAP_SEQ])
          rfl rfl rfl rfl
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (fun h => False.elim (h0Lo h))
          (fun h => False.elim (h0Lo h))
          (fun _ sc' hSc hFit hNeed => Or.inr ⟨rfl, rfl, sc', hSc, by omega, hNeed, hPhys, hSlots, rfl⟩)
          (by unfold Pure.MAX_MALLOC_REQ; omega)
          (fun h => False.elim (h0Lo h))
          hPhys hSlots fun stOut gPosOut idxOut aid offUnits physOut slotsOut ptr hWit => ?_)
      · refine X86.Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
               AllocatorExtraInv physAvail st)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hCtx3) (by sep_perm)
      · obtain ⟨hgPosOut, hidxOut, hPtrEq, hSlotEq, hNe0, hAlign, hVaLim, hLim64, hPhysOut,
          hSlotsOut, hFresh, hTblEq⟩ := hWit
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ stOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPosOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ idxOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ offUnits)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ physOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsOut)
        refine X86.pure_sepConj_intro_left
          ⟨hgPosOut, hidxOut, hPtrEq, hSlotEq, hNe0, hAlign, by omega, by omega, hPhysOut, hSlotsOut⟩ ?_
        dsimp only [mallocImplAllocExtraPost]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left ⟨hgPosOut, hFresh, hTblEq⟩ X86.Entails.rfl)))
        exact X86.Entails.rfl
    | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
  | _ => exact X86.pure_sepConj_elim_left False.elim

/-! ## 6. Granularity- & `HeapP`-Parameterized Open-Step Contracts (`Slotted` & `Mmap`) -/

/-- Exact fast-vs-slow step outcome of `__malloc_alloc_meta` (aligned with `HeapP.Mmap63OpenStepAt`). -/
@[expose] public def MallocImpl.AllocMetaStepOutcome (fastOnly : Bool)
    (st st' : Pure.MallocngState) (physB slotsB physB' slotsB' : Nat) : Prop :=
  ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.freeMetaRing.length + st'.availMetaCount + 1 =
      st.freeMetaRing.length + st.availMetaCount ∧
    physB' = physB ∧
    slotsB' = slotsB) ∨
  (fastOnly = false ∧
    st'.metaAreas.length = st.metaAreas.length + 1 ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.availMetaCount = 100 ∧
    physB - 4096 ≤ physB' ∧
    physB' ≤ physB ∧
    slotsB - 2 ≤ slotsB' ∧
    slotsB' ≤ slotsB ∧
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    4096 + physB' = physB)

/-- Open-step `ccSysv6` contract for `__malloc_alloc_meta()` parameterized by `vg : VaGranularity`
    and `fastOnly : Bool`, tracking exact fast-path (`0` phys, `0` VA slots) vs slow-path
    (`4096` net phys, `≤ 2` VA slots) outcomes via `MallocImpl.AllocMetaStepOutcome`. -/
@[expose] public def MallocImpl.allocMetaOpenStepFnSpec (vg : VaGranularity) (fastOnly : Bool)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        ⌜(st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
          (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail ∧ metaShiftGuardAt vg st 0)⌝ ∗
        UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
        AllocatorExtraInv physAvail st
      post := fun _ rets =>
        match rets with
        | [.int .w64 m] =>
          ∃ₛ (st' : Pure.MallocngState) (physRem slotsRem : Nat),
            ⌜Pure.AllocMetaPostPure st st' m ∧
              m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
                4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
                  physAvail ∧
              MallocImpl.AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem⌝ ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗
            UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
            AllocatorExtraInv physRem st'
        | _ => ⌜False⌝ }

/-- Open-step `ccSysv6Ret2` contract for `alloc_slot(sc, req)` (`sc < 48`, `req < MMAP_THRESHOLD`)
    parameterized by `vg : VaGranularity` and `fastSmall : Bool`, over `HeapP.AllocSlotFastSmallPre`,
    `HeapP.AllocSlotExtraPost`, and `HeapP.metaShiftGuardAt`. -/
@[expose] public def MallocImpl.allocSlotOpenStepFnSpec (vg : VaGranularity) (fastSmall : Bool)
    (pl : LinkPlacement) (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6Ret2
      pre := fun args =>
        match args with
        | .int .w64 aSc :: .int .w64 aReq :: _ =>
          ⌜aSc.truncate 32 = BitVec.ofNat 32 sc ∧ aReq = BitVec.ofNat 64 req ∧
            sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
            req + 4 ≤ Pure.sizeClassStride sc ∧
            (if fastSmall then
               AllocSlotFastSmallPre sc req st physAvail slotsAvail
             else
               Pure.allocSlotPhysNeed sc req ≤ physAvail ∧
               Pure.allocSlotSlotsNeed sc ≤ slotsAvail ∧
               metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1))⌝ ∗
          UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          AllocatorExtraInv physAvail st
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 rIdx, _] =>
          ∃ₛ (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
            ∃ₛ (hgPos : gPos < st'.groups.length),
              let g := st'.groups[gPos]'hgPos
              let idx := Pure.ctz32Pure g.availMask
              ⌜rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
                Pure.AllocSlotPostOk sc req st' gPos ∧
                activeRingHead st' sc = g.metaAddr ∧
                st'.allocTable = st.allocTable ∧
                AllocSlotExtraPost fastSmall sc req st st' gPos physAvail slotsAvail physRem slotsRem ∧
                physRem ≤ physAvail ∧
                slotsRem ≤ slotsAvail⌝ ∗
              PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos
        | _ => ⌜False⌝ }

/-- Per-allocation ghost metadata token (definitionally equal to `Turnkey.MallocngX86Block`). -/
@[expose] public def mallocImplBlock (ghost : X86.GhostNatMapOps := X86.ghostNatMapOps)
    (γ : ghost.GName) (ptr : BitVec 64) (req : Nat) : X86.SepProp :=
  ∃ₛ (aid : Nat) (info : Pure.BlockInfo),
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req⌝ ∗
    ghost.frag γ aid .full (Pure.encodeBlockInfo info)

/-- Generic System V AMD64 `FnSpec` for `__libc_malloc_impl(req)` stepping `heapIn` to `heapOut req`
    under request predicate `reqCond req`, returning a non-null 16-byte-aligned pointer `ptr`
    backed by `X86.ptsToUninit ptr req ∗ block ptr req`. -/
@[expose] public def mallocStepFnSpec (reqCond : Nat → Prop)
    (heapIn : X86.SepProp) (heapOut : Nat → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (stackNeed : Nat := 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          ⌜reqCond reqBv.toNat⌝ ∗ heapIn
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit ptr req ∗ block ptr req ∗ heapOut req
        | _, _ => ⌜False⌝ }

/-- Per-state open-step `FnSpec` for the slotted path (`req < MMAP_THRESHOLD`) of
    `__libc_malloc_impl(req)` at `vg : VaGranularity` and `fastSmall : Bool`, exposing
    `SlottedOpenStepAt` and the exact fresh `aid` `allocTable` update. -/
@[expose] public def mallocImplSlottedStateFnSpec (vg : VaGranularity) (fastSmall : Bool)
    (pl : LinkPlacement) (physBudget slotsBudget : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜req < Pure.MMAP_THRESHOLD ∧
            (if fastSmall then
               ∀ sc, SlottedSizeClassChoice req sc →
                 AllocSlotFastSmallPre sc req st physBudget slotsBudget
             else
               Pure.mallocPhysCost req ≤ physBudget ∧
               Pure.mallocSlotsCost req ≤ slotsBudget ∧
               metaShiftGuardAt vg st 25)⌝ ∗
          MallocngHeapInv x86VmResources vg pl physBudget slotsBudget st ∗
          AllocatorExtraInv physBudget st
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ∃ₛ (st'' : Pure.MallocngState) (aid : Nat) (info : Pure.BlockInfo)
              (physRem slotsRem : Nat),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
              SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem ∧
              info.ptr = ptr ∧ info.reqSize = req ∧
              st.allocTable aid = none ∧
              st''.allocTable = (fun k =>
                if k = aid then some (Pure.encodeBlockInfo info) else st.allocTable k)⌝ ∗
            X86.ptsToUninit ptr req ∗
            MallocngHeapInv x86VmResources vg pl physRem slotsRem st'' ∗
            AllocatorExtraInv physRem st''
        | _, _ => ⌜False⌝ }

/-- Per-state open-step `FnSpec` for the individual-`mmap` (`sc = 63`, `MMAP_THRESHOLD ≤ req`) path
    of `__libc_malloc_impl(req)` at `vg : VaGranularity` and `fastOnly : Bool`, exposing
    `Mmap63OpenStepAt` and the exact fresh `aid` `allocTable` update. -/
@[expose] public def mallocImplMmapStateFnSpec (vg : VaGranularity) (fastOnly : Bool)
    (pl : LinkPlacement) (physBudget slotsBudget : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
            AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes ∧
            (if fastOnly then
               (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
               AsmCore.pageAlignUp (req + 20) ≤ physBudget ∧
               2 ≤ slotsBudget
             else
               AsmCore.pageAlignUp (req + 20) + 8192 ≤ physBudget ∧
               4 ≤ slotsBudget ∧
               metaShiftGuardAt vg st 0)⌝ ∗
          MallocngHeapInv x86VmResources vg pl physBudget slotsBudget st ∗
          AllocatorExtraInv physBudget st
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (aid : Nat)
              (info : Pure.BlockInfo) (physRem slotsRem : Nat),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
              Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem ∧
              info.ptr = ptr ∧ info.reqSize = req ∧
              st.allocTable aid = none ∧
              st'.allocTable = (fun k =>
                if k = aid then some (Pure.encodeBlockInfo info) else st.allocTable k)⌝ ∗
            X86.ptsToUninit ptr req ∗
            MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
            AllocatorExtraInv physRem st'
        | _, _ => ⌜False⌝ }

private theorem vmaTokenSlotCost_eq_two_of_le_maxVma {vg : VaGranularity} {sz : Nat}
    (hle : sz ≤ vg.maxVmaBytes) : AtomSep.vmaTokenSlotCost vg sz = 2 := by
  cases vg with
  | mib64 =>
    dsimp only [AtomSep.vmaTokenSlotCost, VaGranularity.maxVmaBytes] at hle ⊢
    simp [hle]
  | gib64 | gib2 | gib1 | mib512 | mib256 => rfl

private theorem allocSlotExtraPost_refl (fastSmall : Bool) (sc req : Nat)
    (st : Pure.MallocngState) (gPos physBudget slotsBudget : Nat) :
    AllocSlotExtraPost fastSmall sc req st st gPos physBudget slotsBudget physBudget slotsBudget := by
  refine ⟨fun k hp => hp.toExceptAt gPos, rfl, rfl, fun _ => rfl, Nat.le_refl _, ?_, ?_⟩
  · exact ⟨fun g' hg' => Or.inl ⟨g', hg', rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun g0 hg0 => ⟨g0, hg0, rfl, rfl, rfl, rfl, rfl⟩⟩
  · cases fastSmall with
    | true =>
      simp only [↓reduceIte]
      exact ⟨rfl, rfl, Or.inl ⟨fun g' hg' _ => ⟨g', hg', rfl⟩, rfl, rfl, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, fun _ => Nat.sub_le _ _,
        Pure.AllocSlotOpenTrace_refl sc req st physBudget slotsBudget⟩

private theorem mallocImpl_ctx3 {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) :
    ctx ⊢
      (RODataAtomLoaded debruijn32_3108Atom pl ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) := by
  have hDup : ctx ⊢ (ctx ∗ ctx) :=
    X86.Entails.trans X86.SepPersistent.persistent
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup_box ctx))
        (X86.sepConj_mono (X86.pers_elim ctx) (X86.pers_elim ctx)))
  exact X86.Entails.trans hDup (X86.sepConj_mono hDbRodata
    (X86.Entails.trans hDup (X86.sepConj_mono hScRodata hMt0)))

private theorem mallocImpl_linked_of_calls
    {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {stackNeed : Nat}
    {calls : SymId → CallConvId → V4CallSpec X86.SepProp → Prop}
    {stackOf : SymId → Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hStack0 : stackOf 0 = stackNeed)
    (hStackCallee : ∀ c ∈ mallocng_malloc_libc_malloc_implCert.callees,
      56 + 8 + stackOf c.symId ≤ stackNeed)
    (hSn64 : 64 ≤ stackNeed)
    (hCallSound : ∀ sym ccId cc sp, calls sym ccId sp →
      x86CertCallConvTable.lookup ccId = some cc →
      FnSpecAt runCfg (mallocImplSymAddr pl sym)
        ctx { cc := cc, spec := sp, stackNeed := stackOf sym })
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false) :
    let env : ProofLib.X86.Program.X86EnvCtx :=
      { symAddr := mallocImplSymAddr pl
        calls := calls
        callsInd := fun _ _ _ => False
        ctx := ctx
        ctxPers := inferInstance
        stackOf := stackOf
        callConvs := x86CertCallConvTable
        tls := none }
    let P : MidProg := MidProg.empty.add 0 mallocng_malloc_libc_malloc_implCert.toMidFn
    X86ProgLinked runCfg .erased P env ∧
    env.symAddr 1 = pl.atomAddr debruijn32_3108AtomId ∧
    env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId ∧
    env.symAddr 3 = pl.symAddr "__libc" + 3#64 ∧
    env.symAddr 4 = pl.atomAddr malloc_contextAtomId ∧
    env.symAddr 5 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER ∧
    env.symAddr 6 = pl.atomAddr malloc_lockAtomId ∧
    env.symAddr 10 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ ∧
    env.symAddr 13 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ := by
  intro env P
  let certS : X86AtomCert := { mallocng_malloc_libc_malloc_implCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert certS .erased = true :=
    checkX86AtomCert_mono_stackNeed mallocng_malloc_libc_malloc_implCert_ok
      (by rw [mallocImplCert_stackNeed_eq]; omega)
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun sym ccId cc sp hCall hLk => hCallSound sym ccId cc sp hCall hLk)
      lookup_sysv6Cc_cert (fun envCtx hSym _ hEnvCalls => ?_)
    have hToMid : certS.toMidFn = mallocng_malloc_libc_malloc_implCert.toMidFn := by
      dsimp only [X86AtomCert.toMidFn]; congr 1; funext ab
      simp only [X86AtomCert.abPred, show certAllocaSize certS = 0 from rfl,
        show certAllocaSize mallocng_malloc_libc_malloc_implCert = 0 from rfl, true_or]
    rw [← hToMid]
    have hSn0 : certS.stackNeed = env.stackOf 0 := by dsimp only [certS, env]; exact hStack0.symm
    rw [← hSn0]
    exact x86LowerCert_of_check_ext lookup_sysv6Cc_cert hCertOk (calleeStack := env.stackOf)
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun c hc => by
          rcases mallocImplCert_callees_mem c hc with
            ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
            ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
            ⟨h1, h2, _, h4, _, _⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hUnlockDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hErrnoDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hMmapDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hAllocMetaDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hLockFnDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hMunmapDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hAllocSlotDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, alloc_slotAtomId, bv64_ofInt_zero, BitVec.add_zero]⟩
        calleeSound := fun c hc cc' sp hLk hC => by
          have h := hEnvCalls c.symId c.ccId cc' sp hLk hC
          rw [hSym]; exact h
        calleeGotSlots := fun c hc hGot => by
          rcases mallocImplCert_callees_mem c hc with
            ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
            ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
            ⟨_, _, _, _, _, h⟩ <;> simp [h] at hGot
        calleeStacks := fun c hc => by
          have hSt := hStackCallee c hc
          rcases mallocImplCert_callees_mem c hc with
            ⟨_, _, _, _, h5, _⟩ | ⟨_, _, _, _, h5, _⟩ | ⟨_, _, _, _, h5, _⟩ |
            ⟨_, _, _, _, h5, _⟩ | ⟨_, _, _, _, h5, _⟩ | ⟨_, _, _, _, h5, _⟩ |
            ⟨_, _, _, _, h5, _⟩ <;>
          · dsimp only [certS, env]; rw [h5, mallocImplCert_frameSize_eq]; simp; omega
        dataRefAddrs := fun d hd => by
          rcases (mallocImplCert_dataRefs_mem d hd).2 with
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hDbDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, debruijn32_3108AtomId, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hScDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hLibcDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, Pure.CTX_OFF_MMAP_COUNTER]; rfl⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hLockDataDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, bv64_ofInt_zero, BitVec.add_zero]⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, Pure.CTX_OFF_SEQ]; rfl⟩
          · rw [h1, h2, h3, hSym]; exact ⟨hCtxDef, by simp only [env, mallocImplSymAddr, X86.ObjLink.LinkPlacement.targetBase, Pure.CTX_OFF_UNMAP_SEQ]; rfl⟩
        dataRefGotSlots := fun d hd hGot => by
          have h := (mallocImplCert_dataRefs_mem d hd).1; rw [h] at hGot; cases hGot
        callIndSound := fun h => by simp [certS, mallocImplCert_no_ind] at h
        switchTables := fun sw hsw => by simp [certS, mallocImplCert_no_switch] at hsw }
  refine ⟨hLinked, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPl.sym_size_classes
  · exact hPl.sym_malloc_context
  · exact congrArg (· + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) hPl.sym_malloc_context
  · exact hPl.sym_malloc_lock
  · exact congrArg (· + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) hPl.sym_malloc_context
  · exact congrArg (· + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) hPl.sym_malloc_context

private theorem readCallConvArgs_sysv6 (rb : X86.X86Regs) :
    readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl

private theorem readCallConvRets_sysv6 (rb : X86.X86Regs) :
    readCallConvRets sysv6Cc rb = [.int .w64 (rb.readReg64 .rax)] := rfl

private theorem fnSpecAt_heapP_of_coreP
    {runCfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity}
    {P : HeapStatePred} {Q : Nat → HeapStatePred} {reqCond : Nat → Prop}
    {pl : LinkPlacement} {tp : BitVec 64} {γ : ghost.GName}
    {physIn slotsIn stackNeed : Nat} {physOut slotsOut : Nat → Nat}
    {block : BitVec 64 → Nat → X86.SepProp}
    (hCore : FnSpecAt runCfg addr ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapCorePAt ghost vg P pl γ physIn slotsIn)
        (fun req => MallocngX86HeapCorePAt ghost vg (Q req) pl γ (physOut req) (slotsOut req))
        block stackNeed)) :
    FnSpecAt runCfg addr ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapPAt ghost vg P pl tp γ physIn slotsIn)
        (fun req => MallocngX86HeapPAt ghost vg (Q req) pl tp γ (physOut req) (slotsOut req))
        block stackNeed) := by
  have hF := FnSpec.frame (ErrnoOwn tp) hCore
  refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun args rets => ?_) hF
  · dsimp only [mallocStepFnSpec, FnSpec.withFrame]
    cases args with
    | nil => exact X86.pure_elim False.elim
    | cons a0 rest =>
      cases a0 with
      | int w reqBv =>
        cases w with
        | w64 =>
          simp only
          rw [MallocngX86HeapPAt_eq_errno_sep]
          sep_perm
        | w8 | w16 | w32 => exact X86.pure_elim False.elim
      | _ => exact X86.pure_elim False.elim
  · dsimp only [mallocStepFnSpec, FnSpec.withFrame]
    cases args with
    | nil => exact X86.pure_sepConj_elim_left False.elim
    | cons a0 _ =>
      cases a0 with
      | int w reqBv =>
        cases w with
        | w64 =>
          rcases rets with _ | ⟨r0, _ | _⟩
          · simp only; exact X86.pure_sepConj_elim_left False.elim
          · cases r0 with
            | int wr ptr =>
              cases wr with
              | w64 =>
                simp only
                rw [MallocngX86HeapPAt_eq_errno_sep]
                sep_perm
              | w8 | w16 | w32 => simp only; exact X86.pure_sepConj_elim_left False.elim
            | _ => simp only; exact X86.pure_sepConj_elim_left False.elim
          · simp only; exact X86.pure_sepConj_elim_left False.elim
        | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
      | _ => exact X86.pure_sepConj_elim_left False.elim

/-- Per-state open-step `FnSpecAt` for the slotted path (`req < MMAP_THRESHOLD`) of
    `__libc_malloc_impl(req)` at `vg : VaGranularity` and `fastSmall : Bool`, exposing
    `SlottedOpenStepAt`. -/
public theorem libc_malloc_impl_slotted_state_open_fnSpecAt
    {runCfg : X86.RunCfg} {vg : VaGranularity} {fastSmall : Bool} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physBudget slotsBudget : Nat} {st : Pure.MallocngState}
    {unlockStack allocSlotStack stackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hAllocSlot : ∀ sc' req, sc' < 48 → req < Pure.MMAP_THRESHOLD →
      req + 4 ≤ Pure.sizeClassStride sc' →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc' req physBudget slotsBudget st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocImplSlottedStateFnSpec vg fastSmall pl physBudget slotsBudget st stackNeed) := by
  let calls : SymId → CallConvId → V4CallSpec X86.SepProp → Prop := fun s cc sp =>
    (s = 7 ∧ cc = ccSysv6 ∧ sp = (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec) ∨
    (s = 15 ∧ cc = ccSysv6Ret2 ∧ ∃ sc' req, sc' < 48 ∧ req < Pure.MMAP_THRESHOLD ∧
      req + 4 ≤ Pure.sizeClassStride sc' ∧
      sp = (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc' req physBudget slotsBudget st).spec)
  let stackOf : SymId → Nat := fun s =>
    if s = 0 then stackNeed
    else if s = 7 then unlockStack
    else if s = 15 then allocSlotStack
    else 0
  obtain ⟨hLinked, hS1, hS2, hS3, hS4, hS5, hS6, _, _⟩ :=
    mallocImpl_linked_of_calls (stackNeed := stackNeed) (calls := calls) (stackOf := stackOf)
      hNoExt hPl hCode rfl
      (fun c hc => by
        rcases mallocImplCert_callees_mem c hc with
          ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ |
          ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ |
          ⟨h1, _, _, _, _, _⟩ <;> (dsimp only [stackOf]; rw [h1]; simp; omega))
      (by omega)
      (fun sym ccId cc sp hCall hLk => by
        rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, sc', req, hSc, hLt, hFit, rfl⟩
        · have hCc : cc = sysv6Cc := by rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
          subst hCc; exact hUnlock
        · have hCc : cc = sysv6Ret2Cc := by
            rw [lookup_sysv6Ret2Cc_cert_eq] at hLk; exact Option.some.inj hLk.symm
          subst hCc; exact hAllocSlot sc' req hSc hLt hFit)
      hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
      hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef
  have hCtx3 := mallocImpl_ctx3 hDbRodata hScRodata hMt0
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc_cert fun args => ?_
  dsimp only [mallocImplSlottedStateFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w reqBv =>
    cases w with
    | w64 =>
      dsimp only
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨hReqLt, hModePre⟩ => ?_
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      dsimp only [X86AtomCert.toMidFn]
      have hArgEq : [Val.int .w64 reqBv, a1, a2, a3, a4, a5] =
          [Val.int .w64 (BitVec.ofNat 64 reqBv.toNat), a1, a2, a3, a4, a5] := by
        have h : reqBv = BitVec.ofNat 64 reqBv.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [← h]
      rw [hArgEq]
      refine X86.Entails.trans ?_
        (entry_b0_slotted_wp
          (SlotPost := fun sc' st' gPos p s =>
            AllocSlotExtraPost fastSmall sc' reqBv.toNat st st' gPos physBudget slotsBudget p s ∧
            p ≤ physBudget ∧ s ≤ slotsBudget)
          (slotSpec := fun sc' =>
            (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc' reqBv.toNat physBudget slotsBudget st).spec)
          hS1 hS2 hS3 hS4 hS5 hS6 rfl rfl
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (fun sc' hSc' hFit' _ _ => Or.inr ⟨rfl, rfl, sc', reqBv.toNat, hSc', hReqLt, hFit', rfl⟩)
          (fun sc' hSc' hFit' hChoice' hNeed' aSc rest hScTr => by
            dsimp only [MallocImpl.allocSlotOpenStepFnSpec]
            have hModeSc :
                if fastSmall then AllocSlotFastSmallPre sc' reqBv.toNat st physBudget slotsBudget
                else Pure.allocSlotPhysNeed sc' reqBv.toNat ≤ physBudget ∧
                  Pure.allocSlotSlotsNeed sc' ≤ slotsBudget ∧
                  metaShiftGuardAt vg st (if sc' ≤ 23 then 25 - sc' else 1) := by
              cases fastSmall with
              | true =>
                simp only [↓reduceIte] at hModePre ⊢
                exact hModePre sc' hChoice'
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hModePre ⊢
                refine ⟨Nat.le_trans hNeed' hModePre.1,
                  Nat.le_trans (Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc' reqBv.toNat hReqLt) hModePre.2.1,
                  metaShiftGuardAt_mono hModePre.2.2 (by split <;> omega)⟩
            exact X86.pure_sepConj_intro_left ⟨hScTr, rfl, hSc', hReqLt, hFit', hModeSc⟩ X86.Entails.rfl)
          (fun sc' _ _ _ _ rets => by
            dsimp only [MallocImpl.allocSlotOpenStepFnSpec]
            rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
            · simp only; exact X86.pure_elim False.elim
            · simp only; exact X86.pure_elim False.elim
            · cases r0 with
              | int w0 rIdx =>
                cases w0 with
                | w64 =>
                  refine X86.sepExists_elim fun st' => X86.sepExists_elim fun gPos =>
                    X86.sepExists_elim fun physRem => X86.sepExists_elim fun slotsRem =>
                    X86.sepExists_elim fun hgPos => ?_
                  refine X86.pure_sepConj_elim_left
                    fun ⟨hIdxTr, hOk, hHeadEq, hTblEq, hExtra, hPLe, hSLe⟩ => ?_
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rIdx)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ r1)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
                  exact X86.pure_sepConj_intro_left
                    ⟨rfl, hIdxTr, hOk, hHeadEq, hTblEq, hExtra, hPLe, hSLe⟩ X86.Entails.rfl
                | w8 | w16 | w32 => simp only; exact X86.pure_elim False.elim
              | _ => simp only; exact X86.pure_elim False.elim
            · simp only; exact X86.pure_elim False.elim)
          (fun sc' gPos _ _ _ _ =>
            ⟨allocSlotExtraPost_refl fastSmall sc' reqBv.toNat st gPos physBudget slotsBudget,
              Nat.le_refl _, Nat.le_refl _⟩)
          hReqLt
          fun scMid stMid stOut gPosOut idxOut aid offUnits physOut slotsOut ptr hWit => ?_)
      · refine X86.Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ MallocngHeapInv x86VmResources vg pl physBudget slotsBudget st ∗
               AllocatorExtraInv physBudget st)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hCtx3) (by sep_perm)
      · rw [← hArgEq]
        let gOut := stOut.groups[gPosOut]'hWit.hgPosOut
        let info : Pure.BlockInfo :=
          { ptr := ptr, reqSize := reqBv.toNat, groupId := gOut.groupId,
            slotIdx := idxOut, offUnits := offUnits, sc := gOut.sc, mapPages := gOut.mapPages }
        have hStep : SlottedOpenStepAt vg fastSmall reqBv.toNat physBudget slotsBudget
            st stOut physOut slotsOut := by
          refine ⟨hWit.hInvOut, by rw [maxHeapPhysInit_eq]; exact hWit.hCapOut,
            hWit.hSlotPost.2.1, hWit.hSlotPost.2.2,
            scMid, gPosOut, stMid, hWit.hgPos', offUnits,
            hWit.hSc48, hWit.hChoice, hWit.hOk, hWit.hSlotPost.1,
            ⟨by have := hWit.hOffLe; omega, hWit.hBump⟩, hWit.hFit, hWit.hStOutEq⟩
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ stOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ physOut)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsOut)
        exact X86.pure_sepConj_intro_left
          ⟨hWit.hNe0, hWit.hAlign, hWit.hVaLim, hWit.hLim64, hStep, rfl, rfl, hWit.hFresh, hWit.hTblEq⟩
          X86.Entails.rfl
    | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
  | _ => exact X86.pure_sepConj_elim_left False.elim

/-- Open-step `HeapP` (`MallocngX86HeapCorePAt`) `FnSpecAt` contract for the slotted path
    (`req < MMAP_THRESHOLD`) of `__libc_malloc_impl(req)` parameterized by `vg : VaGranularity`,
    `fastSmall : Bool`, `P : HeapStatePred`, and `Q : Nat → HeapStatePred`. -/
public theorem libc_malloc_impl_slotted_open_fnSpecAt
    {runCfg : X86.RunCfg} {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {fastSmall : Bool}
    {P : HeapStatePred} {Q : Nat → HeapStatePred} {reqCond : Nat → Prop}
    {pl : LinkPlacement} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physIn slotsIn unlockStack allocSlotStack stackNeed : Nat}
    {physOut slotsOut : Nat → Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hAllocSlot : ∀ sc' req st physBudget slotsBudget,
      sc' < 48 → req < Pure.MMAP_THRESHOLD → req + 4 ≤ Pure.sizeClassStride sc' →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc' req physBudget slotsBudget st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed)
    (hReqLt : ∀ req, reqCond req → req < Pure.MMAP_THRESHOLD)
    (hPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastSmall then
        ∀ sc, SlottedSizeClassChoice req sc →
          AllocSlotFastSmallPre sc req st (physIn + pe) (slotsIn + se)
      else
        Pure.mallocPhysCost req ≤ physIn + pe ∧
        Pure.mallocSlotsCost req ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 25)
    (hStep : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      SlottedOpenStepAt vg fastSmall req (physIn + pe) (slotsIn + se) st st'' physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st'' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req)) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapCorePAt ghost vg P pl γ physIn slotsIn)
        (fun req => MallocngX86HeapCorePAt ghost vg (Q req) pl γ (physOut req) (slotsOut req))
        (mallocImplBlock ghost γ) stackNeed) := by
  intro rb retAddr cap hAlign hDf hCap
  dsimp only [mallocStepFnSpec] at hCap ⊢
  simp only [readCallConvArgs_sysv6, readCallConvRets_sysv6]
  generalize hReqDef : (rb.readReg64 .rdi).toNat = req
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜reqCond req⌝ ∗ MallocngX86HeapCorePAt ghost vg P pl γ physIn slotsIn ∗ _)) ?_
  refine X86.Reaches.pure_left fun hReqCond => ?_
  refine X86.Reaches.mono_pre (by unfold MallocngX86HeapCorePAt; exact X86.Entails.rfl) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun st => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun pe => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun se => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun retired => ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun hP => ?_
  have hHeapInvPure : MallocngHeapInv x86VmResources vg pl (physIn + pe) (slotsIn + se) st ⊢
      (⌜Pure.MallocngStateInv st⌝ ∗
        MallocngHeapInv x86VmResources vg pl (physIn + pe) (slotsIn + se) st) := by
    refine X86.assert_pure_left ?_
    unfold MallocngHeapInv
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim fun ⟨hI, _⟩ => X86.pure_intro hI)
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (MallocngHeapInv x86VmResources vg pl (physIn + pe) (slotsIn + se) st ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hHeapInvPure) ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun hInv => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (AllocatorExtraInv (physIn + pe) st ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ allocatorExtraInv_cap) ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun hCapSt => ?_
  have hCapVg : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      (physIn + pe) ≤ maxHeapPhysInit vg := by
    rw [maxHeapPhysInit_eq]; exact hCapSt
  have hState := libc_malloc_impl_slotted_state_open_fnSpecAt
    (physBudget := physIn + pe) (slotsBudget := slotsIn + se) (st := st)
    hNoExt hPl hCode hDbRodata hScRodata hMt0 hUnlock
    (fun sc' r hSc' hLt hFit => hAllocSlot sc' r st (physIn + pe) (slotsIn + se) hSc' hLt hFit)
    hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
    hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnSlot
    rb retAddr cap hAlign hDf hCap
  have hFramed := X86.Reaches.frame
    (R := ghost.auth γ st.allocTable ∗ sepList (fun aid => ghost.frag γ aid .full []) retired)
    hState
  refine X86.Reaches.mono_pre ?_
    (X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hFramed))
  · dsimp only [mallocImplSlottedStateFnSpec]
    simp only [readCallConvArgs_sysv6, hReqDef]
    have hPreOk : req < Pure.MMAP_THRESHOLD ∧
        (if fastSmall then
          ∀ sc, SlottedSizeClassChoice req sc →
            AllocSlotFastSmallPre sc req st (physIn + pe) (slotsIn + se)
         else
          Pure.mallocPhysCost req ≤ physIn + pe ∧
          Pure.mallocSlotsCost req ≤ slotsIn + se ∧
          metaShiftGuardAt vg st 25) :=
      ⟨hReqLt req hReqCond, hPre st pe se req hReqCond hInv hCapVg hP⟩
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hPreOk X86.Entails.rfl) ?_
    sep_perm
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rb' => ?_
  rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hPres => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((mallocImplSlottedStateFnSpec vg fastSmall pl (physIn + pe) (slotsIn + se) st stackNeed).spec.post
          (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb') ∗ _)) ?_
  dsimp only [mallocImplSlottedStateFnSpec]
  simp only [readCallConvArgs_sysv6, readCallConvRets_sysv6, hReqDef]
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun st'' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun aid => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun info => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun physRem => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun slotsRem => ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left
    fun ⟨hNe0, hMod, hVaLim, hLim64, hSlStep, hInfoPtr, hInfoReq, hFresh, hTblEq⟩ => ?_
  obtain ⟨hPOutLe, hSOutLe, hQ⟩ := hStep st st'' pe se req physRem slotsRem
    hReqCond hInv hCapVg hP hSlStep
  have hPAdd : physOut req + (physRem - physOut req) = physRem := by omega
  have hSAdd : slotsOut req + (slotsRem - slotsOut req) = slotsRem := by omega
  refine X86.Entails.trans (by sep_perm : _ ⊢ (ghost.auth γ st.allocTable ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (ghost.insert (Pure.encodeBlockInfo info) hFresh)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_mono ?_
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left hPres ?_
  have hBlk : ghost.frag γ aid .full (Pure.encodeBlockInfo info) ⊢
      mallocImplBlock ghost γ (rb'.readReg64 .rax) req := by
    unfold mallocImplBlock
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
    exact X86.pure_sepConj_intro_left ⟨hNe0, hMod, hVaLim, hLim64, hInfoPtr, hInfoReq⟩ X86.Entails.rfl
  have hHeapOut :
      (ghost.auth γ (fun k => if k = aid then some (Pure.encodeBlockInfo info) else st.allocTable k) ∗
       sepList (fun a => ghost.frag γ a .full []) retired ∗
       MallocngHeapInv x86VmResources vg pl physRem slotsRem st'' ∗
       AllocatorExtraInv physRem st'') ⊢
      MallocngX86HeapCorePAt ghost vg (Q req) pl γ (physOut req) (slotsOut req) := by
    unfold MallocngX86HeapCorePAt
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ st'')
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (physRem - physOut req))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (slotsRem - slotsOut req))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ retired)
    rw [hTblEq, hPAdd, hSAdd]
    exact X86.pure_sepConj_intro_left hQ X86.Entails.rfl
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.pure_sepConj_intro_left ⟨hNe0, hMod, hVaLim, hLim64⟩
      (X86.sepConj_mono_right _ (X86.sepConj_mono hBlk hHeapOut))))))
  sep_perm

/-- `ErrnoOwn tp`-framed wrapper of `libc_malloc_impl_slotted_open_fnSpecAt` over `MallocngX86HeapPAt`. -/
public theorem libc_malloc_impl_slotted_heapP_open_fnSpecAt
    {runCfg : X86.RunCfg} {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {fastSmall : Bool}
    {P : HeapStatePred} {Q : Nat → HeapStatePred} {reqCond : Nat → Prop}
    {pl : LinkPlacement} {tp : BitVec 64} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physIn slotsIn unlockStack allocSlotStack stackNeed : Nat}
    {physOut slotsOut : Nat → Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hAllocSlot : ∀ sc' req st physBudget slotsBudget,
      sc' < 48 → req < Pure.MMAP_THRESHOLD → req + 4 ≤ Pure.sizeClassStride sc' →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc' req physBudget slotsBudget st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed)
    (hReqLt : ∀ req, reqCond req → req < Pure.MMAP_THRESHOLD)
    (hPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastSmall then
        ∀ sc, SlottedSizeClassChoice req sc →
          AllocSlotFastSmallPre sc req st (physIn + pe) (slotsIn + se)
      else
        Pure.mallocPhysCost req ≤ physIn + pe ∧
        Pure.mallocSlotsCost req ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 25)
    (hStep : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      SlottedOpenStepAt vg fastSmall req (physIn + pe) (slotsIn + se) st st'' physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st'' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req)) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapPAt ghost vg P pl tp γ physIn slotsIn)
        (fun req => MallocngX86HeapPAt ghost vg (Q req) pl tp γ (physOut req) (slotsOut req))
        (mallocImplBlock ghost γ) stackNeed) :=
  fnSpecAt_heapP_of_coreP (libc_malloc_impl_slotted_open_fnSpecAt
    hNoExt hPl hCode hDbRodata hScRodata hMt0 hUnlock hAllocSlot
    hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
    hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnSlot
    hReqLt hPre hStep)

/-- Per-state open-step `FnSpecAt` for the individual-`mmap` (`sc = 63`, `MMAP_THRESHOLD ≤ req`) path
    of `__libc_malloc_impl(req)` at `vg : VaGranularity` and `fastOnly : Bool`, taking an open-step
    `__malloc_alloc_meta` hypothesis with `hMetaVma` (discharged via `metaShiftGuardAt_implies_metaVma`)
    and exposing `Mmap63OpenStepAt`. -/
public theorem libc_malloc_impl_mmap_state_open_fnSpecAt
    {runCfg : X86.RunCfg} {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physBudget slotsBudget : Nat} {st : Pure.MallocngState}
    {unlockStack allocMetaStack stackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hMmap : ∀ req, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)))
    (hAllocMeta : ∀ (physM slotsM : Nat) (stCur : Pure.MallocngState),
      (fastOnly = false →
        Pure.MallocngStateInv stCur →
        4096 * stCur.metaAreas.length + (stCur.groups.map Pure.GroupDesc.physBytes).sum + physM ≤
          X86_MAX_HEAP_PHYS_INIT →
        stCur.availMetaAreas = 0 →
        4096 * 2 ^ (stCur.metaAllocShift + 1) ≤ vg.maxVmaBytes) →
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl physM slotsM stCur allocMetaStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnMmap : 128 ≤ stackNeed)
    (hSnMeta : 64 + allocMetaStack ≤ stackNeed) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocImplMmapStateFnSpec vg fastOnly pl physBudget slotsBudget st stackNeed) := by
  let calls : SymId → CallConvId → V4CallSpec X86.SepProp → Prop := fun s cc sp =>
    (s = 7 ∧ cc = ccSysv6 ∧ sp = (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId)).spec) ∨
    (s = 9 ∧ cc = ccSysv6 ∧ ∃ req, Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes ∧
      sp = (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)).spec) ∨
    (s = 11 ∧ cc = ccSysv6 ∧ ∃ physM slotsM stCur,
      (fastOnly = false →
        Pure.MallocngStateInv stCur →
        4096 * stCur.metaAreas.length + (stCur.groups.map Pure.GroupDesc.physBytes).sum + physM ≤
          X86_MAX_HEAP_PHYS_INIT →
        stCur.availMetaAreas = 0 →
        4096 * 2 ^ (stCur.metaAllocShift + 1) ≤ vg.maxVmaBytes) ∧
      sp = (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl physM slotsM stCur).spec)
  let stackOf : SymId → Nat := fun s =>
    if s = 0 then stackNeed
    else if s = 7 then unlockStack
    else if s = 9 then 64
    else if s = 11 then allocMetaStack
    else 0
  obtain ⟨hLinked, _, hS2, hS3, _, hS5, hS6, hS10, hS13⟩ :=
    mallocImpl_linked_of_calls (stackNeed := stackNeed) (calls := calls) (stackOf := stackOf)
      hNoExt hPl hCode rfl
      (fun c hc => by
        rcases mallocImplCert_callees_mem c hc with
          ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ |
          ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ |
          ⟨h1, _, _, _, _, _⟩ <;> (dsimp only [stackOf]; rw [h1]; simp; omega))
      (by omega)
      (fun sym ccId cc sp hCall hLk => by
        rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, req, hLo, hHi, hVma, rfl⟩ |
          ⟨rfl, rfl, physM, slotsM, stCur, hMetaVma, rfl⟩
        · have hCc : cc = sysv6Cc := by rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
          subst hCc; exact hUnlock
        · have hCc : cc = sysv6Cc := by rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
          subst hCc; exact hMmap req hLo hHi hVma
        · have hCc : cc = sysv6Cc := by rw [lookup_sysv6Cc_cert] at hLk; exact Option.some.inj hLk.symm
          subst hCc; exact hAllocMeta physM slotsM stCur hMetaVma)
      hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
      hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef
  have hCtx2 : ctx ⊢
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) := by
    have hDup : ctx ⊢ (ctx ∗ ctx) :=
      X86.Entails.trans X86.SepPersistent.persistent
        (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup_box ctx))
          (X86.sepConj_mono (X86.pers_elim ctx) (X86.pers_elim ctx)))
    exact X86.Entails.trans hDup (X86.sepConj_mono hScRodata hMt0)
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc_cert fun args => ?_
  dsimp only [mallocImplMmapStateFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w reqBv =>
    cases w with
    | w64 =>
      dsimp only
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨hReqLo, hReqHi, hSizeVma, hModePre⟩ => ?_
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      dsimp only [X86AtomCert.toMidFn]
      have hArgEq : [Val.int .w64 reqBv, a1, a2, a3, a4, a5] =
          [Val.int .w64 (BitVec.ofNat 64 reqBv.toNat), a1, a2, a3, a4, a5] := by
        have h : reqBv = BitVec.ofNat 64 reqBv.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [← h]
      rw [hArgEq]
      let pgSize := AsmCore.pageAlignUp (reqBv.toNat + 20)
      have hPhysPg : pgSize ≤ physBudget := by
        cases fastOnly <;> simp only [↓reduceIte, Bool.false_eq_true] at hModePre <;> omega
      have hSlots2 : 2 ≤ slotsBudget := by
        cases fastOnly <;> simp only [↓reduceIte, Bool.false_eq_true] at hModePre <;> omega
      have hAdvFields :
          let st1 := advanceSeqState st
          st1.metaAreas = st.metaAreas ∧ st1.groups = st.groups ∧
          st1.activeRings = st.activeRings ∧ st1.usageByClass = st.usageByClass ∧
          st1.freeMetaRing = st.freeMetaRing ∧ st1.availMetaCount = st.availMetaCount ∧
          st1.nextGroupId = st.nextGroupId ∧ st1.nextAllocId = st.nextAllocId := by
        dsimp only [advanceSeqState]
        cases st.seq == 0xff#8 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hMetaVma1 :
          fastOnly = false →
          Pure.MallocngStateInv (advanceSeqState st) →
          4096 * (advanceSeqState st).metaAreas.length +
            ((advanceSeqState st).groups.map Pure.GroupDesc.physBytes).sum +
            (physBudget - pgSize) ≤ X86_MAX_HEAP_PHYS_INIT →
          (advanceSeqState st).availMetaAreas = 0 →
          4096 * 2 ^ ((advanceSeqState st).metaAllocShift + 1) ≤ vg.maxVmaBytes := by
        intro hFalse hInv1 hCap1 hav0
        rw [hFalse] at hModePre
        simp only [Bool.false_eq_true, ↓reduceIte] at hModePre
        have hGuard1 : metaShiftGuardAt vg (advanceSeqState st) 0 :=
          metaShiftGuardAt_mono hModePre.2.2 (by rw [hAdvFields.1]; exact Nat.le_refl _)
        exact metaShiftGuardAt_implies_metaVma hInv1 hCap1 hGuard1 hav0
      refine X86.Entails.trans ?_
        (entry_b0_mmap_wp
          (MetaPost := fun st2 physMeta slotsMeta =>
            MallocImpl.AllocMetaStepOutcome fastOnly (advanceSeqState st) st2
              (physBudget - pgSize) (slotsBudget - 2) physMeta slotsMeta)
          (metaSpec := (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl
            (physBudget - pgSize) (slotsBudget - 2) (advanceSeqState st)).spec)
          hS2 hS3 hS5 hS6 hS10 hS13 rfl rfl rfl
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (Or.inr (Or.inl ⟨rfl, rfl, reqBv.toNat, hReqLo, hReqHi, hSizeVma, rfl⟩))
          (Or.inr (Or.inr ⟨rfl, rfl, physBudget - pgSize, slotsBudget - 2, advanceSeqState st,
            hMetaVma1, rfl⟩))
          (fun _ => by
            dsimp only [MallocImpl.allocMetaOpenStepFnSpec]
            have hPreGuard :
                ((advanceSeqState st).freeMetaRing ≠ [] ∨ 0 < (advanceSeqState st).availMetaCount) ∨
                (fastOnly = false ∧ 8192 ≤ physBudget - pgSize ∧ 2 ≤ slotsBudget - 2 ∧
                  metaShiftGuardAt vg (advanceSeqState st) 0) := by
              cases fastOnly with
              | true =>
                simp only [↓reduceIte] at hModePre
                exact Or.inl (by rw [hAdvFields.2.2.2.2.1, hAdvFields.2.2.2.2.2.1]; exact hModePre.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hModePre
                exact Or.inr ⟨rfl, by omega, by omega,
                  metaShiftGuardAt_mono hModePre.2.2 (by rw [hAdvFields.1]; exact Nat.le_refl _)⟩
            exact X86.pure_sepConj_intro_left hPreGuard X86.Entails.rfl)
          (fun _ rets => by
            dsimp only [MallocImpl.allocMetaOpenStepFnSpec]
            rcases rets with _ | ⟨rM, _ | _⟩
            · simp only; exact X86.pure_elim False.elim
            · cases rM with
              | int wM m =>
                cases wM with
                | w64 =>
                  refine X86.sepExists_elim fun st2 => X86.sepExists_elim fun physMeta =>
                    X86.sepExists_elim fun slotsMeta => ?_
                  refine X86.pure_sepConj_elim_left fun ⟨hAm, hVa, hMon, hOut⟩ => ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ ((∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗ _)) ?_
                  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun oldFlags => ?_
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ m)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ physMeta)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsMeta)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (some oldFlags))
                  refine X86.pure_sepConj_intro_left ⟨rfl, hAm, hVa, hMon, hOut⟩ ?_
                  dsimp only [optU64]
                  sep_perm
                | w8 | w16 | w32 => simp only; exact X86.pure_elim False.elim
              | _ => simp only; exact X86.pure_elim False.elim
            · simp only; exact X86.pure_elim False.elim)
          hReqLo hReqHi hSizeVma hPhysPg hSlots2
          fun st2 st' m base ptr newG gPos aid offUnits physRem slotsRem hWit => ?_)
      · refine X86.Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ MallocngHeapInv x86VmResources vg pl physBudget slotsBudget st ∗
               AllocatorExtraInv physBudget st)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hCtx2) (by sep_perm)
      · rw [← hArgEq]
        obtain ⟨hInv', hCap', hAmPost, hOut, hNewGEq, hSt'Eq, hgPos, hidx, hPtrEq, _,
          hNe0, hAlign, hVaLim, hLim64, hFresh, hTblEq⟩ := hWit
        let gOut := st'.groups[gPos]'hgPos
        let info : Pure.BlockInfo :=
          { ptr := ptr, reqSize := reqBv.toNat, groupId := gOut.groupId,
            slotIdx := 0, offUnits := offUnits, sc := gOut.sc, mapPages := gOut.mapPages }
        have hVmaCost2 : AtomSep.vmaTokenSlotCost vg pgSize = 2 :=
          vmaTokenSlotCost_eq_two_of_le_maxVma hSizeVma
        have hPgDiv : AsmCore.pageAlignUp (reqBv.toNat + 20) / 4096 * 4096 =
            AsmCore.pageAlignUp (reqBv.toNat + 20) := by
          dsimp only [AsmCore.pageAlignUp, AsmCore.PAGE_SIZE]; omega
        have hStep : Mmap63OpenStepAt vg fastOnly reqBv.toNat physBudget slotsBudget
            st st' newG physRem slotsRem := by
          have hAmGrps : st2.groups = st.groups := by rw [hAmPost.2.2.1, hAdvFields.2.1]
          have hAmRings : st2.activeRings = st.activeRings := by rw [hAmPost.2.2.2.1, hAdvFields.2.2.1]
          have hAmUsage : st2.usageByClass = st.usageByClass := by rw [hAmPost.2.2.2.2.1, hAdvFields.2.2.2.1]
          have hAmNGid : st2.nextGroupId = st.nextGroupId := by
            rw [hAmPost.2.2.2.2.2.2.2.2.2.1, hAdvFields.2.2.2.2.2.2.1]
          have hAmNAid : st2.nextAllocId = st.nextAllocId := by
            rw [hAmPost.2.2.2.2.2.2.2.2.2.2.1, hAdvFields.2.2.2.2.2.2.2]
          refine ⟨hInv', by rw [maxHeapPhysInit_eq]; exact hCap',
            ⟨st2, m, base, offUnits, hAmPost, hNewGEq, hSt'Eq⟩,
            by rw [hNewGEq]; exact hAmNGid,
            by rw [hSt'Eq]; simp [Pure.insertMmap63GroupState, hAmNGid],
            by rw [hSt'Eq]; simp [Pure.insertMmap63GroupState, hAmNAid],
            by rw [hNewGEq]; rfl,
            by rw [hNewGEq]; rfl,
            by rw [hNewGEq]; rfl,
            by rw [hNewGEq]; simp [Pure.mkMmap63Group, Pure.GroupDesc.physBytes]; exact hPgDiv,
            ⟨offUnits, by rw [hNewGEq]; simp [Pure.mkMmap63Group, hAmNAid]⟩,
            by rw [hSt'Eq]; simp [Pure.insertMmap63GroupState, hAmGrps],
            by rw [hSt'Eq]; exact hAmRings,
            by rw [hSt'Eq]; exact hAmUsage,
            ?_⟩
          rcases hOut with ⟨hHas, hMaLen, hSup, hPr, hSr⟩ |
            ⟨hF, hMaLen, hRingEq, hAv100, hPrLo, _, hSrLo, hSrHi, hRing0, hAv0, hPrAdd⟩
          · left
            refine ⟨by rw [← hAdvFields.2.2.2.2.1, ← hAdvFields.2.2.2.2.2.1]; exact hHas,
              by rw [hSt'Eq]; simp [Pure.insertMmap63GroupState, hMaLen, hAdvFields.1],
              by rw [hSt'Eq]; simp [Pure.insertMmap63GroupState, hAdvFields.2.2.2.2.1,
                  hAdvFields.2.2.2.2.2.1] at hSup ⊢; exact hSup,
              hPr, by rw [hVmaCost2]; exact hSr⟩
          · right
            refine ⟨hF,
              by rw [← hAdvFields.2.2.2.2.1]; exact hRing0,
              by rw [← hAdvFields.2.2.2.2.2.1]; exact hAv0,
              by rw [hSt'Eq]; simp [Pure.insertMmap63GroupState, hMaLen, hAdvFields.1],
              by rw [hSt'Eq]; simp [Pure.insertMmap63GroupState, hRingEq, hRing0],
              by rw [hSt'Eq]; exact hAv100,
              by dsimp only [pgSize] at hPrLo hPrAdd ⊢; omega,
              by dsimp only [pgSize] at hPrLo hPrAdd ⊢; omega,
              by rw [hVmaCost2]; omega,
              by rw [hVmaCost2]; omega⟩
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ newG)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
        exact X86.pure_sepConj_intro_left
          ⟨hNe0, hAlign, hVaLim, hLim64, hStep, rfl, rfl, hFresh, hTblEq⟩
          X86.Entails.rfl
    | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
  | _ => exact X86.pure_sepConj_elim_left False.elim

/-- Open-step `HeapP` (`MallocngX86HeapCorePAt`) `FnSpecAt` contract for the individual-`mmap`
    (`sc = 63`, `MMAP_THRESHOLD ≤ req`) path of `__libc_malloc_impl(req)` parameterized by
    `vg : VaGranularity`, `fastOnly : Bool`, `P : HeapStatePred`, and `Q : Nat → HeapStatePred`,
    taking an open-step `__malloc_alloc_meta` hypothesis with `hMetaVma`. -/
public theorem libc_malloc_impl_mmap_open_fnSpecAt
    {runCfg : X86.RunCfg} {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {fastOnly : Bool}
    {P : HeapStatePred} {Q : Nat → HeapStatePred} {reqCond : Nat → Prop}
    {pl : LinkPlacement} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physIn slotsIn unlockStack allocMetaStack stackNeed : Nat}
    {physOut slotsOut : Nat → Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hMmap : ∀ req, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)))
    (hAllocMeta : ∀ (physM slotsM : Nat) (stCur : Pure.MallocngState),
      (fastOnly = false →
        Pure.MallocngStateInv stCur →
        4096 * stCur.metaAreas.length + (stCur.groups.map Pure.GroupDesc.physBytes).sum + physM ≤
          X86_MAX_HEAP_PHYS_INIT →
        stCur.availMetaAreas = 0 →
        4096 * 2 ^ (stCur.metaAllocShift + 1) ≤ vg.maxVmaBytes) →
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl physM slotsM stCur allocMetaStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnMmap : 128 ≤ stackNeed)
    (hSnMeta : 64 + allocMetaStack ≤ stackNeed)
    (hReqRange : ∀ req, reqCond req →
      Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes)
    (hPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastOnly then
        (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        AsmCore.pageAlignUp (req + 20) ≤ physIn + pe ∧
        2 ≤ slotsIn + se
      else
        AsmCore.pageAlignUp (req + 20) + 8192 ≤ physIn + pe ∧
        4 ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 0)
    (hStep : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      Mmap63OpenStepAt vg fastOnly req (physIn + pe) (slotsIn + se) st st' newG physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req)) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapCorePAt ghost vg P pl γ physIn slotsIn)
        (fun req => MallocngX86HeapCorePAt ghost vg (Q req) pl γ (physOut req) (slotsOut req))
        (mallocImplBlock ghost γ) stackNeed) := by
  intro rb retAddr cap hAlign hDf hCap
  dsimp only [mallocStepFnSpec] at hCap ⊢
  simp only [readCallConvArgs_sysv6, readCallConvRets_sysv6]
  generalize hReqDef : (rb.readReg64 .rdi).toNat = req
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜reqCond req⌝ ∗ MallocngX86HeapCorePAt ghost vg P pl γ physIn slotsIn ∗ _)) ?_
  refine X86.Reaches.pure_left fun hReqCond => ?_
  refine X86.Reaches.mono_pre (by unfold MallocngX86HeapCorePAt; exact X86.Entails.rfl) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun st => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun pe => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun se => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun retired => ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun hP => ?_
  have hHeapInvPure : MallocngHeapInv x86VmResources vg pl (physIn + pe) (slotsIn + se) st ⊢
      (⌜Pure.MallocngStateInv st⌝ ∗
        MallocngHeapInv x86VmResources vg pl (physIn + pe) (slotsIn + se) st) := by
    refine X86.assert_pure_left ?_
    unfold MallocngHeapInv
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim fun ⟨hI, _⟩ => X86.pure_intro hI)
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (MallocngHeapInv x86VmResources vg pl (physIn + pe) (slotsIn + se) st ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hHeapInvPure) ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun hInv => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (AllocatorExtraInv (physIn + pe) st ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ allocatorExtraInv_cap) ?_
  rw [X86.sepConj_assoc]; refine X86.Reaches.pure_left fun hCapSt => ?_
  have hCapVg : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      (physIn + pe) ≤ maxHeapPhysInit vg := by
    rw [maxHeapPhysInit_eq]; exact hCapSt
  have hState := libc_malloc_impl_mmap_state_open_fnSpecAt
    (physBudget := physIn + pe) (slotsBudget := slotsIn + se) (st := st)
    hNoExt hPl hCode hScRodata hMt0 hUnlock hMmap hAllocMeta
    hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
    hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnMmap hSnMeta
    rb retAddr cap hAlign hDf hCap
  have hFramed := X86.Reaches.frame
    (R := ghost.auth γ st.allocTable ∗ sepList (fun aid => ghost.frag γ aid .full []) retired)
    hState
  refine X86.Reaches.mono_pre ?_
    (X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hFramed))
  · dsimp only [mallocImplMmapStateFnSpec]
    simp only [readCallConvArgs_sysv6, hReqDef]
    obtain ⟨hLo, hHi, hVma⟩ := hReqRange req hReqCond
    have hPreOk : Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
        AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes ∧
        (if fastOnly then
          (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          AsmCore.pageAlignUp (req + 20) ≤ physIn + pe ∧
          2 ≤ slotsIn + se
         else
          AsmCore.pageAlignUp (req + 20) + 8192 ≤ physIn + pe ∧
          4 ≤ slotsIn + se ∧
          metaShiftGuardAt vg st 0) :=
      ⟨hLo, hHi, hVma, hPre st pe se req hReqCond hInv hCapVg hP⟩
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hPreOk X86.Entails.rfl) ?_
    sep_perm
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rb' => ?_
  rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hPres => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((mallocImplMmapStateFnSpec vg fastOnly pl (physIn + pe) (slotsIn + se) st stackNeed).spec.post
          (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb') ∗ _)) ?_
  dsimp only [mallocImplMmapStateFnSpec]
  simp only [readCallConvArgs_sysv6, readCallConvRets_sysv6, hReqDef]
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun st' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun newG => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun aid => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun info => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun physRem => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun slotsRem => ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left
    fun ⟨hNe0, hMod, hVaLim, hLim64, hMmStep, hInfoPtr, hInfoReq, hFresh, hTblEq⟩ => ?_
  obtain ⟨hPOutLe, hSOutLe, hQ⟩ := hStep st st' newG pe se req physRem slotsRem
    hReqCond hInv hCapVg hP hMmStep
  have hPAdd : physOut req + (physRem - physOut req) = physRem := by omega
  have hSAdd : slotsOut req + (slotsRem - slotsOut req) = slotsRem := by omega
  refine X86.Entails.trans (by sep_perm : _ ⊢ (ghost.auth γ st.allocTable ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (ghost.insert (Pure.encodeBlockInfo info) hFresh)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_mono ?_
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left hPres ?_
  have hBlk : ghost.frag γ aid .full (Pure.encodeBlockInfo info) ⊢
      mallocImplBlock ghost γ (rb'.readReg64 .rax) req := by
    unfold mallocImplBlock
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
    exact X86.pure_sepConj_intro_left ⟨hNe0, hMod, hVaLim, hLim64, hInfoPtr, hInfoReq⟩ X86.Entails.rfl
  have hHeapOut :
      (ghost.auth γ (fun k => if k = aid then some (Pure.encodeBlockInfo info) else st.allocTable k) ∗
       sepList (fun a => ghost.frag γ a .full []) retired ∗
       MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st') ⊢
      MallocngX86HeapCorePAt ghost vg (Q req) pl γ (physOut req) (slotsOut req) := by
    unfold MallocngX86HeapCorePAt
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (physRem - physOut req))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (slotsRem - slotsOut req))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ retired)
    rw [hTblEq, hPAdd, hSAdd]
    exact X86.pure_sepConj_intro_left hQ X86.Entails.rfl
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.pure_sepConj_intro_left ⟨hNe0, hMod, hVaLim, hLim64⟩
      (X86.sepConj_mono_right _ (X86.sepConj_mono hBlk hHeapOut))))))
  sep_perm

/-- `ErrnoOwn tp`-framed wrapper of `libc_malloc_impl_mmap_open_fnSpecAt` over `MallocngX86HeapPAt`. -/
public theorem libc_malloc_impl_mmap_heapP_open_fnSpecAt
    {runCfg : X86.RunCfg} {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {fastOnly : Bool}
    {P : HeapStatePred} {Q : Nat → HeapStatePred} {reqCond : Nat → Prop}
    {pl : LinkPlacement} {tp : BitVec 64} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physIn slotsIn unlockStack allocMetaStack stackNeed : Nat}
    {physOut slotsOut : Nat → Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hMmap : ∀ req, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)))
    (hAllocMeta : ∀ (physM slotsM : Nat) (stCur : Pure.MallocngState),
      (fastOnly = false →
        Pure.MallocngStateInv stCur →
        4096 * stCur.metaAreas.length + (stCur.groups.map Pure.GroupDesc.physBytes).sum + physM ≤
          X86_MAX_HEAP_PHYS_INIT →
        stCur.availMetaAreas = 0 →
        4096 * 2 ^ (stCur.metaAllocShift + 1) ≤ vg.maxVmaBytes) →
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl physM slotsM stCur allocMetaStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnMmap : 128 ≤ stackNeed)
    (hSnMeta : 64 + allocMetaStack ≤ stackNeed)
    (hReqRange : ∀ req, reqCond req →
      Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes)
    (hPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastOnly then
        (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        AsmCore.pageAlignUp (req + 20) ≤ physIn + pe ∧
        2 ≤ slotsIn + se
      else
        AsmCore.pageAlignUp (req + 20) + 8192 ≤ physIn + pe ∧
        4 ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 0)
    (hStep : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      reqCond req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      Mmap63OpenStepAt vg fastOnly req (physIn + pe) (slotsIn + se) st st' newG physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req)) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapPAt ghost vg P pl tp γ physIn slotsIn)
        (fun req => MallocngX86HeapPAt ghost vg (Q req) pl tp γ (physOut req) (slotsOut req))
        (mallocImplBlock ghost γ) stackNeed) :=
  fnSpecAt_heapP_of_coreP (libc_malloc_impl_mmap_open_fnSpecAt
    hNoExt hPl hCode hScRodata hMt0 hUnlock hMmap hAllocMeta
    hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
    hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnMmap hSnMeta
    hReqRange hPre hStep)

/-- Combined full-range open-step `HeapP` (`MallocngX86HeapCorePAt`) `FnSpecAt` contract for
    `__libc_malloc_impl(req)` dispatching slotted (`req < MMAP_THRESHOLD`) and individual-`mmap`
    (`MMAP_THRESHOLD ≤ req`) paths cleanly at `vg : VaGranularity`. -/
public theorem libc_malloc_impl_combined_open_fnSpecAt
    {runCfg : X86.RunCfg} {ghost : X86.GhostNatMapOps} {vg : VaGranularity}
    {fastSmall fastOnly : Bool}
    {P : HeapStatePred} {Q : Nat → HeapStatePred} {reqCond : Nat → Prop}
    {pl : LinkPlacement} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physIn slotsIn unlockStack allocMetaStack allocSlotStack stackNeed : Nat}
    {physOut slotsOut : Nat → Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hMmap : ∀ req, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)))
    (hAllocMeta : ∀ (physM slotsM : Nat) (stCur : Pure.MallocngState),
      (fastOnly = false →
        Pure.MallocngStateInv stCur →
        4096 * stCur.metaAreas.length + (stCur.groups.map Pure.GroupDesc.physBytes).sum + physM ≤
          X86_MAX_HEAP_PHYS_INIT →
        stCur.availMetaAreas = 0 →
        4096 * 2 ^ (stCur.metaAllocShift + 1) ≤ vg.maxVmaBytes) →
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl physM slotsM stCur allocMetaStack))
    (hAllocSlot : ∀ sc' req st physBudget slotsBudget,
      sc' < 48 → req < Pure.MMAP_THRESHOLD → req + 4 ≤ Pure.sizeClassStride sc' →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc' req physBudget slotsBudget st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnMmap : 128 ≤ stackNeed)
    (hSnMeta : 64 + allocMetaStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed)
    (hMmapRange : ∀ req, reqCond req → Pure.MMAP_THRESHOLD ≤ req →
      req ≤ Pure.MAX_MALLOC_REQ ∧ AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes)
    (hSlottedPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → req < Pure.MMAP_THRESHOLD → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastSmall then
        ∀ sc, SlottedSizeClassChoice req sc →
          AllocSlotFastSmallPre sc req st (physIn + pe) (slotsIn + se)
      else
        Pure.mallocPhysCost req ≤ physIn + pe ∧
        Pure.mallocSlotsCost req ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 25)
    (hMmapPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → Pure.MMAP_THRESHOLD ≤ req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastOnly then
        (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        AsmCore.pageAlignUp (req + 20) ≤ physIn + pe ∧
        2 ≤ slotsIn + se
      else
        AsmCore.pageAlignUp (req + 20) + 8192 ≤ physIn + pe ∧
        4 ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 0)
    (hSlottedStep : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      reqCond req → req < Pure.MMAP_THRESHOLD → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      SlottedOpenStepAt vg fastSmall req (physIn + pe) (slotsIn + se) st st'' physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st'' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req))
    (hMmapStep : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      reqCond req → Pure.MMAP_THRESHOLD ≤ req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      Mmap63OpenStepAt vg fastOnly req (physIn + pe) (slotsIn + se) st st' newG physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req)) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapCorePAt ghost vg P pl γ physIn slotsIn)
        (fun req => MallocngX86HeapCorePAt ghost vg (Q req) pl γ (physOut req) (slotsOut req))
        (mallocImplBlock ghost γ) stackNeed) := by
  have hSl := libc_malloc_impl_slotted_open_fnSpecAt (ghost := ghost) (γ := γ)
    (reqCond := fun r => reqCond r ∧ r < Pure.MMAP_THRESHOLD)
    hNoExt hPl hCode hDbRodata hScRodata hMt0 hUnlock hAllocSlot
    hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
    hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnSlot
    (fun _ h => h.2)
    (fun st pe se req h => hSlottedPre st pe se req h.1 h.2)
    (fun st st'' pe se req pr sr h => hSlottedStep st st'' pe se req pr sr h.1 h.2)
  have hMm := libc_malloc_impl_mmap_open_fnSpecAt (ghost := ghost) (γ := γ)
    (reqCond := fun r => reqCond r ∧ Pure.MMAP_THRESHOLD ≤ r)
    hNoExt hPl hCode hScRodata hMt0 hUnlock hMmap hAllocMeta
    hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
    hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnMmap hSnMeta
    (fun r h => ⟨h.2, hMmapRange r h.1 h.2⟩)
    (fun st pe se req h => hMmapPre st pe se req h.1 h.2)
    (fun st st' newG pe se req pr sr h => hMmapStep st st' newG pe se req pr sr h.1 h.2)
  intro rb retAddr cap hAlign hDf hCap
  dsimp only [mallocStepFnSpec] at hCap ⊢
  simp only [readCallConvArgs_sysv6, readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜reqCond (rb.readReg64 .rdi).toNat⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hRc => ?_
  by_cases hLarge : Pure.MMAP_THRESHOLD ≤ (rb.readReg64 .rdi).toNat
  · refine X86.Reaches.mono_pre ?_ (hMm rb retAddr cap hAlign hDf hCap)
    dsimp only [mallocStepFnSpec]
    simp only [readCallConvArgs_sysv6]
    refine X86.Entails.trans (X86.pure_sepConj_intro_left (And.intro hRc hLarge) X86.Entails.rfl) ?_
    sep_perm
  · have hLt : (rb.readReg64 .rdi).toNat < Pure.MMAP_THRESHOLD := by omega
    refine X86.Reaches.mono_pre ?_ (hSl rb retAddr cap hAlign hDf hCap)
    dsimp only [mallocStepFnSpec]
    simp only [readCallConvArgs_sysv6]
    refine X86.Entails.trans (X86.pure_sepConj_intro_left (And.intro hRc hLt) X86.Entails.rfl) ?_
    sep_perm

/-- `ErrnoOwn tp`-framed wrapper of `libc_malloc_impl_combined_open_fnSpecAt` over `MallocngX86HeapPAt`. -/
public theorem libc_malloc_impl_combined_heapP_open_fnSpecAt
    {runCfg : X86.RunCfg} {ghost : X86.GhostNatMapOps} {vg : VaGranularity}
    {fastSmall fastOnly : Bool}
    {P : HeapStatePred} {Q : Nat → HeapStatePred} {reqCond : Nat → Prop}
    {pl : LinkPlacement} {tp : BitVec 64} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physIn slotsIn unlockStack allocMetaStack allocSlotStack stackNeed : Nat}
    {physOut slotsOut : Nat → Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt0 : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hUnlock : FnSpecAt runCfg (pl.symAddr "__unlock") ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack))
    (hMmap : ∀ req, Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        (mmapAnonRwZeroVmaFnSpecAt vg (req + 20)))
    (hAllocMeta : ∀ (physM slotsM : Nat) (stCur : Pure.MallocngState),
      (fastOnly = false →
        Pure.MallocngStateInv stCur →
        4096 * stCur.metaAreas.length + (stCur.groups.map Pure.GroupDesc.physBytes).sum + physM ≤
          X86_MAX_HEAP_PHYS_INIT →
        stCur.availMetaAreas = 0 →
        4096 * 2 ^ (stCur.metaAllocShift + 1) ≤ vg.maxVmaBytes) →
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl physM slotsM stCur allocMetaStack))
    (hAllocSlot : ∀ sc' req st physBudget slotsBudget,
      sc' < 48 → req < Pure.MMAP_THRESHOLD → req + 4 ≤ Pure.sizeClassStride sc' →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc' req physBudget slotsBudget st allocSlotStack))
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 8 } 0) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hAllocSlotDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_malloc", idx := 5 } 0) = false)
    (hSnUnlock : 64 + unlockStack ≤ stackNeed)
    (hSnMmap : 128 ≤ stackNeed)
    (hSnMeta : 64 + allocMetaStack ≤ stackNeed)
    (hSnSlot : 64 + allocSlotStack ≤ stackNeed)
    (hMmapRange : ∀ req, reqCond req → Pure.MMAP_THRESHOLD ≤ req →
      req ≤ Pure.MAX_MALLOC_REQ ∧ AsmCore.pageAlignUp (req + 20) ≤ vg.maxVmaBytes)
    (hSlottedPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → req < Pure.MMAP_THRESHOLD → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastSmall then
        ∀ sc, SlottedSizeClassChoice req sc →
          AllocSlotFastSmallPre sc req st (physIn + pe) (slotsIn + se)
      else
        Pure.mallocPhysCost req ≤ physIn + pe ∧
        Pure.mallocSlotsCost req ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 25)
    (hMmapPre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqCond req → Pure.MMAP_THRESHOLD ≤ req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      if fastOnly then
        (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        AsmCore.pageAlignUp (req + 20) ≤ physIn + pe ∧
        2 ≤ slotsIn + se
      else
        AsmCore.pageAlignUp (req + 20) + 8192 ≤ physIn + pe ∧
        4 ≤ slotsIn + se ∧
        metaShiftGuardAt vg st 0)
    (hSlottedStep : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      reqCond req → req < Pure.MMAP_THRESHOLD → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      SlottedOpenStepAt vg fastSmall req (physIn + pe) (slotsIn + se) st st'' physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st'' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req))
    (hMmapStep : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      reqCond req → Pure.MMAP_THRESHOLD ≤ req → Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physIn + pe) ≤
        maxHeapPhysInit vg →
      P st physIn pe slotsIn se →
      Mmap63OpenStepAt vg fastOnly req (physIn + pe) (slotsIn + se) st st' newG physRem slotsRem →
      physOut req ≤ physRem ∧ slotsOut req ≤ slotsRem ∧
        Q req st' (physOut req) (physRem - physOut req) (slotsOut req) (slotsRem - slotsOut req)) :
    FnSpecAt runCfg (pl.atomAddr mallocng_malloc_libc_malloc_implAtomId) ctx
      (mallocStepFnSpec reqCond
        (MallocngX86HeapPAt ghost vg P pl tp γ physIn slotsIn)
        (fun req => MallocngX86HeapPAt ghost vg (Q req) pl tp γ (physOut req) (slotsOut req))
        (mallocImplBlock ghost γ) stackNeed) :=
  fnSpecAt_heapP_of_coreP (libc_malloc_impl_combined_open_fnSpecAt
    hNoExt hPl hCode hDbRodata hScRodata hMt0 hUnlock hMmap hAllocMeta hAllocSlot
    hDbDef hScDef hLibcDef hCtxDef hLockDataDef hUnlockDef hErrnoDef hMmapDef
    hAllocMetaDef hLockFnDef hMunmapDef hAllocSlotDef hSnUnlock hSnMmap hSnMeta hSnSlot
    hMmapRange hSlottedPre hMmapPre hSlottedStep hMmapStep)

end VerifiedLibraries.MallocngX86
