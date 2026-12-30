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

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Generated.X86.AlignedAllocCert

/-!
# ProofLib V5 Verification of `aligned_alloc` (`VerifiedLibraries.MallocngX86.Proofs.AlignedAlloc`)

Proves `aligned_allocAtom` (`237` x86-64 instructions, `54` L2 blocks) over arbitrary
`pl : LinkPlacement` from `aligned_allocCert` (`ProofLib.X86.Program` Tier 0 `MidProg`):
validates power-of-two alignment (`align ∈ {1, 2, 4, 8, 16}`), overflow bounds, and
`__malloc_replaced == 0`, delegates allocation to `__libc_malloc_impl(len)`, runs `get_meta(p)`
and `get_stride(g)`, executes the idempotent `set_size(p, end, len)` rewrite (`adj = 0`), and
returns `p` preserving `MallocngHeapInv` and any caller post-resource `Rpost`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.AlignedAllocCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Open-State Contracts (`mallocOpenResFnSpec`, `alignedAllocSmallOpenFnSpec`) -/

/-- Polymorphic open-state System V AMD64 contract for `__libc_malloc_impl(req)` returning a live
    `.userAlloc` slot in `MallocngHeapInv`, carrying an arbitrary caller resource `Rpost`. -/
@[expose] public def mallocOpenResFnSpec (vm : X86VmResources) (vg : VaGranularity)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (Rpre : X86.SepProp)
    (Rpost : BitVec 64 → Nat → Pure.MallocngState → Nat → Nat → Nat → Nat → Nat → Nat → X86.SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜1 ≤ req ∧ req ≤ maxReq ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          MallocngHeapInv vm vg pl physAvail slotsAvail st ∗ Rpre
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ∃ₛ (st' : Pure.MallocngState) (gPos idx aid offUnits physRem slotsRem : Nat),
            ⌜∃ (hgPos : gPos < st'.groups.length)
                (hidx : idx < (st'.groups[gPos]'hgPos).slots.length),
              ptr = (st'.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
              (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits ∧
              ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
              physAvail - Pure.mallocPhysCost req ≤ physRem ∧
              slotsAvail - Pure.mallocSlotsCost req ≤ slotsRem⌝ ∗
            X86.ptsToUninit ptr req ∗
            MallocngHeapInv vm vg pl physRem slotsRem st' ∗
            Rpost ptr req st' gPos idx aid offUnits physRem slotsRem
        | _, _ => ⌜False⌝ }

/-- Open-state System V AMD64 contract for `aligned_alloc(align, len)` on `align ∈ {1,2,4,8,16}`
    and `1 ≤ len ≤ maxReq`, preserving the allocated `.userAlloc` slot and caller resource `Rpost`. -/
@[expose] public def alignedAllocSmallOpenFnSpec (vm : X86VmResources) (vg : VaGranularity)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (Rpre : X86.SepProp)
    (Rpost : BitVec 64 → Nat → Pure.MallocngState → Nat → Nat → Nat → Nat → Nat → Nat → X86.SepProp)
    (stackNeed : Nat := 32) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 alignBv :: .int .w64 lenBv :: _ =>
          let align := alignBv.toNat
          let len := lenBv.toNat
          ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
            1 ≤ len ∧ len ≤ maxReq ∧
            Pure.mallocPhysCost len ≤ physAvail ∧
            Pure.mallocSlotsCost len ≤ slotsAvail⌝ ∗
          MallocngHeapInv vm vg pl physAvail slotsAvail st ∗ Rpre
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 alignBv :: .int .w64 lenBv :: _, [.int .w64 ptr] =>
          let align := alignBv.toNat
          let len := lenBv.toNat
          ∃ₛ (st' : Pure.MallocngState) (gPos idx aid offUnits physRem slotsRem : Nat),
            ⌜∃ (hgPos : gPos < st'.groups.length)
                (hidx : idx < (st'.groups[gPos]'hgPos).slots.length),
              ptr = (st'.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
              (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid len offUnits ∧
              ptr ≠ 0#64 ∧ ptr.toNat % align = 0 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + len ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + len ≤ 2 ^ 64 ∧
              physAvail - Pure.mallocPhysCost len ≤ physRem ∧
              slotsAvail - Pure.mallocSlotsCost len ≤ slotsRem⌝ ∗
            X86.ptsToUninit ptr len ∗
            MallocngHeapInv vm vg pl physRem slotsRem st' ∗
            Rpost ptr len st' gPos idx aid offUnits physRem slotsRem
        | _, _ => ⌜False⌝ }

/-! ## 2. Cert Metadata & Pure Arithmetic Helpers -/

private theorem alignedAllocCert_stackNeed_eq : aligned_allocCert.stackNeed = 32 := rfl

private theorem alignedAllocCert_frameSize_eq : aligned_allocCert.frameSize = 24 := rfl

private theorem alignedAllocCert_base :
    (aligned_allocCert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) = true := by decide

private theorem alignedAllocCert_callees_mem :
    ∀ c ∈ aligned_allocCert.callees,
      (c.symId = 3 ∧ c.target = .sym "__libc_malloc_impl" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) ∨
      (c.symId = 6 ∧ c.target = .sym "___errno_location" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) := by
  decide

private theorem alignedAllocCert_dataRefs_targets :
    (aligned_allocCert.dataRefs.all fun d =>
      (d.target == .sym "__malloc_replaced" false && d.effAddend == 0) ||
      (d.target == .sym "__aligned_alloc_replaced" false && d.effAddend == 0) ||
      (d.target == .sym "__malloc_context" false && d.effAddend == 0) ||
      (d.target == .sym "__malloc_size_classes" false && d.effAddend == 0)) = true := by decide

private theorem alignedAllocCert_dataRefs_unique :
    (aligned_allocCert.dataRefs.all fun d =>
      match aligned_allocCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
      | some d' => d'.target == d.target && d'.effAddend == d.effAddend
      | none => false) = true := by decide

private theorem alignedAllocCert_dataRefs_ne :
    (aligned_allocCert.dataRefs.all fun d => d.symId != 0 && d.symId != 3 && d.symId != 6) = true := by
  decide

private theorem aa_small_align_props {a : BitVec 64}
    (ha : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 16) :
    (((-a) &&& a == a) = true) ∧
    ((0x7ffffffff#64).ult a = false) ∧
    (a.ule 16#64 = true) ∧
    ((if (16#64).ule a then a else 16#64) = 16#64) ∧
    (a.toNat ≤ 16) := by
  rcases ha with h | h | h | h | h
  · have : a = 1#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 2#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 4#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 8#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 16#64 := BitVec.eq_of_toNat_eq h; subst this; decide

private theorem aa_small_align_not_ult_len {a lenBv : BitVec 64}
    (ha : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 16)
    (hlen : lenBv.toNat ≤ Pure.MAX_MALLOC_REQ) :
    (~~~a).ult lenBv = false := by
  have hlt : lenBv.toNat ≤ 0x7fffffffffff := Nat.le_trans hlen (by decide)
  have haux : ∀ k : BitVec 64, 0x7fffffffffff < (~~~k).toNat → (~~~k).ult lenBv = false := by
    intro k hk
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
    change ¬ (~~~k).toNat < lenBv.toNat; omega
  rcases ha with h | h | h | h | h
  · rw [show a = 1#64 from BitVec.eq_of_toNat_eq h]; exact haux 1#64 (by decide)
  · rw [show a = 2#64 from BitVec.eq_of_toNat_eq h]; exact haux 2#64 (by decide)
  · rw [show a = 4#64 from BitVec.eq_of_toNat_eq h]; exact haux 4#64 (by decide)
  · rw [show a = 8#64 from BitVec.eq_of_toNat_eq h]; exact haux 8#64 (by decide)
  · rw [show a = 16#64 from BitVec.eq_of_toNat_eq h]; exact haux 16#64 (by decide)

private theorem aa_neg_and15_eq_zero {p : BitVec 64} (h : p &&& 15#64 = 0#64) :
    (-p) &&& 15#64 = 0#64 := by
  have h1 : p.toNat % 16 = 0 := by
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hn
    have h15 : 15 % 2 ^ 64 = 15 := by decide
    rw [h15, Nat.and_two_pow_sub_one_eq_mod _ 4] at hn; exact hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_neg, BitVec.toNat_ofNat]
  have h15 : 15 % 2 ^ 64 = 15 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod _ 4]
  omega

private theorem aa_small_align_dvd {a : BitVec 64} {p : BitVec 64}
    (ha : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 16)
    (hp : p.toNat % 16 = 0) : p.toNat % a.toNat = 0 := by
  rcases ha with h | h | h | h | h <;> rw [h] <;> omega

private theorem aa_ibByte_rem0 {idx : Nat} (hidx : idx < 32) :
    BitVec.truncate 8 (BitVec.ofNat 32 idx + 0#32) = Pure.ibHdrByte idx 0 := by
  have hfin : ∀ k : Fin 32,
      BitVec.truncate 8 (BitVec.ofNat 32 k.val + 0#32) = Pure.ibHdrByte k.val 0 := by decide
  exact hfin ⟨idx, hidx⟩

private theorem aa_ibByte_le4 {idx remSlack : Nat} (hidx : idx < 32) (h1 : 1 ≤ remSlack)
    (h4 : remSlack ≤ 4) :
    BitVec.truncate 8
      ((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) +
        (BitVec.ofNat 32 remSlack <<< 5)) = Pure.ibHdrByte idx remSlack := by
  have hfin : ∀ (k : Fin 32) (r : Fin 5), 1 ≤ r.val →
      BitVec.truncate 8
        ((BitVec.zeroExtend 32 (Pure.ibHdrByte k.val r.val) &&& 31#32) +
          (BitVec.ofNat 32 r.val <<< 5)) = Pure.ibHdrByte k.val r.val := by decide
  exact hfin ⟨idx, hidx⟩ ⟨remSlack, by omega⟩ h1

private theorem aa_ibByte_ge5 {idx remSlack : Nat} (hidx : idx < 32) (h5 : 5 ≤ remSlack) :
    BitVec.truncate 8
      ((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) +
        BitVec.truncate 32 0x00000000ffffffa0#64) = Pure.ibHdrByte idx remSlack := by
  have hEq : Pure.ibHdrByte idx remSlack = Pure.ibHdrByte idx 5 := by
    unfold Pure.ibHdrByte Pure.ibHdrTag5
    have hne : (remSlack == 0) = false := by simp; omega
    have hnot : ¬ remSlack ≤ 4 := by omega
    simp [hne, hnot]
  rw [hEq]
  have hfin : ∀ k : Fin 32,
      BitVec.truncate 8
        ((BitVec.zeroExtend 32 (Pure.ibHdrByte k.val 5) &&& 31#32) +
          BitVec.truncate 32 0x00000000ffffffa0#64) = Pure.ibHdrByte k.val 5 := by decide
  exact hfin ⟨idx, hidx⟩

private theorem aa_slotEnd_sub_sext_neg_rem (slotEnd p : BitVec 64) (len remSlack : Nat)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (len + remSlack))
    (hRemLt31 : remSlack < 2 ^ 31) :
    slotEnd + BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 remSlack) =
      p + BitVec.ofNat 64 len := by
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
  rw [hSext]
  have hEq : slotEnd = p + BitVec.ofNat 64 (len + remSlack) := by
    rw [← hEndSubP]; bv_omega
  rw [hEq, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 len = x
  generalize BitVec.ofNat 64 remSlack = y
  bv_omega

private theorem aa_sext_idx1 {idx : Nat} (hidx : idx < 32) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx + 1#64)) =
      BitVec.ofNat 64 (idx + 1) := by
  have hfin : ∀ k : Fin 32,
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val + 1#64)) =
        BitVec.ofNat 64 (k.val + 1) := by decide
  exact hfin ⟨idx, hidx⟩

/-! ## 3. Isolated MidProg Block Proofs for `aligned_allocCert` -/

/-- Entry blocks `B0 -> B1 -> B2 -> B3 -> B5` (`align ∈ {1,2,4,8,16}`, `__malloc_replaced == 0`,
    delegates to `__libc_malloc_impl(len)` -> `B6`). -/
private theorem alignedAlloc_entry_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {qRep : Dfrac} {alignBv lenBv repAddr : BitVec 64}
    {a2 a3 a4 a5 : Val} {mallocSpec : V4CallSpec X86.SepProp}
    {F Rpre : X86.SepProp} {post : List Val → X86.SepProp}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hEnvCtx : env.ctx = ctx)
    (hSymRep : env.symAddr 1 = repAddr)
    (hCallMalloc : x86V4Arch.hasCall env.toV4 3 ccSysv6 mallocSpec)
    (hAlign : alignBv.toNat = 1 ∨ alignBv.toNat = 2 ∨ alignBv.toNat = 4 ∨
              alignBv.toNat = 8 ∨ alignBv.toNat = 16)
    (hLenLe : lenBv.toNat ≤ Pure.MAX_MALLOC_REQ)
    (hRep : ctx ⊢ X86.ptsToU32 repAddr qRep 0#32)
    (hPreMalloc : ∀ v1 v2 v3 v4 v5,
      (Rpre ∗ F ∗ ctx) ⊢ (mallocSpec.pre [.int .w64 lenBv, v1, v2, v3, v4, v5] ∗ F ∗ ctx))
    (hAfterMalloc : ∀ (ab : AllocaId → BitVec 64) (v1 v2 v3 v4 v5 : Val) (rets : List Val),
      (mallocSpec.post [.int .w64 lenBv, v1, v2, v3, v4, v5] rets ∗ F ∗ ctx) ⊢
        match rets with
        | [.int .w64 p] =>
          ⌜p ≠ 0#64⌝ ∗
          wpBlockTerm
            (progArch x86V4Arch .erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
              env.toV4 env.callCfg fun o _ => runCfg.onExit o)
            .erased env.toV4 env.callCfg aligned_allocCert.toMidFn.fn ab post post
            (fun o _ => runCfg.onExit o) 6 [.int .w64 p, .int .w64 16#64, .int .w64 lenBv]
        | _ => ⌜False⌝) :
    (Rpre ∗ F ∗ env.ctx) ⊢
    wpProgCall x86V4Arch LeakModel.erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
      env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      0 ccSysv6 [.int .w64 alignBv, .int .w64 lenBv, a2, a3, a4, a5] post := by
  refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  dsimp only [X86AtomCert.toMidFn]
  have ⟨hPow2, hNotHuge, hLe16, hEff16, _⟩ := aa_small_align_props hAlign
  have hNotOvf := aa_small_align_not_ult_len hAlign hLenLe
  have hPow2Eq : (-alignBv &&& alignBv) = alignBv := eq_of_beq hPow2
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    ↓reduceDIte, L2.cmpPredInvert, evalCmpPred, W.bits, bne, hPow2, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    ↓reduceDIte, hPow2Eq, hNotOvf, Bool.false_eq_true, ↓reduceIte]
  prog_steps
  simp only [
    
    L2.cmpPredInvert, evalCmpPred, W.bits, hNotHuge, Bool.false_eq_true, ↓reduceIte]
  prog_enter
  repeat prog_pure
  rw [hEnvCtx]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ (Rpre ∗ F))) ?_
  rw [X86.pers_dup_left ctx]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ (Rpre ∗ F ∗ ctx))) ?_
  refine X86.Entails.trans (X86.sepConj_mono hRep (X86.Entails.refl _)) ?_
  dsimp only [X86.ptsToU32]
  refine wpOps_load_u32_w32 ?_ ?_
  · dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      progArch, midArch, x86V4Arch, x86V4ArchWith, ProofLib.X86.Program.X86EnvCtx.toV4]
    exact hSymRep
  prog_steps
  have hEff16' :
      (if evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w64 alignBv 16#64 = true then alignBv else 16#64) = 16#64 :=
    hEff16
  have hArgEq' :
      (if evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w64 alignBv 16#64 = true then alignBv else 16#64) +
        lenBv + 0xfffffffffffffff0#64 = lenBv := by
    rw [hEff16']; bv_omega
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4)
    (P := MidProg.empty.add 0 aligned_allocCert.toMidFn) (sym := 3) (cc := ccSysv6)
    (spec := mallocSpec) (F := F ∗ ctx)
    (by simp [MidProg.lookup_add_ne, MidProg.lookup_empty]) hCallMalloc ?_ (fun rets => ?_)
  · change _ ⊢ (_ ∗ _)
    simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hArgEq']
    exact hPreMalloc _ _ _ _ _
  · change (mallocSpec.post _ rets ∗ _) ⊢ _
    conv =>
      arg 1
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, W.bits, hArgEq']
    refine X86.Entails.trans (hAfterMalloc ab _ _ _ _ _ rets) ?_
    rcases rets with _ | ⟨r0, _ | ⟨_, _⟩⟩
    · exact X86.pure_elim False.elim
    · cases r0 with
      | int w p =>
        cases w with
        | w64 =>
          refine X86.pure_sepConj_elim_left fun hPNe0 => ?_
          prog_steps
          have hAnd0 : (p &&& p == 0#64) = false := by
            rw [BitVec.and_self]; exact beq_false_of_ne hPNe0
          simp only [hAnd0, Bool.false_eq_true, ↓reduceIte, hEff16']
          exact X86.Entails.rfl
        | w8 | w16 | w32 => dsimp only; exact X86.pure_elim False.elim
      | _ => dsimp only; exact X86.pure_elim False.elim
    · cases r0 with
      | int w _ => cases w <;> exact X86.pure_elim False.elim
      | _ => exact X86.pure_elim False.elim

private theorem aa_sc_addr_add0 (scAddr : BitVec 64) (sc : Nat) (hSc : sc < 48) :
    scAddr + (BitVec.zeroExtend 64 (BitVec.ofNat 32 sc) <<< (1#64).toNat) =
      scAddr + BitVec.ofNat 64 (2 * sc) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
      show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.shiftLeft_eq]; omega

/-- Blocks `B6 -> B8 -> B13 -> B15 -> B17 -> B19 -> B21 -> B23 -> {B24 -> B26 | B31} -> B33`
    (`get_meta(p)` for `aligned_allocCert`). -/
private theorem alignedAlloc_blk6_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {p lenBv gAddr gMeta maBase ctxAddr scAddr flV secV : BitVec 64}
    {avV frV : BitVec 32} {ibByte : BitVec 8}
    {idx lastIdx sc mapPages totalOff : Nat} {freeable : Bool}
    {ab : AllocaId → BitVec 64} {Rr : X86.SepProp} {post : List Val → X86.SepProp}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (_hEnvCtx : env.ctx = ctx)
    (hSymCtx : env.symAddr 4 = ctxAddr)
    (hSymSc : env.symAddr 5 = scAddr)
    (hAlign16 : (p.truncate 8 &&& 15#8 == 0#8) = true)
    (hBaseEq : p - (BitVec.signExtend W.w64.bits
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff))) <<< 4)) +
        18446744073709551600#64 = gAddr)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
    (hFl : flV = Pure.packMetaFlags lastIdx freeable sc mapPages)
    (hLastLt : lastIdx < 32)
    (hIdxLe : idx ≤ lastIdx)
    (hTotalLt : totalOff ≤ 65535)
    (hAvail : (avV >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32)
    (hFreed : (frV >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32)
    (hMetaMask : gMeta &&& 0xfffffffffffff000#64 = maBase)
    (hScCases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hScBounds : sc < 48 →
      idx * Pure.sizeClassUnits sc ≤ totalOff ∧ totalOff < (idx + 1) * Pure.sizeClassUnits sc)
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hBlk33 :
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       Rr ∗ ctx) ⊢
      wpBlockTerm
        (progArch x86V4Arch .erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
          env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        .erased env.toV4 env.callCfg aligned_allocCert.toMidFn.fn ab post post
        (fun o _ => runCfg.onExit o) 33
        [.int .w64 p, .int .w64 gMeta, .int .w64 16#64, .int .w64 lenBv,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))]) :
    (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
     X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
     X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
     X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
     X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
     X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
     X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
     X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
     Rr ∗ ctx) ⊢
    wpBlockTerm
      (progArch x86V4Arch .erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
        env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      .erased env.toV4 env.callCfg aligned_allocCert.toMidFn.fn ab post post
      (fun o _ => runCfg.onExit o) 6 [.int .w64 p, .int .w64 16#64, .int .w64 lenBv] := by
  have hIdxLt32 : idx < 32 := by omega
  prog_steps
  simp only [W.bits, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    ↓reduceDIte, hAlign16, ↓reduceIte]
  -- B8: load p[-3], p[-2], p[-4]
  prog_enter
  repeat prog_pure
  refine wpOps_load_u8_w8 rfl ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u16_w16 rfl ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
      (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u8_w8 rfl ?_
  prog_steps_block 2
  -- B13: load *(gAddr), *(gMeta + 16)
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, W.bits]
    exact hBaseEq
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
      (X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u64_w64 rfl ?_
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    ↓reduceDIte, hBaseEq, beq_self_eq_true, ↓reduceIte]
  -- B15: load last_idx
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u64_lo8 rfl ?_
  prog_steps
  have hLastIdx : BitVec.zeroExtend W.w32.bits (BitVec.truncate 8 flV) &&& 31#32 = BitVec.ofNat 32 lastIdx := by
    rw [hFl]
    have h8 := packMetaFlags_lastIdx (lastIdx := lastIdx) (freeable := freeable) (sc := sc) (mapPages := mapPages) hLastLt
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, W.bits,
      hi, decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · have hb := congrArg (fun x => x.getLsbD i) h8
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        show i < 8 by omega, decide_true, Bool.true_and] at hb
      simpa [show i < 8 by omega] using hb
    · have h31 : (31 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hl : lastIdx.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : lastIdx < 2 ^ 5)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
      simp [h31, hl]
  have hIdxLeLast : (BitVec.ofNat 32 idx).sle (BitVec.ofNat 32 lastIdx) = true := by
    rw [BitVec.sle]
    have h1 : (BitVec.ofNat 32 idx).toInt = (idx : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    have h2 : (BitVec.ofNat 32 lastIdx).toInt = (lastIdx : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    rw [h1, h2]; exact decide_eq_true (by exact_mod_cast hIdxLe)
  rw [hIbIdx, hLastIdx]
  simp only [hIdxLeLast, ↓reduceIte]
  -- B17: avail_mask
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hAvail, beq_self_eq_true, ↓reduceIte]
  -- B19: freed_mask
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
      (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hFreed, beq_self_eq_true, ↓reduceIte]
  -- B21: secret
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      progArch, midArch, x86V4Arch, x86V4ArchWith, ProofLib.X86.Program.X86EnvCtx.toV4]
    exact hSymCtx
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · exact hMetaMask
  prog_steps
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B23: sc load
  prog_steps_block 1
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ Rr ∗ ctx))) ?_
  refine wpOps_load_u64_lo16 rfl ?_
  prog_steps
  have hSc64 : sc < 64 := by
    rcases hScCases with h | h
    · omega
    · rw [h]; decide
  have hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc := by
    rw [hFl]; exact packMetaFlags_sc_insert16 hLastLt hSc64
  have hScExt8 : BitVec.truncate W.w8.bits (BitVec.ofNat 32 sc) = BitVec.ofNat 8 sc := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
    rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
  dsimp only [L2.cmpPredInvert, evalCmpPred]
  rw [hScExt32, hScExt8]
  rcases hScCases with hSc48 | hScMmap
  · have hNotGt47 : (47#8).ult (BitVec.ofNat 8 sc) = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    simp only [hNotGt47, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
         X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
         X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ Rr))) ?_
    rw [X86.pers_dup_left ctx]
    refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
    refine wpOps_load_u16_w16 ?_ ?_
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
        ProofLib.X86.Program.X86EnvCtx.toV4]
      have hScAnd : BitVec.ofNat 32 sc &&& 63#32 = BitVec.ofNat 32 sc := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        have h63 : 63 % 2 ^ 32 = 63 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod _ 6]; omega
      rw [hSymSc, hScAnd]; exact aa_sc_addr_add0 scAddr sc hSc48
    prog_steps
    have hBounds := hScBounds hSc48
    have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 :=
      (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
    have hTrOff : BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))
        = BitVec.ofNat 32 totalOff := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
      rw [Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 16), Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
    have hOffGe : evalCmpPred (L2.cmpPredInvert CmpPred.slt) W.w32
        (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)))
        (BitVec.ofNat 32 idx * BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) = true := by
      dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)) = BitVec.ofNat 32 totalOff from hTrOff]
      have hMul : BitVec.ofNat 32 idx * BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))
          = BitVec.ofNat 32 (idx * Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 32)]
      rw [hMul, BitVec.sle]
      have h1 : (BitVec.ofNat 32 (idx * Pure.sizeClassUnits sc)).toInt = (idx * Pure.sizeClassUnits sc : Nat) := by
        have hLt : idx * Pure.sizeClassUnits sc < 2 ^ 31 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx ≤ 32) hUnitsLe) (by decide)
        generalize idx * Pure.sizeClassUnits sc = m at hLt ⊢
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      have h2 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Nat) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      rw [h1, h2]; exact decide_eq_true (by exact_mod_cast hBounds.1)
    simp only [hOffGe, ↓reduceIte]
    prog_steps
    have hOffLt : (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))).slt
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32) *
          BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))) = true := by
      rw [hTrOff]; dsimp only [W.bits]
      have hIdx1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32 = BitVec.ofNat 32 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
      have hU : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) = BitVec.ofNat 32 (Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 64)]
      rw [hIdx1, hU]
      have hMul : BitVec.ofNat 32 (idx + 1) * BitVec.ofNat 32 (Pure.sizeClassUnits sc)
          = BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 32)]
      rw [hMul, BitVec.slt]
      have h1 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Nat) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      have hProdLt : (idx + 1) * Pure.sizeClassUnits sc < 2 ^ 31 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx + 1 ≤ 32) hUnitsLe) (by decide)
      have h2 : (BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits sc)).toInt = ((idx + 1) * Pure.sizeClassUnits sc : Nat) := by
        generalize (idx + 1) * Pure.sizeClassUnits sc = m at hProdLt ⊢
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      rw [h1, h2]; exact decide_eq_true (by exact_mod_cast hBounds.2)
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, hOffLt, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
            X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
            X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
            X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
            X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
            X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
            X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
            X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ ctx) ∗
           X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) hBlk33
  · subst hScMmap
    have hGt47 : (47#8).ult (BitVec.ofNat 8 Pure.MMAP_SC) = true := by decide
    simp only [hGt47, ↓reduceIte]
    prog_steps
    have hMmapMask : (BitVec.truncate W.w16.bits (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV)) &&& 4032#16 == 4032#16) = true := by
      rw [hFl]; exact packMetaFlags_mmap_mask16 hLastLt
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, hMmapMask, ↓reduceIte]
    exact X86.Entails.trans (by sep_perm) hBlk33

/-- Blocks `B33 -> {B45 -> B46 | B34 -> B43 -> {B46 | B44}} -> B47 -> B36`
    (`get_stride(g)`, `end = storage + (idx+1)*stride - 4`, `adj = (-p) & 15 = 0`). -/
private theorem alignedAlloc_blk33_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {p lenBv gAddr gMeta scAddr flV slotEnd : BitVec 64}
    {ibByte : BitVec 8}
    {idx lastIdx sc mapPages totalOff stride : Nat} {freeable : Bool}
    {ab : AllocaId → BitVec 64} {R : X86.SepProp} {post : List Val → X86.SepProp}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hSymSc : env.symAddr 5 = scAddr)
    (hPAlign16 : p &&& 15#64 = 0#64)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
    (hFl : flV = Pure.packMetaFlags lastIdx freeable sc mapPages)
    (hLastLt : lastIdx < 32)
    (hIdxLe : idx ≤ lastIdx)
    (hTotalLt : totalOff ≤ 65535)
    (hScCases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hMapBound : 0 < mapPages → totalOff ≤ mapPages * 256 - 1 ∧ mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hMmapPos : sc = Pure.MMAP_SC → 0 < mapPages)
    (hMmapLast : sc = Pure.MMAP_SC → lastIdx = 0)
    (hStrideEq : stride = Pure.groupStride sc lastIdx mapPages)
    (hSlotEnd : gAddr + 16#64 + BitVec.ofNat 64 (idx + 1) * BitVec.ofNat 64 stride - 4#64 = slotEnd)
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hBlk36 :
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R ∗ ctx) ⊢
      wpBlockTerm
        (progArch x86V4Arch .erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
          env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        .erased env.toV4 env.callCfg aligned_allocCert.toMidFn.fn ab post post
        (fun o _ => runCfg.onExit o) 36
        [.int .w64 p, .int .w64 lenBv, .int .w64 slotEnd, .int .w64 (BitVec.zeroExtend 64 ibByte)]) :
    (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
     X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R ∗ ctx) ⊢
    wpBlockTerm
      (progArch x86V4Arch .erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
        env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      .erased env.toV4 env.callCfg aligned_allocCert.toMidFn.fn ab post post
      (fun o _ => runCfg.onExit o) 33
      [.int .w64 p, .int .w64 gMeta, .int .w64 16#64, .int .w64 lenBv,
       .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))] := by
  have hIdxLt32 : idx < 32 := by omega
  have hSc64 : sc < 64 := by
    rcases hScCases with h | h
    · omega
    · rw [h]; decide
  have hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc := by
    rw [hFl]; exact packMetaFlags_sc_insert16 hLastLt hSc64
  have hMapBytes : flV &&& 18446744073709547520#64 = BitVec.ofNat 64 (mapPages * 4096) := by
    rw [hFl]; exact packMetaFlags_mapBytes
  have hAdj0 : (-p) &&& 15#64 = 0#64 := aa_neg_and15_eq_zero hPAlign16
  have hB47 :
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R ∗ ctx) ⊢
      wpBlockTerm
        (progArch x86V4Arch .erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
          env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        .erased env.toV4 env.callCfg aligned_allocCert.toMidFn.fn ab post post
        (fun o _ => runCfg.onExit o) 47
        [.int .w64 p, .int .w64 (BitVec.ofNat 64 stride), .int .w64 gMeta,
         .int .w64 16#64, .int .w64 lenBv, .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.zeroExtend 64 ibByte)] := by
    prog_steps_block 1
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R ∗ ctx))) ?_
    refine wpOps_load_u64_w64 rfl ?_
    prog_steps
    simp only [hAdj0, beq_self_eq_true, ↓reduceIte]
    have hEndEq : gAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx + 1#64)) *
        BitVec.ofNat 64 stride + 12#64 = slotEnd := by
      rw [aa_sext_idx1 hIdxLt32, ← hSlotEnd]
      rw [BitVec.sub_eq_add_neg]
      have h12 : (16#64 : BitVec 64) + -4#64 = 12#64 := by decide
      rw [← h12]; ac_rfl
    rw [hEndEq]
    exact X86.Entails.trans (by sep_perm) hBlk36
  -- B33: load flV, branch on mapPages == 0
  prog_enter
  repeat prog_pure
  refine wpOps_load_u64_w64 rfl ?_
  prog_steps
  rw [hMapBytes]
  by_cases hMp0 : mapPages = 0
  · subst hMp0
    have hSc48 : sc < 48 := by
      rcases hScCases with h | h
      · exact h
      · have := hMmapPos h; omega
    simp only [Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
    -- B45 -> B46
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R ∗ ctx))) ?_
    refine wpOps_load_u8_w8 rfl ?_
    prog_steps_block 2
    rw [hIbIdx]
    prog_steps_block 1
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
        (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R ∗ ctx))) ?_
    refine wpOps_load_u64_lo16 rfl ?_
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R))) ?_
    rw [X86.pers_dup_left ctx]
    refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
    refine wpOps_load_u16_w16 ?_ ?_
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
        ProofLib.X86.Program.X86EnvCtx.toV4]
      rw [hSymSc, hScExt32]
      exact aa_sc_addr_add0 scAddr sc hSc48
    prog_steps_block 2
    have hStrVal : stride = Pure.sizeClassStride sc := by
      rw [hStrideEq]; exact Pure.groupStride_multi_slot hSc48 (Or.inr rfl)
    have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 :=
      (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
    have hStrBv : BitVec.signExtend W.w64.bits
        (BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4)
        = BitVec.ofNat 64 stride := by
      dsimp only [W.bits]; rw [hStrVal, shl4_sext64_eq_mul16' (by omega)]
      unfold Pure.sizeClassStride Pure.UNIT; congr 1; omega
    have hZextIdx : BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    rw [hStrBv, hZextIdx]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
            X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R ∗ ctx) ∗
           X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) hB47
  · -- mapPages > 0 -> B34 -> B43 -> {B46 | B44}
    have hMpPos : 0 < mapPages := Nat.pos_of_ne_zero hMp0
    have hMapB := hMapBound hMpPos
    have hNe0 : (BitVec.ofNat 64 (mapPages * 4096) == 0#64) = false := by
      apply beq_false_of_ne
      intro hEq; have hN := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hN
      unfold Pure.PURE_USER_VA_LIMIT at hMapB; omega
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    have hShr4 : evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
        (BitVec.ofNat 64 (mapPages * 4096)) (BitVec.ofNat 64 (4#8).toNat) - 1#64
        = BitVec.ofNat 64 (mapPages * 256 - 1) := by
      simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits, show (4#8).toNat = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have h4m : 4 % 2 ^ 64 % 64 = 4 := by decide
      rw [h4m, Nat.shiftRight_eq_div_pow]
      unfold Pure.PURE_USER_VA_LIMIT at hMapB; omega
    have hUle : (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)).ule
        (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
          (flV &&& 18446744073709547520#64) (BitVec.ofNat 64 (4#8).toNat) - 1#64) = true := by
      rw [hMapBytes, hShr4, BitVec.ule]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      unfold Pure.PURE_USER_VA_LIMIT at hMapB
      have h1 : totalOff % 2 ^ 16 = totalOff := Nat.mod_eq_of_lt (by omega)
      have h2 : totalOff % 2 ^ 64 = totalOff := Nat.mod_eq_of_lt (by omega)
      have h3 : (mapPages * 256 - 1) % 2 ^ 64 = mapPages * 256 - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2, h3]; exact decide_eq_true hMapB.1
    simp only [hUle, ↓reduceIte]
    -- B43: load p[-3] and gMeta[32] lo8
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R ∗ ctx))) ?_
    refine wpOps_load_u8_w8 rfl ?_
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
        (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R ∗ ctx))) ?_
    refine wpOps_load_u64_lo8 rfl ?_
    prog_steps
    have hLast8 : BitVec.truncate 8 flV &&& 31#8 = BitVec.ofNat 8 lastIdx := by
      rw [hFl]; exact packMetaFlags_lastIdx hLastLt
    rw [hIbIdx, hLast8]
    have hZextIdx : BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    rw [hZextIdx]
    by_cases hLast0 : lastIdx = 0
    · subst hLast0
      simp only [L2.cmpPredInvert, evalCmpPred, W.bits, bne, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hStrVal : stride = mapPages * 4096 - 16 := by
        rw [hStrideEq]; unfold Pure.groupStride
        rcases hScCases with hSc48 | hScMmap
        · have : 0 < mapPages := hMpPos
          simp [hSc48, this]
        · subst hScMmap; simp [Pure.MMAP_SC]
      have hSub16 : BitVec.ofNat 64 (mapPages * 4096) - 16#64 = BitVec.ofNat 64 stride := by
        rw [hStrVal]; unfold Pure.PURE_USER_VA_LIMIT at hMapB
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : mapPages * 4096 < 2 ^ 64)]; omega
      rw [hMapBytes, hSub16]
      exact X86.Entails.trans (by sep_perm) hB47
    · have hSc48 : sc < 48 := by
        rcases hScCases with h | h
        · exact h
        · exact absurd (hMmapLast h) hLast0
      have hNeLast : (BitVec.ofNat 8 lastIdx == 0#8) = false := by
        apply beq_false_of_ne; intro hEq; have hN := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at hN; omega
      simp only [L2.cmpPredInvert, evalCmpPred, W.bits, bne, hNeLast, Bool.not_false, ↓reduceIte]
      prog_steps_block 1
      repeat prog_pure
      refine wpOps_load_u64_lo16 rfl ?_
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗
          (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
           X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R))) ?_
      rw [X86.pers_dup_left ctx]
      refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
      refine wpOps_load_u16_w16 ?_ ?_
      · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
          ProofLib.X86.Program.X86EnvCtx.toV4]
        rw [hSymSc, hScExt32]
        exact aa_sc_addr_add0 scAddr sc hSc48
      prog_steps_block 2
      have hStrVal : stride = Pure.sizeClassStride sc := by
        rw [hStrideEq]; exact Pure.groupStride_multi_slot hSc48 (Or.inl hLast0)
      have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 :=
        (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
      have hStrBv : BitVec.signExtend W.w64.bits
          (BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4)
          = BitVec.ofNat 64 stride := by
        dsimp only [W.bits]; rw [hStrVal, shl4_sext64_eq_mul16' (by omega)]
        unfold Pure.sizeClassStride Pure.UNIT; congr 1; omega
      rw [hStrBv]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
              X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
              X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R ∗ ctx) ∗
             X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
               (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) hB47

private theorem aa_sub5_add1 (a : BitVec 64) :
    a - 5#64 + BitVec.ofNat 64 1 = a + 0xfffffffffffffffc#64 := by
  bv_omega

private theorem aa_sub5_eq_add (a : BitVec 64) :
    a - 5#64 = a + 0xfffffffffffffffb#64 := by
  bv_omega

private theorem aa_addr5_of_sub {slotEnd p x : BitVec 64} (h : slotEnd - p = x + 5#64) :
    p + x = slotEnd + 0xfffffffffffffffb#64 := by
  bv_omega

/-- Blocks `B36 -> {B39 | B37 -> {B40 | B38} -> B39} -> B29` (`adj == 0` idempotent
    `set_size(p, end, len)` returning `p`). -/
private theorem alignedAlloc_blk36_wp
    {runCfg : X86.RunCfg} {env : ProofLib.X86.Program.X86EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {p lenBv slotEnd : BitVec 64} {ibByte : BitVec 8}
    {idx len remSlack : Nat} {R : X86.SepProp}
    (hLenEq : lenBv = BitVec.ofNat 64 len)
    (hIdxLt32 : idx < 32)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
    (hIbEq : ibByte = Pure.ibHdrByte idx remSlack)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (len + remSlack))
    (hLenRemBound : len + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hRemLt31 : remSlack < 2 ^ 31)
    (hPost :
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 len) slotEnd remSlack ∗ R) ⊢
      post [.int .w64 p]) :
    (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 len) slotEnd remSlack ∗ R) ⊢
    wpBlockTerm
      (progArch x86V4Arch .erased (MidProg.empty.add 0 aligned_allocCert.toMidFn)
        env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      .erased env.toV4 env.callCfg aligned_allocCert.toMidFn.fn ab post post
      (fun o _ => runCfg.onExit o) 36
      [.int .w64 p, .int .w64 lenBv, .int .w64 slotEnd, .int .w64 (BitVec.zeroExtend 64 ibByte)] := by
  subst hLenEq
  have hDiff32 : BitVec.truncate 32 (slotEnd - p) - BitVec.truncate 32 (BitVec.ofNat 64 len)
      = BitVec.ofNat 32 remSlack := by
    rw [hEndSubP]
    unfold Pure.PURE_USER_VA_LIMIT at hLenRemBound
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : len + remSlack < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
    have hMod : (len + remSlack) % 2 ^ 32 = (len % 2 ^ 32 + remSlack) % 2 ^ 32 := by omega
    rw [hMod]; omega
  prog_steps
  by_cases hRem0 : remSlack = 0
  · subst hRem0
    have hEq32 : (BitVec.truncate 32 (slotEnd - p) == BitVec.truncate 32 (BitVec.ofNat 64 len)) = true := by
      rw [hEndSubP, Nat.add_zero]; exact beq_self_eq_true _
    simp only [hEq32, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine wpOps_store_u8_full rfl rfl ?_
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hByteEq : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) &&& 31#32) = ibByte := by
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) = BitVec.zeroExtend 32 ibByte := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
      rw [hTr, show BitVec.zeroExtend 32 ibByte &&& 31#32 = BitVec.ofNat 32 idx from hIbIdx, hIbEq]
      simpa using aa_ibByte_rem0 hIdxLt32
    rw [hByteEq]
    exact hPost
  · have hNe32 : (BitVec.truncate 32 (slotEnd - p) == BitVec.truncate 32 (BitVec.ofNat 64 len)) = false := by
      apply beq_false_of_ne; intro hEq
      have h0 : BitVec.ofNat 32 remSlack = 0#32 := by rw [← hDiff32, hEq, BitVec.sub_self]
      have hN := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at hN; omega
    simp only [hNe32, Bool.false_eq_true, ↓reduceIte]
    rw [hDiff32]
    have hAddrPLen : slotEnd + BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack))) =
        p + BitVec.ofNat 64 len := by
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) = BitVec.ofNat 32 remSlack := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      rw [hTr]; exact aa_slotEnd_sub_sext_neg_rem slotEnd p len remSlack hEndSubP hRemLt31
    have hRemZextTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) = BitVec.ofNat 32 remSlack := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    by_cases hLe4 : remSlack ≤ 4
    · -- 1 ≤ remSlack ≤ 4: B37 -> B40 -> B39 -> B29
      have hSufUnfold : activeSlotSuffixSep (p + BitVec.ofNat 64 len) slotEnd remSlack =
          (X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 1)) := by
        unfold activeSlotSuffixSep X86.ptsToU8
        have hne0 : (remSlack == 0) = false := by simp; omega
        simp [hne0, hLe4]
      rw [hSufUnfold] at hPost ⊢
      prog_enter
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
          (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 1) ∗ R))) ?_
      refine wpOps_store_u8_full ?_ rfl ?_
      · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, W.bits]
        exact hAddrPLen
      prog_steps
      have hSle4 : (BitVec.ofNat 32 remSlack).sle 4#32 = true := by
        rw [BitVec.sle]
        have h1 : (BitVec.ofNat 32 remSlack).toInt = (remSlack : Nat) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
        rw [h1, show (4#32 : BitVec 32).toInt = 4 from rfl]; exact decide_eq_true (by omega)
      simp only [show BitVec.truncate 32 4#64 = 4#32 from rfl, hSle4, ↓reduceIte]
      -- B40: load p[-3]
      prog_enter
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
          (X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 1) ∗ R))) ?_
      refine wpOps_load_u8_w8 rfl ?_
      prog_steps_block 2
      -- B39: store p[-3]
      prog_enter
      repeat prog_pure
      refine wpOps_store_u8_full rfl rfl ?_
      prog_steps
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, Option.getD_some,
        ↓reduceDIte, W.bits]
      have hByteEq' : BitVec.truncate 8
          ((BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) &&& 31#32) +
            (BitVec.ofNat 32 remSlack <<< 5)) = ibByte := by
        have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) = BitVec.zeroExtend 32 ibByte := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
        rw [h1, hIbEq]; exact aa_ibByte_le4 hIdxLt32 (by omega) hLe4
      rw [hRemZextTr, hByteEq']
      exact X86.Entails.trans (by sep_perm) hPost
    · -- remSlack ≥ 5: B37 -> B38 -> B39 -> B29
      have h5 : 5 ≤ remSlack := by omega
      have hNotSle4 : (BitVec.ofNat 32 remSlack).sle 4#32 = false := by
        rw [BitVec.sle]
        have h1 : (BitVec.ofNat 32 remSlack).toInt = (remSlack : Nat) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
        rw [h1, show (4#32 : BitVec 32).toInt = 4 from rfl]; exact decide_eq_false (by omega)
      have hSplit5 : ∀ v : BitVec 32,
          X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 v) =
          (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 v)) := by
        intro v
        have hAdd1 : slotEnd - 5#64 + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = slotEnd + 0xfffffffffffffffc#64 := by
          simp only [List.length_singleton]; exact aa_sub5_add1 slotEnd
        have hSub5 : slotEnd - 5#64 = slotEnd + 0xfffffffffffffffb#64 := aa_sub5_eq_add slotEnd
        rw [X86.ptsTo_append (by simp [AsmCore.leBytes32]), hAdd1, hSub5]
      by_cases hEq5 : remSlack = 5
      · subst hEq5
        have hSufUnfold : activeSlotSuffixSep (p + BitVec.ofNat 64 len) slotEnd 5 =
            (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32)) := by
          unfold activeSlotSuffixSep; simp only [show (5 == 0) = false from rfl,
            show ¬(5 ≤ 4) by decide, show (5 == 5) = true from rfl, ↓reduceIte]
          exact hSplit5 5#32
        have hAddr5 : p + BitVec.ofNat 64 len = slotEnd + 0xfffffffffffffffb#64 := by
          rw [BitVec.ofNat_add] at hEndSubP
          exact aa_addr5_of_sub hEndSubP
        rw [hSufUnfold] at hPost ⊢
        prog_enter
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
            (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R))) ?_
        refine wpOps_store_u8_full ?_ rfl ?_
        · simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, Val.as64, W.bits]
          rw [hAddrPLen, hAddr5]
        prog_steps
        simp only [show BitVec.truncate 32 4#64 = 4#32 from rfl, hNotSle4,
          Bool.false_eq_true, ↓reduceIte]
        -- B38: store u32 at slotEnd-4, u8 at slotEnd-5, load p[-3]
        prog_enter
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32) ∗
            (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R))) ?_
        refine wpOps_store_u32_full rfl (by simp [AsmCore.leBytes32]) rfl ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
            (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 5#32))) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R))) ?_
        refine wpOps_store_u8_full rfl rfl ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
            (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 5#32))) ∗ R))) ?_
        refine wpOps_load_u8_w8 rfl ?_
        prog_steps_block 2
        -- B39: store p[-3]
        prog_enter
        repeat prog_pure
        refine wpOps_store_u8_full rfl rfl ?_
        prog_steps
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, Option.getD_some,
          ↓reduceDIte, W.bits]
        have hByteEq : BitVec.truncate 8
            ((BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) &&& 31#32) +
              4294967200#32) = ibByte := by
          have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) = BitVec.zeroExtend 32 ibByte := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
          rw [h1, hIbEq]; exact aa_ibByte_ge5 hIdxLt32 (by omega)
        rw [hByteEq, show BitVec.truncate 32 (BitVec.zeroExtend 64 (5#32)) = 5#32 from rfl]
        exact X86.Entails.trans (by sep_perm) hPost
      · -- remSlack > 5
        have hGt5 : 5 < remSlack := by omega
        have hSufUnfold : activeSlotSuffixSep (p + BitVec.ofNat 64 len) slotEnd remSlack =
            (X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
             X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 6) ∗
             X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) := by
          unfold activeSlotSuffixSep X86.ptsToU8
          have hne0 : (remSlack == 0) = false := by simp; omega
          have hne5 : (remSlack == 5) = false := by simp; omega
          simp only [hne0, hne5, show ¬(remSlack ≤ 4) by omega, ↓reduceIte, Bool.false_eq_true]
          rw [hSplit5]
        rw [hSufUnfold] at hPost ⊢
        prog_enter
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
            (X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 6) ∗
             X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R))) ?_
        refine wpOps_store_u8_full ?_ rfl ?_
        · simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, Val.as64, W.bits]
          exact hAddrPLen
        prog_steps
        simp only [show BitVec.truncate 32 4#64 = 4#32 from rfl, hNotSle4,
          Bool.false_eq_true, ↓reduceIte]
        -- B38
        prog_enter
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
            (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
             X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 6) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R))) ?_
        refine wpOps_store_u32_full rfl (by simp [AsmCore.leBytes32]) rfl ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
            (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
             X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
             X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 6) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R))) ?_
        refine wpOps_store_u8_full rfl rfl ?_
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
            (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
             X86.ptsTo (p + BitVec.ofNat 64 len) .full [0#8] ∗
             X86.ptsToUninit (p + BitVec.ofNat 64 len + 1#64) (remSlack - 6) ∗ R))) ?_
        refine wpOps_load_u8_w8 rfl ?_
        prog_steps_block 2
        -- B39
        prog_enter
        repeat prog_pure
        refine wpOps_store_u8_full rfl rfl ?_
        prog_steps
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, Option.getD_some,
          ↓reduceDIte, W.bits]
        have hByteEq : BitVec.truncate 8
            ((BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) &&& 31#32) +
              4294967200#32) = ibByte := by
          have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte) = BitVec.zeroExtend 32 ibByte := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
          rw [h1, hIbEq]; exact aa_ibByte_ge5 hIdxLt32 h5
        rw [hByteEq]
        exact X86.Entails.trans (by sep_perm) hPost

/-! ## 4. Top-Level Proof of `aligned_alloc_small_open_fnSpecAt` -/

private theorem aa_slotEnd_eq_mul (a : BitVec 64) (idx stride : Nat) :
    a + 16#64 + BitVec.ofNat 64 (idx + 1) * BitVec.ofNat 64 stride - 4#64 =
      a + BitVec.ofNat 64 (12 + (idx + 1) * stride) := by
  rw [← BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.sub_eq_add_neg]
  have h12 : (16#64 : BitVec 64) + -4#64 = 12#64 := by decide
  rw [← h12]; ac_rfl

private theorem aa_slotEnd_sub_ptr (a : BitVec 64) (idx stride offUnits req : Nat)
    (hfit : 16 * offUnits + req + 4 ≤ stride) (hStrLt : stride < Pure.PURE_USER_VA_LIMIT) :
    a + BitVec.ofNat 64 (12 + (idx + 1) * stride) -
        (a + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * offUnits)) =
      BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) := by
  have h1 : a + BitVec.ofNat 64 (12 + (idx + 1) * stride) -
      (a + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * offUnits))
      = BitVec.ofNat 64 stride - 4#64 - BitVec.ofNat 64 (16 * offUnits) := by
    rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
    have hSub : ∀ u v w : BitVec 64, (u + v) - (u + w) = v - w := fun u v w => by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-u) w, BitVec.add_comm u v,
          BitVec.add_assoc v u (-u + -w), ← BitVec.add_assoc u (-u) (-w),
          ← BitVec.sub_eq_add_neg u u, BitVec.sub_self, BitVec.zero_add, ← BitVec.sub_eq_add_neg]
    have hL : a + (12#64 + (BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride)) =
        (a + BitVec.ofNat 64 (idx * stride)) + (12#64 + BitVec.ofNat 64 stride) := by ac_rfl
    have hR : a + (16#64 + BitVec.ofNat 64 (idx * stride)) + BitVec.ofNat 64 (16 * offUnits) =
        (a + BitVec.ofNat 64 (idx * stride)) + (16#64 + BitVec.ofNat 64 (16 * offUnits)) := by ac_rfl
    rw [hL, hR, hSub, BitVec.sub_eq_add_neg (12#64 + BitVec.ofNat 64 stride),
        BitVec.neg_add, BitVec.sub_eq_add_neg (-16#64),
        BitVec.sub_eq_add_neg (BitVec.ofNat 64 stride) 4#64,
        BitVec.sub_eq_add_neg (BitVec.ofNat 64 stride + -4#64)]
    have h4 : (12#64 : BitVec 64) + -16#64 = -4#64 := by decide
    rw [← h4]; ac_rfl
  rw [h1]; unfold Pure.PURE_USER_VA_LIMIT at hStrLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * offUnits < 2 ^ 64)]; omega

/-- Full ProofLib V5 proof of `aligned_alloc(align, len)` for `align ∈ {1, 2, 4, 8, 16}` over
    arbitrary `pl : LinkPlacement`, delegating allocation to `__libc_malloc_impl(len)` and
    preserving `MallocngHeapInv` and caller post-resource `Rpost`. -/
public theorem aligned_alloc_small_open_fnSpecAt {runCfg : X86.RunCfg}
    {vm : X86VmResources} {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {qRep : Dfrac} {physAvail slotsAvail mallocStackNeed maxReq : Nat}
    {st : Pure.MallocngState} {Rpre : X86.SepProp}
    {Rpost : BitVec 64 → Nat → Pure.MallocngState → Nat → Nat → Nat → Nat → Nat → Nat → X86.SepProp}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86ExtPlacement pl)
    (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hCode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRep : ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hAaRepDef : pl.isUndefWeakTarget (.sym "__aligned_alloc_replaced" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hMalloc : FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
      (mallocOpenResFnSpec vm vg pl physAvail slotsAvail st Rpre Rpost mallocStackNeed maxReq)) :
    FnSpecAt runCfg (pl.atomAddr aligned_allocAtomId) ctx
      (alignedAllocSmallOpenFnSpec vm vg pl physAvail slotsAvail st Rpre Rpost
        (32 + mallocStackNeed) maxReq) := by
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  let mallocSpec :=
    (mallocOpenResFnSpec vm vg pl physAvail slotsAvail st Rpre Rpost mallocStackNeed maxReq).spec
  let cert : X86AtomCert := { aligned_allocCert with stackNeed := 32 + mallocStackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed aligned_allocCert_ok (by rw [alignedAllocCert_stackNeed_eq]; omega)
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr aligned_allocAtomId
        else if s = 3 then pl.symAddr "__libc_malloc_impl"
        else if s = 6 then pl.symAddr "___errno_location"
        else match aligned_allocCert.dataRefs.find? (fun d => d.symId == s) with
          | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
          | none => 0#64
      calls := fun s cc spec => s = 3 ∧ cc = ccSysv6 ∧ spec = mallocSpec
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 32 + mallocStackNeed else if s = 3 then mallocStackNeed else 0
      tls := none }
  let P : MidProg := MidProg.empty.add 0 aligned_allocCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single
      (fun s cId c sp hCall hLk => by
        rcases hCall with ⟨rfl, rfl, rfl⟩
        rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk
        cases hLk
        exact hMalloc)
      lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    have hCertMid : cert.toMidFn = aligned_allocCert.toMidFn := by
      dsimp only [X86AtomCert.toMidFn]; congr 1; funext ab
      simp only [X86AtomCert.abPred, show certAllocaSize cert = 0 from rfl,
        show certAllocaSize aligned_allocCert = 0 from rfl, true_or]
    rw [← hCertMid]
    exact x86LowerCert_of_check lookup_sysv6Cc hCertOk (calleeStack := env.stackOf)
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun c hc => by
          rcases alignedAllocCert_callees_mem c hc with
            ⟨hId, hTgt, hAdd, _⟩ | ⟨hId, hTgt, hAdd, _⟩
          · refine ⟨by rw [hTgt]; exact hMallocDef, ?_⟩
            rw [hSym, hId, hTgt, hAdd]
            simp [env, X86.ObjLink.LinkPlacement.targetBase]
          · refine ⟨by rw [hTgt]; exact hErrnoDef, ?_⟩
            rw [hSym, hId, hTgt, hAdd]
            simp [env, X86.ObjLink.LinkPlacement.targetBase]
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeStacks := fun c hc => by
          rcases alignedAllocCert_callees_mem c hc with ⟨hId, _, _, hT⟩ | ⟨hId, _, _, hT⟩
          · dsimp only [cert]; rw [hT, hId, alignedAllocCert_frameSize_eq]; simp [env]; try omega
          · dsimp only [cert]; rw [hT, hId, alignedAllocCert_frameSize_eq]; simp [env]; try omega
        dataRefAddrs := fun d hd => by
          have hTgt := List.all_eq_true.mp alignedAllocCert_dataRefs_targets d hd
          have hUniq := List.all_eq_true.mp alignedAllocCert_dataRefs_unique d hd
          have hNe := List.all_eq_true.mp alignedAllocCert_dataRefs_ne d hd
          simp only [Bool.and_eq_true, bne_iff_ne] at hNe
          refine ⟨?_, ?_⟩
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTgt
            rcases hTgt with ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩
            · rw [h1]; exact hRepDef
            · rw [h1]; exact hAaRepDef
            · rw [h1]; exact hCtxDef
            · rw [h1]; exact hScDef
          · rw [hSym]
            dsimp only [env]
            simp only [hNe.1.1, hNe.1.2, hNe.2, ↓reduceIte]
            cases hfind : aligned_allocCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
            | none => simp [hfind] at hUniq
            | some d' =>
              simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
              dsimp only; rw [hUniq.1, hUniq.2] }
      alignedAllocCert_base
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [alignedAllocSmallOpenFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w0 alignBv =>
    cases w0 with
    | w64 =>
      cases a1 with
      | int w1 lenBv =>
        cases w1 with
        | w64 =>
          dsimp only
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun ⟨hAlign, hLen1, hLenMax, hPhys, hSlots⟩ => ?_
          have hSymRep : env.symAddr 1 = pl.symAddr "__malloc_replaced" := by
            have hfind : (aligned_allocCert.dataRefs.find? (fun d => d.symId == 1)).map
                (fun d => (d.target, d.effAddend)) = some (.sym "__malloc_replaced" false, 0) := by decide
            dsimp only [env]
            cases hf : aligned_allocCert.dataRefs.find? (fun d => d.symId == 1) with
            | none => simp [hf] at hfind
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
              simp [hfind.1, hfind.2, X86.ObjLink.LinkPlacement.targetBase]
          have hSymCtx : env.symAddr 4 = pl.atomAddr malloc_contextAtomId := by
            have hfind : (aligned_allocCert.dataRefs.find? (fun d => d.symId == 4)).map
                (fun d => (d.target, d.effAddend)) = some (.sym "__malloc_context" false, 0) := by decide
            dsimp only [env]
            cases hf : aligned_allocCert.dataRefs.find? (fun d => d.symId == 4) with
            | none => simp [hf] at hfind
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
              simp [hfind.1, hfind.2, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]
          have hSymSc : env.symAddr 5 = pl.atomAddr malloc_size_classesAtomId := by
            have hfind : (aligned_allocCert.dataRefs.find? (fun d => d.symId == 5)).map
                (fun d => (d.target, d.effAddend)) = some (.sym "__malloc_size_classes" false, 0) := by decide
            dsimp only [env]
            cases hf : aligned_allocCert.dataRefs.find? (fun d => d.symId == 5) with
            | none => simp [hf] at hfind
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
              simp [hfind.1, hfind.2, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_size_classes]
          have hPreWrap :
              ((MallocngHeapInv vm vg pl physAvail slotsAvail st ∗ Rpre) ∗ X86.emp ∗ env.ctx) =
              ((MallocngHeapInv vm vg pl physAvail slotsAvail st ∗ Rpre) ∗ env.ctx) := by
            sep_perm
          refine X86.Entails.trans (X86.Entails.of_eq hPreWrap.symm) ?_
          refine alignedAlloc_entry_wp (runCfg := runCfg) (ctx := ctx) (qRep := qRep)
            (repAddr := pl.symAddr "__malloc_replaced") (mallocSpec := mallocSpec)
            (F := X86.emp) (Rpre := MallocngHeapInv vm vg pl physAvail slotsAvail st ∗ Rpre)
            env rfl hSymRep ⟨rfl, rfl, rfl⟩ hAlign (Nat.le_trans hLenMax hMaxReq) hRep ?_ ?_
          · intro v1 v2 v3 v4 v5
            dsimp only [mallocSpec, mallocOpenResFnSpec]
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((MallocngHeapInv vm vg pl physAvail slotsAvail st ∗ Rpre) ∗ (X86.emp ∗ ctx))) ?_
            exact X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left ⟨hLen1, hLenMax, hPhys, hSlots⟩ X86.Entails.rfl)
          · intro ab v1 v2 v3 v4 v5 rets
            dsimp only [mallocSpec, mallocOpenResFnSpec]
            rcases rets with _ | ⟨r0, _ | ⟨_, _⟩⟩
            · exact X86.pure_sepConj_elim_left False.elim
            · cases r0 with
              | int wr p =>
                cases wr with
                | w64 =>
                  dsimp only
                  simp only [X86.sepExists_sepConj_left]
                  refine X86.sepExists_elim fun st' =>
                    X86.sepExists_elim fun gPos =>
                    X86.sepExists_elim fun idx =>
                    X86.sepExists_elim fun aid =>
                    X86.sepExists_elim fun offUnits =>
                    X86.sepExists_elim fun physRem =>
                    X86.sepExists_elim fun slotsRem => ?_
                  simp only [X86.sepConj_assoc]
                  refine X86.pure_sepConj_elim_left fun ⟨hgPos, hidx, hPEq, hsl, hPNe0, hPMod16, hPVa, hP64, hPhRem, hSlRem⟩ => ?_
                  refine X86.pure_sepConj_intro_left hPNe0 ?_
                  let g := st'.groups[gPos]'hgPos
                  have hInvOpen : MallocngHeapInv vm vg pl physRem slotsRem st' ⊢
                      (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                        MallocngHeapInv vm vg pl physRem slotsRem st') := by
                    unfold MallocngHeapInv
                    refine X86.pure_sepConj_elim_left fun h => ?_
                    exact X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (MallocngHeapInv vm vg pl physRem slotsRem st' ∗
                      (X86.ptsToUninit p lenBv.toNat ∗
                       Rpost p lenBv.toNat st' gPos idx aid offUnits physRem slotsRem ∗ X86.emp ∗ ctx))) ?_
                  refine X86.Entails.trans (X86.sepConj_mono_left _ hInvOpen) ?_
                  rw [X86.sepConj_assoc]
                  refine X86.pure_sepConj_elim_left fun ⟨hInv, _⟩ => ?_
                  obtain ⟨ai, uf⟩ := extract_userAllocFacts hInv hgPos hidx hsl
                  let ma := st'.metaAreas[ai]'uf.hai
                  obtain ⟨Fheap, hHeapEq⟩ := mallocngHeapInv_focus_getMeta_slot_canary (vm := vm) (vg := vg) (pl := pl)
                    (physAvail := physRem) (slotsAvail := slotsRem) hInv hgPos uf.hai hidx
                  let remSlack := g.stride - Pure.IB - (Pure.UNIT * offUnits + lenBv.toNat)
                  let totalOff := idx * (g.stride / 16) + offUnits
                  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
                  let ibByte := Pure.ibHdrByte idx remSlack
                  let slotEnd := g.slotEndAddr idx
                  let Rrest : X86.SepProp :=
                    (if offUnits == 0 then X86.emp
                     else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                          X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
                    X86.ptsToU8 slotEnd .full 0#8 ∗
                    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
                    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
                    Fheap
                  have hUnfoldHeap :
                      MallocngHeapInv vm vg pl physRem slotsRem st' =
                      (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
                       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
                       X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                       X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                       X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st'.secret) ∗
                       X86.ptsTo ma.base .full (AsmCore.leBytes64 st'.secret) ∗
                       activeSlotSuffixSep (p + BitVec.ofNat 64 lenBv.toNat) slotEnd remSlack ∗
                       Rrest) := by
                    rw [hHeapEq, hsl]
                    dsimp only [SlotAt, remSlack, totalOff, flags, ibByte, slotEnd, Rrest]
                    rw [activeSlotPrefixSep_focus_ibHdr, ptsTo_ibHeaderBytes_split]
                    have hPayEnd : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + lenBv.toNat) =
                        p + BitVec.ofNat 64 lenBv.toNat := by
                      rw [hPEq, BitVec.ofNat_add, BitVec.add_assoc]
                    rw [hPayEnd, ← hPEq, add_neg4, add_neg3, add_neg2]
                    unfold MetaSlot
                    dsimp only [Pure.META_OFF_MEM, Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK,
                      Pure.META_OFF_FLAGS, X86.ptsToU8, X86.ptsToU16, X86.ptsToU32, X86.ptsToU64]
                    sep_perm
                  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hUnfoldHeap)) ?_
                  simp only [X86.sepConj_assoc]
                  refine X86.pure_sepConj_elim_left fun hInvVa => ?_
                  have hPAlign := userAllocFacts_ptr_align16 uf
                  have hStrideLt : g.stride < Pure.PURE_USER_VA_LIMIT := by
                    rcases uf.hsc_cases with hsc48 | hsc63
                    · have h : g.stride < 2 ^ 31 := uf.hstride_lt hsc48
                      unfold Pure.PURE_USER_VA_LIMIT; omega
                    · have hmp : 0 < g.mapPages := (uf.hmmap_shape hsc63).2.1
                      have hb := uf.hmap_bound hmp
                      have hs : g.stride = g.mapPages * 4096 - 16 := by
                        unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
                      have hle : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hb.2
                      omega
                  have hRemLt31 : remSlack < 2 ^ 31 := by
                    dsimp only [remSlack]
                    rcases uf.hsc_cases with hsc48 | hsc63
                    · have h : g.stride < 2 ^ 31 := uf.hstride_lt hsc48; omega
                    · have hSlotWf := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
                      rw [hsl] at hSlotWf
                      have hMmapSlack : g.mapPages * 4096 - (16 + 16 * offUnits + lenBv.toNat + 4) < 4096 :=
                        hSlotWf.2.2.2.2.2 hsc63
                      have hs : g.stride = g.mapPages * 4096 - 16 := by
                        unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
                      rw [hs]; unfold Pure.IB Pure.UNIT; omega
                  have hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx := by
                    have h := Pure.ibHdrByte_idx (remSlack := remSlack) uf.hidx_lt32
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
                    have hlt : ibByte.toNat < 2 ^ 32 := Nat.lt_trans ibByte.isLt (by decide)
                    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by have := uf.hidx_lt32; omega : idx < 2 ^ 32)]
                    exact h
                  have hRoSc : g.sc < 48 →
                      ctx ⊢ X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
                              .discarded (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) :=
                    fun hsc48 => X86.Entails.trans hRodata (rodata_size_classes_u16 pl hsc48)
                  let Rtail : X86.SepProp :=
                    activeSlotSuffixSep (p + BitVec.ofNat 64 lenBv.toNat) slotEnd remSlack ∗ Rrest ∗
                    X86.ptsToUninit p lenBv.toNat ∗
                    Rpost p lenBv.toNat st' gPos idx aid offUnits physRem slotsRem ∗ X86.emp
                  refine X86.Entails.trans (by dsimp only [Rtail]; sep_perm :
                    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
                         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
                         X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                         X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                         X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                         X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                         X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                         X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st'.secret) ∗
                         X86.ptsTo ma.base .full (AsmCore.leBytes64 st'.secret) ∗ Rtail ∗ ctx)) ?_
                  refine alignedAlloc_blk6_wp (runCfg := runCfg) (ctx := ctx) env rfl hSymCtx hSymSc
                    (by rw [hPEq]; exact trunc8_and15_eq_zero' hPAlign.2)
                    (by
                      have htr : BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff)) =
                          (BitVec.ofNat 16 totalOff).zeroExtend 32 := by
                        apply BitVec.eq_of_toNat_eq; simp [W.bits]
                      rw [htr, shl4_sext64_eq_mul16' uf.htotalOff_le, ← add_neg16, hPEq]
                      exact get_meta_groupAddr_recover uf.hstride_mod16)
                    hIbIdx rfl uf.hlast_lt uf.hidx_le uf.htotalOff_le
                    (bt_w32_false' uf.hidx_lt32 uf.havail_false)
                    (bt_w32_false' uf.hidx_lt32 uf.hfreed_false)
                    uf.hmeta_mask uf.hsc_cases
                    (fun hsc48 => by
                      have hoff : offUnits < Pure.sizeClassUnits g.sc := uf.hoff_slotted hsc48
                      by_cases hidx0 : idx = 0
                      · subst hidx0; simp [totalOff]; exact hoff
                      · have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
                        have hne0 : g.lastIdx ≠ 0 := by omega
                        have hstr : g.stride = Pure.sizeClassStride g.sc :=
                          Pure.groupStride_multi_slot hsc48 (Or.inl hne0)
                        have hdiv : g.stride / 16 = Pure.sizeClassUnits g.sc := by
                          rw [hstr]; unfold Pure.sizeClassStride Pure.UNIT; omega
                        dsimp only [totalOff]; rw [hdiv, Nat.add_mul, Nat.one_mul]; omega)
                    hRoSc ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                         X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
                         (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
                          X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                          X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                          X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                          X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st'.secret) ∗
                          X86.ptsTo ma.base .full (AsmCore.leBytes64 st'.secret) ∗ Rtail) ∗ ctx)) ?_
                  refine alignedAlloc_blk33_wp (runCfg := runCfg) (ctx := ctx) (stride := g.stride)
                    (slotEnd := slotEnd) env hSymSc (by rw [hPEq]; exact hPAlign.2)
                    hIbIdx rfl uf.hlast_lt uf.hidx_le uf.htotalOff_le uf.hsc_cases
                    (fun hmp => by
                      rcases uf.hmap_bound hmp with ⟨h1, h2⟩
                      have h1' : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := h1
                      refine ⟨?_, h2⟩
                      have hmul16 : 16 * totalOff < (g.lastIdx + 1) * g.stride := by
                        have hmod16 : g.stride % 16 = 0 := uf.hstride_mod16
                        have hmul_eq : 16 * (g.stride / 16) = g.stride := by omega
                        have htot : 16 * totalOff = idx * g.stride + 16 * offUnits := by
                          dsimp only [totalOff]; rw [Nat.mul_add, Nat.mul_left_comm, hmul_eq]
                        rw [htot]
                        have hfit : 16 * offUnits + lenBv.toNat + 4 ≤ g.stride := uf.hfit
                        have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
                        have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
                          Nat.mul_le_mul_right g.stride (by omega)
                        rw [Nat.add_mul, Nat.one_mul] at hle1; omega
                      omega)
                    (fun h63 => (uf.hmmap_shape h63).2.1)
                    (fun h63 => (uf.hmmap_shape h63).1)
                    rfl
                    (by dsimp only [slotEnd]; unfold Pure.GroupDesc.slotEndAddr; exact aa_slotEnd_eq_mul g.groupAddr idx g.stride)
                    hRoSc ?_
                  refine X86.Entails.trans (by dsimp only [Rtail]; sep_perm :
                    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
                         activeSlotSuffixSep (p + BitVec.ofNat 64 lenBv.toNat) slotEnd remSlack ∗
                         (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
                          X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                          X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                          X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                          X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                          X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                          X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st'.secret) ∗
                          X86.ptsTo ma.base .full (AsmCore.leBytes64 st'.secret) ∗ Rrest ∗
                          X86.ptsToUninit p lenBv.toNat ∗
                          Rpost p lenBv.toNat st' gPos idx aid offUnits physRem slotsRem ∗ X86.emp ∗ ctx))) ?_
                  refine alignedAlloc_blk36_wp (runCfg := runCfg) (env := env) (len := lenBv.toNat)
                    (remSlack := remSlack) (by simp) uf.hidx_lt32 hIbIdx rfl
                    (by dsimp only [slotEnd, remSlack]; rw [hPEq]
                        unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT Pure.IB
                        exact aa_slotEnd_sub_ptr g.groupAddr idx g.stride offUnits lenBv.toNat uf.hfit hStrideLt)
                    (by dsimp only [remSlack]; unfold Pure.UNIT Pure.IB Pure.PURE_USER_VA_LIMIT
                        have hfit : 16 * offUnits + lenBv.toNat + 4 ≤ g.stride := uf.hfit
                        have hSL : g.stride < 2 ^ 48 := hStrideLt
                        omega)
                    hRemLt31 ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ ((X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
                          X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
                          X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                          X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                          X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                          X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                          X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                          X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st'.secret) ∗
                          X86.ptsTo ma.base .full (AsmCore.leBytes64 st'.secret) ∗
                          activeSlotSuffixSep (p + BitVec.ofNat 64 lenBv.toNat) slotEnd remSlack ∗ Rrest) ∗
                         X86.ptsToUninit p lenBv.toNat ∗
                         Rpost p lenBv.toNat st' gPos idx aid offUnits physRem slotsRem ∗ (X86.emp ∗ ctx))) ?_
                  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hInvVa X86.Entails.rfl)) ?_
                  rw [← hUnfoldHeap]
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ ((X86.ptsToUninit p lenBv.toNat ∗
                          MallocngHeapInv vm vg pl physRem slotsRem st' ∗
                          Rpost p lenBv.toNat st' gPos idx aid offUnits physRem slotsRem) ∗ (X86.emp ∗ ctx))) ?_
                  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ idx)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ offUnits)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
                  exact X86.pure_sepConj_intro_left
                    ⟨hgPos, hidx, hPEq, hsl, hPNe0, aa_small_align_dvd hAlign hPMod16,
                     hPMod16, hPVa, hP64, hPhRem, hSlRem⟩
                    X86.Entails.rfl
                | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
              | _ => exact X86.pure_sepConj_elim_left False.elim
            · cases r0 with
              | int w _ => cases w <;> exact X86.pure_sepConj_elim_left False.elim
              | _ => exact X86.pure_sepConj_elim_left False.elim
        | w8 | w16 | w32 => dsimp only; exact X86.pure_sepConj_elim_left False.elim
      | _ => dsimp only; exact X86.pure_sepConj_elim_left False.elim
    | w8 | w16 | w32 => dsimp only; exact X86.pure_sepConj_elim_left False.elim
  | _ => dsimp only; exact X86.pure_sepConj_elim_left False.elim

end VerifiedLibraries.MallocngX86
