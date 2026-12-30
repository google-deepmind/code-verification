/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import LibsignalBinary.Proofs.Wire.BytesPromotableCow
import ProofLib.Arm64.V5
import GeneratedLean.VDec.WireV5BytesSharedVIsUniqueDecomp
import GeneratedLean.VDec.WireV5BytesSharedVDropDecomp
import GeneratedLean.VDec.WireV5BytesSharedVCloneDecomp
import GeneratedLean.VDec.WireV5BytesSharedVToMutDecomp
import GeneratedLean.VDec.WireV5BytesSharedVToVecDecomp

/-!
# `bytes_mut` Shared Vtable Function Proofs (`Wire.BytesSharedMut`)

Proves the 8 `bytes_mut::shared_v_*` contracts of `WireBytesContracts` (`LibsignalBinary`)
via ProofLib V5 (`wpProgCall` / `prog_enter` / `prog_steps_block` / `prog_ext_call!`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesSharedMut

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk AbiSpec
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit CodeAtomLoaded
)
open AtomSep.ObjLink (CodeAtom LinkPlacement TargetRef)
open AtomSep.ABI.V2 (
  FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs
)
open ProofLib.V4 (
  CallConv CallConvId CallConvTable SymId V4Fn V4CallSpec
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64AtomHints Arm64EnvCtx Arm64AtomCalleeDesc
  AtomLiveVeneersLoaded Arm64AbiLowerSoundTermNoTpidrWith
  aapcs64CallConv callConvToCallSig? checkArm64Atom fnUsesTlsBase
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  atomLiveVeneersLoaded_of_relocs arm64V4Arch
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee Arm64ProgLinked Arm64ExtSound
  aapcs64GprVals
  abiCallOk_of_midFn_ext abiCallOk_of_wpProgCall_gpr
  abiCallOk_of_wpProgCall_sret_first
  arm64ExtSound_empty arm64ExtSound_withCall
  arm64ProgLinked_empty arm64ProgLinked_add arm64ProgLinked_midFn_ext
  fnSpecAt_of_abiCallOk_gpr
)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (freePhysRefund)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec)
open LibsignalBinary.Generated.Wire (
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  sharedVIsUniqueSym sharedVDropSym sharedVCloneSym sharedVToMutSym sharedVToVecSym
  bytesMutSharedVtableSym ldadd8RelSym ldadd8RelaxSym
  WireBytesPlacement WireBytesLoadedCtx
  bytesMutOrigCapRepr bytesMutInlineData
  VecU8HeaderOwn BytesValOwn BytesMutValOwn BytesMutSharedHeaderOwn
  sharedVIsUniqueSpec sharedVDropDecSpec sharedVDropLastSpec
  sharedVCloneSpec sharedVToMutUniqueSpec sharedVToMutSharedSpec
  sharedVToVecUniqueSpec sharedVToVecSharedSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  max_malloc_req_lt_pow63 getLsbD_63_false_of_lt ptsToU64_to_uninit8
  add_sub_cancel_off add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  getLsbD_63_false_of_toNat_lt writeSlice_zero_readSlice_eq bv_sub_ofNat_eq
)
open GeneratedLean.VDec.WireV5BytesSharedVIsUniqueDecomp (
  bytesSharedVIsUnique_cc bytesSharedVIsUnique_ccTable
  bytesSharedVIsUnique_hints bytesSharedVIsUnique_l2
  bytesSharedVIsUnique_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesSharedVDropDecomp (
  bytesSharedVDrop_cc bytesSharedVDrop_ccTable
  bytesSharedVDrop_hints bytesSharedVDrop_l2
  bytesSharedVDrop_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesSharedVCloneDecomp (
  bytesSharedVClone_cc bytesSharedVClone_ccTable
  bytesSharedVClone_hints bytesSharedVClone_l1
)
open GeneratedLean.VDec.WireV5BytesSharedVToMutDecomp (
  bytesSharedVToMut_cc bytesSharedVToMut_ccTable
  bytesSharedVToMut_hints bytesSharedVToMut_l1
)
open GeneratedLean.VDec.WireV5BytesSharedVToVecDecomp (
  bytesSharedVToVec_cc bytesSharedVToVec_ccTable
  bytesSharedVToVec_hints bytesSharedVToVec_l1
)

/-! ## 1. 40-Byte `bytes_mut::Shared` Header Helpers & Private V5 Infrastructure -/

theorem shared_plus32_mod8 {sharedPtr : BitVec 64}
    (hal : sharedPtr.toNat % 8 = 0) (hbnd : sharedPtr.toNat + 40 ≤ 2 ^ 64) :
    (sharedPtr + 32#64).toNat % 8 = 0 := by
  have hlt : sharedPtr.toNat + 32 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt hlt]
  omega

theorem bytesMutSharedHeader_to_uninit40
    (addr vecCap vecPtr vecLen origRepr refCnt : BitVec 64) :
    BytesMutSharedHeaderOwn addr vecCap vecPtr vecLen origRepr refCnt ⊢
      |==> ptsToUninit addr 40 := by
  have h24_40 := ProofLib.V4.Tactics.bupd_reclaim_merge
    (ptsToU64_to_uninit8 (addr + 24#64) origRepr) (ptsToU64_to_uninit8 (addr + 32#64) refCnt)
    (by bv_omega) rfl
  have h16_40 := ProofLib.V4.Tactics.bupd_reclaim_merge
    (ptsToU64_to_uninit8 (addr + 16#64) vecLen) h24_40 (by bv_omega) rfl
  have h8_40 := ProofLib.V4.Tactics.bupd_reclaim_merge
    (ptsToU64_to_uninit8 (addr + 8#64) vecPtr) h16_40 (by bv_omega) rfl
  exact ProofLib.V4.Tactics.bupd_reclaim_merge
    (ptsToU64_to_uninit8 addr vecCap) h8_40 (by bv_omega) rfl

private theorem bv_and7_eq_zero_of_mod8 {x : BitVec 64} (h : x.toNat % 8 = 0) :
    (x &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

private theorem bv_and_sign_eq_zero_of_lsb63_false {x : BitVec 64} (h : x.getLsbD 63 = false) :
    (x &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · rw [h63, h]; rfl
  · have hb : (0x8000000000000000#64).getLsbD i = false := by
      have hdiv : 2 ^ 63 / 2 ^ i = 2 ^ (63 - i) := Nat.pow_div (by omega) (by decide)
      obtain ⟨k, hk⟩ : ∃ k, 63 - i = k + 1 := ⟨63 - i - 1, by omega⟩
      have heven : 2 ^ (63 - i) % 2 = 0 := by rw [hk, Nat.pow_succ]; omega
      show Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      simp [heven]
    rw [hb, Bool.and_false]

private theorem bvClz_go_eq {n : Nat} (v : BitVec n) :
    ∀ k, ProofLib.V4.bvClz.go v k = AsmCore.countLeadingZeros.loop v k
  | 0 => rfl
  | k + 1 => by
    simp only [ProofLib.V4.bvClz.go, AsmCore.countLeadingZeros.loop]
    split
    · rfl
    · exact bvClz_go_eq v k

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    ProofLib.V4.bvClz v = countLeadingZeros v := bvClz_go_eq v n

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((if (64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10))).ult 7#64 = true
      then 64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10))
      else 7#64) <<< 2)) = bytesMutInlineData 0#64 cap := by
  simp only [bytesMutInlineData, bytesMutOrigCapRepr, bvClz_eq_countLeadingZeros,
    BitVec.ult, BitVec.lt_def]
  have hsh : (0#64 <<< 5 : BitVec 64) = 0#64 := rfl
  rw [hsh, BitVec.add_zero]

private theorem ptsToUninit_split3 (base : BitVec 64) :
    ptsToUninit base 24 =
      ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8 := by
  have h1 := AtomSep.ptsToUninit_split base 8 16 (by decide)
  have h2 := AtomSep.ptsToUninit_split (base + 8#64) 8 8 (by decide)
  have ha : (base + 8#64) + 8#64 = base + 16#64 := by bv_omega
  rw [ha] at h2
  change ptsToUninit base (8 + 16) = _
  rw [h1, show (16 : Nat) = 8 + 8 from rfl, h2]

private theorem ptsToUninit_split4 (base : BitVec 64) :
    ptsToUninit base 32 =
      ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
      ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 := by
  have h1 := AtomSep.ptsToUninit_split base 24 8 (by decide)
  change ptsToUninit base (24 + 8) = _
  rw [h1, ptsToUninit_split3]
  simp only [AtomSep.sepConj_assoc]

private theorem ptsToUninit_split_16_8 (base : BitVec 64) :
    ptsToUninit base 24 = ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 8 :=
  AtomSep.ptsToUninit_split base 16 8 (by decide)

private theorem ptsToU128_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64]
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hiLt
    rw [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_append,
      ite_eq_left_iff.mpr (fun h => absurd hiLt h), BitVec.getLsbD_eq_getElem]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hiLt
    rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append,
      ite_eq_right_iff.mpr (fun h => by omega), Nat.add_sub_cancel_left, BitVec.getLsbD_eq_getElem]
  rw [hlo, hhi]

private theorem pull_ctx_pure {ctx : SepProp} {φ : Prop} {P Q : SepProp}
    (h : φ → (P ⊢ Q)) : (ctx ∗ ⌜φ⌝ ∗ P) ⊢ Q := by
  have h1 : (ctx ∗ ⌜φ⌝ ∗ P) ⊢ (emp ∗ ⌜φ⌝ ∗ P) :=
    AtomSep.sepConj_mono (AtomSep.IPM.IpmLogic.affine_elim ctx) Entails.rfl
  refine Entails.trans h1 ?_
  rw [AtomSep.emp_sepConj, AtomSep.sepConj_comm]
  exact @ProofLib.Core.V5.entails_unpack_pure_right SepProp AtomSep.IPM.instIpmLogicAtomSep P φ Q h

private theorem pull_post_pure {φ : Prop} {P F Q : SepProp}
    (h : φ → (P ∗ F ⊢ Q)) : ((⌜φ⌝ ∗ P) ∗ F) ⊢ Q := by
  rw [AtomSep.sepConj_assoc, AtomSep.sepConj_comm]
  exact @ProofLib.Core.V5.entails_unpack_pure_right SepProp AtomSep.IPM.instIpmLogicAtomSep (P ∗ F) φ Q h

private def markDeadHints (dead : List Nat) (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with blocks := h.blocks.zipIdx.map fun (b, i) =>
      if dead.contains i then { b with dead := true } else b }

private def markDeadFn (dead : List Nat) (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.zipIdx.map fun (b, i) =>
      if dead.contains i then { b with ops := [], term := .unreachable } else b }

private def raiseL2 (fn : V4Fn) : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased fn {}

private def extraAddrOf (pl : LinkPlacement) (hints : Arm64AtomHints) (s : SymId) : BitVec 64 :=
  match hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private theorem liveVeneers_of_allowed {ctx : SepProp}
    (atom : CodeAtom) (hints : Arm64AtomHints) (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
      allowed.contains r.offset) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  have hemp : emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
    apply atomLiveVeneersLoaded_of_relocs
    intro r hmem hkind hlive
    have hall := List.all_eq_true.mp hchk r hmem
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    have hbl : hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
      rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
      exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
    simp only [hk, hbl, Bool.not_true, Bool.false_or] at hall
    exact hnone r.offset (List.contains_iff_mem.mp hall)
  exact Entails.trans (AtomSep.IPM.IpmLogic.affine_elim ctx) hemp

private theorem veneers_of_allowed {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || allowed.contains r.offset) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hemp : emp ⊢ AtomVeneersLoaded atom pl := by
    apply atomVeneersLoaded_of_relocs
    intro r hmem hkind
    have hall := List.all_eq_true.mp hchk r hmem
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hk, Bool.not_true, Bool.false_or] at hall
    exact hnone r.offset (List.contains_iff_mem.mp hall)
  exact Entails.trans (AtomSep.IPM.IpmLogic.affine_elim ctx) hemp

/-! ### Private Callee Specs (`Arm64ExtCallee` / `V4CallSpec`) -/

private def ldadd8Pre (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [_, ptr] => ⌜ptr.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full old0
  | _ => ⌜False⌝

private def ldadd8Post (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [delta, ptr], [rv] =>
    ⌜rv = old0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full (old0 + delta)
  | _, _ => ⌜False⌝

private def mkLdaddCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag old0))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (ldadd8Pre lseAddr dqLse lseFlag old0) (ldadd8Post lseAddr dqLse lseFlag old0)
    (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [aarch64Ldadd8Spec, ldadd8Post, aapcs64GprVals]
      v5_ipm_unpack
      v5_ipm_frame)
    hOk hCc

private def deallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, _, _] =>
    ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def deallocPost (heap : Nat → Nat → SepProp) (req physAvail slotsAvail : Nat)
    (_xs _rs : List (BitVec 64)) : SepProp :=
  heap (physAvail + freePhysRefund req) slotsAvail

private def mkDeallocCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail freeStackNeed : Nat)
    (hOk : AbiCallOk onExit addr ctx
      (freeBlockBudgetSpec heap block ptr req physAvail slotsAvail freeStackNeed))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 0 addr
    (deallocPre heap block ptr req physAvail slotsAvail)
    (deallocPost heap req physAvail slotsAvail)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def mkShimCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx rustNoAllocShimSpec)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 0 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 0 0 addr
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def allocPre (heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [reqBv, alignBv] =>
    let req := reqBv.toNat
    let align := alignBv.toNat
    ⌜1 ≤ req ∧ req ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧ align ≤ req ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  | _ => ⌜False⌝

private def allocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [reqBv, _], [ptr] =>
    let req := reqBv.toNat
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost req)
  | _, _ => ⌜False⌝

private def mkAllocCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hOk : AbiCallOk onExit addr ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (allocPre heap physAvail slotsAvail) (allocPost heap block physAvail slotsAvail)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def memcpyPre (dqSrc : Dfrac) (bs : List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, n] =>
    ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dqSrc bs
  | _ => ⌜False⌝

private def memcpyPost (dqSrc : Dfrac) (bs : List (BitVec 8))
    (xs _rs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, _] => ptsTo dst .full bs ∗ ptsTo src dqSrc bs
  | _ => ⌜False⌝

private def mkMemcpyCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8))
    (hOk : AbiCallOk onExit addr ctx (memcpyUninitSpec dqSrc bs))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 addr
    (memcpyPre dqSrc bs) (memcpyPost dqSrc bs)
    (fun _ => Entails.rfl)
    (fun _ _ => by dsimp only [memcpyUninitSpec, memcpyPost, aapcs64GprVals]; v5_ipm_frame)
    hOk hCc

private def memmovePre (vecPtr : BitVec 64) (bufBs : List (BitVec 8)) (off : Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, n] =>
    ⌜dst = vecPtr + BitVec.ofNat 64 0 ∧ src = vecPtr + BitVec.ofNat 64 off ∧
      0 + n.toNat ≤ bufBs.length ∧ off + n.toNat ≤ bufBs.length ∧
      n.toNat < 2 ^ 63 ∧ vecPtr.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo vecPtr .full bufBs
  | _ => ⌜False⌝

private def memmovePost (vecPtr : BitVec 64) (bufBs : List (BitVec 8)) (off : Nat)
    (xs _rs : List (BitVec 64)) : SepProp :=
  match xs with
  | [_, _, n] =>
    ptsTo vecPtr .full (AtomSep.Pure.writeSlice bufBs 0 (AtomSep.Pure.readSlice bufBs off n.toNat))
  | _ => ⌜False⌝

private def mkMemmoveCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (vecPtr : BitVec 64) (bufBs : List (BitVec 8)) (off : Nat)
    (hOk : AbiCallOk onExit addr ctx (memmoveInBufSpec vecPtr bufBs 0 off))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 addr
    (memmovePre vecPtr bufBs off) (memmovePost vecPtr bufBs off)
    (fun _ => Entails.rfl)
    (fun _ _ => by dsimp only [memmoveInBufSpec, memmovePost, aapcs64GprVals]; v5_ipm_frame)
    hOk hCc

private theorem lowerSoundWith_dead_l2 {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {l1 : V4Fn} {envCtx : Arm64EnvCtx}
    {maxCalleeStack : Nat} {calleeStack : Arm64AtomCalleeDesc → Nat}
    (hcc : ccTable.lookup l1.cc = some cc)
    (hPres : ∀ l ∈ ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase l1 = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints l1 = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)))
    (hData : ∀ d ∈ hints.dataRefs,
        envCtx.symAddr d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
      intro _ h; cases h)
    (hSyms : ∀ d ∈ hints.syms,
        envCtx.symAddr d.sym = pl.resolveTarget d.target d.addend := by
      intro _ h; cases h)
    (hInd : hints.indCallees = [] := by decide)
    (hGot : hints.gotPairs = [] := by decide)
    (hTlsD : hints.tlsDescRefs = [] := by decide)
    (hNoLoc : ProofLib.Arm64.V4.frameChunksNoLocalAllocas hints.chunks = true := by decide)
    (hIndC : hints.indCalls = [] := by decide)
    (hGotR : hints.gotRefs = [] := by decide)
    (hTailA : hints.tailAllocCallees = [] := by decide)
    (hIndE : hints.indCalleesExt = [] := by decide)
    (hTailI : hints.tailAllocIndCallees = [] := by decide)
    (hJt : hints.jumpTablesExt = [] := by decide)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl l1 = true := by decide +kernel) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout hints.frameSize hints.chunks) (raiseL2 l1) := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    ccTable cc hints l1 envCtx maxCalleeStack calleeStack
    hcc hPres hNoTls hCode hVen hChk hStackLe hCalls
    hData
    (fun d => d.stackNeed)
    (by rw [hInd]; intro _ h; cases h)
    (by rw [hInd]; intro _ _ _ _ _ h; cases h)
    (by rw [hGot]; intro _ h; cases h)
    (by rw [hTlsD]; intro _ h; cases h)
    (Or.inl hNoLoc)
    (by rw [hIndC]; intro _ _ _ _ h; cases h)
    (by rw [hGotR]; intro _ h; cases h)
    hSyms
    (by rw [hTailA]; intro _ h; cases h)
    (by rw [hIndE]; intro _ h; cases h)
    hTailI
    (by rw [hJt]; intro _ h; cases h)
    (hNoStxr := hNoStxr)
  have hPers : arm64V4Arch.logic.Persistent emp := (inferInstance : SepPersistent emp)
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers (raiseL2 l1) l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp hPers l1 {}
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hEmp : ctx ⊢ emp := AtomSep.IPM.IpmLogic.affine_elim ctx
  exact ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (ProofLib.V4.L2.raiseFn_meta .erased l1 {}).2.2 hEmp hRef hL1

private theorem progArch_arm64_symAddr {P ext cfg onExit} (s : SymId) :
    (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit).symAddr ext s = ext.symAddr s := rfl

theorem shared_v_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr sharedVIsUniqueSym) ctx
      (sharedVIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  rw [hpl.sym_shared_v_is_unique]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom pl :=
    veneers_of_allowed _ pl [] (by decide +kernel) (fun _ h => by cases h)
  refine abiCallOk_of_midFn_ext (ccTable := bytesSharedVIsUnique_ccTable)
    (abPred := ProofLib.Arm64.V4.FrameChunksAbLayout
      bytesSharedVIsUnique_hints.frameSize bytesSharedVIsUnique_hints.chunks)
    10 0 1 1 bytesSharedVIsUnique_l2 [] 0
    (fun xs => match xs with
      | [x0] =>
        ⌜x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
          sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsToU64 dataPtr dqData sharedPtr ∗ ptsToU64 (sharedPtr + 32#64) dqRc refCnt
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ⌜r0 = (if refCnt == 1#64 then 1#64 else 0#64)⌝ ∗
        ptsToU64 dataPtr dqData sharedPtr ∗ ptsToU64 (sharedPtr + 32#64) dqRc refCnt
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_ ?_
  · intro envCtx _ _ _ _
    exact bytesSharedVIsUnique_lowerSoundWith onExit pl ctx envCtx hcode hven
  · intro xs hlen
    rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
    dsimp only []
    refine pull_ctx_pure fun ⟨hx0, hdal, hdbnd, hshal, hshbnd⟩ => ?_
    subst hx0
    have hal_and := bv_and7_eq_zero_of_mod8 hdal
    dsimp only [Arm64ExtCallee.progOf]
    refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
      (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
    prog_enter
    prog_pure_n 4
    simp only [hal_and]
    prog_steps_block
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    have hret : BitVec.zeroExtend 64 (if (refCnt != 1#64) = true then 0#32 else 1#32) =
        if (refCnt == 1#64) = true then 1#64 else 0#64 := by
      by_cases h1 : refCnt = 1#64
      · subst h1; decide
      · have hne : (refCnt == 1#64) = false := beq_eq_false_iff_ne.mpr h1
        have hne' : (refCnt != 1#64) = true := bne_iff_ne.mpr h1
        simp [hne, hne']
    rw [hret]
    v5_ipm_frame

theorem shared_v_drop_dec_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVDropSym) ctx
      (sharedVDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt) := by
  rw [hpl.sym_shared_v_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom pl :=
    veneers_of_allowed _ pl [0x1c, 0x3c, 0x54] (by decide +kernel) (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl
      · exact hpl.ven_shared_v_drop_ldadd
      · exact hpl.ven_shared_v_drop_dealloc1
      · exact hpl.ven_shared_v_drop_dealloc2)
  let cLd : Arm64ExtCallee onExit ctx bytesSharedVDrop_ccTable .sysv :=
    mkLdaddCallee 0 1 (pl.symAddr ldadd8RelSym) lseAddr dqLse lseFlag refCnt hldadd
  let extra := extraAddrOf pl bytesSharedVDrop_hints
  let abP := ProofLib.Arm64.V4.FrameChunksAbLayout
    bytesSharedVDrop_hints.frameSize bytesSharedVDrop_hints.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 bytesSharedVDrop_l2 abP)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id) [cLd] extra)
      (Arm64ExtCallee.stackOf 10 32 [cLd]) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := aapcs64CallConv 1 0 0 0 false)
      (by decide) (by simp [cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
      (by simp [cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine bytesSharedVDrop_lowerSoundWith onExit pl ctx envCtx 0
      (fun d => Arm64ExtCallee.stackOf 10 32 [cLd] d.sym) hcode hven
      (by intro d hd
          simp only [bytesSharedVDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, aarch64Ldadd8Spec]) ?_
    refine Arm64ExtCallee.lowerCallsBridge hEnvCalls ?_
    intro desc hmem
    simp only [bytesSharedVDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, ldadd8RelSym]⟩
    · exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, extra, extraAddrOf, bytesSharedVDrop_hints]⟩
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id) [cLd] extra).symAddr 10 =
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, sharedVDropDecSpec, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
    (fun xs => match xs with
      | [x0] =>
        ⌜x0 = sharedPtr ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
          refCnt ≠ 1#64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 32#64) .full refCnt
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 32#64) .full (refCnt - 1#64))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  dsimp only []
  refine pull_ctx_pure fun ⟨hx0, hshal, hshbnd, hrc_ne⟩ => ?_
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  dsimp only [Arm64ExtCallee.progOf]
  refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_enter
  prog_steps_block
  prog_ext_call! => rv
  refine pull_post_pure fun hrv => ?_
  subst hrv
  prog_steps_block
  prog_branch_true by simp [hrc_ne]
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
  rw [add_neg_one_eq_sub_one rv]
  v5_ipm_frame

theorem shared_v_drop_last_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr vecPtr vecLen origRepr : BitVec 64)
    (vecCap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64))
    (hdealloc1 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block vecPtr vecCap physAvail slotsAvail freeStackNeed))
    (hdealloc2 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 40
        (physAvail + freePhysRefund vecCap) slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr sharedVDropSym) ctx
      (sharedVDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr vecLen origRepr
        vecCap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_shared_v_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom pl :=
    veneers_of_allowed _ pl [0x1c, 0x3c, 0x54] (by decide +kernel) (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl
      · exact hpl.ven_shared_v_drop_ldadd
      · exact hpl.ven_shared_v_drop_dealloc1
      · exact hpl.ven_shared_v_drop_dealloc2)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 10 then pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id
    else if s = 0 then pl.symAddr ldadd8RelSym
    else if s = 1 then pl.symAddr rustDeallocSym
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s = 10 then 32 + freeStackNeed
    else if s = 1 then freeStackNeed
    else 0
  let ldV4 := mkV4GprSpec 1 2 1 (ldadd8Pre lseAddr dqLse lseFlag 1#64) (ldadd8Post lseAddr dqLse lseFlag 1#64)
  let d1V4 := mkV4GprSpec 2 3 0
    (deallocPre heap block vecPtr vecCap physAvail slotsAvail)
    (deallocPost heap vecCap physAvail slotsAvail)
  let d2V4 := mkV4GprSpec 2 3 0
    (deallocPre heap block sharedPtr 40 (physAvail + freePhysRefund vecCap) slotsAvail)
    (deallocPost heap 40 (physAvail + freePhysRefund vecCap) slotsAvail)
  let ext0 := Arm64EnvCtx.empty symAddr bytesSharedVDrop_ccTable
  let ext1 := ext0.withCall 0 1 ldV4
  let ext2 := ext1.withCall 1 2 d1V4
  let ext3 := ext2.withCall 1 2 d2V4
  have hLdFn : ctx ⊢ FnSpecAt onExit (pl.symAddr ldadd8RelSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv) ldV4) :=
    fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => by
      dsimp only [aarch64Ldadd8Spec, ldadd8Post, aapcs64GprVals]; v5_ipm_unpack; v5_ipm_frame) hldadd
  have hD1Fn : ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 0 freeStackNeed .sysv) d1V4) :=
    fnSpecAt_of_abiCallOk_gpr (Nat.le_refl freeStackNeed) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc1
  have hD2Fn : ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 0 freeStackNeed .sysv) d2V4) :=
    fnSpecAt_of_abiCallOk_gpr (Nat.le_refl freeStackNeed) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc2
  have hExt : Arm64ExtSound onExit ctx ext3 stackOf .sysv := by
    have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
      arm64ExtSound_withCall (cc := aapcs64CallConv 2 1 0 0 false)
        (arm64ExtSound_empty symAddr bytesSharedVDrop_ccTable stackOf)
        (by dsimp only [ext0, Arm64EnvCtx.empty]; decide)
        (by dsimp only [stackOf]; simp) hLdFn
    have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
      arm64ExtSound_withCall (cc := aapcs64CallConv 3 0 0 0 false)
        hExt1 (by rw [Arm64EnvCtx.withCall_callConvs]; dsimp only [ext0, Arm64EnvCtx.empty]; decide)
        (by dsimp only [stackOf]; simp) hD1Fn
    exact arm64ExtSound_withCall (cc := aapcs64CallConv 3 0 0 0 false)
      hExt2 (by rw [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCall_callConvs]; dsimp only [ext0, Arm64EnvCtx.empty]; decide)
      (by dsimp only [stackOf]; simp) hD2Fn
  let abP := ProofLib.Arm64.V4.FrameChunksAbLayout
    bytesSharedVDrop_hints.frameSize bytesSharedVDrop_hints.chunks
  let P := MidProg.empty.add 10 { fn := bytesSharedVDrop_l2, cc := 0, abPred := abP }
  have hLinked : Arm64ProgLinked onExit ctx P ext3 stackOf .sysv := by
    refine arm64ProgLinked_add (cc := aapcs64CallConv 1 0 0 0 false)
      (arm64ProgLinked_empty hExt)
      (by rw [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCall_callConvs]
          dsimp only [ext0, Arm64EnvCtx.empty]; decide) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine bytesSharedVDrop_lowerSoundWith onExit pl ctx envCtx freeStackNeed
      (fun d => stackOf d.sym) hcode hven
      (by intro d hd
          simp only [bytesSharedVDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> simp [stackOf]) ?_
    refine Arm64ExtCallee.lowerCallsBridge hEnvCalls ?_
    intro desc hmem
    simp only [bytesSharedVDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨rfl, rfl, by simp [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, symAddr, ldadd8RelSym]⟩
    · exact ⟨rfl, rfl, by simp [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, symAddr, rustDeallocSym]⟩
  have hEntryAddr : ext3.symAddr 10 =
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id := by
    simp [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, symAddr]
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked
    (by rw [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCall_callConvs]
        dsimp only [ext0, Arm64EnvCtx.empty]; decide)
    (by simp [stackOf, sharedVDropLastSpec])
    (fun xs => match xs with
      | [x0] =>
        ⌜x0 = sharedPtr ∧ sharedPtr ≠ 0#64 ∧
          sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
          vecPtr ≠ 0#64 ∧ 1 ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗
        BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64 ∗
        ptsToUninit vecPtr vecCap ∗ block vecPtr vecCap ∗ block sharedPtr 40 ∗
        heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsToU8 lseAddr dqLse lseFlag ∗
      heap (physAvail + freePhysRefund vecCap + freePhysRefund 40) slotsAvail)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  dsimp only [BytesMutSharedHeaderOwn]
  refine pull_ctx_pure fun ⟨hx0, hsh_nz, hshal, hshbnd, hvec_nz, hcap1, hcap64⟩ => ?_
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hal32_and := bv_and7_eq_zero_of_mod8 hal32
  have hcap_ne : BitVec.ofNat 64 vecCap ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64] at this; simp at this; omega
  have hLdCall : ext3.calls 0 1 ldV4 :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
  have hD1Call : ext3.calls 1 2 d1V4 :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
  have hD2Call : ext3.calls 1 2 d2V4 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _
  dsimp only [P]
  refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_enter
  prog_steps_block
  prog_ext_call! hLdCall => rv
  refine pull_post_pure fun hrv => ?_
  subst hrv
  prog_steps_block
  prog_enter
  prog_pure_n 4
  simp only [hal32_and]
  prog_steps_block
  prog_branch_false by simp [hcap_ne]
  prog_enter
  prog_steps_block
  prog_ext_call! hD1Call => _
  prog_steps_block
  refine ProofLib.Arm64.V5.wpProgTerm_tailCall_ext_gpr0_bupd (P := P) (ext := ext3)
    (xs := [x0, 40#64, 8#64]) (F := ptsToU8 lseAddr dqLse lseFlag)
    (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]) hD2Call rfl rfl ?_ ?_
  · have hHdr : BytesMutSharedHeaderOwn x0 (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr
        (1#64 + 0xffffffffffffffff#64) ⊢ |==> ptsToUninit x0 40 :=
      bytesMutSharedHeader_to_uninit40 x0 (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr _
    dsimp only [deallocPre]
    unfold BytesMutSharedHeaderOwn at hHdr
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ hHdr)
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel))))
  · dsimp only [deallocPost, ProofLib.Arm64.V4.Bridges.matchGprList]
    v5_ipm_frame

private def sharedVCloneDead : List Nat := [2]
private def sharedVCloneHints' : Arm64AtomHints := markDeadHints sharedVCloneDead bytesSharedVClone_hints
private def sharedVCloneL1' : V4Fn := markDeadFn sharedVCloneDead bytesSharedVClone_l1
private def sharedVCloneL2' : V4Fn := raiseL2 sharedVCloneL1'

private theorem sharedVClone_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom
      bytesSharedVClone_ccTable sharedVCloneHints' sharedVCloneL1' = true := by
  decide +kernel

private theorem sharedVClone_noTls' : fnUsesTlsBase sharedVCloneL1' = false := by
  decide +kernel

private theorem sharedVClone_liveVen {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom
      sharedVCloneHints' pl :=
  liveVeneers_of_allowed _ _ pl [0x28] (by decide +kernel) (by
    intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    subst hoff; exact hpl.ven_shared_v_clone_ldadd)

theorem shared_v_clone_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVCloneSym) ctx
      (sharedVCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
        refCnt dqData) := by
  rw [hpl.sym_shared_v_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cLd : Arm64ExtCallee onExit ctx bytesSharedVClone_ccTable .sysv :=
    mkLdaddCallee 0 1 (pl.symAddr ldadd8RelaxSym) lseAddr dqLse lseFlag refCnt hldadd
  let extra := extraAddrOf pl sharedVCloneHints'
  let abP := ProofLib.Arm64.V4.FrameChunksAbLayout
    sharedVCloneHints'.frameSize sharedVCloneHints'.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 sharedVCloneL2' abP)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id) [cLd] extra)
      (Arm64ExtCallee.stackOf 10 48 [cLd]) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := bytesSharedVClone_cc)
      (by decide) (by simp [cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
      (by simp [cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSoundWith_dead_l2 (l1 := sharedVCloneL1') (hints := sharedVCloneHints')
      (maxCalleeStack := 0) (calleeStack := fun d => Arm64ExtCallee.stackOf 10 48 [cLd] d.sym)
      (by decide) (fun _ h => h) sharedVClone_noTls' hcode (sharedVClone_liveVen hpl)
      sharedVClone_ok'
      (by intro d hd
          simp only [sharedVCloneHints', markDeadHints, bytesSharedVClone_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, aarch64Ldadd8Spec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro desc hmem
        simp only [sharedVCloneHints', markDeadHints, bytesSharedVClone_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, ldadd8RelaxSym]⟩
        · exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, extra, extraAddrOf, sharedVCloneHints', markDeadHints, bytesSharedVClone_hints]⟩))
      (hSyms := by
        intro d hd
        simp only [sharedVCloneHints', markDeadHints, bytesSharedVClone_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        rw [hSym]
        simp [Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk,
          extra, extraAddrOf, sharedVCloneHints', markDeadHints, bytesSharedVClone_hints])
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id) [cLd] extra).symAddr 10 =
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := bytesSharedVClone_cc) (nArgs := 3)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, sharedVCloneSpec, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
    (fun s0 xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = dataPtr ∧ x1 = ptr ∧ x2 = len ∧ s0 = sretPtr ∧
          dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
          sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
          refCnt.toNat < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr dqData sharedPtr ∗
        ptsToU64 (sharedPtr + 32#64) .full refCnt ∗ ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr dqData sharedPtr ∗
      ptsToU64 (sharedPtr + 32#64) .full (refCnt + 1#64) ∗
      BytesValOwn sretPtr (pl.symAddr bytesMutSharedVtableSym) ptr len sharedPtr)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (by simp [Arm64ExtCallee.stackOf, cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]; rfl)
  intro s0 xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [BytesValOwn]
  refine pull_ctx_pure fun ⟨hx0, hx1, hx2, hs0, hdbnd, hshal, hshbnd, href63, hsret32⟩ => ?_
  subst hx0 hx1 hx2 hs0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have href_b63 := getLsbD_63_false_of_toNat_lt href63
  have href_sign := bv_and_sign_eq_zero_of_lsb63_false href_b63
  rw [ptsToUninit_split4 s0]
  dsimp only [Arm64ExtCallee.progOf]
  refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_enter
  prog_steps_block
  prog_ext_call! => rv
  refine pull_post_pure fun hrv => ?_
  subst hrv
  prog_steps_block
  prog_branch_false by simp [href_sign]
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE,
    ProofLib.V4.Val.as64, ptsToU64]
  have hVt :
      (ProofLib.Core.V5.progArch arm64V4Arch .erased
        (MidProg.empty.add 10 { fn := sharedVCloneL2', cc := 0, abPred := abP })
        (Arm64ExtCallee.envCtxOf 10
          (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id) [cLd] extra)
        { } (fun o _ => onExit o)).symAddr
        (Arm64ExtCallee.envCtxOf 10
          (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id) [cLd] extra) 1 =
      pl.symAddr bytesMutSharedVtableSym := by
    change (Arm64ExtCallee.envCtxOf 10
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id) [cLd] extra).symAddr 1 = _
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cLd, mkLdaddCallee,
      Arm64ExtCallee.ofAbiCallOk, extra, extraAddrOf, sharedVCloneHints', markDeadHints,
      bytesSharedVClone_hints, bytesMutSharedVtableSym]
  rw [hVt]
  v5_ipm_frame

/-! ## 3. `shared_v_to_mut` (Unique In-Place & Shared Copy-on-Write) -/

private def sharedVToMutDead : List Nat := [2, 8, 9, 10, 11, 14, 15]
private def sharedVToMutHints' : Arm64AtomHints := markDeadHints sharedVToMutDead bytesSharedVToMut_hints
private def sharedVToMutL1' : V4Fn := markDeadFn sharedVToMutDead bytesSharedVToMut_l1
private def sharedVToMutL2' : V4Fn := raiseL2 sharedVToMutL1'

private theorem sharedVToMut_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom
      bytesSharedVToMut_ccTable sharedVToMutHints' sharedVToMutL1' = true := by
  decide +kernel

private theorem sharedVToMut_noTls' : fnUsesTlsBase sharedVToMutL1' = false := by
  decide +kernel

private theorem sharedVToMut_liveVen {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom
      sharedVToMutHints' pl :=
  liveVeneers_of_allowed _ _ pl [0x58, 0x68, 0x7c, 0x90] (by decide +kernel) (by
    intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl
    · exact hpl.ven_shared_v_to_mut_shim
    · exact hpl.ven_shared_v_to_mut_alloc
    · exact hpl.ven_shared_v_to_mut_memcpy
    · exact hpl.ven_shared_v_to_mut_ldadd1)

theorem shared_v_to_mut_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64)
    (off len vecCap : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr sharedVToMutSym) ctx
      (sharedVToMutUniqueSpec sharedPtr vecPtr ptr vecLen origRepr sretPtr off len vecCap) := by
  rw [hpl.sym_shared_v_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let extra := extraAddrOf pl sharedVToMutHints'
  let abP := ProofLib.Arm64.V4.FrameChunksAbLayout
    sharedVToMutHints'.frameSize sharedVToMutHints'.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 sharedVToMutL2' abP)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id)
        ([] : List (Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv)) extra)
      (Arm64ExtCallee.stackOf 10 64
        ([] : List (Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv))) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := bytesSharedVToMut_cc)
      (by decide) (by simp) (by simp) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSoundWith_dead_l2 (l1 := sharedVToMutL1') (hints := sharedVToMutHints')
      (maxCalleeStack := 0)
      (calleeStack := fun d => Arm64ExtCallee.stackOf 10 64
        ([] : List (Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv)) d.sym)
      (by decide) (fun _ h => h) sharedVToMut_noTls' hcode (sharedVToMut_liveVen hpl)
      sharedVToMut_ok'
      (by intro d hd
          simp only [sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro desc hmem
        simp only [sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, extra, extraAddrOf, sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints]⟩))
      (hSyms := by
        intro d hd
        simp only [sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; rw [hSym]
        simp [Arm64ExtCallee.symAddrOf, extra, extraAddrOf, sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints])
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id)
        ([] : List (Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv)) extra).symAddr 10 =
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf]
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := bytesSharedVToMut_cc) (nArgs := 3)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, sharedVToMutUniqueSpec])
    (fun s0 xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = sharedPtr ∧ x1 = ptr ∧ x2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
          sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
          ptr = vecPtr + BitVec.ofNat 64 off ∧ off ≤ vecCap ∧
          vecPtr.toNat + vecCap ≤ 2 ^ 64 ∧ vecCap < 2 ^ 64 ∧
          sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64 ∗
        ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ =>
      BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64 ∗
      BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (vecCap - off)) sharedPtr)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (by simp [Arm64ExtCallee.stackOf]; rfl)
  intro s0 xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [BytesMutSharedHeaderOwn, BytesMutValOwn]
  refine pull_ctx_pure fun ⟨hx0, hx1, hx2, hs0, hshal, hshbnd, hptr, hoff_le, hvec_bnd, hcap64, hsret32⟩ => ?_
  subst hx0 hx1 hx2 hs0 hptr
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hal32_and := bv_and7_eq_zero_of_mod8 hal32
  have hge : BitVec.ule (BitVec.ofNat 64 off) (BitVec.ofNat 64 vecCap) = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hcap64, decide_eq_true_eq]
    exact hoff_le
  rw [ptsToUninit_split4 s0]
  dsimp only [Arm64ExtCallee.progOf]
  refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_enter
  prog_pure_n 10
  simp only [hal32_and]
  prog_steps_block
  prog_enter
  prog_steps_block
  prog_branch_true by rw [add_sub_cancel_off vecPtr off]; exact hge
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE,
    ProofLib.V4.Val.as64, ptsToU64]
  rw [add_sub_cancel_off vecPtr off, bv_sub_ofNat_eq hoff_le hcap64]
  v5_ipm_frame

theorem shared_v_to_mut_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVToMutSym) ctx
      (sharedVToMutSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_shared_v_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cShim : Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv :=
    mkShimCallee 2 2 (pl.symAddr rustNoAllocShimSym) hshim
  let cAlloc : Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv :=
    mkAllocCallee 3 3 (pl.symAddr rustAllocSym) heap block physAvail slotsAvail allocStackNeed halloc
  let cMemcpy : Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv :=
    mkMemcpyCallee 4 4 (pl.symAddr "memcpy") dqSrc bs hmemcpy
  let cLd : Arm64ExtCallee onExit ctx bytesSharedVToMut_ccTable .sysv :=
    mkLdaddCallee 5 3 (pl.symAddr ldadd8RelSym) lseAddr dqLse lseFlag refCnt hldadd
  let cs := [cShim, cAlloc, cMemcpy, cLd]
  let extra := extraAddrOf pl sharedVToMutHints'
  let abP := ProofLib.Arm64.V4.FrameChunksAbLayout
    sharedVToMutHints'.frameSize sharedVToMutHints'.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 sharedVToMutL2' abP)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id) cs extra)
      (Arm64ExtCallee.stackOf 10 (64 + allocStackNeed) cs) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := bytesSharedVToMut_cc)
      (by decide)
      (by simp [cs, cShim, cAlloc, cMemcpy, cLd, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
      (by simp [cs, cShim, cAlloc, cMemcpy, cLd, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSoundWith_dead_l2 (l1 := sharedVToMutL1') (hints := sharedVToMutHints')
      (maxCalleeStack := allocStackNeed)
      (calleeStack := fun d => Arm64ExtCallee.stackOf 10 (64 + allocStackNeed) cs d.sym)
      (by decide) (fun _ h => h) sharedVToMut_noTls' hcode (sharedVToMut_liveVen hpl)
      sharedVToMut_ok'
      (by intro d hd
          simp only [sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cs, cShim, cAlloc, cMemcpy, cLd,
              mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk,
              rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec, aarch64Ldadd8Spec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro desc hmem
        simp only [sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cs, cShim, cAlloc, cMemcpy, cLd,
              mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk,
              rustNoAllocShimSym, rustAllocSym, ldadd8RelSym,
              extra, extraAddrOf, sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints]⟩))
      (hSyms := by
        intro d hd
        simp only [sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; rw [hSym]
        simp [Arm64ExtCallee.symAddrOf, cs, cShim, cAlloc, cMemcpy, cLd,
          mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk,
          extra, extraAddrOf, sharedVToMutHints', markDeadHints, bytesSharedVToMut_hints])
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id) cs extra).symAddr 10 =
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cs, cShim, cAlloc, cMemcpy, cLd,
      mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := bytesSharedVToMut_cc) (nArgs := 3)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, sharedVToMutSharedSpec, cs, cShim, cAlloc, cMemcpy, cLd,
      mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
    (fun s0 xs => match xs with
      | [x0, x1, x2] =>
        let n := bs.length
        ⌜x0 = sharedPtr ∧ x1 = ptr ∧ x2 = BitVec.ofNat 64 n ∧ s0 = sretPtr ∧
          sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
          1 ≤ n ∧ n ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
          ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
          VerifiedLibraries.Mallocng.Pure.mallocPhysCost n ≤ physAvail ∧
          VerifiedLibraries.Mallocng.Pure.mallocSlotsCost n ≤ slotsAvail⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 32#64) .full refCnt ∗
        ptsTo ptr dqSrc bs ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      let n := bs.length
      let nBv := BitVec.ofNat 64 n
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 32#64) .full (refCnt - 1#64) ∗
        ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗
        BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗
        heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost n)
          (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost n))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (by simp [Arm64ExtCallee.stackOf, cs, cShim, cAlloc, cMemcpy, cLd,
      mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk]; rfl)
  intro s0 xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [BytesMutValOwn]
  refine pull_ctx_pure fun ⟨hx0, hx1, hx2, hs0, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret32, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2 hs0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hal32_and := bv_and7_eq_zero_of_mod8 hal32
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_sign := bv_and_sign_eq_zero_of_lsb63_false hn_b63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_ne : BitVec.ofNat 64 bs.length ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hn_toNat, BitVec.toNat_ofNat] at this; omega
  have hAllocPre : 1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
      (BitVec.ofNat 64 bs.length).toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
    rw [hn_toNat]; exact ⟨hn1, hnMax, by decide, by simpa using hn1, hphys, hslots⟩
  rw [ptsToUninit_split4 s0]
  dsimp only [Arm64ExtCallee.progOf]
  refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_enter
  prog_pure_n 10
  simp only [hal32_and]
  prog_steps_block
  prog_branch_true by simp [hrc_ne]
  prog_enter
  prog_steps_block
  prog_branch_false by simp [hn_sign]
  prog_enter
  prog_steps_block
  prog_branch_false by simp [hn_ne]
  prog_enter
  prog_ext_call! => _
  prog_steps_block
  prog_ext_call! => newPtr
  refine pull_post_pure fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
  have hMemcpyPre : bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
      newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
      x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
    rw [hn_toNat]; exact ⟨rfl, by rw [hn_toNat] at hnew_64; exact hnew_64, hsrc_bnd⟩
  prog_steps_block
  prog_branch_false by simp [hnew_nz]
  prog_enter
  prog_steps_block
  prog_ext_call! => _mc
  prog_steps_block
  prog_ext_call! => rv
  refine pull_post_pure fun hrv => ?_
  subst hrv
  prog_steps_block
  prog_branch_false by simp [hrc_ne]
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE,
    ProofLib.V4.Val.as64, ptsToU64]
  rw [hn_toNat] at hnew_va hnew_64 ⊢
  rw [add_neg_one_eq_sub_one rv, inline_data_zero_off_eq (BitVec.ofNat 64 bs.length)]
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
  v5_ipm_frame

/-! ## 4. `shared_v_to_vec` (Unique `mem::take` + `memmove` & Shared Copy-on-Write) -/

private def sharedVToVecDead : List Nat := [3, 10, 11, 12, 13, 15, 16]
private def sharedVToVecHints' : Arm64AtomHints := markDeadHints sharedVToVecDead bytesSharedVToVec_hints
private def sharedVToVecL1' : V4Fn := markDeadFn sharedVToVecDead bytesSharedVToVec_l1
private def sharedVToVecL2' : V4Fn := raiseL2 sharedVToVecL1'

private theorem sharedVToVec_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom
      bytesSharedVToVec_ccTable sharedVToVecHints' sharedVToVecL1' = true := by
  decide +kernel

private theorem sharedVToVec_noTls' : fnUsesTlsBase sharedVToVecL1' = false := by
  decide +kernel

private theorem sharedVToVec_liveVen {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom
      sharedVToVecHints' pl :=
  liveVeneers_of_allowed _ _ pl [0x58, 0x8c, 0x9c, 0xc0, 0xd0, 0xe4, 0xf8] (by decide +kernel) (by
    intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpl.ven_shared_v_to_vec_ldadd1
    · exact hpl.ven_shared_v_to_vec_dealloc2
    · exact hpl.ven_shared_v_to_vec_memmove
    · exact hpl.ven_shared_v_to_vec_shim
    · exact hpl.ven_shared_v_to_vec_alloc
    · exact hpl.ven_shared_v_to_vec_memcpy
    · exact hpl.ven_shared_v_to_vec_ldadd2)

theorem shared_v_to_vec_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 40 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec vecPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr sharedVToVecSym) ctx
      (sharedVToVecUniqueSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr ptr vecLen
        origRepr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_shared_v_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cLd : Arm64ExtCallee onExit ctx bytesSharedVToVec_ccTable .sysv :=
    mkLdaddCallee 0 1 (pl.symAddr ldadd8RelSym) lseAddr dqLse lseFlag 1#64 hldadd
  let cDealloc : Arm64ExtCallee onExit ctx bytesSharedVToVec_ccTable .sysv :=
    mkDeallocCallee 1 2 (pl.symAddr rustDeallocSym) heap block sharedPtr 40 physAvail slotsAvail freeStackNeed hdealloc
  let cMemmove : Arm64ExtCallee onExit ctx bytesSharedVToVec_ccTable .sysv :=
    mkMemmoveCallee 2 3 (pl.symAddr "memmove") vecPtr bufBs off hmemmove
  let cs := [cLd, cDealloc, cMemmove]
  let extra := extraAddrOf pl sharedVToVecHints'
  let abP := ProofLib.Arm64.V4.FrameChunksAbLayout
    sharedVToVecHints'.frameSize sharedVToVecHints'.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 sharedVToVecL2' abP)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id) cs extra)
      (Arm64ExtCallee.stackOf 10 (64 + freeStackNeed) cs) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := bytesSharedVToVec_cc)
      (by decide)
      (by simp [cs, cLd, cDealloc, cMemmove, mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk])
      (by simp [cs, cLd, cDealloc, cMemmove, mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk]) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSoundWith_dead_l2 (l1 := sharedVToVecL1') (hints := sharedVToVecHints')
      (maxCalleeStack := freeStackNeed)
      (calleeStack := fun d => Arm64ExtCallee.stackOf 10 (64 + freeStackNeed) cs d.sym)
      (by decide) (fun _ h => h) sharedVToVec_noTls' hcode (sharedVToVec_liveVen hpl)
      sharedVToVec_ok'
      (by intro d hd
          simp only [sharedVToVecHints', markDeadHints, bytesSharedVToVec_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cs, cLd, cDealloc, cMemmove,
              mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk,
              aarch64Ldadd8Spec, freeBlockBudgetSpec, memmoveInBufSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro desc hmem
        simp only [sharedVToVecHints', markDeadHints, bytesSharedVToVec_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cs, cLd, cDealloc, cMemmove,
              mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk,
              ldadd8RelSym, rustDeallocSym,
              extra, extraAddrOf, sharedVToVecHints', markDeadHints, bytesSharedVToVec_hints]⟩))
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id) cs extra).symAddr 10 =
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cs, cLd, cDealloc, cMemmove,
      mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk]
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := bytesSharedVToVec_cc) (nArgs := 3)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, sharedVToVecUniqueSpec, cs, cLd, cDealloc, cMemmove,
      mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk])
    (fun s0 xs => match xs with
      | [x0, x1, x2] =>
        let cap := bufBs.length
        ⌜x0 = sharedPtr ∧ x1 = ptr ∧ x2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
          sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
          ptr = vecPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
          vecPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗
        BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 cap) vecPtr vecLen origRepr 1#64 ∗
        block sharedPtr 40 ∗ ptsTo vecPtr .full bufBs ∗ ptsToUninit sretPtr 24 ∗
        heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      let cap := bufBs.length
      let moved := (bufBs.drop off).take len ++ bufBs.drop len
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsTo vecPtr .full moved ∗
      VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) vecPtr (BitVec.ofNat 64 len) ∗
      heap (physAvail + freePhysRefund 40) slotsAvail)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (by simp [Arm64ExtCallee.stackOf, cs, cLd, cDealloc, cMemmove,
      mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk]; rfl)
  intro s0 xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [BytesMutSharedHeaderOwn, VecU8HeaderOwn]
  refine pull_ctx_pure fun ⟨hx0, hx1, hx2, hs0, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hvec_bnd, hsret24⟩ => ?_
  subst hx0 hx1 hx2 hs0 hptr
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hal32_and := bv_and7_eq_zero_of_mod8 hal32
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMvPre : vecPtr = vecPtr + BitVec.ofNat 64 0 ∧
      vecPtr + BitVec.ofNat 64 off = vecPtr + BitVec.ofNat 64 off ∧
      0 + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
      off + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
      (BitVec.ofNat 64 len).toNat < 2 ^ 63 ∧
      vecPtr.toNat + bufBs.length ≤ 2 ^ 64 := by
    rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, hle, by omega, hvec_bnd⟩
  rw [ptsToUninit_split_16_8 s0]
  rw [← AtomSep.sepConj_assoc (ptsToU64 x0 .full (BitVec.ofNat 64 bufBs.length)),
    ← ptsToU128_pair64 x0 .full (BitVec.ofNat 64 bufBs.length) vecPtr]
  dsimp only [Arm64ExtCallee.progOf]
  refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_enter
  prog_pure_n 10
  simp only [hal32_and]
  prog_steps_block
  prog_enter
  prog_steps_block
  rw [ptsToU128_pair64 x0 .full (BitVec.ofNat 64 bufBs.length) vecPtr]
  prog_steps_block
  prog_ext_call! => rv
  refine pull_post_pure fun hrv => ?_
  subst hrv
  prog_steps_block
  prog_enter
  prog_pure_n 4
  simp only [hal32_and]
  prog_steps_block
  prog_branch_true by decide
  prog_enter
  prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
    (P := MidProg.empty.add 10 { fn := sharedVToVecL2', cc := 0, abPred := abP })
    (ext := Arm64ExtCallee.envCtxOf 10
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id) cs extra)
    (preFn := deallocPre heap block x0 40 physAvail slotsAvail)
    (postFn := deallocPost heap 40 physAvail slotsAvail)
    (xs := [x0, 40#64, 8#64])
    (F := ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU128 s0 .full (vecPtr ++ BitVec.ofNat 64 bufBs.length) ∗
      ptsToU64 (s0 + 16#64) .full vecLen ∗ ptsTo vecPtr .full bufBs)
    (by simp [MidProg.lookup_add_ne, MidProg.lookup_empty])
    (by simp [Arm64ExtCallee.envCtxOf, cs, cLd, cDealloc, cMemmove,
      mkLdaddCallee, mkDeallocCallee, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk])
    rfl rfl ?_ ?_
  · have hHdr : BytesMutSharedHeaderOwn x0 0#64 1#64 0#64 origRepr
        (1#64 + 0xffffffffffffffff#64) ⊢ |==> ptsToUninit x0 40 :=
      bytesMutSharedHeader_to_uninit40 x0 0#64 1#64 0#64 origRepr _
    dsimp only [deallocPre, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    unfold BytesMutSharedHeaderOwn at hHdr
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ hHdr)
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel))))
  · dsimp only [deallocPost]
    rw [ptsToU128_pair64 s0 .full (BitVec.ofNat 64 bufBs.length) vecPtr]
    prog_steps_block
    prog_ext_call! => _mv
    prog_steps_block
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE,
      ProofLib.V4.Val.as64, ptsToU64]
    rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len hle]
    v5_ipm_frame

theorem shared_v_to_vec_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVToVecSym) ctx
      (sharedVToVecSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_shared_v_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cLd : Arm64ExtCallee onExit ctx bytesSharedVToVec_ccTable .sysv :=
    mkLdaddCallee 0 1 (pl.symAddr ldadd8RelSym) lseAddr dqLse lseFlag refCnt hldadd
  let cShim : Arm64ExtCallee onExit ctx bytesSharedVToVec_ccTable .sysv :=
    mkShimCallee 3 4 (pl.symAddr rustNoAllocShimSym) hshim
  let cAlloc : Arm64ExtCallee onExit ctx bytesSharedVToVec_ccTable .sysv :=
    mkAllocCallee 4 1 (pl.symAddr rustAllocSym) heap block physAvail slotsAvail allocStackNeed halloc
  let cMemcpy : Arm64ExtCallee onExit ctx bytesSharedVToVec_ccTable .sysv :=
    mkMemcpyCallee 5 3 (pl.symAddr "memcpy") dqSrc bs hmemcpy
  let cs := [cLd, cShim, cAlloc, cMemcpy]
  let extra := extraAddrOf pl sharedVToVecHints'
  let abP := ProofLib.Arm64.V4.FrameChunksAbLayout
    sharedVToVecHints'.frameSize sharedVToVecHints'.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 sharedVToVecL2' abP)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id) cs extra)
      (Arm64ExtCallee.stackOf 10 (64 + allocStackNeed) cs) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := bytesSharedVToVec_cc)
      (by decide)
      (by simp [cs, cLd, cShim, cAlloc, cMemcpy, mkLdaddCallee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk])
      (by simp [cs, cLd, cShim, cAlloc, cMemcpy, mkLdaddCallee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk]) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSoundWith_dead_l2 (l1 := sharedVToVecL1') (hints := sharedVToVecHints')
      (maxCalleeStack := allocStackNeed)
      (calleeStack := fun d => Arm64ExtCallee.stackOf 10 (64 + allocStackNeed) cs d.sym)
      (by decide) (fun _ h => h) sharedVToVec_noTls' hcode (sharedVToVec_liveVen hpl)
      sharedVToVec_ok'
      (by intro d hd
          simp only [sharedVToVecHints', markDeadHints, bytesSharedVToVec_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, cs, cLd, cShim, cAlloc, cMemcpy,
              mkLdaddCallee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk,
              aarch64Ldadd8Spec, rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro desc hmem
        simp only [sharedVToVecHints', markDeadHints, bytesSharedVToVec_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, cs, cLd, cShim, cAlloc, cMemcpy,
              mkLdaddCallee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk,
              ldadd8RelSym, rustNoAllocShimSym, rustAllocSym,
              extra, extraAddrOf, sharedVToVecHints', markDeadHints, bytesSharedVToVec_hints]⟩))
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id) cs extra).symAddr 10 =
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cs, cLd, cShim, cAlloc, cMemcpy,
      mkLdaddCallee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk]
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := bytesSharedVToVec_cc) (nArgs := 3)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, sharedVToVecSharedSpec, cs, cLd, cShim, cAlloc, cMemcpy,
      mkLdaddCallee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk])
    (fun s0 xs => match xs with
      | [x0, x1, x2] =>
        let n := bs.length
        ⌜x0 = sharedPtr ∧ x1 = ptr ∧ x2 = BitVec.ofNat 64 n ∧ s0 = sretPtr ∧
          sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
          1 ≤ n ∧ n ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
          ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          VerifiedLibraries.Mallocng.Pure.mallocPhysCost n ≤ physAvail ∧
          VerifiedLibraries.Mallocng.Pure.mallocSlotsCost n ≤ slotsAvail⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 32#64) .full refCnt ∗
        ptsTo ptr dqSrc bs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      let n := bs.length
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 32#64) .full (refCnt - 1#64) ∗
        ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗
        VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗
        heap (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost n)
          (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost n))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (by simp [Arm64ExtCallee.stackOf, cs, cLd, cShim, cAlloc, cMemcpy,
      mkLdaddCallee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk]; rfl)
  intro s0 xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [VecU8HeaderOwn]
  refine pull_ctx_pure fun ⟨hx0, hx1, hx2, hs0, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret24, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2 hs0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hal32_and := bv_and7_eq_zero_of_mod8 hal32
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_sign := bv_and_sign_eq_zero_of_lsb63_false hn_b63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_ne : BitVec.ofNat 64 bs.length ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hn_toNat, BitVec.toNat_ofNat] at this; omega
  have hAllocPre : 1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
      (BitVec.ofNat 64 bs.length).toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
    rw [hn_toNat]; exact ⟨hn1, hnMax, by decide, by simpa using hn1, hphys, hslots⟩
  rw [ptsToUninit_split3 s0]
  dsimp only [Arm64ExtCallee.progOf]
  refine @ProofLib.Core.V5.wpProgCall_enter_noAllocas SepProp arm64V4Arch .erased _ _ _ _ _ _ _ _ _ _
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun _ _ => ?_
  prog_enter
  prog_pure_n 10
  simp only [hal32_and]
  prog_steps_block
  prog_branch_true by simp [hrc_ne]
  prog_enter
  prog_steps_block
  prog_branch_false by simp [hn_sign]
  prog_enter
  prog_steps_block
  prog_branch_false by simp [hn_ne]
  prog_enter
  prog_ext_call! => _
  prog_steps_block
  prog_ext_call! => newPtr
  refine pull_post_pure fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
  have hMemcpyPre : bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
      newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
      x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
    rw [hn_toNat]; exact ⟨rfl, by rw [hn_toNat] at hnew_64; exact hnew_64, hsrc_bnd⟩
  prog_steps_block
  prog_branch_false by simp [hnew_nz]
  prog_enter
  prog_steps_block
  prog_ext_call! => _mc
  prog_steps_block
  prog_ext_call! => rv
  refine pull_post_pure fun hrv => ?_
  subst hrv
  prog_steps_block
  prog_branch_true by simp [hrc_ne]
  prog_enter
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE,
    ProofLib.V4.Val.as64, ptsToU64]
  rw [hn_toNat] at hnew_va hnew_64 ⊢
  rw [add_neg_one_eq_sub_one rv]
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
  v5_ipm_frame

end LibsignalBinary.Proofs.Wire.BytesSharedMut
