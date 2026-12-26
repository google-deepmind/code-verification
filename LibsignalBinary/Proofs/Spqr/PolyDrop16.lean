/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DropStates1Decomp
import GeneratedLean.VDec.SpqrV5DropStates2Decomp
import GeneratedLean.VDec.SpqrV5DropStates3Decomp

/-!
# SPQR v1.6.0 16-Way Slice & `PolyEncoder` Drop Glues (`LibsignalBinary.Proofs.Spqr.PolyDrop16`)

Proves `0-sorry` `AbiCallOk` contracts via ProofLib V5 (`MidProg` + decompiled L2 CFGs) for:
1. `core::ptr::drop_in_place::<[Poly; 16]>` (`dropGluePoly16Atom`),
2. `core::ptr::drop_in_place::<[SortedSet<Pt>; 16]>` (`dropGlueSortedSet16Atom`),
3. `core::ptr::drop_in_place::<PolyEncoder>` (`dropGluePolyEncoderAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDrop16

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left pure_intro pure_elim
  ptsToUninit_add ptsToUninit_zero bupd_intro bupd_trans bupd_mono bupd_frame_r
)
open AtomSep.ABI.V2 (
  CallSig FnSpecAt AtomVeneersLoaded RegLoc fnSpecAt_of_abiCallOk_conseq atomVeneersLoaded_of_relocs
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded TargetRef)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (SortedSetPt PolyEncoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlDeallocNoRefundSpec
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes ptListLeBytes SpqrFlatVecOwn PolySliceOwn PointSliceOwn PolyEncoderOwn SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGluePolyEncoderAtom dropGlueSortedSet16Atom
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement SpqrDropCodeCtx dealloc_noRefund_of_mallocng FlatVecSliceOwn
  polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn sortedSetSliceOwn_eq_flatVecSliceOwn
  merge_slot_uninit pair_u32_pad4_to_uninit8
)
open ProofLib.V4 (
  V4Fn V4Block Op Val BlockId VarId SymId AllocaId CallConv CallConvId CallConvTable V4CallSpec
  wpFnTerm wpBlockTerm wpOps wpTerm envGet envGetList
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomHints Arm64AtomCalleeDesc
  Arm64AbiLowerSoundTermNoTpidr arm64V4Arch aapcs64CallConv callConvToCallSig?
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch wpProgCall wpProgCall_mono midAllocaRes midAllocaResAux)
open ProofLib.Arm64.V5 (
  abiCallOk_of_singleMidFn_noTpidr wpProgOps_call_ext_gpr0_bupd wpProgTerm_tailCall_ext_gpr0_bupd
)
open GeneratedLean.VDec.SpqrV5DropStates1Decomp (
  spqrDropStates1_ccTable spqrDropStates1_hints spqrDropStates1_l2 spqrDropStates1_lowerSoundWith
)
open GeneratedLean.VDec.SpqrV5DropStates2Decomp (
  spqrDropStates2_ccTable spqrDropStates2_hints spqrDropStates2_l2 spqrDropStates2_lowerSoundWith
)
open GeneratedLean.VDec.SpqrV5DropStates3Decomp (
  spqrDropStates3_ccTable spqrDropStates3_hints spqrDropStates3_l2 spqrDropStates3_lowerSoundWith
)

attribute [local simp] unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30

/-- Parametric AAPCS64 contract for 16-element `FlatVecSliceOwn` drop glues (`elemSize ∈ {2, 4}`). -/
@[expose] def dropGlueFlat16UnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
    FlatVecSliceOwn Block elemSize 2 basePtr bss ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit basePtr 384 ∗
    Heap physAvail slotsAvail

#derive_abi_frames dropGlueFlat16UnifiedSpec

attribute [local simp] dropGlueFlat16UnifiedSpec_frameX16 dropGlueFlat16UnifiedSpec_frameX30

/-- AAPCS64 contract for 16-element `FlatVecSliceOwn` drop glues (`elemSize ∈ {2, 4}`). -/
@[expose] def dropGlueFlat16Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
    FlatVecSliceOwn m.Block elemSize 2 basePtr bss ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit basePtr 384 ∗
    m.Heap physAvail slotsAvail

#derive_abi_frames dropGlueFlat16Spec

/-! ### Shared ProofLib V5 Helpers -/

private def freeAnyNoRefundSpec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := deallocSN
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ Block rb.x0 rb.x1.toNat ∗ Heap physAvail slotsAvail
  post := fun _ _ => Heap physAvail slotsAvail

private def deallocUnifiedV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 ≠ 0#64⌝ ∗ ptsToUninit (xs.getD 0 0#64) (xs.getD 1 0#64).toNat ∗
        Block (xs.getD 0 0#64) (xs.getD 1 0#64).toNat ∗ Heap physAvail slotsAvail)
    (fun _ _ => Heap physAvail slotsAvail)

private theorem dealloc_unified_v4_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail deallocSN : Nat)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block p req phys slots deallocSN)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 0 deallocSN .sysv)
        (deallocUnifiedV4Spec Heap Block physAvail slotsAvail)) := by
  have hAny : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec Heap Block physAvail slotsAvail deallocSN) := by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    have h := (hdealloc_ok rb.x0 rb.x1.toNat physAvail slotsAvail) rb deallocSN hsp (Nat.le_refl _)
    simp only [unifiedRdlDeallocNoRefundSpec] at h
    refine AtomSep.Reaches.mono_pre ?_ h
    simp only [freeAnyNoRefundSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun hne =>
        Entails.trans (by rw [emp_sepConj]; exact Entails.refl _)
          (sepConj_mono_left _ (pure_intro ⟨trivial, hne⟩)))))
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hAny
  · intro rb
    simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, deallocUnifiedV4Spec, mkV4GprSpec,
      freeAnyNoRefundSpec, CallSig.readArgs, CallSig.c, RegLoc.gprs]
    exact Entails.refl _
  · intro rb rb' _
    simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, deallocUnifiedV4Spec, mkV4GprSpec,
      freeAnyNoRefundSpec, CallSig.readArgs, CallSig.readRets, CallSig.c, RegLoc.gprs]
    exact Entails.refl _

private theorem ctx_entails_veneers {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs hno)

private theorem shl_cap_toNat {cap sh : Nat} (hsh : sh ≤ 2) (hreq : cap * 2 ^ sh < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< ((BitVec.ofNat 64 sh).toNat % 64)).toNat = cap * 2 ^ sh := by
  have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by rw [BitVec.toNat_ofNat]; omega
  rw [hsh_mod, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hcap : cap < 2 ^ 64 := by
    have : cap ≤ cap * 2 ^ sh := Nat.le_mul_of_pos_right cap Nat.one_le_two_pow; omega
  rw [Nat.mod_eq_of_lt hcap, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)

private theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap = 0#64 ↔ cap = 0 := by
  constructor
  · intro h; have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hnat; rwa [Nat.mod_eq_of_lt (by omega)] at hnat
  · rintro rfl; rfl

private theorem bupd_bind {P Q R : SepProp} (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) : P ⊢ |==> R := by
  have h2' := bupd_mono h2; rw [bupd_trans] at h2'; exact Entails.trans h1 h2'

private theorem bupd_step_l {P P' Q R : SepProp} (h1 : P ⊢ |==> P') (h2 : (P' ∗ Q) ⊢ |==> R) :
    (P ∗ Q) ⊢ |==> R :=
  bupd_bind (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)) h2

private theorem matchGprList_1_elim {P : List (BitVec 64) → SepProp} {Q : SepProp} {args : List Val}
    (h : ∀ bv : BitVec 64, args = [.int .w64 bv] → P [bv] ⊢ Q) : matchGprList 1 args P ⊢ Q := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons v vs =>
    cases v with
    | int w bv => cases w <;> cases vs <;> first | exact h bv rfl | exact pure_elim False.elim
    | _ => exact pure_elim False.elim

private theorem abiCallOk_single_ext_dropGlue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (fn : V4Fn) (hints : Arm64AtomHints) (ccTable : CallConvTable Arm64Loc)
    (calleeTarget : TargetRef) (calleeAddr : BitVec 64) (calleeArgs calleeSN totalSN : Nat)
    (calleeSpec : V4CallSpec SepProp) (preProp postProp : BitVec 64 → SepProp)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv calleeArgs 0 0 0 false))
    (hSig1 : callConvToCallSig? (aapcs64CallConv calleeArgs 0 0 0 false) calleeSN .sysv =
      some (CallSig.c calleeArgs 0 calleeSN .sysv))
    (hStackEq : hints.frameSize + calleeSN = totalSN)
    (hCallees : hints.callees =
      [{ sym := 0, ccId := 1, target := calleeTarget, stackNeed := 0, flavor := .sysv }])
    (hTargetAddr : pl.targetBase calleeTarget = calleeAddr)
    (hNotWeak : pl.isUndefWeakTarget calleeTarget = false)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (fun s => if s == 0 then calleeAddr else pl.atomAddr atom.id) →
      envCtx.callsInd = (fun _ _ _ => False) → envCtx.callConvs = ccTable →
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc calleeSN desc.flavor = some sig → envCtx.calls desc.sym desc.ccId sp →
        pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (hints.frameSize + calleeSN) .sysv fn)
    (hCalleeFn : ctx ⊢ FnSpecAt onExit calleeAddr
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c calleeArgs 0 calleeSN .sysv) calleeSpec))
    (hWp : ∀ (ext : Arm64EnvCtx) (cfg : Arm64CallCfg) (x0 : BitVec 64), ext.calls 0 1 calleeSpec →
      preProp x0 ⊢ wpProgCall arm64V4Arch .erased (MidProg.empty.add 1 { cc := 0, fn := fn }) ext cfg
        (fun o _ => onExit o) 1 0 [.int .w64 x0] (fun rets => ⌜rets = []⌝ ∗ postProp x0)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := totalSN, pre := fun rb => preProp rb.x0, post := fun rb _ => postProp rb.x0 } := by
  let ext : Arm64EnvCtx :=
    { symAddr := fun s => if s == 0 then calleeAddr else pl.atomAddr atom.id
      calls := fun s cId sp => s = 0 ∧ cId = 1 ∧ sp = calleeSpec
      callsInd := fun _ _ _ => False, callConvs := ccTable }
  let stackOf : SymId → Nat := fun s => if s == 0 then calleeSN else totalSN
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 1 0 (fun xs => preProp (xs.getD 0 0#64)) (fun xs _ => postProp (xs.getD 0 0#64))
  have hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) .sysv = some sig' →
      ctx ⊢ FnSpecAt onExit (ext.symAddr s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig' sp) := by
    intro s cId c sig' sp ⟨hs, hcId, hsp⟩ hLk hSg; subst hs; subst hcId; subst hsp
    change ccTable.lookup 1 = some c at hLk; rw [hCc1] at hLk; cases hLk
    change callConvToCallSig? _ calleeSN .sysv = some sig' at hSg; rw [hSig1] at hSg; cases hSg
    exact hCalleeFn
  have hLower' : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 1) .sysv fn := by
    intro envCtx hSym hInd hCc hCalls
    change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx _ totalSN .sysv fn
    rw [← hStackEq]
    refine hLower envCtx hSym hInd hCc fun desc calleeCc sig sp hMem hLk hSg hCall => ?_
    rw [hCallees, List.mem_singleton] at hMem; subst hMem
    refine ⟨hNotWeak, ?_⟩; rw [LinkPlacement.resolveTarget_zero, hTargetAddr]
    exact hCalls 0 1 calleeCc sig sp hLk hSg hCall
  have hOk := abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := stackOf)
    (sym := 1) (ccId := 0) (cc := aapcs64CallConv 1 0 0 0 false)
    (sig := CallSig.c 1 0 totalSN .sysv) (fn := fn) (spec := v4Spec) hExt hCc0 rfl hLower'
    (fun args => matchGprList_1_elim fun bv hEq => by
      subst hEq; simp only [v4Spec, mkV4GprSpec, List.getD_cons_zero]
      exact Entails.trans (hWp ext {} bv ⟨rfl, rfl, rfl⟩)
        (wpProgCall_mono arm64V4Arch .erased _ ext {} (fun o _ => onExit o) fun rets =>
          pure_sepConj_elim_left fun hrets => by subst hrets; simp only [matchGprList]; exact Entails.refl _))
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have h := hOk rb totalSN hsp (Nat.le_refl _); simp only [v4Spec, mkV4GprSpec] at h ⊢; exact h

/-! ### Parametric 33-Block Unrolled 16-Element FlatVec Slice Drop Proof -/

private def expectedEvenBlock (N i : Nat) : V4Block :=
  if i == 0 then
    { params := [.int .w64]
      ops := [.load .w64 0, .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 2],
        .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [3, 0]]
      term := .condBr 0 2 [2] 1 [2, 4] }
  else
    { params := [.int .w64]
      ops := [.pure (.const .w64 (BitVec.ofNat 64 (24 * i))) [], .pure (.bin .add .w64) [1, 0],
        .load .w64 0, .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
      term := if i + 1 < N then .condBr 0 (2 * i + 2) [5] (2 * i + 1) [5, 2]
        else .condBr 0 (2 * N) [] (2 * i + 1) [5, 2] }

private def expectedOddBlock (N i elemShift align : Nat) : V4Block :=
  let baseOps : List Op :=
    [.pure (.const .w64 (BitVec.ofNat 64 (24 * i + 8))) [], .pure (.bin .add .w64) [2, 0],
     .load .w64 0, .pure (.const .w64 (BitVec.ofNat 64 elemShift)) [], .pure (.bin .shl .w64) [4, 0]]
  if i + 1 < N then
    { params := [.int .w64, .int .w64]
      ops := baseOps ++ [.pure (.const .w32 (BitVec.ofNat 32 align)) [],
        .pure (.const .w64 (BitVec.ofNat 64 align)) [], .call 0 1 [4, 2, 0]]
      term := .br (2 * i + 2) [8] }
  else
    { params := [.int .w64, .int .w64]
      ops := baseOps ++ [.pure (.const .w64 (BitVec.ofNat 64 align)) []]
      term := .tailCall 0 1 [3, 1, 0] }

private def expectedRetBlock : V4Block := { params := [], ops := [], term := .ret [] }

private def checkDropSliceFn (fn : V4Fn) (N elemShift align : Nat) : Bool :=
  (fn.entry == 0) && fn.allocas.isEmpty &&
  ((List.range N).all fun i =>
    (fn.blocks[2 * i]? == some (expectedEvenBlock N i)) &&
    (fn.blocks[2 * i + 1]? == some (expectedOddBlock N i elemShift align))) &&
  (fn.blocks[2 * N]? == some expectedRetBlock)

private theorem checkDropSliceFn_elim {fn : V4Fn} {N elemShift align : Nat}
    (h : checkDropSliceFn fn N elemShift align = true) :
    fn.entry = 0 ∧ fn.allocas = [] ∧
    (∀ i < N, fn.blocks[2 * i]? = some (expectedEvenBlock N i)) ∧
    (∀ i < N, fn.blocks[2 * i + 1]? = some (expectedOddBlock N i elemShift align)) ∧
    fn.blocks[2 * N]? = some expectedRetBlock := by
  simp only [checkDropSliceFn, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
    List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨he, ha⟩, hall⟩, hret⟩
  exact ⟨he, ha, fun i hi => (hall i hi).1, fun i hi => (hall i hi).2, hret⟩

private theorem spqrDropStates1_check : checkDropSliceFn spqrDropStates1_l2 16 2 2 = true := by decide
private theorem spqrDropStates2_check : checkDropSliceFn spqrDropStates2_l2 16 1 2 = true := by decide

private theorem spqrFlatVec_buf_to_uninit
    {bufPtr : BitVec 64} {bs : List (BitVec 8)} {elemSize len cap : Nat}
    (hlen : bs.length = len * elemSize) (hle : len ≤ cap) (hcap : cap * elemSize < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize)) ⊢
    |==> ptsToUninit bufPtr (cap * elemSize) := by
  have h1 : ptsTo bufPtr .full bs ⊢ |==> ptsToUninit bufPtr (len * elemSize) := by
    rw [← hlen]; exact AtomSep.IPM.ptsTo_to_uninit bufPtr bs
  have hsum : len * elemSize + (cap - len) * elemSize = cap * elemSize := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) ?_)
  rw [← ptsToUninit_add (by omega), hsum]; exact Entails.refl _

private theorem bupd_merge_slot (basePtr slotPtr w0 w1 w2 : BitVec 64) (off nextOff : Nat)
    (hslot : slotPtr = basePtr + BitVec.ofNat 64 off) (hnext : off + 24 = nextOff)
    (hbnd : basePtr.toNat + nextOff ≤ 2 ^ 64) :
    ((|==> ptsToUninit basePtr off) ∗ ptsToU64 slotPtr .full w0 ∗
      ptsToU64 (slotPtr + 8#64) .full w1 ∗ ptsToU64 (slotPtr + 16#64) .full w2) ⊢
    |==> ptsToUninit basePtr nextOff :=
  bupd_bind (bupd_frame_r _ _) (merge_slot_uninit basePtr slotPtr w0 w1 w2 off nextOff hslot hnext hbnd)

private theorem wpBlockTerm_enter_prog {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {blkId : BlockId} {blk : V4Block} {args : List Val} {Pre : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) blk.ops args.reverse fun env' =>
      wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId
        (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
          .erased ext cfg fn ab post tailPost (fun o _ => onExit o)) post tailPost blk.term env') :
    Pre ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg fn ab post tailPost (fun o _ => onExit o) blkId args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased
    (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) hBlk hBody

private theorem wpTerm_condBr_prog {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cond : VarId} {tBlk eBlk : BlockId} {tArgs eArgs : List VarId} {env : List Val} {Pre : SepProp}
    (h : Pre ⊢ if (envGet env cond).asBool
      then jump tBlk (envGetList env tArgs) else jump eBlk (envGetList env eArgs)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env := by
  by_cases hc : (envGet env cond).asBool = true
  · exact ProofLib.V4.Tactics.wpTerm_condBr_true_erased
      (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) hc (by rw [hc] at h; exact h)
  · have hcf : (envGet env cond).asBool = false := by cases hb : (envGet env cond).asBool <;> simp_all
    exact ProofLib.V4.Tactics.wpTerm_condBr_false_erased
      (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) hcf (by rw [hcf] at h; exact h)

private theorem drop_slice16_wp {onExit : ProcessOutcome → Prop}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (fn : V4Fn) (elemShift : Nat) (hsh : elemShift ≤ 2) (hchk : checkDropSliceFn fn 16 elemShift 2 = true)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (basePtr : BitVec 64) (bss : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hbnd384 : basePtr.toNat + 384 ≤ 2 ^ 64) (hlen16 : bss.length = 16)
    (hExtDealloc : ext.calls 0 1 (deallocUnifiedV4Spec Heap Block physAvail slotsAvail)) :
    (FlatVecSliceOwn Block (2 ^ elemShift) 2 basePtr bss ∗ Heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.empty.add 1 { cc := 0, fn := fn }) ext cfg
        (fun o _ => onExit o) 1 0 [.int .w64 basePtr]
        (fun rets => ⌜rets = []⌝ ∗ (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)) := by
  obtain ⟨hEntry, hAllocas, hEven, hOdd, hRet⟩ := checkDropSliceFn_elim hchk
  prog_inline; intro ab _; dsimp only [List.map]; rw [hAllocas]
  simp only [wpFnTerm, hEntry, midAllocaRes, midAllocaResAux]
  rw [show (AtomSep.IPM.IpmLogic.emp : SepProp) = emp from rfl]; simp only [sepConj_emp, emp_sepConj]
  let P : MidProg := MidProg.empty.add 1 { cc := 0, fn := fn }
  let post : List Val → SepProp :=
    fun rets => |==> (⌜rets = []⌝ ∗ (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail))
  let wpBlk : BlockId → List Val → SepProp :=
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg fn ab post post (fun o _ => onExit o)
  suffices hInd : ∀ (rem : Nat), rem ≤ 16 →
      ((|==> ptsToUninit basePtr (24 * (16 - rem))) ∗
        FlatVecSliceOwn Block (2 ^ elemShift) 2
          (basePtr + BitVec.ofNat 64 (24 * (16 - rem))) (bss.drop (16 - rem)) ∗
        Heap physAvail slotsAvail) ⊢ wpBlk (2 * (16 - rem)) [.int .w64 basePtr] by
    have h0 := hInd 16 (Nat.le_refl 16)
    simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, List.drop_zero, ptsToUninit_zero] at h0
    exact Entails.trans (by rw [emp_sepConj]; exact Entails.refl _)
      (Entails.trans (sepConj_mono_left _ (bupd_intro emp)) h0)
  intro rem
  induction rem with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    rw [show bss.drop 16 = [] by simp [List.drop_eq_nil_iff, hlen16]]; simp only [FlatVecSliceOwn, emp_sepConj]
    refine wpBlockTerm_enter_prog hRet ?_
    simp only [expectedRetBlock, wpOps, wpTerm, envGetList, List.map_nil]
    exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_cancel))
  | succ rem ih =>
    intro hrem; generalize hi_def : 16 - (rem + 1) = i
    have hi16 : i < 16 := by omega
    have hNext := ih (by omega); rw [show 16 - rem = i + 1 by omega] at hNext
    rw [List.drop_eq_getElem_cons (by omega)]; simp only [FlatVecSliceOwn]
    have hSlotNext : (basePtr + BitVec.ofNat 64 (24 * i)) + 24#64 =
        basePtr + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hSlotNext]; unfold SpqrFlatVecOwn
    rw [sepConj_comm (|==> _), sepConj_assoc, sepConj_assoc, sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hlen_bs, hle_cap, hcap63, hreq63, hbuf_ne, _, _⟩ => ?_
    set slotPtr := basePtr + BitVec.ofNat 64 (24 * i)
    set lenWord : BitVec 64 := BitVec.ofNat 64 (bss[i].length / 2 ^ elemShift)
    refine wpBlockTerm_enter_prog (hEven i hi16) ?_
    have hAfterEven :
        ((|==> ptsToUninit basePtr (24 * i)) ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full lenWord ∗
          (if cap = 0 then emp
           else ptsTo bufPtr .full bss[i] ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bss[i].length / 2 ^ elemShift * 2 ^ elemShift))
               ((cap - bss[i].length / 2 ^ elemShift) * 2 ^ elemShift) ∗
             Block bufPtr (cap * 2 ^ elemShift)) ∗
          FlatVecSliceOwn Block (2 ^ elemShift) 2
            (basePtr + BitVec.ofNat 64 (24 * (i + 1))) (bss.drop (i + 1)) ∗ Heap physAvail slotsAvail) ⊢
        if (BitVec.ofNat 64 cap == 0#64) then
          if i + 1 < 16 then wpBlk (2 * i + 2) [.int .w64 basePtr] else wpBlk 32 []
        else wpBlk (2 * i + 1) [.int .w64 basePtr, .int .w64 (BitVec.ofNat 64 cap)] := by
      by_cases hc0 : cap = 0
      · subst hc0; simp only [↓reduceIte, beq_self_eq_true, emp_sepConj]
        by_cases hi_lt : i + 1 < 16
        · simp only [hi_lt, ↓reduceIte]; rw [show 2 * i + 2 = 2 * (i + 1) by omega]
          have hm := bupd_merge_slot basePtr slotPtr 0#64 bufPtr lenWord (24 * i) (24 * (i + 1))
            rfl (by omega) (by omega)
          exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hm)
            (Entails.trans (by sep_perm) hNext))
        · simp only [hi_lt, ↓reduceIte]; have hi15 : i = 15 := by omega
          subst hi15
          rw [show bss.drop (15 + 1) = [] by simp [List.drop_eq_nil_iff, hlen16]]
          simp only [FlatVecSliceOwn, emp_sepConj]
          have hm := bupd_merge_slot basePtr slotPtr 0#64 bufPtr lenWord (24 * 15) 384 rfl (by omega) (by omega)
          refine wpBlockTerm_enter_prog hRet ?_
          simp only [expectedRetBlock, wpOps, wpTerm, envGetList, List.map_nil]
          exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hm)
            (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_cancel))))
      · have hbeq : (BitVec.ofNat 64 cap == 0#64) = false :=
          beq_false_of_ne fun h => hc0 ((cap_ofNat64_eq_zero_iff hcap63).mp h)
        simp only [hc0, hbeq, Bool.false_eq_true, ↓reduceIte]
        refine wpBlockTerm_enter_prog (hOdd i hi16) ?_
        have hSlot8 : basePtr + BitVec.ofNat 64 (24 * i + 8) = slotPtr + 8#64 := by
          dsimp only [slotPtr]; rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hShl := shl_cap_toNat (cap := cap) hsh hreq63
        have hBuf := spqrFlatVec_buf_to_uninit (bufPtr := bufPtr) hlen_bs hle_cap hreq63
        by_cases hi_lt' : i + 1 < 16
        · simp only [expectedOddBlock, hi_lt', ↓reduceIte, List.cons_append, List.nil_append]
          prog_pure_n 2; rw [hSlot8]; prog_load; prog_pure_n 4
          refine wpProgOps_call_ext_gpr0_bupd (P := P) (ext := ext)
            (xs := [bufPtr, BitVec.ofNat 64 cap <<< ((BitVec.ofNat 64 elemShift).toNat % 64), 2#64])
            (F := (|==> ptsToUninit basePtr (24 * (i + 1))) ∗
              FlatVecSliceOwn Block (2 ^ elemShift) 2
                (basePtr + BitVec.ofNat 64 (24 * (i + 1))) (bss.drop (i + 1)))
            rfl hExtDealloc rfl rfl ?_ ?_
          · simp only [List.getD_cons_zero, List.getD_cons_succ, hShl]
            have hm := bupd_merge_slot basePtr slotPtr (BitVec.ofNat 64 cap) bufPtr lenWord
              (24 * i) (24 * (i + 1)) rfl (by omega) (by omega)
            refine Entails.trans (by sep_perm) (bupd_step_l hBuf ?_)
            exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hm)
              (Entails.trans (by sep_cancel) (bupd_intro _)))
          · prog_steps_block; rw [show 2 * i + 2 = 2 * (i + 1) by omega]
            exact Entails.trans (by sep_cancel) hNext
        · have hi15 : i = 15 := by omega
          subst hi15
          simp only [expectedOddBlock, show ¬ (15 + 1 < 16) by omega, ↓reduceIte,
            List.cons_append, List.nil_append]
          rw [show bss.drop (15 + 1) = [] by simp [List.drop_eq_nil_iff, hlen16]]
          simp only [FlatVecSliceOwn, emp_sepConj]
          prog_pure_n 2; rw [hSlot8]; prog_load; prog_pure_n 3; simp only [wpOps]
          refine wpProgTerm_tailCall_ext_gpr0_bupd (P := P) (ext := ext)
            (xs := [bufPtr, BitVec.ofNat 64 cap <<< ((BitVec.ofNat 64 elemShift).toNat % 64), 2#64])
            (F := ptsToUninit basePtr 384) rfl hExtDealloc rfl rfl ?_ ?_
          · simp only [List.getD_cons_zero, List.getD_cons_succ, hShl]
            have hm := bupd_merge_slot basePtr slotPtr (BitVec.ofNat 64 cap) bufPtr lenWord
              (24 * 15) 384 rfl (by omega) (by omega)
            refine Entails.trans (by sep_perm) (bupd_step_l hBuf ?_)
            exact Entails.trans (by sep_perm) (bupd_step_l hm (Entails.trans (by sep_cancel) (bupd_intro _)))
          · exact Entails.trans (by sep_cancel) (bupd_intro _)
    refine Entails.trans (by sep_perm) ?_
    by_cases hi0 : i = 0
    · subst hi0
      simp only [expectedEvenBlock, beq_self_eq_true, ↓reduceIte, show (0 : Nat) + 1 < 16 by omega]
        at hAfterEven ⊢
      have hSlot0 : slotPtr = basePtr := by simp [slotPtr]
      rw [hSlot0] at hAfterEven ⊢
      prog_load; prog_pure_n 4; simp only [wpOps]
      refine wpTerm_condBr_prog ?_; dsimp only [envGet, envGetList, Val.asBool, List.map]
      exact Entails.trans (by sep_perm) hAfterEven
    · simp only [expectedEvenBlock, show (i == 0) = false from beq_false_of_ne hi0,
        Bool.false_eq_true, ↓reduceIte]
      prog_pure_n 2; prog_load; prog_pure_n 2; simp only [wpOps]
      by_cases hi_lt : i + 1 < 16 <;>
        (simp only [hi_lt, ↓reduceIte] at hAfterEven ⊢; refine wpTerm_condBr_prog ?_;
         dsimp only [envGet, envGetList, Val.asBool, List.map];
         exact Entails.trans (by sep_perm) hAfterEven)

private theorem drop_flat16_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (atom : CodeAtom) (fn : V4Fn) (hints : Arm64AtomHints) (ccTable : CallConvTable Arm64Loc)
    (elemShift : Nat) (hsh : elemShift ≤ 2) (hchk : checkDropSliceFn fn 16 elemShift 2 = true)
    (basePtr : BitVec 64) (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false))
    (hStackEq : hints.frameSize + deallocSN = 32 + deallocSN)
    (hCallees : hints.callees =
      [{ sym := 0, ccId := 1, target := .sym rustDeallocSym false, stackNeed := 0, flavor := .sysv }])
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (fun s => if s == 0 then pl.symAddr rustDeallocSym else pl.atomAddr atom.id) →
      envCtx.callsInd = (fun _ _ _ => False) → envCtx.callConvs = ccTable →
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc deallocSN desc.flavor = some sig → envCtx.calls desc.sym desc.ccId sp →
        pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (hints.frameSize + deallocSN) .sysv fn)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (dropGlueFlat16UnifiedSpec Heap Block (2 ^ elemShift) basePtr bss physAvail slotsAvail deallocSN) :=
  abiCallOk_single_ext_dropGlue atom fn hints ccTable
    (.sym rustDeallocSym false) (pl.symAddr rustDeallocSym) 3 deallocSN (32 + deallocSN)
    (deallocUnifiedV4Spec Heap Block physAvail slotsAvail)
    (fun x0 => ⌜x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
      FlatVecSliceOwn Block (2 ^ elemShift) 2 basePtr bss ∗ Heap physAvail slotsAvail)
    (fun _ => ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
    hCc0 hCc1 rfl hStackEq hCallees rfl rfl hLower
    (dealloc_unified_v4_fnSpecAt Heap Block physAvail slotsAvail deallocSN hdealloc_ok)
    (fun ext cfg x0 hExt => pure_sepConj_elim_left fun ⟨hx0, hbnd384, hlen16⟩ => by
      subst hx0
      exact drop_slice16_wp Heap Block fn elemShift hsh hchk ext cfg x0 bss physAvail slotsAvail
        hbnd384 hlen16 hExt)

private theorem polyEncoderOwn_to_flatVec (Block : BitVec 64 → Nat → SepProp)
    (encPtr : BitVec 64) (enc : PolyEncoder) :
    let bss := match enc.s with
      | .points pts => pts.map fun p => gf16ListLeBytes p.value
      | .polys polys => polys.map fun p => gf16ListLeBytes p.coefficients
    PolyEncoderOwn Block encPtr .full enc ⊢
      |==> (⌜(encPtr + 8#64).toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        ptsToUninit encPtr 8 ∗ ptsToUninit (encPtr + 0x188#64) 8 ∗
        FlatVecSliceOwn Block 2 2 (encPtr + 8#64) bss) := by
  intro bss; unfold PolyEncoderOwn
  refine sepExists_elim fun pad0 => sepExists_elim fun pad1 =>
    pure_sepConj_elim_left fun ⟨hbnd400, hpad0, hpad1⟩ => ?_
  have hmid : (encPtr + 8#64).toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hhi_bnd : (encPtr + 0x188#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x188#64 : BitVec 64).toNat = 392 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hhi := pair_u32_pad4_to_uninit8 (encPtr + 0x188#64) enc.idx pad1 hpad1 hhi_bnd
  rw [← (show encPtr + 0x18c#64 = (encPtr + 0x188#64) + 4#64 by rw [BitVec.add_assoc]; rfl)] at hhi
  have hfinish : ∀ (disc : BitVec 32), bss.length = 16 →
      (ptsTo (encPtr + 4#64) .full pad0 ∗ ptsToU32 (encPtr + 0x188#64) .full enc.idx ∗
        ptsTo (encPtr + 0x18c#64) .full pad1 ∗ ptsToU32 encPtr .full disc ∗
        FlatVecSliceOwn Block 2 2 (encPtr + 8#64) bss) ⊢
      |==> (⌜(encPtr + 8#64).toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        ptsToUninit encPtr 8 ∗ ptsToUninit (encPtr + 0x188#64) 8 ∗
        FlatVecSliceOwn Block 2 2 (encPtr + 8#64) bss) := by
    intro disc hbss16
    have hlo := pair_u32_pad4_to_uninit8 encPtr disc pad0 hpad0 (by omega)
    refine Entails.trans (by sep_perm) (bupd_step_l hlo ?_)
    exact Entails.trans (by sep_perm) (bupd_step_l hhi (Entails.trans (by sep_cancel) (bupd_intro _)))
  cases hs : enc.s with
  | points pts =>
    simp only [hs, bss] at hfinish ⊢; rw [pointSliceOwn_eq_flatVecSliceOwn]
    exact Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _)
      (pure_sepConj_elim_left fun hl => Entails.trans (by sep_cancel) (hfinish 0#32 (by simp [hl])))
  | polys polys =>
    simp only [hs, bss] at hfinish ⊢; rw [polySliceOwn_eq_flatVecSliceOwn]
    exact Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _)
      (pure_sepConj_elim_left fun hl => Entails.trans (by sep_cancel) (hfinish 1#32 (by simp [hl])))

/-! ### Public `AbiCallOk` Theorems -/

/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[Poly; 16]>`
(`dropGluePoly16Atom`), covering both `PolySliceOwn` and `PointSliceOwn`. -/
theorem drop_glue_poly16_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueFlat16UnifiedSpec Heap Block 2 basePtr bss physAvail slotsAvail deallocSN) :=
  drop_flat16_unified_atom_ok Heap Block dropGluePoly16Atom spqrDropStates2_l2
    spqrDropStates2_hints spqrDropStates2_ccTable 1 (by decide) spqrDropStates2_check
    basePtr bss physAvail slotsAvail deallocSN rfl rfl rfl rfl
    (fun envCtx _ _ _ hCalls =>
      (spqrDropStates2_lowerSoundWith onExit pl ctx envCtx deallocSN (fun _ => deallocSN) hcode
        (ctx_entails_veneers fun r hr _ => hpl.ven_poly16 r.offset (by revert r hr; decide))
        (fun _ _ => Nat.le_refl _) hCalls).forget)
    hdealloc_ok

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[Poly; 16]>` (`dropGluePoly16Atom`),
covering both `PolySliceOwn` and `PointSliceOwn`. -/
theorem drop_glue_poly16_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueFlat16Spec m 2 basePtr bss physAvail slotsAvail deallocSN) :=
  drop_glue_poly16_unified_atom_ok m.Heap m.Block basePtr bss physAvail slotsAvail deallocSN
    hpl hcode (dealloc_noRefund_of_mallocng m hdealloc_ok)

/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[SortedSet<Pt>; 16]>`
(`dropGlueSortedSet16Atom`). -/
theorem drop_glue_sorted_set16_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64)
    (sets : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      { stackNeed := 32 + deallocSN
        pre := fun rb =>
          ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
          SortedSetSliceOwn Block basePtr .full sets ∗
          Heap physAvail slotsAvail
        post := fun _ _ =>
          ptsToUninit basePtr 384 ∗
          Heap physAvail slotsAvail } := by
  have h := drop_flat16_unified_atom_ok Heap Block dropGlueSortedSet16Atom spqrDropStates1_l2
    spqrDropStates1_hints spqrDropStates1_ccTable 2 (by decide) spqrDropStates1_check
    basePtr (sets.map fun s => ptListLeBytes s.vec) physAvail slotsAvail deallocSN rfl rfl rfl rfl
    (fun envCtx _ _ _ hCalls =>
      (spqrDropStates1_lowerSoundWith onExit pl ctx envCtx deallocSN (fun _ => deallocSN) hcode
        (ctx_entails_veneers fun r hr _ => hpl.ven_sorted16 r.offset (by revert r hr; decide))
        (fun _ _ => Nat.le_refl _) hCalls).forget)
    hdealloc_ok
  simpa only [dropGlueFlat16UnifiedSpec, sortedSetSliceOwn_eq_flatVecSliceOwn, List.length_map,
    show (2 ^ 2 : Nat) = 4 from rfl] using h

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[SortedSet<Pt>; 16]>`
(`dropGlueSortedSet16Atom`). -/
theorem drop_glue_sorted_set16_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (sets : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      { stackNeed := 32 + deallocSN
        pre := fun rb =>
          ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
          SortedSetSliceOwn m.Block basePtr .full sets ∗
          m.Heap physAvail slotsAvail
        post := fun _ _ =>
          ptsToUninit basePtr 384 ∗
          m.Heap physAvail slotsAvail } :=
  drop_glue_sorted_set16_unified_atom_ok m.Heap m.Block basePtr sets physAvail slotsAvail deallocSN
    hpl hcode (dealloc_noRefund_of_mallocng m hdealloc_ok)

/-- Parametric AAPCS64 contract for `core::ptr::drop_in_place::<PolyEncoder>`
(`dropGluePolyEncoderAtom`). -/
@[expose] def dropGluePolyEncoderUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = encPtr⌝ ∗
    PolyEncoderOwn Block encPtr .full enc ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit encPtr 0x190 ∗
    Heap physAvail slotsAvail

/-- AAPCS64 contract for `core::ptr::drop_in_place::<PolyEncoder>` (`dropGluePolyEncoderAtom`). -/
@[expose] def dropGluePolyEncoderSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = encPtr⌝ ∗
    PolyEncoderOwn m.Block encPtr .full enc ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit encPtr 0x190 ∗
    m.Heap physAvail slotsAvail

/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<PolyEncoder>`
(`dropGluePolyEncoderAtom`). -/
theorem drop_glue_poly_encoder_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hctx : ctx ⊢ SpqrDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGluePolyEncoderUnifiedSpec Heap Block encPtr enc physAvail slotsAvail deallocSN) := by
  have hcode_enc : ctx ⊢ CodeAtomLoaded dropGluePolyEncoderAtom pl :=
    Entails.trans hctx (by unfold SpqrDropCodeCtx; sep_cancel)
  have hcode_p16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrDropCodeCtx; sep_cancel)
  have hven_enc : ctx ⊢ AtomVeneersLoaded dropGluePolyEncoderAtom pl :=
    ctx_entails_veneers fun r hr _ => by
      rw [show r.offset = 4 by revert r hr; decide]; exact hpl.ven_poly_enc
  let bss : List (List (BitVec 8)) := match enc.s with
    | .points pts => pts.map fun p => gf16ListLeBytes p.value
    | .polys polys => polys.map fun p => gf16ListLeBytes p.coefficients
  let p16V4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 0
      (fun xs =>
        ⌜xs.getD 0 0#64 = encPtr + 8#64 ∧ (encPtr + 8#64).toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        FlatVecSliceOwn Block 2 2 (encPtr + 8#64) bss ∗ Heap physAvail slotsAvail)
      (fun _ _ => ptsToUninit (encPtr + 8#64) 384 ∗ Heap physAvail slotsAvail)
  have hp16_fn : ctx ⊢ FnSpecAt onExit (pl.atomAddr dropGluePoly16Atom.id)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 1 0 (32 + deallocSN) .sysv) p16V4Spec) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_
      (drop_glue_poly16_unified_atom_ok Heap Block (encPtr + 8#64) bss
        physAvail slotsAvail deallocSN hpl hcode_p16 hdealloc_ok)
    · intro rb
      simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, p16V4Spec, mkV4GprSpec,
        dropGlueFlat16UnifiedSpec, CallSig.readArgs, CallSig.c, RegLoc.gprs]
      exact Entails.refl _
    · intro rb rb' _
      simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, p16V4Spec, mkV4GprSpec,
        dropGlueFlat16UnifiedSpec, CallSig.readArgs, CallSig.readRets, CallSig.c, RegLoc.gprs]
      exact Entails.refl _
  exact abiCallOk_single_ext_dropGlue
    dropGluePolyEncoderAtom spqrDropStates3_l2 spqrDropStates3_hints spqrDropStates3_ccTable
    (.atom dropGluePoly16Atom.id 0) (pl.atomAddr dropGluePoly16Atom.id)
    1 (32 + deallocSN) (32 + deallocSN) p16V4Spec
    (fun x0 => ⌜x0 = encPtr⌝ ∗ PolyEncoderOwn Block encPtr .full enc ∗ Heap physAvail slotsAvail)
    (fun _ => ptsToUninit encPtr 0x190 ∗ Heap physAvail slotsAvail)
    rfl rfl rfl (Nat.zero_add _) rfl (by simp [LinkPlacement.targetBase]) rfl
    (fun envCtx _ _ _ hCalls =>
      (spqrDropStates3_lowerSoundWith onExit pl ctx envCtx (32 + deallocSN)
        (fun _ => 32 + deallocSN) hcode_enc hven_enc (fun _ _ => Nat.le_refl _) hCalls).forget)
    hp16_fn
    (fun ext cfg x0 hExt => pure_sepConj_elim_left fun hx0 => by
      rw [hx0]; prog_inline; intro ab _; prog_enter; prog_pure_n 2; simp only [wpOps]
      refine wpProgTerm_tailCall_ext_gpr0_bupd
        (P := MidProg.empty.add 1 { cc := 0, fn := spqrDropStates3_l2 })
        (ext := ext) (xs := [encPtr + 8#64])
        (F := ptsToUninit encPtr 8 ∗ ptsToUninit (encPtr + 0x188#64) 8)
        rfl hExt rfl rfl ?_ ?_
      · simp only [List.getD_cons_zero]
        refine bupd_step_l (polyEncoderOwn_to_flatVec Block encPtr enc) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(encPtr + 8#64).toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗ _) ?_
        exact pure_sepConj_elim_left fun ⟨hbnd, hlen⟩ => Entails.trans (by sep_cancel) (bupd_intro _)
      · have hmerge : (ptsToUninit encPtr 8 ∗
            (ptsToUninit (encPtr + 8#64) 384 ∗ ptsToUninit (encPtr + 0x188#64) 8)) =
            ptsToUninit encPtr 0x190 := by
          rw [show encPtr + 0x188#64 = (encPtr + 8#64) + BitVec.ofNat 64 384 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 384 + 8 ≤ 2 ^ 64),
            show encPtr + 8#64 = encPtr + BitVec.ofNat 64 8 from rfl,
            ← ptsToUninit_add (by decide : 8 + (384 + 8) ≤ 2 ^ 64)]
        rw [← hmerge]; sep_cancel)

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<PolyEncoder>`
(`dropGluePolyEncoderAtom`). -/
theorem drop_glue_poly_encoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hctx : ctx ⊢ SpqrDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGluePolyEncoderSpec m encPtr enc physAvail slotsAvail deallocSN) :=
  drop_glue_poly_encoder_unified_atom_ok m.Heap m.Block encPtr enc physAvail slotsAvail deallocSN
    hpl hctx (dealloc_noRefund_of_mallocng m hdealloc_ok)

end LibsignalBinary.Proofs.Spqr.PolyDrop16
