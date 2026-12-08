/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
import ProofLib.IPM

/-!
# Shared ProofLib V2 Bridges & Callee `CallSpec`s for `Spqr/ProtoDecode*` & `Spqr/ProtoMerge*`

Provides O(1) V1-`AbiCallOk` → V2-`FnSpecAt` callee wrappers, `CallCfg.checkCall` discharge
lemmas, `AtomVeneersLoaded` bridges from `AtomNoVeneers`, and reusable IPM memory / layout helpers
for `LibsignalBinary.Proofs.Spqr.ProtoDecode*` and `ProtoMerge*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk AbiFlavor Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero affine_elim
  length_leBytes64 length_leBytes128
  bupd_intro
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs
  fnSpecAt_of_abiCallOk_conseq
)
open VDec.Lift (FnMachCFG FnHints symSimdSigOf)
open VDec.V2 (CallCfg symSigOfSigs symSigMatches)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ChainEpochPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT decodeVarint skipField mergeBytes mergeMessage spqrDecodeState
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn ChainEpochPBSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstDecodeErrOwn ProstBufCursorOwn spqrDecodeStateSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (ProstSubCursorOwn prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (
  AtomNoVeneers veneerAt_of_all freeBlockNoRefundSpec prostErrFromUninitSpec prostErrPushWrapSpec
  subDecodeVarintSpec subSkipFieldSpec
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode MaybeZeroCapByteVecOwn nestedByteVecGrowOneSpecU
  prostMessageMergeUnifiedSpec subBytesMergeUnifiedSpec subMessageMergeUnifiedSpec
)

/-! ## 1. Veneer & O(1) `CallCfg.checkCall` Bridges -/

/-- Discharge `ctx ⊢ AtomVeneersLoaded atom pl` from `AtomNoVeneers pl atom.id offs` when all
call/jump relocations of `atom` lie in `offs`. -/
theorem atomVeneersLoaded_of_atomNoVeneers {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} {offs : List Nat}
    (hven : AtomNoVeneers pl atom.id offs)
    (hall : (atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || offs.contains r.offset) = true := by decide) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact veneerAt_of_all hven (List.contains_iff_mem.mp hcon)

/-- O(1) discharge of `(CallCfg.ofFn pl m hints mcs .sysv).checkCall` for a standard GPR-only
callee (`CallSig.c nArgs nRets stackNeed .sysv`) with symbolic `stackNeed ≤ mcs`. -/
theorem checkCall_ofFn_c (pl : LinkPlacement) (m : FnMachCFG) (hints : FnHints)
    (mcs sym nArgs nRets stackNeed : Nat)
    (hsret : m.sretSyms.contains sym = false := by decide)
    (hsimd : symSimdSigOf m.symSimdSigs sym = (0, 0) := by decide)
    (hsig : symSigMatches (symSigOfSigs m.symSigs) sym nArgs nRets = true := by decide)
    (hn : nArgs ≤ 8 := by decide) (hr : nRets ≤ 2 := by decide)
    (hstk : stackNeed ≤ mcs) :
    (CallCfg.ofFn pl m hints mcs .sysv).checkCall (some sym) nArgs nRets
      (CallSig.c nArgs nRets stackNeed .sysv) false 0 0 = true := by
  unfold CallCfg.checkCall CallCfg.ofFn CallSig.fitsCall CallSig.c
  simp only [hsret, hsimd, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_zero,
    Nat.zero_le, decide_true, beq_self_eq_true, Bool.true_and,
    AtomSep.ABI.V2.RegLoc.simds_zero, List.append_nil]
  rw [hsig]
  simp only [hn, hr, hstk, decide_true, Bool.true_and]
  rfl

/-- Normalize `pl.atomAddr id + 0#64` to `pl.atomAddr id` inside `FnSpecAt` so `wp_call`
matches `symAddrOfSigs` without unfolding `AtomId`. -/
theorem fnSpecAt_atom_add_zero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {id : AtomSep.ObjLink.AtomId} {spec : CallSpec} {ctx : SepProp}
    (h : ctx ⊢ FnSpecAt onExit (pl.atomAddr id) spec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr id + 0#64) spec := by
  rwa [BitVec.add_zero]

/-! ## 2. Clean V2 `CallSpec` Wrappers (`@[expose] def`, Not `abbrev`) & V1→V2 `FnSpecAt` Lifts -/

/-- V2 `CallSpec` for `subDecodeVarintSpec` (`x0 = bufPtrPtr -> x0, x1`). -/
@[expose] def subDecodeVarintV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn1_pair (stackNeed := stackNeed)
    (pre := fun x0 =>
      ⌜x0 = bufPtrPtr ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa)
    (post := fun _ r0 r1 =>
      match decodeVarint cur with
      | .ok (val, cur') =>
        ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
        ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
      | .error _ =>
        ∃ₛ pa' sa' : Nat, ⌜r0 = 1#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
          ProstDecodeErrOwn block r1 0 ∗ heap pa' sa')

theorem fnSpecAt_subDecodeVarint {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bufPtrPtr slicePtr basePtr : BitVec 64} {dq : Dfrac} {baseBs cur : List (BitVec 8)}
    {pa sa physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (subDecodeVarintSpec heap block bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa physNeed slotsNeed stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa physNeed slotsNeed stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ _ => by dsimp only [subDecodeVarintSpec, subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSig.c, AtomSep.ABI.V2.RegLoc.gprs, List.finRange, List.take, List.map, CallSig.readArgs, CallSig.readRets, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]; exact Entails.rfl) hok

/-- V2 `CallSpec` for `subSkipFieldSpec` (`x0=wt, x1=tag, x2=bufPtrPtr, x3=depth -> x0`). -/
@[expose] def subSkipFieldV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn4 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1.truncate 32 = tag ∧
        x2 = bufPtrPtr ∧ x3.truncate 32 = BitVec.ofNat 32 depth ∧
        depth < 2 ^ 32 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa)
    (post := fun _ _ _ _ r0 =>
      match skipField wt tag cur depth with
      | .ok cur' =>
        ⌜r0 = 0#64⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
        ptsTo basePtr dq baseBs ∗ heap pa sa
      | .error _ =>
        ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
          ProstDecodeErrOwn block r0 0 ∗ heap pa' sa')

theorem fnSpecAt_subSkipField {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {tag : BitVec 32} {depth : Nat}
    {bufPtrPtr slicePtr basePtr : BitVec 64} {dq : Dfrac} {baseBs cur : List (BitVec 8)}
    {pa sa physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (subSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa physNeed slotsNeed stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (subSkipFieldV2Spec heap block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa physNeed slotsNeed stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `subBytesMergeUnifiedSpec` (`x0=wt, x1=vecPtr, x2=bufPtrPtr -> x0`). -/
@[expose] def subBytesMergeV2Spec (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn3 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
        cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa)
    (post := fun _ _ _ r0 =>
      match mergeBytes wt cur with
      | .ok (newBs, cur') =>
        ∃ₛ pa' sa' : Nat, ⌜r0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          SpqrByteVecOwn block vecPtr .full newBs ∗
          ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
          ptsTo basePtr dq baseBs ∗ heap pa' sa'
      | .error _ =>
        ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          SpqrByteVecOwn block vecPtr .full oldBs ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
          ProstDecodeErrOwn block r0 0 ∗ heap pa' sa')

theorem fnSpecAt_subBytesMerge {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {fresh : Bool}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {vecPtr bufPtrPtr slicePtr basePtr : BitVec 64}
    {dq : Dfrac} {oldBs baseBs cur : List (BitVec 8)}
    {pa sa physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (subBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq
        oldBs baseBs cur pa sa physNeed slotsNeed stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (subBytesMergeV2Spec fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq
        oldBs baseBs cur pa sa physNeed slotsNeed stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `subMessageMergeUnifiedSpec` (`x0=wt, x1=msgPtr, x2=bufPtrPtr -> x0`). -/
@[expose] def subMessageMergeV2Spec {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn3 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
        depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      msgOwnIn block msgPtr .full msg ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa)
    (post := fun _ _ _ r0 =>
      match mergeMessage mergeField wt msg cur depth with
      | .ok (msg', cur') =>
        ∃ₛ pa' sa' : Nat, ⌜r0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          msgOwnOut block msgPtr .full msg' ∗
          ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
          ptsTo basePtr dq baseBs ∗ heap pa' sa'
      | .error _ =>
        ∃ₛ mErr : M, ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          msgOwnOut block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
          ProstDecodeErrOwn block r0 maxStack ∗ heap pa' sa')

theorem fnSpecAt_subMessageMerge {M : Type} {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {depth maxStack : Nat} {msgPtr bufPtrPtr slicePtr basePtr : BitVec 64}
    {dq : Dfrac} {msg : M} {baseBs cur : List (BitVec 8)}
    {pa sa physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (subMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (subMessageMergeV2Spec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `prostErrFromUninitSpec` (`x0 = kindPtr -> x0`). -/
@[expose] def prostErrFromUninitV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa allocStack : Nat) : CallSpec :=
  CallSpec.fn1 (stackNeed := 32 + allocStack)
    (pre := fun x0 =>
      ⌜x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
        (∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
        prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
      ptsTo kindPtr .full initBytes ∗
      ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa)
    (post := fun _ r0 =>
      ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block r0 maxStack ∗
      heap (pa - prostErrStepPhys) (sa - prostErrStepSlots))

theorem fnSpecAt_errFromUninit {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {kindPtr : BitVec 64} {initBytes : List (BitVec 8)} {maxStack pa sa allocStack : Nat}
    (hok : AbiCallOk onExit entry ctx
      (prostErrFromUninitSpec heap block kindPtr initBytes maxStack pa sa allocStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (prostErrFromUninitV2Spec heap block kindPtr initBytes maxStack pa sa allocStack) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `prostErrPushWrapSpec` (`x0..x4 -> void`). -/
@[expose] def prostErrPushWrapV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa allocStack reallocStack : Nat) : CallSpec :=
  CallSpec.fn5_void (stackNeed := 176 + Nat.max allocStack reallocStack)
    (pre := fun x0 x1 x2 x3 x4 =>
      ⌜x0 = selfPtr ∧ x1 = entry.msgPtr ∧ x2 = entry.msgLen ∧
        x3 = entry.fieldPtr ∧ x4 = entry.fieldLen ∧ k ≤ 5 ∧
        prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa)
    (post := fun _ _ _ _ _ =>
      ∃ₛ pa' sa' : Nat, ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
        ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa')

theorem fnSpecAt_errPushWrap {onExit : ProcessOutcome → Prop} {entryAddr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {selfPtr boxPtr : BitVec 64} {entry : ProstStackEntry} {k pa sa allocStack reallocStack : Nat}
    (hok : AbiCallOk onExit entryAddr ctx
      (prostErrPushWrapSpec heap block selfPtr boxPtr entry k pa sa allocStack reallocStack)) :
    ctx ⊢ FnSpecAt onExit entryAddr
      (prostErrPushWrapV2Spec heap block selfPtr boxPtr entry k pa sa allocStack reallocStack) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `freeBlockNoRefundSpec` (`x0=ptr, x1, x2 -> void`). -/
@[expose] def freeBlockNoRefundV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa freeStack : Nat) : CallSpec :=
  CallSpec.fn3_void (stackNeed := freeStack)
    (pre := fun x0 _ _ =>
      ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa)
    (post := fun _ _ _ => heap pa sa)

theorem fnSpecAt_freeBlockNoRefund {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {req pa sa freeStack : Nat}
    (hok : AbiCallOk onExit entry ctx (freeBlockNoRefundSpec heap block ptr req pa sa freeStack)) :
    ctx ⊢ FnSpecAt onExit entry (freeBlockNoRefundV2Spec heap block ptr req pa sa freeStack) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `memcpyUninitSpec` (`x0=dst, x1=src, x2=n -> x0`). -/
@[expose] def memcpyUninitV2Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3 (stackNeed := 0)
    (pre := fun x0 x1 x2 =>
      ⌜srcBs.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 x2.toNat ∗ ptsTo x1 dq srcBs)
    (post := fun x0 x1 _ r0 =>
      ptsTo x0 .full srcBs ∗ ptsTo x1 dq srcBs ∗ ⌜r0 = x0⌝)

theorem fnSpecAt_memcpyUninit {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hok : AbiCallOk onExit entry ctx (memcpyUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit entry (memcpyUninitV2Spec dq srcBs) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `dropGlueSpec` (`x0 = ptr -> void`). -/
@[expose] def dropGlueV2Spec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : CallSpec :=
  CallSpec.fn1_void (stackNeed := stackNeed)
    (pre := fun x0 =>
      ⌜x0 = ptr ∧ ptr.toNat + size ≤ 2 ^ 64⌝ ∗ ownPred ∗ heap physAvail slotsAvail)
    (post := fun _ =>
      ∃ₛ physAfter : Nat, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit ptr size ∗ heap physAfter slotsAvail)

theorem fnSpecAt_dropGlue {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {ptr : BitVec 64} {size : Nat} {ownPred : SepProp}
    {physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (dropGlueSpec heap ptr size ownPred physAvail slotsAvail stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry (dropGlueV2Spec heap ptr size ownPred physAvail slotsAvail stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-- V2 `CallSpec` for `nestedByteVecGrowOneSpecU` (`x0 = hdrPtr -> void`). -/
@[expose] def nestedByteVecGrowOneV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (pa sa growPhys growSlots stackNeed : Nat) : CallSpec :=
  CallSpec.fn1_void (stackNeed := stackNeed)
    (pre := fun x0 =>
      ⌜x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecs.length * 24 ≤ 2 ^ 64 ∧
        growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 vecs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      (if vecs.length = 0 then emp
       else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ block bufPtr (vecs.length * 24)) ∗
      heap pa sa)
    (post := fun _ =>
      let newCap := rawVecGrowOneCap vecs.length
      ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
        ⌜vecs.length < newCap ∧ newCap * 24 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
          newPtr.toNat + newCap * 24 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
        SpqrByteVecSliceOwn block newPtr .full vecs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (vecs.length * 24)) ((newCap - vecs.length) * 24) ∗
        block newPtr (newCap * 24) ∗ heap pa' sa')

theorem fnSpecAt_nestedByteVecGrowOne {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {vecs : List (List (BitVec 8))}
    {pa sa growPhys growSlots stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (nestedByteVecGrowOneSpecU heap block hdrPtr bufPtr vecs pa sa growPhys growSlots stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (nestedByteVecGrowOneV2Spec heap block hdrPtr bufPtr vecs pa sa growPhys growSlots stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-! ## 3. Top-Level Export Bridges (`spqrDecodeStateV2Spec` & `prostMessageMergeV2Spec`) -/

/-- V2 `CallSpec` matching `ProtoCodecDefs.spqrDecodeStateSpec` (`x8 = sretPtr, x0 = vecHdrPtr`). -/
@[expose] def spqrDecodeStateV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.sret1 (stackNeed := stackNeed)
    (pre := fun x8 x0 =>
      ⌜x0 = vecHdrPtr ∧ x8 = sretPtr ∧
        vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecHdrPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 0x160 ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap physAfter slotsAfter)

theorem spqrDecodeStateV2Spec_toAbiSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (spqrDecodeStateV2Spec heap block vecHdrPtr sretPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).toAbiSpec =
    spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed := rfl

/-- V2 `CallSpec` matching `prostMessageMergeUnifiedSpec` (`x0=wt, x1=msgPtr, x2=bufPtrPtr -> x0`). -/
@[expose] def prostMessageMergeV2Spec {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn3 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
        depth ≤ RECURSION_LIMIT ∧ bs.length < 2 ^ 62 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      msgOwnIn block msgPtr .full msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)
    (post := fun _ _ _ r0 =>
      match mergeMessage mergeField wt msg bs depth with
      | .ok (msg', bs') =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜r0 = 0#64 ∧ physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
          msgOwnOut block msgPtr .full msg' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
      | .error _ =>
        ∃ₛ mErr : M, ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
          msgOwnOut block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 maxStack ∗ heap physAfter slotsAfter)

theorem prostMessageMergeV2Spec_toAbiSpec {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostMessageMergeV2Spec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed stackNeed).toAbiSpec =
    prostMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed stackNeed := rfl

theorem fnSpecAt_prostMessageMerge {M : Type} {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {depth maxStack : Nat} {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {msg : M} {bs : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (prostMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (prostMessageMergeV2Spec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok

/-! ## 4. Reusable IPM Memory & Layout Helpers -/

theorem ptsToUninit_split_len (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ptsToUninit_add h

theorem ptsTo_u64_to_uninit (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (leBytes64 w)
  rwa [length_leBytes64] at h

theorem ptsTo_u128_to_uninit (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 := by
  have h := ptsTo_uninit_of_full p (leBytes128 w)
  rwa [length_leBytes128] at h

theorem add_bnd_v2 {p : BitVec 64} {off sz : Nat} (h : p.toNat + (off + sz) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; exact Nat.le_of_lt (BitVec.isLt _)
  · have hlt := p.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Low 64 bits of callee-saved SIMD register `v8` are preserved across a call that clobbers the
upper 64 bits (`v8.truncate 64 = 1#64` stays `1#64`). -/
theorem v8_after_call {v8 : BitVec 128} {hi : BitVec 64} (h : v8.truncate 64 = 1#64) :
    ((BitVec.zeroExtend 128 (v8.truncate 64) &&& 0xffffffffffffffff#128) |||
      BitVec.zeroExtend 128 hi <<< 64).truncate 64 = 1#64 := by
  rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i _; simp

/-! ## 5. Generic V2 `prost::encoding::message::merge` Postcondition, Soundness & Memory Engine -/

/-- Canonical V2 `wpBlock` postcondition for any single-alloca (`[sz]`) `prost::encoding::message::merge`
atom matching `prostMessageMergeUnifiedSpec`. -/
@[expose] def pmPost {M : Type}
    (msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (sz : Nat) : List VDec.IR.Val → SepProp :=
  fun retVals =>
    (match mergeMessage mergeField wt msg bs depth with
    | .ok (msg', bs') =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜AtomSep.ABI.V2.CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 0 = 0#64 ∧
          physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwnOut block msgPtr .full msg' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
    | .error _ =>
      ∃ₛ mErr : M, ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwnOut block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block (AtomSep.ABI.V2.CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 0) maxStack ∗
        heap physAfter slotsAfter) ∗
    ptsToUninit (ab 0) sz

/-- One-line OK-return discharge for any single-alloca `prost::encoding::message::merge` V2 proof. -/
theorem pm_ret_ok {M : Type}
    {msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {depth maxStack : Nat} {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {msg msg' : M} {bs bs' : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed pa sa : Nat}
    {ab : VDec.IR.AllocaId → BitVec 64} {sz : Nat}
    (hmm : mergeMessage mergeField wt msg bs depth = .ok (msg', bs'))
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    ptsToUninit (ab 0) sz ∗ msgOwnOut block msgPtr .full msg' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ⊢
    pmPost msgOwnOut mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr dataPtr
      dq msg bs physAvail slotsAvail physNeed slotsNeed ab sz [.i64 0#64] := by
  unfold pmPost; rw [hmm]; dsimp only
  iStart as [ha hm hc hd hh]
  iSplitR [ha]
  · iExists pa, sa; iSplit; · exact ⟨rfl, hpa, hsa⟩
    · iFrame
  · iExact ha

/-- One-line error-return discharge for any single-alloca `prost::encoding::message::merge` V2 proof. -/
theorem pm_ret_err {M : Type}
    {msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {depth maxStack : Nat} {msgPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64}
    {dq : Dfrac} {msg : M} (mErr : M) {bs : List (BitVec 8)} {e : DecodeErr}
    {physAvail slotsAvail physNeed slotsNeed pa sa : Nat}
    {ab : VDec.IR.AllocaId → BitVec 64} {sz : Nat}
    (hmm : mergeMessage mergeField wt msg bs depth = .error e)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    ptsToUninit (ab 0) sz ∗ msgOwnOut block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr maxStack ∗ heap pa sa ⊢
    pmPost msgOwnOut mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr dataPtr
      dq msg bs physAvail slotsAvail physNeed slotsNeed ab sz [.i64 errPtr] := by
  unfold pmPost; rw [hmm]; dsimp only
  iStart as [ha hm hb hs hd he hh]
  iSplitR [ha]
  · iExists mErr, pa, sa; iSplit; · exact ⟨hpa, hsa⟩
    · iFrame
  · iExact ha

/-- One-shot V2 soundness wrapper for ANY single-alloca (`[sz]`) `prost::encoding::message::merge`
atom: handles `prostMessageMergeV2Spec_toAbiSpec`, `AtomVeneersLoaded`, `ArgsMatchSig` for
`CallSig.c 3 1`, `AllocaBaseBoundsOk`, `allocasUninit`, `allAllocasNonNull`, and `pmPost`. -/
theorem liftFn_prostMerge_abiCallOk {M : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : VDec.IR.IRFn)
    (offs : List Nat) (sz : Nat)
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_no : AtomNoVeneers pl atom.id offs)
    (hdec : VDec.Lift.checkFnDecompiled atom m hints fn .sysv = true)
    (hframe : hints.layout.frameSize < stackNeed)
    (hbody : ∀ (ab : VDec.IR.AllocaId → BitVec 64) (wtVal : BitVec 64)
        (tailPost : List VDec.IR.Val → SepProp),
      (ab 0).toNat + sz ≤ 2 ^ 64 →
      wtVal.truncate 8 = wt.toU32.truncate 8 →
      depth ≤ RECURSION_LIMIT → bs.length < 2 ^ 62 →
      physNeed ≤ physAvail → slotsNeed ≤ slotsAvail →
      ctx ∗ ptsToUninit (ab 0) sz ∗
        msgOwnIn block msgPtr .full msg ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail ⊢
      VDec.V2.wpBlock onExit
        (CallCfg.ofFn pl m hints (stackNeed - hints.layout.frameSize) .sysv)
        fn ab
        (pmPost msgOwnOut mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr dataPtr
          dq msg bs physAvail slotsAvail physNeed slotsNeed ab sz)
        fn.entry [.i64 wtVal, .i64 msgPtr, .i64 bufPtrPtr] tailPost)
    (hall_ven : (atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || offs.contains r.offset) = true := by decide)
    (halloc : fn.allocas = [sz] := by decide)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : VDec.V2.checkFnCallSpecShape m hints fn
      (CallSig.c 3 1 stackNeed .sysv).argLocs (CallSig.c 3 1 stackNeed .sysv).retLocs = true :=
      by dsimp only [CallSig.c]; decide)
    (hstrong : VDec.V2.allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (prostMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [← prostMessageMergeV2Spec_toAbiSpec]
  have hven : ctx ⊢ AtomVeneersLoaded atom pl := atomVeneersLoaded_of_atomNoVeneers hven_no hall_ven
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack atom m hints fn
    (prostMessageMergeV2Spec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed stackNeed)
    (stackNeed - hints.layout.frameSize) hcode hven hdec ?_
    (hstack := by dsimp only [prostMessageMergeV2Spec, CallSpec.fn3, CallSig.c]; omega)
    (hnoGot := hnoGot) (hentry0 := hentry0)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
    (hchkShape := hchkShape) (hstrong := hstrong)
  intro ab args hab hmatch
  have hab0 : (ab 0).toNat + sz ≤ 2 ^ 64 := by
    have h0 := hab 0 sz (by rw [halloc]; rfl)
    have hu : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact Nat.le_trans h0.2 hu
  obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, args = [.i64 x0, .i64 x1, .i64 x2] := by
    have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := rfl
    dsimp only [VDec.V2.ArgsMatchSig, prostMessageMergeV2Spec, CallSpec.fn3, CallSig.c,
      AtomSep.ABI.V2.RegLoc.simds_zero, List.append_nil] at hmatch
    rw [hg3] at hmatch
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
    · exact False.elim hmatch
    · exact False.elim hmatch.2
    · exact False.elim hmatch.2.2
    · cases a0 with
      | i64 x0 =>
        cases a1 with
        | i64 x1 =>
          cases a2 with
          | i64 x2 => exact ⟨x0, x1, x2, rfl⟩
          | _ => exact False.elim hmatch.2.2.1
        | _ => exact False.elim hmatch.2.1
      | _ => exact False.elim hmatch.1
    · exact False.elim hmatch.2.2.2
  dsimp only [prostMessageMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
    VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64, List.map]
  iStart as [#hctx hpre halloc_u]
  iDestruct hpre as ⟨%hpure, hmsg, hbuf, hdata, hh⟩
  rcases hpure with ⟨hwt_tr, hx1, hx2, hdep, hbs_lt, hphys, hslots⟩
  subst x1; subst x2
  rw [halloc]
  have ha_eq : VDec.IR.allocasUninit ab [sz] 0 = (ptsToUninit (ab 0) sz ∗ emp) := rfl
  rw [ha_eq]
  iDestruct halloc_u as ⟨ha0, _⟩
  have hpost_eq : (fun retVals =>
      (match mergeMessage mergeField wt msg bs depth with
      | .ok (msg', bs') =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜AtomSep.ABI.V2.CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 0 = 0#64 ∧
            physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
          msgOwnOut block msgPtr .full msg' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
      | .error _ =>
        ∃ₛ mErr : M, ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
          msgOwnOut block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block (AtomSep.ABI.V2.CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 0) maxStack ∗
          heap physAfter slotsAfter) ∗
      (ptsToUninit (ab 0) sz ∗ emp)) =
    pmPost msgOwnOut mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr dataPtr
      dq msg bs physAvail slotsAvail physNeed slotsNeed ab sz := by
    funext retVals; dsimp only [pmPost]; rw [sepConj_emp]
  rw [hpost_eq]
  iApply (hbody ab x0 _ hab0 hwt_tr hdep hbs_lt hphys hslots)
  iFrame

/-! ## 6. Shared Cursor, Error-Kind Buffer, & Branch Helpers -/

theorem subCursor_expose_raw (bufPtrPtr slicePtr basePtr : BitVec 64) (baseBs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ⊢
      ⌜cur.length ≤ baseBs.length ∧ cur = baseBs.drop (baseBs.length - cur.length) ∧
        bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        basePtr.toNat + baseBs.length ≤ 2 ^ 64⌝ ∗
      ptsTo bufPtrPtr .full (leBytes64 slicePtr) ∗
      ptsTo slicePtr .full (leBytes64 (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length))) ∗
      ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) := by
  unfold ProstSubCursorOwn ProstBufCursorOwn
  iStart as [h]
  iDestruct h as ⟨%h1, h2⟩
  iDestruct h2 as ⟨%h3, hb, hs, hl⟩
  iSplit
  · exact ⟨h1.1, h1.2.2, h3.1, h3.2.1, h1.2.1⟩
  · iFrame

theorem subCursor_reclose_raw (bufPtrPtr slicePtr basePtr : BitVec 64) (baseBs cur : List (BitVec 8))
    (hle : cur.length ≤ baseBs.length) (hdrop : cur = baseBs.drop (baseBs.length - cur.length))
    (hbuf : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hslice : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbase : basePtr.toNat + baseBs.length ≤ 2 ^ 64) :
    ptsTo bufPtrPtr .full (leBytes64 slicePtr) ∗
      ptsTo slicePtr .full (leBytes64 (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length))) ∗
      ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ⊢
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur := by
  unfold ProstSubCursorOwn ProstBufCursorOwn
  have hd_bnd : (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64 := by
    by_cases hcur0 : cur.length = 0
    · rw [hcur0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  iStart as [hb hs hl]
  iSplit; · exact ⟨hle, hbase, hdrop⟩
  · iSplit; · exact ⟨hbuf, hslice, hd_bnd⟩
    · iFrame

theorem forget_bufCursor_v2 (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) := by
  unfold ProstBufCursorOwn
  iStart as [h]
  iDestruct h as ⟨%hp, hb, hs0, hs8⟩
  iMod (ptsTo_u64_to_uninit slicePtr dataPtr) with [hs0] as hu0
  iMod (ptsTo_u64_to_uninit (slicePtr + 8#64) (BitVec.ofNat 64 bs.length)) with [hs8] as hu8
  iModIntro
  have hs16 : (ptsToUninit slicePtr 8 ∗ ptsToUninit (slicePtr + 8#64) 8) = ptsToUninit slicePtr 16 :=
    (ptsToUninit_split_len slicePtr 8 8 (by decide)).symm
  rw [← hs16]; iFrame

theorem forget_subCursor_v2 (bufPtrPtr slicePtr basePtr : BitVec 64) (baseBs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) := by
  unfold ProstSubCursorOwn
  iStart as [h]
  iDestruct h as ⟨%h1, hbuf⟩
  iApply (forget_bufCursor_v2 bufPtrPtr slicePtr _ cur)
  iExact hbuf

theorem uninit_split_8 (p : BitVec 64) (sz : Nat) (h8 : 8 ≤ sz) (hsz : sz ≤ 2 ^ 64) :
    ptsToUninit p sz = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) (sz - 8)) := by
  have h := ptsToUninit_split_len p 8 (sz - 8) (by omega)
  rwa [Nat.add_sub_of_le h8] at h

theorem ptsTo_8_rejoin_uninit (p w : BitVec 64) (sz : Nat) (h8 : 8 ≤ sz) (hsz : sz ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 w) ∗ ptsToUninit (p + 8#64) (sz - 8) ⊢ |==> ptsToUninit p sz := by
  iStart as [hw hr]
  iMod (ptsTo_u64_to_uninit p w) with [hw] as hu8
  iModIntro
  rw [uninit_split_8 p sz h8 hsz]
  iFrame

theorem uninit_split_72 (p : BitVec 64) :
    ptsToUninit p 72 = (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 48) :=
  ptsToUninit_split_len p 24 48 (by decide)

theorem bv64_add16_8 (a : BitVec 64) : a + 16#64 + 8#64 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add16_9 (a : BitVec 64) : a + 16#64 + 9#64 = a + 25#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add16_10 (a : BitVec 64) : a + 16#64 + 10#64 = a + 26#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add16_16 (a : BitVec 64) : a + 16#64 + 16#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add16_ofNat (a : BitVec 64) (n : Nat) : a + 16#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (16 + n) := by
  rw [BitVec.add_assoc, show 16#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 16 + BitVec.ofNat 64 n from rfl, ← BitVec.ofNat_add]
theorem bv64_add24_8 (a : BitVec 64) : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add24_9 (a : BitVec 64) : a + 24#64 + 9#64 = a + 33#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add24_10 (a : BitVec 64) : a + 24#64 + 10#64 = a + 34#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add24_16 (a : BitVec 64) : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add24_ofNat (a : BitVec 64) (n : Nat) : a + 24#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (24 + n) := by
  rw [BitVec.add_assoc, show 24#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 24 + BitVec.ofNat 64 n from rfl, ← BitVec.ofNat_add]
theorem bv64_add224_8 (a : BitVec 64) : a + 224#64 + 8#64 = a + 232#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add224_9 (a : BitVec 64) : a + 224#64 + 9#64 = a + 233#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add224_10 (a : BitVec 64) : a + 224#64 + 10#64 = a + 234#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add224_16 (a : BitVec 64) : a + 224#64 + 16#64 = a + 240#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add224_ofNat (a : BitVec 64) (n : Nat) : a + 224#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (224 + n) := by
  rw [BitVec.add_assoc, show 224#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 224 + BitVec.ofNat 64 n from rfl, ← BitVec.ofNat_add]
theorem bv64_ofNat_16_8 : BitVec.ofNat 64 (16 + 8) = 24#64 := rfl
theorem bv64_ofNat_16_9 : BitVec.ofNat 64 (16 + 9) = 25#64 := rfl
theorem bv64_ofNat_16_10 : BitVec.ofNat 64 (16 + 10) = 26#64 := rfl
theorem bv64_ofNat_16_16 : BitVec.ofNat 64 (16 + 16) = 32#64 := rfl
theorem bv64_ofNat_24_8 : BitVec.ofNat 64 (24 + 8) = 32#64 := rfl
theorem bv64_ofNat_24_9 : BitVec.ofNat 64 (24 + 9) = 33#64 := rfl
theorem bv64_ofNat_24_10 : BitVec.ofNat 64 (24 + 10) = 34#64 := rfl
theorem bv64_ofNat_24_16 : BitVec.ofNat 64 (24 + 16) = 40#64 := rfl
theorem bv64_ofNat_224_8 : BitVec.ofNat 64 (224 + 8) = 232#64 := rfl
theorem bv64_ofNat_224_9 : BitVec.ofNat 64 (224 + 9) = 233#64 := rfl
theorem bv64_ofNat_224_10 : BitVec.ofNat 64 (224 + 10) = 234#64 := rfl
theorem bv64_ofNat_224_16 : BitVec.ofNat 64 (224 + 16) = 240#64 := rfl

theorem uninit_48_for_err8 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40) :=
  ptsToUninit_split_len p 8 40 (by decide)

theorem uninit_48_for_err10 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by
  have h1 := ptsToUninit_split_len p 8 40 (by decide)
  have h2 := ptsToUninit_split_len (p + 8#64) 1 39 (by decide)
  have h3 := ptsToUninit_split_len ((p + 8#64) + 1#64) 1 38 (by decide)
  have h9 : (p + 8#64) + 1#64 = p + 9#64 := by rw [BitVec.add_assoc]; rfl
  have h10 : (p + 9#64) + 1#64 = p + 10#64 := by rw [BitVec.add_assoc]; rfl
  rw [h9] at h3; rw [h10] at h3
  calc ptsToUninit p 48
      = ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40 := h1
    _ = ptsToUninit p 8 ∗ (ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 39) := by rw [h2, h9]
    _ = ptsToUninit p 8 ∗ (ptsToUninit (p + 8#64) 1 ∗ (ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38)) := by rw [h3]

theorem uninit_48_for_err16 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  have h1 := ptsToUninit_split_len p 8 40 (by decide)
  have h2 := ptsToUninit_split_len (p + 8#64) 8 32 (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16] at h2
  calc ptsToUninit p 48
      = ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40 := h1
    _ = ptsToUninit p 8 ∗ (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by rw [h2]

theorem trunc32_and_0xff (x : BitVec 64) :
    (x.truncate 32 &&& 0xff#32) = (x.truncate 8).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      show (0xff#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem pm_wt_ne2 {wt : WireType} {wtVal : BitVec 64}
    (htr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hne : (wtVal.truncate 32 &&& 0xff#32) ≠ 2#32) : wt ≠ .lengthDelimited := by
  intro heq; subst heq; apply hne
  rw [trunc32_and_0xff, htr]; rfl

theorem pm_wt_eq2 {wt : WireType} {wtVal : BitVec 64}
    (htr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (heq : (wtVal.truncate 32 &&& 0xff#32) = 2#32) : wt = .lengthDelimited := by
  rw [trunc32_and_0xff, htr] at heq
  cases wt <;> first | rfl | cases heq

theorem pm_and7_eq_wt_u64 {keyVal : BitVec 64} {wt : WireType}
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    keyVal &&& 7#64 = wt.toU32.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have htr := congrArg BitVec.toNat hwt_tr8
  have hwt_u32_lt : wt.toU32.toNat < 6 := by cases wt <;> decide
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htr
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact htr.symm

theorem pm_tag_trunc32_zext64 (t : BitVec 32) :
    (BitVec.zeroExtend 64 t).truncate 32 = t := by
  bv_omega

theorem pm_le_of_sub_cs {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64)
    (h : (len ≤ BitVec.ofNat 64 n)) : len.toNat ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h; exact h

theorem pm_lt_of_not_cs {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64)
    (h : ¬ (len ≤ BitVec.ofNat 64 n)) : n < len.toNat := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h; omega

theorem pm_sub_len_eq {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64) (hle : len.toNat ≤ n) :
    BitVec.ofNat 64 n - len = BitVec.ofNat 64 (n - len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact hle),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem subPState_z_eq_beq (x y : BitVec 64) : (AtomSep.subPState x y).z = (x == y) := by
  dsimp only [AtomSep.subPState, AtomSep.AddWithCarry]
  simp only [↓reduceIte]
  cases hx : (x == y)
  · simp only [beq_eq_false_iff_ne] at hx
    rw [beq_eq_false_iff_ne]; intro heq; apply hx
    have h1 := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
      BitVec.toNat_ofNat] at h1
    apply BitVec.eq_of_toNat_eq; omega
  · simp only [beq_iff_eq] at hx; subst hx
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
      BitVec.toNat_ofNat]; omega

theorem pm_ofNat_le_of_ls {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) :
    a ≤ b := by
  have hle : a % 2 ^ 64 ≤ b % 2 ^ 64 := by simpa [BitVec.le_def] using h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hle

theorem pm_ofNat_gt_of_ls {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false) :
    b < a := by
  have hgt : ¬ (a % 2 ^ 64 ≤ b % 2 ^ 64) := by simpa [BitVec.le_def] using h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hgt; omega

theorem pm_ofNat_ne_of_subPState {a b : Nat} (_ha : a < 2 ^ 64) (_hb : b < 2 ^ 64)
    (h : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) :
    a ≠ b := by
  intro heq; subst heq
  simp [ConditionHolds] at h

theorem pm_ofNat_eq_of_subPState {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false) :
    a = b := by
  simp only [ConditionHolds, subPState_z_eq_beq, Bool.not_eq_false', beq_iff_eq] at h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
  exact hn

theorem pm_tag_eq {tag k : BitVec 32} (h : (BitVec.zeroExtend 64 tag).truncate 32 = k) : tag = k :=
  (pm_tag_trunc32_zext64 tag).symm.trans h

theorem pm_tag_ne {tag k : BitVec 32} (h : (BitVec.zeroExtend 64 tag).truncate 32 ≠ k) : tag ≠ k :=
  fun heq => h ((pm_tag_trunc32_zext64 tag).trans heq)

theorem ptsTo_nil_intro (p : BitVec 64) : emp ⊢ ptsTo p .full [] := by
  rw [AtomSep.ptsTo_nil]; exact Entails.rfl

theorem ptsToU64_to_raw (p w : BitVec 64) : ptsToU64 p .full w ⊢ ptsTo p .full (leBytes64 w) :=
  Entails.rfl

theorem ptsToU32_to_raw (p : BitVec 64) (w : BitVec 32) :
    ptsToU32 p .full w ⊢ ptsTo p .full (leBytes32 w) := Entails.rfl

theorem raw_to_ptsToU64 (p w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ ptsToU64 p .full w := Entails.rfl

theorem raw_to_ptsToU32 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ ptsToU32 p .full w := Entails.rfl

theorem ptsTo_16_to_uninit (p : BitVec 64) (q : BitVec 128) :
    ptsTo p .full (leBytes128 q) ⊢ |==> ptsToUninit p 16 := by
  have h := ptsTo_uninit_of_full (addr := p) (bs := leBytes128 q)
  rwa [length_leBytes128] at h

theorem ptsTo_raw_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p bs.length :=
  ptsTo_uninit_of_full (addr := p) (bs := bs)

theorem uninit_split_at (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
  ptsToUninit_split_len p a b h

theorem uninit_rejoin_at (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ⊢ ptsToUninit p (a + b) :=
  AtomSep.Entails.of_eq (ptsToUninit_split_len p a b h).symm

theorem pm_errRem_eq (p w : BitVec 64) (tail : List (BitVec 8)) :
    ptsToUninit (p + BitVec.ofNat 64 (8 + tail.length)) (40 - tail.length) ⊢
      ptsToUninit (p + BitVec.ofNat 64 (leBytes64 w ++ tail).length) (48 - (leBytes64 w ++ tail).length) := by
  rw [List.length_append, AtomSep.length_leBytes64, show 48 - (8 + tail.length) = 40 - tail.length by omega]
  exact AtomSep.Entails.rfl

theorem pm_wt_ne0 {wt : WireType} {keyVal : BitVec 64}
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hne : keyVal &&& 7#64 ≠ 0#64) : wt ≠ .varint := by
  intro heq; subst heq; apply hne
  have h := pm_and7_eq_wt_u64 hwt_lt hwt_tr8
  simpa [WireType.toU32] using h

theorem pm_wt_eq0 {wt : WireType} {keyVal : BitVec 64}
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (heq : keyVal &&& 7#64 = 0#64) : wt = .varint := by
  have h := pm_and7_eq_wt_u64 hwt_lt hwt_tr8
  rw [heq] at h
  cases wt <;> first | rfl | cases h

theorem pm_tag_lt29 (keyVal : BitVec 64) : (keyVal.truncate 32 >>> 3).toNat < 2 ^ 29 := by
  rw [BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := Nat.mod_lt keyVal.toNat (show 0 < 2 ^ 32 by decide)
  omega

theorem pm_tag_gt_true {tag k : BitVec 32} (ht : tag.toNat < 2 ^ 29) (hk : k.toNat < 16)
    (h : ConditionHolds .GT (AtomSep.subPState ((BitVec.zeroExtend 64 tag).truncate 32) k) = true) :
    k.toNat < tag.toNat := by
  rw [pm_tag_trunc32_zext64, AtomSep.conditionHolds_GT_subPState] at h
  unfold BitVec.slt at h
  rw [decide_eq_true_eq, BitVec.toInt, BitVec.toInt] at h
  split at h <;> split at h <;> omega

theorem pm_tag_gt_false {tag k : BitVec 32} (ht : tag.toNat < 2 ^ 29) (hk : k.toNat < 16)
    (h : ConditionHolds .GT (AtomSep.subPState ((BitVec.zeroExtend 64 tag).truncate 32) k) = false) :
    tag.toNat ≤ k.toNat := by
  rw [pm_tag_trunc32_zext64, AtomSep.conditionHolds_GT_subPState] at h
  unfold BitVec.slt at h
  rw [decide_eq_false_iff_not, BitVec.toInt, BitVec.toInt] at h
  split at h <;> split at h <;> omega

private theorem conditionHolds_LE_eq_not_GT (p : PState) :
    ConditionHolds .LE p = !ConditionHolds .GT p := by
  cases p; unfold ConditionHolds
  cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> rfl

theorem pm_tag_le_true {tag k : BitVec 32} (ht : tag.toNat < 2 ^ 29) (hk : k.toNat < 16)
    (h : ConditionHolds .LE (AtomSep.subPState ((BitVec.zeroExtend 64 tag).truncate 32) k) = true) :
    tag.toNat ≤ k.toNat := by
  rw [conditionHolds_LE_eq_not_GT, Bool.not_eq_true'] at h
  exact pm_tag_gt_false ht hk h

theorem pm_tag_le_false {tag k : BitVec 32} (ht : tag.toNat < 2 ^ 29) (hk : k.toNat < 16)
    (h : ConditionHolds .LE (AtomSep.subPState ((BitVec.zeroExtend 64 tag).truncate 32) k) = false) :
    k.toNat < tag.toNat := by
  rw [conditionHolds_LE_eq_not_GT, Bool.not_eq_false'] at h
  exact pm_tag_gt_true ht hk h

theorem pm_err_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {errPtr : BitVec 64} {k : Nat} :
    ProstDecodeErrOwn block errPtr k ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k := by
  unfold ProstDecodeErrOwn
  apply sepExists_elim; intro kb; apply sepExists_elim; intro sc; apply sepExists_elim; intro es
  apply pure_sepConj_elim_left; intro hp
  refine pure_sepConj_intro_left hp.1 ?_
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ sc)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left hp Entails.rfl

theorem pm_join2_b8 (p : BitVec 64) (b0 b1 : BitVec 8) :
    ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1] ⊢ ptsTo (p + 8#64) .full [b0, b1] := by
  have h1 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)).symm
  have h9 : (p + 8#64) + BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = p + 9#64 := by
    rw [List.length_singleton, BitVec.add_assoc]; rfl
  rw [h9] at h1; dsimp only [List.cons_append, List.nil_append] at h1
  exact AtomSep.Entails.of_eq h1

theorem pm_join_errKind (p w : BitVec 64) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) :
    ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full tailBs ⊢
      ptsTo p .full (leBytes64 w ++ tailBs) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := tailBs)
    (by rw [length_leBytes64]; omega)).symm
  rw [length_leBytes64] at h
  exact AtomSep.Entails.of_eq h

theorem pm_errKind_tail_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) :
    let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length ≤ 48 ∧ 8 ≤ init.length ∧
      ∃ k' : Nat, k' < 11 ∧ init.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k') := by
  refine ⟨by simp; omega, by simp, k, hk, ?_⟩
  rw [List.take_append_of_le_length (by simp)]; simp

/-! ## 7. Clean Composable V2 Prost-Merge Tactic Macros -/

/-- Expose raw `ProstSubCursorOwn`, step `wp_steps`, and immediately reclose `ProstSubCursorOwn`. -/
macro "pm_step_subcur" bufPtrPtr:term "," slicePtr:term "," dataPtr:term "," bs:term "," cur:term "," hcur:ident : tactic => do
  let hcurW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hcur:ident)
  let hcurP : Lean.TSyntax `ipat ← `(ipat| $hcur:ident)
  `(tactic| (
    iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subCursor_expose_raw $bufPtrPtr $slicePtr $dataPtr $bs $cur)
      with [$hcurW] as [%hcb_sc hbp_sc hsp_sc hlp_sc]
    wp_steps
    iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subCursor_reclose_raw $bufPtrPtr $slicePtr $dataPtr $bs $cur
      hcb_sc.1 hcb_sc.2.1 hcb_sc.2.2.1 hcb_sc.2.2.2.1 hcb_sc.2.2.2.2)
      with [hbp_sc hsp_sc hlp_sc] as $hcurP))

meta def mkPmCall (hctx : Lean.Ident) (hspec spec hpure : Lean.Term)
    (specNm fnNm : Lean.Ident) (splitTac introTac : Lean.TSyntax `tactic) :
    Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic| (
    iDestruct ($hspec) with [#$hctx] as #hcall_pm
    wp_steps
    wp_call ($spec)
    dsimp only [$specNm:ident, $fnNm:ident, AtomSep.ABI.V2.CallSpec.a64,
      AtomSep.ABI.V2.CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    $splitTac:tactic
    · iSplit; · exact $hpure
      · iFrame
    $introTac:tactic; iClear hcall_pm))

/-- Discharge a `subDecodeVarintV2Spec` call cleanly in 1 line. -/
macro "pm_call_dv" hctx:ident "," hspec:term "," spec:term "," "[" hcur:ident hdata:ident hh:ident "]" "," hpure:term "=>" r0:ident r1:ident hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subDecodeVarintV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn1_pair)) (← `(tactic| iSplitL [$hcur $hdata $hh])) (← `(tactic| iIntros %$r0 %$r1 $hpost))

/-- Discharge a `subSkipFieldV2Spec` call cleanly in 1 line. -/
macro "pm_call_skip" hctx:ident "," hspec:term "," spec:term "," "[" hcur:ident hdata:ident hh:ident "]" "," hpure:term "=>" r0:ident hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subSkipFieldV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn4)) (← `(tactic| iSplitL [$hcur $hdata $hh])) (← `(tactic| iIntros %$r0 $hpost))

/-- Discharge a `subBytesMergeV2Spec` call cleanly in 1 line. -/
macro "pm_call_bytes" hctx:ident "," hspec:term "," spec:term "," "[" hv:ident hcur:ident hdata:ident hh:ident "]" "," hpure:term "=>" r0:ident hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subBytesMergeV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn3)) (← `(tactic| iSplitL [$hv $hcur $hdata $hh])) (← `(tactic| iIntros %$r0 $hpost))

/-- Discharge a `subMessageMergeV2Spec` call cleanly in 1 line. -/
macro "pm_call_submsg" hctx:ident "," hspec:term "," spec:term "," "[" hm:ident hcur:ident hdata:ident hh:ident "]" "," hpure:term "=>" r0:ident hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subMessageMergeV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn3)) (← `(tactic| iSplitL [$hm $hcur $hdata $hh])) (← `(tactic| iIntros %$r0 $hpost))

/-- Discharge a `prostErrPushWrapV2Spec` call cleanly in 1 line. -/
macro "pm_call_errPush" hctx:ident "," hspec:term "," spec:term "," "[" hbox:ident herr:ident hh:ident "]" "," hpure:term "=>" hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.prostErrPushWrapV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn5_void)) (← `(tactic| iSplitL [$hbox $herr $hh])) (← `(tactic| iIntros $hpost))

/-- Discharge a `prostErrFromUninitV2Spec` call cleanly in 1 line. -/
macro "pm_call_errFrom" hctx:ident "," hspec:term "," spec:term "," "[" hinit:ident hrem:ident hh:ident "]" "," hpure:term "=>" r0:ident hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.prostErrFromUninitV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn1)) (← `(tactic| iSplitL [$hinit $hrem $hh])) (← `(tactic| iIntros %$r0 $hpost))

/-- Discharge a `nestedByteVecGrowOneV2Spec` call cleanly in 1 line. -/
macro "pm_call_grow" hctx:ident "," hspec:term "," spec:term "," "[" hcap:ident hptr:ident hbody:ident hh:ident "]" "," hpure:term "=>" hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.nestedByteVecGrowOneV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn1_void)) (← `(tactic| iSplitL [$hcap $hptr $hbody $hh])) (← `(tactic| iIntros $hpost))

/-- Discharge a `dropGlueV2Spec` call cleanly in 1 line. -/
macro "pm_call_drop" hctx:ident "," hspec:term "," spec:term "," "[" hown:ident hh:ident "]" "," hpure:term "=>" hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.dropGlueV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn1_void)) (← `(tactic| iSplitL [$hown $hh])) (← `(tactic| iIntros $hpost))

/-- Discharge a `freeBlockNoRefundV2Spec` call cleanly in 1 line. -/
macro "pm_call_free" hctx:ident "," hspec:term "," spec:term "," "[" hbu:ident hblk:ident hh:ident "]" "," hpure:term "=>" hpost:ipat : tactic => do
  mkPmCall hctx hspec spec hpure (← `(ident| LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.freeBlockNoRefundV2Spec))
    (← `(ident| AtomSep.ABI.V2.CallSpec.fn3_void)) (← `(tactic| iSplitL [$hbu $hblk $hh])) (← `(tactic| iIntros $hpost))

/-- Discharge a `DecodeError::push` error-push block body up through rejoining `ptsToUninit errSlot 48`. -/
macro "pm_do_errPush" hctx:ident "," hspec:term "," spec:term ","
    errSlot:term "," boxPtr:term ","
    "[" hbox:ident ha40:ident herr:ident hh:ident "]" "," hpure:term
    "=>" paOut:ident saOut:ident hpe:ident ha48:ident herrOut:ipat hhOut:ipat : tactic => do
  let hboxW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hbox:ident)
  let ha40W : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $ha40:ident)
  let ha48P : Lean.TSyntax `ipat ← `(ipat| $ha48:ident)
  let paP : Lean.TSyntax `ipat ← `(ipat| %$paOut:ident)
  let saP : Lean.TSyntax `ipat ← `(ipat| %$saOut:ident)
  let hpeP : Lean.TSyntax `ipat ← `(ipat| %$hpe:ident)
  `(tactic| (
    iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.raw_to_ptsToU64 $errSlot $boxPtr)
      with [$hboxW] as hbox_u64
    pm_call_errPush $hctx, $hspec, $spec, [hbox_u64 $herr $hh], $hpure => hpost_push
    iDestruct hpost_push as ⟨$paP, $saP, $hpeP, hbox_out, $herrOut, $hhOut⟩
    have hpa_ep_pm := ($hpe).1
    have hsa_ep_pm := ($hpe).2
    iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.ptsToU64_to_raw $errSlot $boxPtr)
      with [hbox_out] as hbox_raw
    wp_steps
    have hrejoin_ep_pm := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.ptsTo_8_rejoin_uninit $errSlot $boxPtr 48 (by decide) (by decide)
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_8] at hrejoin_ep_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_8] at hrejoin_ep_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_8] at hrejoin_ep_pm
    iMod (hrejoin_ep_pm) with [hbox_raw $ha40W] as $ha48P))

/-- Normalize nested alloca error-slot offsets (`ab 0 + 16 + 8 -> ab 0 + 24`, etc.) in the goal. -/
macro "pm_norm_err_addrs" : tactic => `(tactic| (
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_8]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_9]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_10]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_16]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_ofNat]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_8]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_9]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_10]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_16]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_ofNat]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_8]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_9]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_10]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_16]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_ofNat]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_16_8]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_16_9]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_16_10]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_16_16]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_24_8]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_24_9]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_24_10]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_24_16]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_224_8]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_224_9]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_224_10]
  try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_ofNat_224_16]))

/-- Discharge a `DecodeError::from` call given `[h0, htail, hrem, hh]` (joining `h0` + `htail` via `pm_join_errKind`). -/
macro "pm_do_errFrom" hctx:ident "," hspec:term "," spec:term ","
    errSlot:term "," tagWord:term "," tailBs:term "," ht:term ","
    "[" h0:ident htail:ident hrem:ident hh:ident "]" "," hpure:term
    "=>" retFrom:ident ha48:ipat herrOut:ipat hhOut:ipat : tactic => do
  let h0W : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $h0:ident)
  let htailW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $htail:ident)
  let hremW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hrem:ident)
  `(tactic| (
    have hjoin_ef_pm := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_join_errKind $errSlot $tagWord $tailBs $ht
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_8] at hjoin_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_8] at hjoin_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_8] at hjoin_ef_pm
    iDestruct (hjoin_ef_pm) with [$h0W $htailW] as hinit_pm
    have hrem_ef_pm := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_errRem_eq $errSlot $tagWord $tailBs
    try dsimp only [List.length_cons, List.length_nil, Nat.add_zero] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_8] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_10] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_16] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_ofNat] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_8] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_10] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_16] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_ofNat] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_8] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_10] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_16] at hrem_ef_pm
    try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_ofNat] at hrem_ef_pm
    iDestruct (hrem_ef_pm) with [$hremW] as hrem_pm
    iDestruct ($hspec) with [#$hctx] as #hfrom_pm
    wp_steps
    wp_call ($spec)
    dsimp only [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.prostErrFromUninitV2Spec,
      AtomSep.ABI.V2.CallSpec.fn1, AtomSep.ABI.V2.CallSpec.a64,
      AtomSep.ABI.V2.CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hinit_pm hrem_pm $hh]
    · iSplit; · exact $hpure
      · pm_norm_err_addrs; iFrame
    iIntros %$retFrom hpost_from; iClear hfrom_pm
    iDestruct hpost_from as ⟨$ha48, $herrOut, $hhOut⟩
    wp_steps))

meta def mkPmSkipArm (isEq : Bool) (hctx : Lean.Ident) (hspec spec : Lean.Term)
    (hmsg hcur hdata hh : Lean.Ident) (hpure curF curM hprefix hdv0 hlen_le hgt hdk hloop_eq hb
      flexFn stepErrFn stepOkFn errRetFn : Lean.Term)
    (restOut hltOut hloopOut hbOut : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let hmsgW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hmsg:ident)
  let hcurP : Lean.TSyntax `ipat ← `(ipat| $hcur:ident)
  let hdataP : Lean.TSyntax `ipat ← `(ipat| $hdata:ident)
  let hhP : Lean.TSyntax `ipat ← `(ipat| $hh:ident)
  let errBranch ← if isEq then
      `(tactic| (
        wp_steps; wp_branch hzr
        · exfalso; exact hne0 (by simpa using hzr)
        · wp_steps; wp_jump
          iDestruct ($flexFn) with [$hmsgW] as hm_own
          iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.prostDecodeErrOwn_mono _ retSk (by decide : 0 ≤ 1))
            with [herr] as herr1
          iApply ($errRetFn hlin retSk pa' sa' e hmm (by omega) (by omega)); iFrame))
    else
      `(tactic| (
        wp_steps; wp_branch hnz
        · iDestruct ($flexFn) with [$hmsgW] as hm_own
          iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.prostDecodeErrOwn_mono _ retSk (by decide : 0 ≤ 1))
            with [herr] as herr1
          iApply ($errRetFn hlin retSk pa' sa' e hmm (by omega) (by omega)); iFrame
        · exfalso; exact hne0 (by simpa using hnz)))
  let okBranch ← if isEq then
      `(tactic| (wp_steps; wp_branch hzr; rotate_left; · simp [hpok] at hzr))
    else
      `(tactic| (wp_steps; wp_branch hnz; · simp [hpok] at hnz))
  `(tactic| (
    pm_call_skip $hctx, $hspec, $spec, [$hcur $hdata $hh], $hpure => retSk hpostSk
    rcases hsk_r : CryptoVerification.LibsignalSpqrV1.Proto.skipField _ _ _ _ with esk | $restOut
    · dsimp only; iDestruct hpostSk as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hpa_sk, hsa_sk⟩
      iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_err_ptr_ne_zero (errPtr := retSk) (k := 0))
        with [herr] as [%hne0 herr]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_field $hprefix $hdv0 $hlen_le $hgt $hdk
          ($stepErrFn esk hsk_r) $hloop_eq $hb
      $errBranch:tactic
    dsimp only; iDestruct hpostSk as ⟨%hpok, $hcurP, $hdataP, $hhP⟩
    have ⟨$hltOut, _⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeBase.skipField_suffix hsk_r
    $okBranch:tactic
    have ⟨$hloopOut, $hbOut⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_ok_of_field $hprefix $hgt $hdk
      (nextM := $curM) (rest' := $restOut) ($stepOkFn $restOut hsk_r) (costP := 0) (costS := 0) (nextF := $curF)
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (fun (h : LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.BudgetMode.linear = .canon) => nomatch h)
      (Nat.le_refl _) (Nat.le_refl _) $hloop_eq $hb
    try simp only [Nat.sub_zero] at $hbOut:ident))

/-- Discharge a `skip_field` block whose terminator is `.condBr (.neZero64 _) errBlk loopBlk`.
Closes the error branch via `errRet` and leaves ONLY the ok continuation goal with
`rest'`, `hlt_sk`, `hloop'`, `hb'` in the local context and updated `hcur`, `hdata`, `hh` in the IPM context! -/
macro "pm_skip_arm_ne" hctx:ident "," hspec:term "," spec:term ","
    "[" hmsg:ident hcur:ident hdata:ident hh:ident "]" "," hpure:term ","
    curF:term "," curM:term ","
    hprefix:term "," hdv0:term "," hlen_le:term "," hgt:term "," hdk:term ","
    hloop_eq:term "," hb:term ","
    "flexToOwn" ":=" flexFn:term ","
    "stepErr" ":=" stepErrFn:term ","
    "stepOk" ":=" stepOkFn:term ","
    "errRet" ":=" errRetFn:term
    "=>" restOut:ident hltOut:ident hloopOut:ident hbOut:ident : tactic =>
  mkPmSkipArm false hctx hspec spec hmsg hcur hdata hh hpure curF curM hprefix hdv0 hlen_le hgt hdk
    hloop_eq hb flexFn stepErrFn stepOkFn errRetFn restOut hltOut hloopOut hbOut

/-- Discharge a `skip_field` block whose terminator is `.condBr (.eqZero64 _) loopBlk errStubBlk`
(where `errStubBlk` jumps directly to `errRet`). Closes the error branch and leaves ONLY the ok
continuation goal with `rest'`, `hlt_sk`, `hloop'`, `hb'` in scope! -/
macro "pm_skip_arm_eq" hctx:ident "," hspec:term "," spec:term ","
    "[" hmsg:ident hcur:ident hdata:ident hh:ident "]" "," hpure:term ","
    curF:term "," curM:term ","
    hprefix:term "," hdv0:term "," hlen_le:term "," hgt:term "," hdk:term ","
    hloop_eq:term "," hb:term ","
    "flexToOwn" ":=" flexFn:term ","
    "stepErr" ":=" stepErrFn:term ","
    "stepOk" ":=" stepOkFn:term ","
    "errRet" ":=" errRetFn:term
    "=>" restOut:ident hltOut:ident hloopOut:ident hbOut:ident : tactic =>
  mkPmSkipArm true hctx hspec spec hmsg hcur hdata hh hpure curF curM hprefix hdv0 hlen_le hgt hdk
    hloop_eq hb flexFn stepErrFn stepOkFn errRetFn restOut hltOut hloopOut hbOut

/-- Discharge the entire 5-block prost `message::merge` loop header + key-decode cascade
(`cur ≤ lim` EOF/OK, `decodeVarint` key, `hi32 ≠ 0`, `wt ≥ 6`, `tag == 0`), leaving ONLY
the tag-dispatch block with `keyVal`, `rest`, `wt_f`, `tag`, `hgt`, `hlt_dv`, `hwt_lt`,
`hwt_tr8`, `hdk`, and the updated cursor/data/heap hypotheses `hcur`, `hdata`, `hh`! -/
macro "pm_loop_key_cascade"
    bufPtrPtr:term "," slicePtr:term "," dataPtr:term "," bs:term "," rest0:term "," len:term "," cur:term ","
    errSlot:term ","
    "[" hctx:ident ha48:ident hmsg:ident hcur:ident hdata:ident hh:ident "]" ","
    hprefix:term "," hdv0:term "," hr0_sub:term "," hr0_le:term "," hlen_le:term ","
    hcur_lt64:term "," hlim_lt64:term "," hloop_eq:term "," hb:term ","
    hspec_dv:term "," dvSpec:term "," hp_dv:term "," hs_dv:term ","
    "flexToOwn" ":=" flexFn:term ","
    "okRet" ":=" okFn:term ","
    "errRet" ":=" errRetFn:term ","
    "errStore" ":=" errStoreFn:term
    "=>" keyVal:ident rest:ident wt_f:ident tag:ident hgt:ident hlt_dv:ident hwt_lt:ident hwt_tr8:ident hdk:ident : tactic => do
  let ha48W : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $ha48:ident)
  let hmsgW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hmsg:ident)
  let hcurW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hcur:ident)
  let hcurP : Lean.TSyntax `ipat ← `(ipat| $hcur:ident)
  let hdataP : Lean.TSyntax `ipat ← `(ipat| $hdata:ident)
  let hhP : Lean.TSyntax `ipat ← `(ipat| $hh:ident)
  `(tactic| (
    pm_step_subcur $bufPtrPtr, $slicePtr, $dataPtr, $bs, $cur, $hcur
    wp_branch hls_pm
    · wp_steps; wp_branch hne_pm
      · have hle_lim := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_ofNat_le_of_ls $hcur_lt64 $hlim_lt64 hls_pm
        have hne_lim := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_ofNat_ne_of_subPState $hcur_lt64 $hlim_lt64 hne_pm
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ :=
          LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_eof $hprefix $hdv0 $hlen_le hle_lim hne_lim $hloop_eq $hb
        wp_steps; wp_jump
        iDestruct ($flexFn) with [$hmsgW] as hm_own
        iMod (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.forget_subCursor_v2 $bufPtrPtr $slicePtr $dataPtr $bs $cur)
          with [$hcurW] as [hbp' hsp']
        iDestruct (AtomSep.Entails.of_eq (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.uninit_48_for_err8 $errSlot))
          with [$ha48W] as [ha8 ha40]
        iApply ($errStoreFn hlin 8 (by decide) [] (by decide) e hmm hp_e hs_e hpa_rem hsa_rem)
        dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]
        pm_norm_err_addrs; iFrame; iApply (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.ptsTo_nil_intro _); iFrame
      · have heq_lim := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_ofNat_eq_of_subPState $hcur_lt64 $hlim_lt64 hne_pm
        have ⟨hmm, hpa_ok, hsa_ok⟩ :=
          LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_exit_ok $hprefix $hdv0 $hlen_le heq_lim $hloop_eq $hb
        iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeStep.prostSubCursorOwn_finish_ok
          $bufPtrPtr $slicePtr $dataPtr $bs $rest0 $cur ($len).toNat $hr0_sub $hr0_le $hlen_le heq_lim) with [$hcurW] as [%hfin_pm hbuf']
        rw [← hfin_pm] at hmm; rw [← hfin_pm]
        iDestruct ($flexFn) with [$hmsgW] as hm_own
        iApply ($okFn hmm hpa_ok hsa_ok); iFrame
    have $hgt := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_ofNat_gt_of_ls $hcur_lt64 $hlim_lt64 hls_pm
    pm_call_dv $hctx, $hspec_dv, $dvSpec, [$hcur $hdata $hh], ⟨rfl, $hp_dv, $hs_dv⟩ => ret0_pm ret1_pm hpostDv_pm
    rcases hdv_k_pm : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint $cur with edv | ⟨$keyVal, $rest⟩
    · dsimp only; iDestruct hpostDv_pm as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hret_dv_pm, hpa_dv_pm, hsa_dv_pm⟩
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
        LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk $hprefix $hdv0 $hlen_le $hgt
          (by simp [CryptoVerification.LibsignalSpqrV1.Proto.decodeKey, hdv_k_pm, Bind.bind, Except.bind, Except.toOption])
          $hloop_eq $hb
      wp_steps; wp_branch hbit_pm
      · iDestruct ($flexFn) with [$hmsgW] as hm_own
        iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.prostDecodeErrOwn_mono _ ret1_pm (by decide : 0 ≤ 1))
          with [herr] as herr1
        iApply ($errRetFn hlin ret1_pm pa' sa' e hmm (by omega) (by omega)); iFrame
      · exfalso; simp [hret_dv_pm] at hbit_pm
    dsimp only; iDestruct hpostDv_pm as ⟨%hpok, $hcurP, $hdataP, $hhP⟩
    have ⟨$hlt_dv, _⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeVarint_suffix hdv_k_pm
    wp_steps; wp_branch hbit_pm
    · exfalso; simp [hpok.1] at hbit_pm
    rw [hpok.2]; wp_steps; wp_branch hhi_pm
    · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ :=
        LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk $hprefix $hdv0 $hlen_le $hgt
          (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_err_of_hi32 hdv_k_pm (bne_iff_ne.mp hhi_pm))
          $hloop_eq $hb
      iDestruct ($flexFn) with [$hmsgW] as hm_own
      iMod (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.forget_subCursor_v2 $bufPtrPtr $slicePtr $dataPtr $bs $rest)
        with [$hcurW] as [hbp' hsp']
      iDestruct (AtomSep.Entails.of_eq (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.uninit_48_for_err16 $errSlot))
        with [$ha48W] as [ha8 [ha8b ha32]]
      pm_norm_err_addrs; wp_steps; wp_jump
      iApply ($errStoreFn hlin 4 (by decide) (Arm64.leBytes64 $keyVal) (by simp) e hmm hp_e hs_e hpa_rem hsa_rem)
      rw [AtomSep.length_leBytes64]; pm_norm_err_addrs; iFrame
    have hhi_eq : $keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi_pm
    wp_steps; wp_branch hwt6_pm
    · have hwt_ge : 6 ≤ ($keyVal &&& 7#64).toNat := by
        have hcs : 6#64 ≤ ($keyVal &&& 7#64) := by simpa using hwt6_pm
        rw [BitVec.le_def] at hcs; exact hcs
      obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ :=
        LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk $hprefix $hdv0 $hlen_le $hgt
          (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_err_of_wt_ge6 hdv_k_pm hhi_eq (by omega))
          $hloop_eq $hb
      iDestruct ($flexFn) with [$hmsgW] as hm_own
      iMod (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.forget_subCursor_v2 $bufPtrPtr $slicePtr $dataPtr $bs $rest)
        with [$hcurW] as [hbp' hsp']
      iDestruct (AtomSep.Entails.of_eq (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.uninit_48_for_err16 $errSlot))
        with [$ha48W] as [ha8 [ha8b ha32]]
      pm_norm_err_addrs; wp_steps; wp_jump
      iApply ($errStoreFn hlin 3 (by decide) (Arm64.leBytes64 ($keyVal &&& 7#64)) (by simp) e hmm hp_e hs_e hpa_rem hsa_rem)
      rw [AtomSep.length_leBytes64]; pm_norm_err_addrs; iFrame
    have $hwt_lt : ($keyVal &&& 7#64).toNat < 6 := by
      have hcs : ¬ (6#64 ≤ ($keyVal &&& 7#64)) := by simpa using hwt6_pm
      rw [BitVec.le_def] at hcs
      change ¬ (6 ≤ ($keyVal &&& 7#64).toNat) at hcs
      omega
    wp_steps; wp_branch htag0_pm
    · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ :=
        LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk $hprefix $hdv0 $hlen_le $hgt
          (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_err_of_zero_tag hdv_k_pm hhi_eq $hwt_lt (by simpa using htag0_pm))
          $hloop_eq $hb
      iDestruct ($flexFn) with [$hmsgW] as hm_own
      iMod (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.forget_subCursor_v2 $bufPtrPtr $slicePtr $dataPtr $bs $rest)
        with [$hcurW] as [hbp' hsp']
      iDestruct (AtomSep.Entails.of_eq (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.uninit_48_for_err8 $errSlot))
        with [$ha48W] as [ha8 ha40]
      wp_steps; wp_jump
      iApply ($errStoreFn hlin 5 (by decide) [] (by decide) e hmm hp_e hs_e hpa_rem hsa_rem)
      dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]
      pm_norm_err_addrs; iFrame; iApply (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.ptsTo_nil_intro _); iFrame
    have htag_ne0 : ($keyVal).truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0_pm
    obtain ⟨$wt_f, $hwt_tr8, _, _, $hdk⟩ :=
      LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_ok_of_checks hdv_k_pm hhi_eq $hwt_lt htag_ne0
    let $tag : BitVec 32 := ($keyVal).truncate 32 >>> 3))

/-- Discharge the standard entry `B0` + `B1` + `B2` for `Style B` atoms (`B5` wt≠2 stores tag 6 + 2B -> `B6` errFrom,
`B3` len>rem -> `B4` errStore -> `B6` errFrom). Leaves ONLY the `len ≤ rem` loop-entry goal! -/
macro "pm_entry_styleB"
    mf:term "," msg:term "," depth:term "," depth':term ","
    bufPtrPtr:term "," slicePtr:term "," dataPtr:term "," bs:term ","
    wt:ident "," wtVal:term "," hwt_tr:term "," errSlot:term ","
    "[" hctx:ident ha48:ident hmsg:ident hbuf:ident hdata:ident hh:ident "]" ","
    hprefix:term "," hcan:term "," hphys:ident "," hslots:ident ","
    deps:term "," hspec_dv:term "," dvSpec:term ","
    "flexToOwn" ":=" flexFn:term ","
    "errRet" ":=" errRetFn:term ","
    "errStore" ":=" errStoreFn:term ","
    "errFrom" ":=" errFromFn:term
    "=>" len:ident rest0:ident hdv0:ident hlt0:ident hr0_sub:ident hr0_lt64:ident hlen_le:ident hb0:ident hcur:ident : tactic => do
  let ha48W : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $ha48:ident)
  let hmsgW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hmsg:ident)
  let hbufW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hbuf:ident)
  let hcurW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hcur:ident)
  let hcurP : Lean.TSyntax `ipat ← `(ipat| $hcur:ident)
  let hdataP : Lean.TSyntax `ipat ← `(ipat| $hdata:ident)
  let hhP : Lean.TSyntax `ipat ← `(ipat| $hh:ident)
  `(tactic| (
    wp_steps; wp_branch hwt_ne_pm
    · have hwt_ne2 := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_wt_ne2 $hwt_tr (by simpa using hwt_ne_pm)
      have hlin := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.entry_err_wt_is_linear hwt_ne2 $hcan
      subst hlin
      have hmm : CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage $mf $wt $msg $bs $depth =
          .error (.unexpectedWireType .lengthDelimited $wt) := by
        simp [CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne2]
      dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgPhysNeedU] at $hphys:ident
      unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed at $hphys:ident
      rw [hmm] at $hphys:ident; dsimp only at $hphys:ident
      dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgSlotsNeedU] at $hslots:ident
      unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergeSlotsNeed
        LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed at $hslots:ident
      rw [hmm] at $hslots:ident; dsimp only at $hslots:ident
      iDestruct (AtomSep.Entails.of_eq (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.uninit_48_for_err10 $errSlot))
        with [$ha48W] as [ha8 [ha1a [ha1b ha38]]]
      pm_norm_err_addrs; wp_steps; wp_jump
      iDestruct ($flexFn) with [$hmsgW] as hm_own
      iMod (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.forget_bufCursor_v2 $bufPtrPtr $slicePtr $dataPtr $bs)
        with [$hbufW] as [hbp hsp]
      have hjoin_wt_pm := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_join2_b8 $errSlot (($wtVal).truncate 8) 2#8
      try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_8] at hjoin_wt_pm
      try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add16_9] at hjoin_wt_pm
      try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_8] at hjoin_wt_pm
      try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add24_9] at hjoin_wt_pm
      try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_8] at hjoin_wt_pm
      try rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.bv64_add224_9] at hjoin_wt_pm
      iDestruct (hjoin_wt_pm) with [ha1a ha1b] as htail2
      iApply ($errFromFn rfl $wt 6 (by decide) [($wtVal).truncate 8, 2#8] (by simp) (.unexpectedWireType .lengthDelimited $wt) hmm
        (by omega) (by omega)
        (by dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgPhysNeedU]; unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed; rw [hmm]; dsimp only; omega)
        (by dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgSlotsNeedU]; unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergeSlotsNeed LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed; rw [hmm]; dsimp only; omega))
      pm_norm_err_addrs; iFrame
    have hwt2 := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_wt_eq2 $hwt_tr (by simpa using hwt_ne_pm); subst hwt2
    have ⟨hp_dv0_pm, hs_dv0_pm⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.need_ge_varint_u $deps (by omega) $hphys $hslots
    iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.prostSubCursorOwn_init $bufPtrPtr $slicePtr $dataPtr $bs)
      with [$hbufW] as $hcurP
    pm_call_dv $hctx, $hspec_dv, $dvSpec, [$hcur $hdata $hh], ⟨rfl, hp_dv0_pm, hs_dv0_pm⟩ => ret0_pm ret1_pm hpostDv_pm
    rcases hdv0_pm : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint $bs with edv | ⟨$len, $rest0⟩
    · dsimp only; iDestruct hpostDv_pm as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hret_dv_pm, hpa_dv_pm, hsa_dv_pm⟩
      have hlin := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.entry_err_dv_is_linear hdv0_pm $hcan
      subst hlin
      have hmm : CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage $mf .lengthDelimited $msg $bs $depth = .error edv := by
        simp [CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, hdv0_pm]
      dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgPhysNeedU] at $hphys:ident
      unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed at $hphys:ident
      rw [hmm] at $hphys:ident; dsimp only at $hphys:ident
      dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgSlotsNeedU] at $hslots:ident
      unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergeSlotsNeed
        LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed at $hslots:ident
      rw [hmm] at $hslots:ident; dsimp only at $hslots:ident
      wp_steps; wp_branch hbit_pm
      · iDestruct ($flexFn) with [$hmsgW] as hm_own
        iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.prostDecodeErrOwn_mono _ ret1_pm (by decide : 0 ≤ 1))
          with [herr] as herr1
        iApply ($errRetFn rfl ret1_pm pa' sa' edv hmm
          (by dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgPhysNeedU]; unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgSlotsNeedU]; unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergeSlotsNeed LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed; rw [hmm]; dsimp only; omega))
        iFrame
      · exfalso; simp [hret_dv_pm] at hbit_pm
    have $hdv0 := hdv0_pm
    dsimp only; iDestruct hpostDv_pm as ⟨%hpok, $hcurP, $hdataP, $hhP⟩
    have ⟨$hlt0, $hr0_sub⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeVarint_suffix $hdv0
    have $hr0_lt64 : ($rest0).length < 2 ^ 64 := by omega
    wp_steps; wp_branch hbit_pm
    · exfalso; simp [hpok.1] at hbit_pm
    rw [hpok.2]
    pm_step_subcur $bufPtrPtr, $slicePtr, $dataPtr, $bs, $rest0, $hcur
    wp_branch hcs_pm
    rotate_left
    · have hlt_len := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_lt_of_not_cs $hr0_lt64 (by simpa using hcs_pm)
      have hlin := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.entry_err_len_is_linear $hdv0 hlt_len $hcan
      subst hlin
      obtain ⟨e, hmm⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeStep.mergeMessage_of_bin_none $hprefix
        (show CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin $mf .lengthDelimited $msg $bs $depth' = none by
          unfold CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin
          simp [$hdv0:term, Except.toOption, hlt_len])
      dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgPhysNeedU] at $hphys:ident
      unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed at $hphys:ident
      rw [hmm] at $hphys:ident; dsimp only at $hphys:ident
      dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgSlotsNeedU] at $hslots:ident
      unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergeSlotsNeed
        LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed at $hslots:ident
      rw [hmm] at $hslots:ident; dsimp only at $hslots:ident
      wp_steps; wp_jump
      iDestruct ($flexFn) with [$hmsgW] as hm_own
      iMod (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.forget_subCursor_v2 $bufPtrPtr $slicePtr $dataPtr $bs $rest0)
        with [$hcurW] as [hbp' hsp']
      iDestruct (AtomSep.Entails.of_eq (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.uninit_48_for_err8 $errSlot))
        with [$ha48W] as [ha8 ha40]
      iApply ($errStoreFn rfl .lengthDelimited 7 (by decide) [] (by decide) e hmm
        (by omega) (by omega)
        (by dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgPhysNeedU]; unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed; rw [hmm]; dsimp only; omega)
        (by dsimp only [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.msgSlotsNeedU]; unfold LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergeSlotsNeed LibsignalBinary.Proofs.Spqr.ProtoMergeBase.mergePhysNeed; rw [hmm]; dsimp only; omega))
      dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]
      pm_norm_err_addrs; iFrame; iApply (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.ptsTo_nil_intro _); iFrame
    have $hlen_le := LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_le_of_sub_cs $hr0_lt64 (by simpa using hcs_pm)
    have $hb0 := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopBudgetU_init $hprefix $hdv0 $hlen_le $hcan $hphys $hslots
    rw [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.pm_sub_len_eq $hr0_lt64 $hlen_le]))

/-- Discharge the standard entry `B0` + `B1` + `B2` for `Style A` atoms (`B4` wt≠2 -> `B5` errStore,
`B3` len>rem -> `B5` errStore). Delegates directly to `pm_entry_styleB` with `errFrom := errStore`. -/
macro "pm_entry_styleA"
    mf:term "," msg:term "," depth:term "," depth':term ","
    bufPtrPtr:term "," slicePtr:term "," dataPtr:term "," bs:term ","
    wt:ident "," wtVal:term "," hwt_tr:term "," errSlot:term ","
    "[" hctx:ident ha48:ident hmsg:ident hbuf:ident hdata:ident hh:ident "]" ","
    hprefix:term "," hcan:term "," hphys:ident "," hslots:ident ","
    deps:term "," hspec_dv:term "," dvSpec:term ","
    "flexToOwn" ":=" flexFn:term ","
    "errRet" ":=" errRetFn:term ","
    "errStore" ":=" errStoreFn:term
    "=>" len:ident rest0:ident hdv0:ident hlt0:ident hr0_sub:ident hr0_lt64:ident hlen_le:ident hb0:ident hcur:ident : tactic =>
  `(tactic| pm_entry_styleB $mf, $msg, $depth, $depth', $bufPtrPtr, $slicePtr, $dataPtr, $bs,
    $wt, $wtVal, $hwt_tr, $errSlot, [$hctx $ha48 $hmsg $hbuf $hdata $hh],
    $hprefix, $hcan, $hphys, $hslots, $deps, $hspec_dv, $dvSpec,
    flexToOwn := $flexFn, errRet := $errRetFn, errStore := $errStoreFn, errFrom := $errStoreFn
    => $len $rest0 $hdv0 $hlt0 $hr0_sub $hr0_lt64 $hlen_le $hb0 $hcur)

end LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
