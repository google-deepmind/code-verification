/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5SkipFieldDecomp
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase

/-!
# SPQR v1.6.0 `prost::encoding::skip_field` Contract (`ProtoVarintSkip`)

Proves the `0-sorry` `AbiCallOk` contract `prost_skip_field_atom_ok` for `skipFieldAtom`
against `prostSkipFieldSpec` (`LibsignalBinary`) via ProofLib V5 (`ProofLib.Arm64.V5`)
and depth-indexed self-recursion (`Arm64ProgLinkedDepth` / `wpProgCallN`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintSkip

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append)
open AtomSep.ABI.V2 (CallSig AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (Val V4CallSpec BlockId SymId AllocaId wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch callConvToCallSig? aapcs64CallConv)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg midAllocaRes wpProgCallN progArchN wpBlockTerm_loop_gen)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinkedDepth arm64ExtSound_empty
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinkedDepth_single
  abiCallOk_of_wpProgCallN_noTpidr ptsToU64_to_uninit bupd_pair)
open GeneratedLean.VDec.SpqrV5SkipFieldDecomp (spqrSkipField_cc spqrSkipField_ccTable
  spqrSkipField_hints spqrSkipField_l2 spqrSkipField_lowerSoundWith)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr MIN_TAG decodeVarint decodeKey
  dropExact skipGroupLoop skipFieldNonGroup skipFieldAux skipField)
open LibsignalBinary.Proofs.Spqr.Defs (extProstDecodeErrorFromSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstKindNonOwning
  ProstDecodeErrOwn prostDecodeVarintSpec prostSkipFieldSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (decodeVarintAtom skipFieldAtom skipFieldOffs
  veneersNone ProtoEncodePlacement ProtoVarintCodeCtx veneer_none_of_all
  prostDecodeErrOwn_of_inner_zero)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (cursor_advance_bound
  decodeVarintAux_ok_drop)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDec (prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase (dropExact_ok_of_le dropExact_err_of_gt
  drop_chain suffix_of_drop_k skipFieldAux_ok_suffix skipGroupLoop_fuel_irrel
  skipGroupLoop_of_decodeVarint_err cursor_chain_ptr ptsTo_split_at_drop
  prostDecodeErrOwn_peek_nz wireType_ofU64_of_lt6 wireType_ofU64_of_ge6
  key_hi32_iff lsr_w_3_eq_innerTag)
open LibsignalBinary.Proofs.Wire.Prost (ProstDecodeErrorInnerOwn prostDecodeErrorFromSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)

/-! ## 1. ProofLib V5 Environment, Callee Specs, & Depth-Indexed Linking -/

private structure DecVarintIdx where
  curPtr : BitVec 64
  s : List (BitVec 8)
  hs_lt : s.length < 2 ^ 64

private structure ErrFromIdx where
  kindPtr : BitVec 64
  kindBytes : List (BitVec 8)
  pa : Nat
  sa : Nat

private def skipSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintAtom.id
  | 1 => pl.symAddr extProstDecodeErrorFromSym
  | 2 => pl.atomAddr skipFieldAtom.id
  | _ => 0#64

private def skipStackOf (allocStackNeed d : Nat) : SymId → Nat
  | 0 => 160 + allocStackNeed
  | 1 => 32 + allocStackNeed
  | 2 => 96 * d + 160 + allocStackNeed
  | _ => 0

private def decVarintPre (heap : Nat → Nat → SepProp) (bufPtrPtr slicePtr : BitVec 64)
    (dq : Dfrac) (physAvail slotsAvail : Nat) (idx : DecVarintIdx) : List (BitVec 64) → SepProp
  | [x0] =>
    ⌜x0 = bufPtrPtr ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr idx.curPtr idx.s ∗
    ptsTo idx.curPtr dq idx.s ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def decVarintPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr : BitVec 64) (dq : Dfrac) (physAvail slotsAvail : Nat)
    (idx : DecVarintIdx) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0, r1] =>
    match decodeVarint idx.s with
    | .ok (val, s') =>
      ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (idx.curPtr + BitVec.ofNat 64 (idx.s.length - s'.length)) s' ∗
      ptsTo idx.curPtr dq idx.s ∗ heap physAvail slotsAvail
    | .error _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜r0 = 1#64 ∧ physAvail - mallocPhysCost 72 ≤ physAfter ∧
          slotsAvail - mallocSlotsCost 72 ≤ slotsAfter⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo idx.curPtr dq idx.s ∗ ProstDecodeErrOwn block r1 0 ∗ heap physAfter slotsAfter
  | _, _ => ⌜False⌝

private def errFromPre (heap : Nat → Nat → SepProp) (idx : ErrFromIdx) : List (BitVec 64) → SepProp
  | [x0] =>
    ⌜x0 = idx.kindPtr ∧ idx.kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ idx.kindBytes.length = 48 ∧
      mallocPhysCost 72 ≤ idx.pa ∧ mallocSlotsCost 72 ≤ idx.sa⌝ ∗
    ptsTo idx.kindPtr .full idx.kindBytes ∗ heap idx.pa idx.sa
  | _ => ⌜False⌝

private def errFromPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (idx : ErrFromIdx) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0] =>
    ptsTo idx.kindPtr .full idx.kindBytes ∗
    ProstDecodeErrorInnerOwn block r0 idx.kindBytes 0 [] ∗
    heap (idx.pa - mallocPhysCost 72) (idx.sa - mallocSlotsCost 72)
  | _, _ => ⌜False⌝

private def skipExtEnv (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bufPtrPtr slicePtr : BitVec 64)
    (dq : Dfrac) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  let base := Arm64EnvCtx.empty (skipSymAddr pl) spqrSkipField_ccTable
  (base.withCallFam 0 1 fun idx =>
      mkV4GprSpec 1 1 2 (decVarintPre heap bufPtrPtr slicePtr dq physAvail slotsAvail idx)
        (decVarintPost heap block bufPtrPtr slicePtr dq physAvail slotsAvail idx)).withCallFam
    1 2 fun idx => mkV4GprSpec 2 1 1 (errFromPre heap idx) (errFromPost heap block idx)

private def skipProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := spqrSkipField_l2, cc := 0 }

private theorem skipField_relocs_covered :
    (skipFieldAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || skipFieldOffs.contains r.offset) = true := by
  decide +kernel

private theorem skipField_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hven : veneersNone pl skipFieldAtom.id skipFieldOffs = true) :
    ctx ⊢ AtomVeneersLoaded skipFieldAtom pl := by
  refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp) (Entails.trans (sepConj_elim_right ctx emp) ?_)
  refine atomVeneersLoaded_of_relocs fun r hmem hkind => ?_
  have hall := List.all_eq_true.mp skipField_relocs_covered r hmem
  exact veneer_none_of_all hven (by rcases hkind with hk | hk <;> simp [hk] at hall <;> exact hall)

private theorem skipField_cc_eq : spqrSkipField_cc = aapcs64CallConv 4 1 0 0 false := rfl
private theorem skipField_ccTable_0 : spqrSkipField_ccTable.lookup 0 = some (aapcs64CallConv 4 1 0 0 false) := rfl
private theorem skipField_ccTable_1 : spqrSkipField_ccTable.lookup 1 = some (aapcs64CallConv 1 2 0 0 false) := rfl
private theorem skipField_ccTable_2 : spqrSkipField_ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := rfl

private theorem skipLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr : BitVec 64) (dq : Dfrac) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl)
    (hven : veneersNone pl skipFieldAtom.id skipFieldOffs = true)
    (hdec_varint : ∀ (curPtr : BitVec 64) (s : List (BitVec 8)), s.length < 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
        (prostDecodeVarintSpec heap block bufPtrPtr slicePtr curPtr dq s
          physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed)))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa allocStackNeed)) :
    Arm64ProgLinkedDepth onExit ctx skipProg
      (skipExtEnv pl heap block bufPtrPtr slicePtr dq physAvail slotsAvail)
      (skipStackOf allocStackNeed) .sysv := by
  have hExt : ∀ d, Arm64ExtSound onExit ctx
      (skipExtEnv pl heap block bufPtrPtr slicePtr dq physAvail slotsAvail)
      (skipStackOf allocStackNeed d) .sysv := fun d =>
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun idx => prostDecodeErrorFromSpec heap block idx.kindPtr .full idx.kindBytes idx.pa idx.sa allocStackNeed)
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (abiSpec := fun idx => prostDecodeVarintSpec heap block bufPtrPtr slicePtr idx.curPtr dq idx.s
          physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed))
        (arm64ExtSound_empty (skipSymAddr pl) spqrSkipField_ccTable (skipStackOf allocStackNeed d))
        skipField_ccTable_1 (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
        (fun idx => by simpa [Arm64EnvCtx.empty, skipSymAddr] using hdec_varint idx.curPtr idx.s idx.hs_lt))
      skipField_ccTable_2 (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
      (fun idx => by simpa [Arm64EnvCtx.empty, skipSymAddr] using herr_from idx.kindPtr idx.kindBytes idx.pa idx.sa)
  refine arm64ProgLinkedDepth_single (hExt := hExt) (hCc := skipField_ccTable_0)
    (hLower := fun d envCtx _ _ _ hEnv => ?_)
  have hStackEq : spqrSkipField_hints.frameSize + (96 * d + 160 + allocStackNeed) =
      skipStackOf allocStackNeed (d + 1) 2 := by
    change 96 + (96 * d + 160 + allocStackNeed) = 96 * (d + 1) + 160 + allocStackNeed; omega
  rw [← hStackEq, ← skipField_cc_eq]
  refine (spqrSkipField_lowerSoundWith onExit pl ctx envCtx (96 * d + 160 + allocStackNeed)
    (fun desc => skipStackOf allocStackNeed d desc.sym) hcode (skipField_veneers_loaded hven)
    (fun desc hmem => by
      simp only [spqrSkipField_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp only [skipStackOf] <;> omega)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [spqrSkipField_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hFn := hEnv 0 1 calleeCc sig spec (by simpa [skipExtEnv, Arm64EnvCtx.empty] using hLk) hSig hCall
        have hid : decodeVarintAtom.id =
            LibsignalBinary.Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId := rfl
        exact ⟨rfl, by simpa [skipExtEnv, Arm64EnvCtx.empty, skipSymAddr, hid] using hFn⟩
      · have hFn := hEnv 1 2 calleeCc sig spec (by simpa [skipExtEnv, Arm64EnvCtx.empty] using hLk) hSig hCall
        exact ⟨rfl, by simpa [skipExtEnv, Arm64EnvCtx.empty, skipSymAddr, extProstDecodeErrorFromSym] using hFn⟩
      · have hFn := hEnv 2 0 calleeCc sig spec (by simpa [skipExtEnv, Arm64EnvCtx.empty] using hLk) hSig hCall
        exact ⟨rfl, by simpa [skipExtEnv, Arm64EnvCtx.empty, skipSymAddr, skipFieldAtom] using hFn⟩)).forget

/-! ## 2. V5 Specification Predicates & Shared Block Helpers -/

private def skipPre (heap : Nat → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (tag : BitVec 32) (depth : Nat) : List Val → SepProp
  | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3] =>
    ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1.truncate 32 = tag ∧ x2 = bufPtrPtr ∧
      x3.truncate 32 = BitVec.ofNat 32 depth ∧ depth < 2 ^ 32 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def skipPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (wt : WireType) (tag : BitVec 32) (depth : Nat) :
    List Val → SepProp
  | [.int .w64 r0] =>
    match skipField wt tag bs depth with
    | .ok bs' =>
      ⌜r0 = 0#64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | .error _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - mallocPhysCost 72 ≤ physAfter ∧ slotsAvail - mallocSlotsCost 72 ≤ slotsAfter⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap physAfter slotsAfter
  | _ => ⌜False⌝

private abbrev skipBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (wt : WireType) (tag : BitVec 32) (depth d : Nat)
    (ab : AllocaId → BitVec 64) (blk : BlockId) (args : List Val) : SepProp :=
  let ext := skipExtEnv pl heap block bufPtrPtr slicePtr dq physAvail slotsAvail
  let post := fun rets => |==> (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
    skipPost heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail wt tag depth rets)
  wpBlockTerm (progArchN arm64V4Arch .erased skipProg ext { tlsBase := 0#64 }
    (fun o _ => onExit o) d) .erased ext { tlsBase := 0#64 } spqrSkipField_l2 ab
    post post (fun o _ => onExit o) blk args

private theorem blk16_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd spqrSkipField_l2 4 16 false = true := by decide +kernel

private theorem blk17_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd spqrSkipField_l2 4 17 false = true := by decide +kernel

section SkipHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  {bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
  {physAvail slotsAvail : Nat} {wt : WireType} {tag : BitVec 32} {depth d : Nat}
  {ab : AllocaId → BitVec 64}

private theorem cursor_intro {curPtr : BitVec 64} {curBs : List (BitVec 8)}
    (hb1 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hb2 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hb3 : curPtr.toNat + curBs.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs :=
  pure_sepConj_intro_left ⟨hb1, hb2, hb3⟩ (Entails.refl _)

private theorem skip_cursor_elim {Q : SepProp} {curPtr : BitVec 64} {curBs : List (BitVec 8)}
    (h : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 → slicePtr.toNat + 16 ≤ 2 ^ 64 →
      curPtr.toNat + curBs.length ≤ 2 ^ 64 →
      (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢ Q) :
    (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢ Q := by
  dsimp only [ProstBufCursorOwn]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        curPtr.toNat + curBs.length ≤ 2 ^ 64⌝ ∗
        (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)) ?_
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => h h1 h2 h3

private theorem cursor_repack_skip {Q : SepProp} {curPtr : BitVec 64} {curBs : List (BitVec 8)}
    (hb1 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hb2 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hb3 : curPtr.toNat + curBs.length ≤ 2 ^ 64)
    (h : (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
        ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢ Q) :
    (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢ Q :=
  Entails.trans (by sep_perm :
      _ ⊢ midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
        (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length)) ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (cursor_intro hb1 hb2 hb3))) h)

private theorem err_exists_elim {φ : Nat → Nat → Prop} {P : Nat → Nat → SepProp} {R Q : SepProp}
    (h : ∀ pa' sa', φ pa' sa' → (P pa' sa' ∗ R) ⊢ Q) :
    ((∃ₛ pa' sa' : Nat, ⌜φ pa' sa'⌝ ∗ P pa' sa') ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
  refine Entails.trans (by sep_perm : (⌜φ pa' sa'⌝ ∗ P pa' sa') ∗ R ⊢ ⌜φ pa' sa'⌝ ∗ (P pa' sa' ∗ R)) ?_
  exact pure_sepConj_elim_left (h pa' sa')

private theorem err_post_intro {errPtr : BitVec 64} {pa' sa' : Nat} {err : DecodeErr}
    (hskip : skipField wt tag bs depth = .error err)
    (hpa : physAvail - mallocPhysCost 72 ≤ pa') (hsa : slotsAvail - mallocSlotsCost 72 ≤ sa') :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa') ⊢
    skipPost heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail wt tag depth
      [.int .w64 errPtr] := by
  dsimp only [skipPost]; rw [hskip]
  refine Entails.trans ?_ (sepExists_intro _ pa')
  refine Entails.trans ?_ (sepExists_intro _ sa')
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (Entails.refl _)

private theorem cursor_forget_bupd {R Q : SepProp} {curPtr : BitVec 64} {curBs : List (BitVec 8)}
    (hElim : (|==> Q) ⊢ Q)
    (h : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ R) ⊢ Q) :
    (ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗ R) ⊢ Q := by
  dsimp only [ProstBufCursorOwn]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        curPtr.toNat + curBs.length ≤ 2 ^ 64⌝ ∗
        (ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length)) ∗
        (ptsToU64 bufPtrPtr .full slicePtr ∗ R)) (pure_sepConj_elim_left fun _ => ?_)
  have hF : (ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      |==> ptsToUninit slicePtr 16 :=
    Entails.trans (bupd_pair (ptsToU64_to_uninit slicePtr curPtr) (ptsToU64_to_uninit (slicePtr + 8#64) _))
      (AtomSep.bupd_mono (Entails.of_eq (AtomSep.ptsToUninit_add (addr := slicePtr) (m := 8) (n := 8) (by omega)).symm))
  exact Entails.trans (sepConj_mono_left _ hF)
    (Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (AtomSep.bupd_mono (Entails.trans (by sep_perm) h)) hElim))

private theorem decVarint_ext (curPtr : BitVec 64) (s : List (BitVec 8)) (hs_lt : s.length < 2 ^ 64) :
    (skipExtEnv pl heap block bufPtrPtr slicePtr dq physAvail slotsAvail).calls 0 1
      (mkV4GprSpec 1 1 2 (decVarintPre heap bufPtrPtr slicePtr dq physAvail slotsAvail ⟨curPtr, s, hs_lt⟩)
        (decVarintPost heap block bufPtrPtr slicePtr dq physAvail slotsAvail ⟨curPtr, s, hs_lt⟩)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1
    (fun idx => mkV4GprSpec 1 1 2
      (decVarintPre heap bufPtrPtr slicePtr dq physAvail slotsAvail idx)
      (decVarintPost heap block bufPtrPtr slicePtr dq physAvail slotsAvail idx))
    (DecVarintIdx.mk curPtr s hs_lt))

private theorem blk11_err {errPtr : BitVec 64} {pa' sa' : Nat} {err : DecodeErr}
    (hskip : skipField wt tag bs depth = .error err)
    (hpa : physAvail - mallocPhysCost 72 ≤ pa') (hsa : slotsAvail - mallocSlotsCost 72 ≤ sa') :
    (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa') ⊢
    skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail wt tag depth d ab 11 [.int .w64 errPtr] := by
  prog_enter; prog_steps_block; prog_reclaim
  exact Entails.trans (by sep_perm) (err_post_intro hskip hpa hsa)

private theorem blk17_err_uninit {headBytes : List (BitVec 8)} {err : DecodeErr}
    (hskip : skipField wt tag bs depth = .error err) (hkind : ProstKindNonOwning headBytes)
    (hle8 : 8 ≤ headBytes.length) (hle48 : headBytes.length ≤ 48)
    (hbudget : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail) :
    (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full headBytes ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 headBytes.length) (48 - headBytes.length) ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail wt tag depth d ab 17 [] := by
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (ab 0 + BitVec.ofNat 64 headBytes.length) (48 - headBytes.length) ∗
        ptsTo (ab 0) .full headBytes ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)
    ((ProofLib.Core.V5.instElimUninitWpOpsProgCallN arm64V4Arch skipProg _ _ ab _ d 1 2 [0] [] _ _).elim_uninit
      _ _ _ fun tail htail => ?_)
  have hlen48 : (headBytes ++ tail).length = 48 := by simp [htail]; omega
  have hkind' : ProstKindNonOwning (headBytes ++ tail) := by
    rcases hkind with ⟨k, hk, htake⟩
    exact ⟨k, hk, by rw [List.take_append_of_le_length hle8]; exact htake⟩
  have hMerge := (ptsTo_append (addr := ab 0) (dq := .full) (bs1 := headBytes) (bs2 := tail) (by omega)).symm
  have hExt := Arm64EnvCtx.withCallFam_self
    ((Arm64EnvCtx.empty (skipSymAddr pl) spqrSkipField_ccTable).withCallFam 0 1 fun idx =>
      mkV4GprSpec 1 1 2 (decVarintPre heap bufPtrPtr slicePtr dq physAvail slotsAvail idx)
        (decVarintPost heap block bufPtrPtr slicePtr dq physAvail slotsAvail idx))
    1 2 (fun idx => mkV4GprSpec 2 1 1 (errFromPre heap idx) (errFromPost heap block idx))
    (ErrFromIdx.mk (ab 0) (headBytes ++ tail) physAvail slotsAvail)
  refine Entails.trans (by
      change (ptsTo (ab 0 + BitVec.ofNat 64 headBytes.length) .full tail ∗
        ptsTo (ab 0) .full headBytes ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢ _
      rw [← hMerge]; sep_perm :
      _ ⊢ ptsTo (ab 0) .full (headBytes ++ tail) ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ?_
  prog_ext_call! hExt => r0
  prog_steps_block; prog_reclaim
  have hErr := prostDecodeErrOwn_of_inner_zero block r0 (headBytes ++ tail) hkind'
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrorInnerOwn block r0 (headBytes ++ tail) 0 [] ∗
        heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) ?_
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hErr))))
    (err_post_intro hskip (Nat.le_refl _) (Nat.le_refl _))

private theorem blk16_err_cursor {curPtr tagWord : BitVec 64} {curBs : List (BitVec 8)}
    {k : Nat} {err : DecodeErr}
    (hskip : skipField wt tag bs depth = .error err) (hk : k < 11)
    (htagw : tagWord = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hbudget : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail) :
    (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail wt tag depth d ab 16 [.int .w64 tagWord] := by
  refine Entails.trans (by sep_perm :
      _ ⊢ ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗
        (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail))
    (cursor_forget_bupd
      (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbsN_false (A := arm64V4Arch) blk16_absorbs_bupd) ?_)
  prog_alloca_split (ab 0) into [8, 40]; dsimp only [ProofLib.V4.AllocaSlot.size]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) (pure_sepConj_elim_left fun hab_bnd => ?_)
  prog_enter; prog_steps_block
  have hlen8 : (leBytes64 tagWord).length = 8 := ProofLib.Core.V5.leBytes64_len tagWord
  have hkind : ProstKindNonOwning (leBytes64 tagWord) :=
    ⟨k, hk, by rw [List.take_of_length_le (by omega), htagw]⟩
  refine Entails.trans ?_ (blk17_err_uninit hskip hkind (by omega) (by omega) hbudget)
  refine pure_sepConj_intro_left hab_bnd ?_
  dsimp only [AtomSep.ptsToU64]; rw [hlen8]; sep_perm

private theorem blk17_err_cursor_w2 {curPtr tagWord w1 : BitVec 64} {curBs : List (BitVec 8)}
    {k : Nat} {err : DecodeErr}
    (hskip : skipField wt tag bs depth = .error err) (hk : k < 11)
    (htagw : tagWord = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hbudget : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail) :
    (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 (ab 0) .full tagWord ∗ ptsToU64 (ab 0 + 8#64) .full w1 ∗
      ptsToUninit (ab 0 + 16#64) 32 ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail wt tag depth d ab 17 [] := by
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗
        (ptsToU64 (ab 0) .full tagWord ∗ ptsToU64 (ab 0 + 8#64) .full w1 ∗
          ptsToUninit (ab 0 + 16#64) 32 ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail))
    (cursor_forget_bupd
      (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbsN_false (A := arm64V4Arch) blk17_absorbs_bupd) ?_)
  have hlen1 : (leBytes64 tagWord).length = 8 := ProofLib.Core.V5.leBytes64_len tagWord
  have hlen2 : (leBytes64 w1).length = 8 := ProofLib.Core.V5.leBytes64_len w1
  have hMerge : (ptsToU64 (ab 0) .full tagWord ∗ ptsToU64 (ab 0 + 8#64) .full w1) =
      ptsTo (ab 0) .full (leBytes64 tagWord ++ leBytes64 w1) := by
    have h := (ptsTo_append (addr := ab 0) (dq := .full) (bs1 := leBytes64 tagWord)
      (bs2 := leBytes64 w1) (by omega)).symm
    dsimp only [AtomSep.ptsToU64]; rw [hlen1] at h; exact h
  have hkind : ProstKindNonOwning (leBytes64 tagWord ++ leBytes64 w1) :=
    ⟨k, hk, by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), htagw]⟩
  have hlen16 : (leBytes64 tagWord ++ leBytes64 w1).length = 16 := by simp [hlen1, hlen2]
  refine Entails.trans ?_ (blk17_err_uninit hskip hkind (by omega) (by omega) hbudget)
  refine pure_sepConj_intro_left hab_bnd ?_
  rw [← hMerge, hlen16]; sep_perm

private theorem blk31_ok {curBs : List (BitVec 8)} {n : Nat}
    (hbs_lt : bs.length < 2 ^ 64) (hcur_le : curBs.length ≤ bs.length) (hn_le : n ≤ curBs.length)
    (hskip : skipField wt tag bs depth = .ok (curBs.drop n)) :
    (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail wt tag depth d ab 31
      [.int .w64 (BitVec.ofNat 64 n), .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 curBs.length)] := by
  refine skip_cursor_elim fun hbnd1 hbnd2 hbnd3 => ?_
  prog_enter; prog_steps_block; prog_reclaim
  dsimp only [skipPost]; rw [hskip]
  have hlenDrop : (curBs.drop n).length = curBs.length - n := List.length_drop
  have hPtrEq : dataPtr + BitVec.ofNat 64 (bs.length - curBs.length) + BitVec.ofNat 64 n =
      dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n).length) := by
    have h := cursor_chain_ptr dataPtr hbs_lt hcur_le (show (curBs.drop n).length ≤ curBs.length by omega)
    simpa [hlenDrop, show curBs.length - (curBs.length - n) = n by omega] using h
  have hSubEq : BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 n =
      BitVec.ofNat 64 (curBs.drop n).length := by rw [hlenDrop]; bv_omega
  have hbnd3' : (dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n).length)).toNat +
      (curBs.drop n).length ≤ 2 ^ 64 := by rw [← hPtrEq, hlenDrop]; exact cursor_advance_bound hbnd3 hn_le
  refine pure_sepConj_intro_left rfl ?_
  have hcur := cursor_intro (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) hbnd1 hbnd2 hbnd3'
  rw [← hPtrEq, ← hSubEq] at hcur
  have hcur' : (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length) + BitVec.ofNat 64 n) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 n)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n).length)) (curBs.drop n) := by
    rw [← hPtrEq]; exact hcur
  exact Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length) + BitVec.ofNat 64 n) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 n)) ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)
    (sepConj_mono_left _ hcur')

private theorem blk30_ok {curBs : List (BitVec 8)}
    (hbs_lt : bs.length < 2 ^ 64) (hcur_le : curBs.length ≤ bs.length)
    (hskip : skipField wt tag bs depth = .ok curBs) :
    (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail wt tag depth d ab 30 [.int .w64 bufPtrPtr] := by
  refine skip_cursor_elim fun hb1 hb2 hb3 => ?_
  prog_enter; prog_steps_block
  exact cursor_repack_skip hb1 hb2 hb3
    (blk31_ok (n := 0) hbs_lt hcur_le (Nat.zero_le _) (by simpa using hskip))

private theorem blk14_drop {nVal : BitVec 64} {curBs : List (BitVec 8)}
    (hbs_lt : bs.length < 2 ^ 64) (hcur_le : curBs.length ≤ bs.length)
    (hbudget : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail)
    (hskip : skipField wt tag bs depth = dropExact nVal.toNat curBs) :
    (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail wt tag depth d ab 14 [.int .w64 nVal, .int .w64 bufPtrPtr] := by
  refine skip_cursor_elim fun hb1 hb2 hb3 => ?_
  prog_enter; prog_steps_block
  by_cases hle : nVal.toNat ≤ curBs.length
  · have hcur_lt : curBs.length < 2 ^ 64 := by omega
    have hule : BitVec.ule nVal (BitVec.ofNat 64 curBs.length) = true := by simp [BitVec.ule]; omega
    prog_branch_true
    have hblk := blk31_ok (onExit := onExit) (pl := pl) (heap := heap) (block := block)
      (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq)
      (bs := bs) (curBs := curBs) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (n := nVal.toNat) (wt := wt) (tag := tag) (depth := depth) (d := d) (ab := ab)
      hbs_lt hcur_le hle (by rw [hskip, dropExact_ok_of_le hle])
    rw [BitVec.ofNat_toNat] at hblk
    exact cursor_repack_skip hb1 hb2 hb3 hblk
  · have hcur_lt : curBs.length < 2 ^ 64 := by omega
    have hule : BitVec.ule nVal (BitVec.ofNat 64 curBs.length) = false := by simp [BitVec.ule]; omega
    prog_branch_false; prog_enter; prog_steps_block
    exact cursor_repack_skip hb1 hb2 hb3
      (blk16_err_cursor (by rw [hskip, dropExact_err_of_gt (by omega)]) (k := 7) (by omega) rfl hbudget)

/-! ## 3. `.startGroup` Loop (`Block 19`) & Recursive `wpProgCallN` Proof -/

private theorem blk19_loop {depth' : Nat}
    (hbs_lt : bs.length < 2 ^ 64) (hdepth'_lt : depth' < 2 ^ 32)
    (hbnd_data : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail)
    (hself : ∀ (wtI : WireType) (tagI : BitVec 32) (curPtr : BitVec 64) (s : List (BitVec 8)),
      s.length < 2 ^ 64 →
      ∀ args, skipPre heap bufPtrPtr slicePtr curPtr dq s physAvail slotsAvail wtI tagI depth' args ⊢
        wpProgCallN arm64V4Arch .erased skipProg
          (skipExtEnv pl heap block bufPtrPtr slicePtr dq physAvail slotsAvail)
          { tlsBase := 0#64 } (fun o _ => onExit o) (depth' + 1) 2 0 args
          (skipPost heap block bufPtrPtr slicePtr curPtr dq s physAvail slotsAvail wtI tagI depth')) :
    ∀ (curBs : List (BitVec 8)),
      curBs.length ≤ bs.length → curBs = bs.drop (bs.length - curBs.length) →
      skipField .startGroup tag bs (depth' + 1) = skipGroupLoop (skipFieldAux depth') curBs.length tag curBs →
      (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
      skipBlk (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail .startGroup tag (depth' + 1) (depth' + 1) ab 19
        [.int .w64 bufPtrPtr, .int .w64 (BitVec.ofNat 64 depth'), .int .w64 (tag.zeroExtend 64)] := by
  let ext := skipExtEnv pl heap block bufPtrPtr slicePtr dq physAvail slotsAvail
  let inv : Nat → List Val → SepProp := fun n args =>
    ∃ₛ (curBs : List (BitVec 8)),
      ⌜args = [.int .w64 bufPtrPtr, .int .w64 (BitVec.ofNat 64 depth'), .int .w64 (tag.zeroExtend 64)] ∧
        curBs.length = n ∧ curBs.length ≤ bs.length ∧ curBs = bs.drop (bs.length - curBs.length) ∧
        skipField .startGroup tag bs (depth' + 1) =
          skipGroupLoop (skipFieldAux depth') curBs.length tag curBs⌝ ∗
      midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  have hLoop := wpBlockTerm_loop_gen
    (A := progArchN arm64V4Arch .erased skipProg ext { tlsBase := 0#64 } (fun o _ => onExit o) (depth' + 1))
    (lm := .erased) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := spqrSkipField_l2) (ab := ab)
    (post := fun rets => |==> (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      skipPost heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail .startGroup tag (depth' + 1) rets))
    (tailPost := fun rets => |==> (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
      skipPost heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail .startGroup tag (depth' + 1) rets))
    (onExit := fun o _ => onExit o) 19 inv fun n args ih_loop => by
      dsimp only [inv]
      refine sepExists_elim fun curBs => pure_sepConj_elim_left fun ⟨hargs, hlen, hcur_le, hdrop, hskip_loop⟩ => ?_
      subst hargs
      have hcur_lt : curBs.length < 2 ^ 64 := by omega
      have hSplit := ptsTo_split_at_drop (dq := dq) hbnd_data hcur_le hdrop
      let curPtr : BitVec 64 := dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)
      let pref := bs.take (bs.length - curBs.length)
      change (midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
        ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢ _
      rw [hSplit]; prog_enter; prog_steps_block
      prog_ext_call! (decVarint_ext (pl := pl) (heap := heap) (block := block)
        (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dq := dq)
        (physAvail := physAvail) (slotsAvail := slotsAvail) curPtr curBs hcur_lt) => (rFlag, rVal)
      cases hdec : decodeVarint curBs with
      | error eDec =>
        dsimp only [decVarintPost]
        refine err_exists_elim fun pa' sa' ⟨hrFlag, hpa', hsa'⟩ => ?_
        refine Entails.trans (by sep_perm :
            _ ⊢ midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              (ptsTo dataPtr dq pref ∗ ptsTo curPtr dq curBs) ∗
              ProstDecodeErrOwn block rVal 0 ∗ heap pa' sa') ?_
        rw [← hSplit]; subst hrFlag; prog_steps_block
        obtain ⟨eLoop, heLoop⟩ := skipGroupLoop_of_decodeVarint_err (d := depth') (tag := tag) hdec
        exact blk11_err (hskip_loop.trans heLoop) hpa' hsa'
      | ok p =>
        obtain ⟨key, rest⟩ := p; dsimp only [decVarintPost]
        refine Entails.trans (by sep_perm :
            _ ⊢ ⌜rFlag = 0#64 ∧ rVal = key⌝ ∗
              midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
              ProstBufCursorOwn bufPtrPtr slicePtr (curPtr + BitVec.ofNat 64 (curBs.length - rest.length)) rest ∗
              (ptsTo dataPtr dq pref ∗ ptsTo curPtr dq curBs) ∗ heap physAvail slotsAvail)
          (pure_sepConj_elim_left fun ⟨hrFlag, hrVal⟩ => ?_)
        rw [← hSplit]; subst hrFlag; subst rVal
        obtain ⟨kDec, hk1, hkle, hdrop_rest⟩ := decodeVarintAux_ok_drop 10 0 0#64 curBs hdec
        have ⟨hrest_le_cur, hrest_drop_cur⟩ := suffix_of_drop_k hkle hdrop_rest
        have hrest_lt_cur : rest.length < curBs.length := by rw [hdrop_rest, List.length_drop]; omega
        have ⟨hrest_le_bs, hrest_drop_bs⟩ := drop_chain hcur_le hdrop hrest_le_cur hrest_drop_cur
        have hrest_lt : rest.length < 2 ^ 64 := by omega
        rw [cursor_chain_ptr dataPtr hbs_lt hcur_le hrest_le_cur]
        have hcur_pos : curBs.length = (curBs.length - 1) + 1 := by omega
        prog_steps_block; prog_enter; prog_steps_block
        by_cases hgt : key > 0xffffffff#64
        · have hhi : (key >>> 32 != 0#64) = true := key_hi32_iff.mpr hgt
          prog_branch_true
          have herr : skipField .startGroup tag bs (depth' + 1) = .error (.invalidKey key) := by
            rw [hskip_loop, hcur_pos]; simp [skipGroupLoop, decodeKey, hdec, hgt, Bind.bind, Except.bind]
          prog_alloca_split (ab 0) into [8, 8, 32]; dsimp only [ProofLib.V4.AllocaSlot.size]
          refine Entails.trans (by sep_perm :
              _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                ptsToUninit (ab 0 + 16#64) 32 ∗
                ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
                ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) (pure_sepConj_elim_left fun hab_bnd => ?_)
          prog_enter; prog_steps_block; prog_enter; prog_steps_block
          exact Entails.trans (pure_sepConj_intro_left hab_bnd (by sep_perm))
            (blk17_err_cursor_w2 (curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
              (curBs := rest) (tagWord := 9223372036854775817#64 - 5#64) (w1 := key)
              herr (k := 4) (by omega) rfl hbudget)
        · have hhi : (key >>> 32 != 0#64) = false := by
            cases hb : (key >>> 32 != 0#64) <;> [rfl; exact absurd (key_hi32_iff.mp hb) hgt]
          prog_branch_false; prog_enter; prog_steps_block
          by_cases hge6 : 6#64 ≤ (key &&& 7#64)
          · have hule6 : BitVec.ule 6#64 (key &&& 7#64) = true := by
              simp only [BitVec.ule]; rw [decide_eq_true_iff]; exact hge6
            prog_branch_true
            have herr : skipField .startGroup tag bs (depth' + 1) = .error (.invalidWireType (key &&& 7#64)) := by
              rw [hskip_loop, hcur_pos]
              simp [skipGroupLoop, decodeKey, hdec, hgt, wireType_ofU64_of_ge6 hge6, Bind.bind, Except.bind]
            prog_alloca_split (ab 0) into [8, 8, 32]; dsimp only [ProofLib.V4.AllocaSlot.size]
            refine Entails.trans (by sep_perm :
                _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                  ptsToUninit (ab 0 + 16#64) 32 ∗
                  ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
                  ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) (pure_sepConj_elim_left fun hab_bnd => ?_)
            prog_enter; prog_steps_block
            exact Entails.trans (pure_sepConj_intro_left hab_bnd (by sep_perm))
              (blk17_err_cursor_w2 (curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
                (curBs := rest) (tagWord := 9223372036854775811#64) (w1 := key &&& 7#64)
                herr (k := 3) (by omega) rfl hbudget)
          · have hlt6 : (key &&& 7#64) < 6#64 := by
              rw [BitVec.lt_def]; simp only [BitVec.le_def] at hge6; omega
            have hule6 : BitVec.ule 6#64 (key &&& 7#64) = false := by
              simp only [BitVec.ule]; rw [decide_eq_false_iff_not]; exact hge6
            obtain ⟨innerWt, hwt_eq, hwt_val⟩ := wireType_ofU64_of_lt6 hlt6
            prog_branch_false; prog_enter; prog_steps_block
            have htag_eq : key.truncate 32 >>> 3 = (key >>> 3).truncate 32 := lsr_w_3_eq_innerTag hgt
            let innerTag : BitVec 32 := (key >>> 3).truncate 32
            by_cases hzero : innerTag = 0#32
            · have hcmp0 : (key.truncate 32 >>> 3 == 0#32) = true := by rw [htag_eq]; simp [innerTag, hzero]
              prog_branch_true; prog_enter; prog_steps_block
              have hlt1 : innerTag < MIN_TAG := by simp [MIN_TAG, hzero]
              have herr : skipField .startGroup tag bs (depth' + 1) = .error (.invalidTag innerTag) := by
                rw [hskip_loop, hcur_pos]
                simp [skipGroupLoop, decodeKey, hdec, hgt, hwt_eq, hlt1, innerTag, Bind.bind, Except.bind]
              exact blk16_err_cursor herr (k := 5) (by omega) rfl hbudget
            · have hcmp0 : (key.truncate 32 >>> 3 == 0#32) = false := by rw [htag_eq]; simp [innerTag, hzero]
              have hnotlt1 : ¬ (innerTag < MIN_TAG) := by
                simp only [MIN_TAG]; intro hlt; apply hzero; apply BitVec.eq_of_toNat_eq
                have : innerTag.toNat < 1 := hlt; simp; omega
              have hdk : decodeKey curBs = .ok ((innerTag, innerWt), rest) := by
                simp [decodeKey, hdec, hgt, hwt_eq, hnotlt1, innerTag, Bind.bind, Except.bind]
              prog_branch_false; prog_enter; prog_steps_block
              by_cases heg : innerWt = .endGroup
              · subst heg
                have h4 : (key &&& 7#64) = 4#64 := by simpa [WireType.toU32] using hwt_val
                prog_branch_true; prog_enter; prog_steps_block
                by_cases hne : innerTag ≠ tag
                · have hne' : (key.truncate 32 >>> 3 != tag) = true := by rw [htag_eq]; simp [innerTag, hne]
                  prog_branch_true; prog_enter; prog_steps_block
                  have herr : skipField .startGroup tag bs (depth' + 1) = .error .unexpectedEndGroupTag := by
                    rw [hskip_loop, hcur_pos]; simp [skipGroupLoop, hdk, hne, Bind.bind, Except.bind]
                  exact blk16_err_cursor herr (k := 9) (by omega) rfl hbudget
                · have heq : innerTag = tag := Classical.not_not.mp hne
                  have hne' : (key.truncate 32 >>> 3 != tag) = false := by rw [htag_eq]; simp [innerTag, heq]
                  prog_branch_false
                  have hok : skipField .startGroup tag bs (depth' + 1) = .ok rest := by
                    rw [hskip_loop, hcur_pos]; simp [skipGroupLoop, hdk, heq, Bind.bind, Except.bind]
                  exact blk30_ok hbs_lt hrest_le_bs hok
              · have hne4 : (key &&& 7#64) ≠ 4#64 := by
                  rw [hwt_val]; cases innerWt <;> first | exact absurd rfl heg | decide
                prog_branch_false; prog_enter; prog_steps_block
                let restPtr : BitVec 64 := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
                have hSplitRest := ptsTo_split_at_drop (dq := dq) hbnd_data hrest_le_bs hrest_drop_bs
                have hSelfCall := hself innerWt innerTag restPtr rest hrest_lt
                  [.int .w64 (((key &&& 7#64).truncate 32).zeroExtend 64),
                   .int .w64 ((key.truncate 32 >>> 3).zeroExtend 64),
                   .int .w64 bufPtrPtr,
                   .int .w64 (((BitVec.ofNat 64 depth').truncate 32).zeroExtend 64)]
                dsimp only [skipPre] at hSelfCall
                rw [hSplitRest]
                prog_call! hSelfCall
                · refine ⟨?_, ?_, rfl, ?_, hdepth'_lt, hbudget.1, hbudget.2⟩
                  · rw [hwt_val]; cases innerWt <;> decide
                  · rw [ProofLib.Core.V5.trunc32_zext64, htag_eq]
                  · rw [ProofLib.Core.V5.trunc32_zext64, ProofLib.Core.V5.trunc32_ofNat64]
                intro rets; unfold skipPost; split
                swap; · exact pure_sepConj_elim_left False.elim
                rename_i rRes
                cases hrec : skipField innerWt innerTag rest depth' with
                | error eRec =>
                  refine err_exists_elim fun pa' sa' ⟨hpa', hsa'⟩ => ?_
                  refine Entails.trans (by sep_perm :
                      _ ⊢ ProstDecodeErrOwn block rRes 0 ∗
                        midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
                        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                        (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo restPtr dq rest) ∗
                        heap pa' sa') ?_
                  rw [← hSplitRest]
                  refine Entails.trans (sepConj_mono_left _ (prostDecodeErrOwn_peek_nz block rRes)) ?_
                  refine Entails.trans (by sep_perm :
                      _ ⊢ ⌜rRes ≠ 0#64⌝ ∗ midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
                        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block rRes 0 ∗ heap pa' sa')
                    (pure_sepConj_elim_left fun hResNz => ?_)
                  prog_steps_block; prog_branch_false; prog_enter; prog_steps_block; prog_reclaim
                  have herr : skipField .startGroup tag bs (depth' + 1) = .error eRec := by
                    rw [hskip_loop, hcur_pos]
                    have hrec' : skipFieldAux depth' innerWt innerTag rest = .error eRec := hrec
                    simp [skipGroupLoop, hdk, beq_iff_eq, heg, hrec', Bind.bind, Except.bind]
                  exact Entails.trans (by sep_perm) (err_post_intro herr hpa' hsa')
                | ok rest' =>
                  dsimp only
                  refine Entails.trans (by sep_perm :
                      _ ⊢ ⌜rRes = 0#64⌝ ∗ midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
                        ProstBufCursorOwn bufPtrPtr slicePtr
                          (restPtr + BitVec.ofNat 64 (rest.length - rest'.length)) rest' ∗
                        (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo restPtr dq rest) ∗
                        heap physAvail slotsAvail) (pure_sepConj_elim_left fun hrRes => ?_)
                  rw [← hSplitRest]; subst hrRes
                  have ⟨hrest'_le_rest, hrest'_drop_rest⟩ := skipFieldAux_ok_suffix depth' innerWt innerTag rest rest' hrec
                  have ⟨hrest'_le_bs, hrest'_drop_bs⟩ := drop_chain hrest_le_bs hrest_drop_bs hrest'_le_rest hrest'_drop_rest
                  rw [cursor_chain_ptr dataPtr hbs_lt hrest_le_bs hrest'_le_rest]
                  prog_steps_block
                  have hskip_next : skipField .startGroup tag bs (depth' + 1) =
                      skipGroupLoop (skipFieldAux depth') rest'.length tag rest' := by
                    rw [hskip_loop, hcur_pos]
                    simp only [skipGroupLoop, hdk, Bind.bind, Except.bind, beq_iff_eq, heg, ↓reduceIte]
                    have hrec' : skipFieldAux depth' innerWt innerTag rest = .ok rest' := hrec
                    rw [hrec']
                    exact skipGroupLoop_fuel_irrel
                      (fun w t s s' hs => (skipFieldAux_ok_suffix depth' w t s s' hs).1)
                      rest'.length rest' (curBs.length - 1) tag (Nat.le_refl _) (by omega)
                  refine Entails.trans ?_ (ih_loop rest'.length _ (by omega))
                  dsimp only [inv]
                  refine Entails.trans ?_ (sepExists_intro _ rest')
                  exact pure_sepConj_intro_left ⟨rfl, rfl, hrest'_le_bs, hrest'_drop_bs, hskip_next⟩ (Entails.refl _)
  intro curBs hcur_le hdrop hskip_loop
  refine Entails.trans ?_ (hLoop curBs.length _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ curBs)
  exact pure_sepConj_intro_left ⟨rfl, rfl, hcur_le, hdrop, hskip_loop⟩ (Entails.refl _)

end SkipHelpers

private theorem skip_field_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr : BitVec 64) (dq : Dfrac) (physAvail slotsAvail : Nat) :
    ∀ (depth : Nat) (wt : WireType) (tag : BitVec 32) (dataPtr : BitVec 64) (bs : List (BitVec 8)),
      bs.length < 2 ^ 64 →
      ∀ (args : List Val),
        skipPre heap bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail wt tag depth args ⊢
        wpProgCallN arm64V4Arch .erased skipProg
          (skipExtEnv pl heap block bufPtrPtr slicePtr dq physAvail slotsAvail)
          { tlsBase := 0#64 } (fun o _ => onExit o) (depth + 1) 2 0 args
          (skipPost heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail wt tag depth) := by
  intro depth
  induction depth with
  | zero =>
    intro wt tag dataPtr bs _ args
    unfold skipPre; split
    swap; · exact AtomSep.pure_elim False.elim
    rename_i x0 x1 x2 x3
    refine pure_sepConj_elim_left fun ⟨_, _, hx2, hx3, _, hp_le, hs_le⟩ => ?_
    subst hx2; prog_inline; intro ab _; prog_enter; prog_steps_block
    have hcmp0 : (x3.truncate 32 == 0#32) = true := by simp [hx3]
    prog_branch_true; prog_enter; prog_steps_block
    exact Entails.trans (by sep_perm)
      (blk16_err_cursor (curPtr := dataPtr) (curBs := bs)
        (show skipField wt tag bs 0 = .error .recursionLimitExceeded from rfl)
        (k := 2) (by omega) rfl ⟨hp_le, hs_le⟩)
  | succ depth' ih =>
    intro wt tag dataPtr bs hbs_lt args
    unfold skipPre; split
    swap; · exact AtomSep.pure_elim False.elim
    rename_i x0 x1 x2 x3
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hdepth_lt, hp_le, hs_le⟩ => ?_
    subst hx2
    have hbudget : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail := ⟨hp_le, hs_le⟩
    prog_inline; intro ab _; prog_enter; prog_steps_block
    have hne0 : (x3.truncate 32 == 0#32) = false := by
      rw [hx3]; simp only [beq_eq_false_iff_ne]
      intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
    prog_branch_false; prog_enter; prog_steps_block
    have hwt8 : (x0.truncate 32 &&& 255#32) = wt.toU32 := by
      have h : (x0.truncate 32 &&& 255#32) = (x0.truncate 8).zeroExtend 32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        change (x0.toNat % 2 ^ 32 &&& (2 ^ 8 - 1)) = (x0.toNat % 2 ^ 8) % 2 ^ 32
        rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [h, hx0]; cases wt <;> decide
    cases wt with
    | varint =>
      have hw0 : (x0.truncate 32 &&& 255#32) = 0#32 := hwt8
      prog_branch_false; prog_enter; prog_steps_block; prog_branch_true; prog_enter; prog_steps_block
      prog_ext_call! (decVarint_ext (pl := pl) (heap := heap) (block := block)
        (bufPtrPtr := x2) (slicePtr := slicePtr) (dq := dq)
        (physAvail := physAvail) (slotsAvail := slotsAvail) dataPtr bs hbs_lt) => (rFlag, rVal)
      cases hdec : decodeVarint bs with
      | error eDec =>
        dsimp only [decVarintPost]
        refine err_exists_elim fun pa' sa' ⟨hrFlag, hpa', hsa'⟩ => ?_
        subst hrFlag; prog_steps_block; prog_enter; prog_steps_block
        exact Entails.trans (by sep_perm)
          (blk11_err (err := eDec)
            (by simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind]) hpa' hsa')
      | ok p =>
        obtain ⟨valV, rest⟩ := p; dsimp only [decVarintPost]
        refine Entails.trans (by sep_perm :
            _ ⊢ ⌜rFlag = 0#64 ∧ rVal = valV⌝ ∗ midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
              ProstBufCursorOwn x2 slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
              ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) (pure_sepConj_elim_left fun ⟨hrFlag, _⟩ => ?_)
        subst hrFlag; obtain ⟨_, _, hkle, hdrop⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
        prog_steps_block
        exact blk30_ok hbs_lt (suffix_of_drop_k hkle hdrop).1
          (by simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind])
    | SixtyFourBit =>
      have hw1 : (x0.truncate 32 &&& 255#32) = 1#32 := hwt8
      prog_branch_false; prog_enter; prog_steps_block; prog_branch_false
      prog_enter; prog_steps_block; prog_branch_false; prog_enter; prog_steps_block
      have h0 : dataPtr + BitVec.ofNat 64 (bs.length - bs.length) = dataPtr := by simp
      refine Entails.trans ?_ (blk14_drop (nVal := 8#64) (curBs := bs) hbs_lt (Nat.le_refl _) hbudget rfl)
      rw [h0]; sep_perm
    | lengthDelimited =>
      have hw2 : (x0.truncate 32 &&& 255#32) = 2#32 := hwt8
      prog_branch_false; prog_enter; prog_steps_block; prog_branch_false
      prog_enter; prog_steps_block; prog_branch_true; prog_enter; prog_steps_block
      prog_ext_call! (decVarint_ext (pl := pl) (heap := heap) (block := block)
        (bufPtrPtr := x2) (slicePtr := slicePtr) (dq := dq)
        (physAvail := physAvail) (slotsAvail := slotsAvail) dataPtr bs hbs_lt) => (rFlag, rVal)
      cases hdec : decodeVarint bs with
      | error eDec =>
        dsimp only [decVarintPost]
        refine err_exists_elim fun pa' sa' ⟨hrFlag, hpa', hsa'⟩ => ?_
        subst hrFlag; prog_steps_block
        exact Entails.trans (by sep_perm)
          (blk11_err (err := eDec)
            (by simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind]) hpa' hsa')
      | ok p =>
        obtain ⟨lenVal, rest⟩ := p; dsimp only [decVarintPost]
        refine Entails.trans (by sep_perm :
            _ ⊢ ⌜rFlag = 0#64 ∧ rVal = lenVal⌝ ∗ midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
              ProstBufCursorOwn x2 slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
              ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) (pure_sepConj_elim_left fun ⟨hrFlag, hrVal⟩ => ?_)
        subst hrFlag; subst rVal; obtain ⟨_, _, hkle, hdrop⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
        prog_steps_block
        exact blk14_drop hbs_lt (suffix_of_drop_k hkle hdrop).1 hbudget
          (by simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind])
    | ThirtyTwoBit =>
      have hw5 : (x0.truncate 32 &&& 255#32) = 5#32 := hwt8
      prog_branch_true; prog_enter; prog_steps_block; prog_branch_true; prog_enter; prog_steps_block
      have h0 : dataPtr + BitVec.ofNat 64 (bs.length - bs.length) = dataPtr := by simp
      refine Entails.trans ?_ (blk14_drop (nVal := 4#64) (curBs := bs) hbs_lt (Nat.le_refl _) hbudget rfl)
      rw [h0]; sep_perm
    | endGroup =>
      have hw4 : (x0.truncate 32 &&& 255#32) = 4#32 := hwt8
      prog_branch_true; prog_enter; prog_steps_block; prog_branch_false
      prog_enter; prog_steps_block; prog_branch_false; prog_enter; prog_steps_block
      exact Entails.trans (by sep_perm)
        (blk16_err_cursor (curPtr := dataPtr) (curBs := bs)
          (show skipField .endGroup tag bs (depth' + 1) = .error .unexpectedEndGroupTag from rfl)
          (k := 9) (by omega) rfl hbudget)
    | startGroup =>
      have hw3 : (x0.truncate 32 &&& 255#32) = 3#32 := hwt8
      prog_branch_true; prog_enter; prog_steps_block; prog_branch_false
      prog_enter; prog_steps_block; prog_branch_true; prog_enter; prog_steps_block
      have hdsub : ((x3.truncate 32 - 1#32).zeroExtend 64) = BitVec.ofNat 64 depth' := by rw [hx3]; bv_omega
      have htagz : (x1.truncate 32).zeroExtend 64 = tag.zeroExtend 64 := by rw [hx1]
      rw [hdsub, htagz]
      refine Entails.trans (by sep_perm :
          _ ⊢ midAllocaRes arm64V4Arch.logic spqrSkipField_l2.allocas ab ∗
            ProstBufCursorOwn x2 slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)
        (skip_cursor_elim fun hb1 hb2 hb3 => ?_)
      have h0 : dataPtr + BitVec.ofNat 64 (bs.length - bs.length) = dataPtr := by simp
      have hblk := blk19_loop (onExit := onExit) (pl := pl) (heap := heap) (block := block)
        (bufPtrPtr := x2) (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq)
        (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (depth' := depth')
        (tag := tag) (ab := ab) hbs_lt (by omega) hb3 hbudget ih bs (Nat.le_refl _) (by simp) rfl
      rw [h0] at hblk
      exact cursor_repack_skip hb1 hb2 hb3 hblk

/-! ## 4. Main `prost_skip_field_of_code` & `prost_skip_field_atom_ok` Theorems -/

/-- Single-atom `0-sorry` `AbiCallOk` contract for `prost::encoding::skip_field::<&[u8]>`, taking
only `skipFieldAtom`'s `CodeAtomLoaded`, its veneer checks, and direct `AbiCallOk` contracts for
`decode_varint` and `DecodeError::from`. -/
theorem prost_skip_field_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hbs_lt : bs.length < 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl)
    (hven : veneersNone pl skipFieldAtom.id skipFieldOffs = true)
    (hdec_varint : ∀ (curPtr : BitVec 64) (s : List (BitVec 8)), s.length < 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
        (prostDecodeVarintSpec heap block bufPtrPtr slicePtr curPtr dq s
          physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed)))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
        (96 * (depth + 1) + 160 + allocStackNeed)) := by
  let spec : V4CallSpec SepProp :=
    { cc := 0,
      pre := skipPre heap bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail wt tag depth,
      post := fun _ rets =>
        skipPost heap block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail wt tag depth rets }
  have hLinked := skipLinked (onExit := onExit) (pl := pl) (ctx := ctx) heap block
    bufPtrPtr slicePtr dq physAvail slotsAvail allocStackNeed hcode hven hdec_varint herr_from
  have hSig : callConvToCallSig? spqrSkipField_cc
      (skipStackOf allocStackNeed (depth + 1) 2) .sysv =
      some (CallSig.c 4 1 (skipStackOf allocStackNeed (depth + 1) 2) .sysv) := rfl
  have hOk := abiCallOk_of_wpProgCallN_noTpidr (spec := spec) hLinked (depth + 1)
    skipField_ccTable_0 hSig
    (skip_field_wp (onExit := onExit) (pl := pl) heap block bufPtrPtr slicePtr dq
      physAvail slotsAvail depth wt tag dataPtr bs hbs_lt)
  simp only [skipExtEnv, Arm64EnvCtx.empty, skipSymAddr, Arm64EnvCtx.withCallFam_symAddr] at hOk
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::skip_field::<&[u8]>`. -/
theorem prost_skip_field_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hbs_lt : bs.length < 2 ^ 64) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
        (96 * (depth + 1) + 160 + allocStackNeed)) :=
  prost_skip_field_of_code heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
    physAvail slotsAvail allocStackNeed hbs_lt
    (Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))))))
    hpl.ven_skip_field
    (fun curPtr s hs_lt => prost_decode_varint_atom_ok heap block bufPtrPtr slicePtr curPtr dq s
      physAvail slotsAvail allocStackNeed hs_lt hpl hctx herr_from)
    herr_from

end LibsignalBinary.Proofs.Spqr.ProtoVarintSkip
