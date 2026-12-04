/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::decode_state` Pure Bridges & Shared Helpers (`ProtoDecodeStateBase`)

Pure specification bridge theorems connecting `Proto.spqrDecodeState` to
`CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K)`, top-level `mergeTopLevelMessage`
loop reduction lemmas (`limit = 0`), `ChainEpochPBSliceOwn` relocation/append helpers, and
`PqRatchetStateResultOwn` / `ProstKindNonOwning` epilogue lemmas for `ProtoDecodeState*` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  Reaches emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsToUninit_merge_step length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ reallocPhysCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error ChainEpochPB PolynomialEncoder
  PolynomialDecoder V1State PqRatchetState PqRatchetStatePB
  pqRatchetStateToPb pbToPqRatchetState pbToPqRatchetState_pqRatchetStateToPb spqrDeps)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeKey mergeMessage mergeFieldsLoop mergeTopLevelMessage decodeTopLevelMessage
  decodeState spqrDecodeState)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeKey_length_lt
  mergeLoopBin mergeLoopBin_fuel mergeLoopBin_append_eq protoPrefixStep_pqRatchetState_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ChainEpochPBOwn ChainEpochPBSliceOwn
  OptVersionNegotiationPBOwn OptChainPBOwn SpqrErrorOwn SpqrErrorBytesMatch spqrErrorTag)
open LibsignalBinary.Proofs.Spqr.RawVec (growOneChainEpochSym rawVecGrowOneCap
  rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word nicheMinus3Word
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom dropOptInnerStateAtom
  dropPqRatchetStateAtom mergeChainParamsAtom mergeEpochDirectionAtom mergeV1StateAtom
  Relocatable relocatable_emp relocatable_sepConj mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chainEpochPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (chainParamsCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch (epochDirectionCallOffs)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeLoopCanon mergeMsgCanon
  mergeLoopCanon_fuel prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU msgPhysNeedU msgSlotsNeedU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (vnStepCanon chainStepCanon
  v1StateStepCanon pqRatchetStepCanon)
open LibsignalBinary.Generated.Spqr (cst8_off0Atom)

/-! ## 1. Pure Bridge Between `Proto.spqrDecodeState` and `(spqrDeps F K).decodeState` -/

/-- Pure forward bridge connecting `Proto.spqrDecodeState bs` to the top-level protocol model
`CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) bs`. -/
theorem decodeState_spqrDeps_eq_map_spqrDecodeState (F : ShaCompress) (K : MlKem)
    (bs : List (BitVec 8)) :
    CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) bs =
      pqRatchetStateToPb <$> spqrDecodeState bs := by
  unfold CryptoVerification.LibsignalSpqrV1.decodeState spqrDeps spqrDecodeState decodeState
  cases bs.isEmpty
  · dsimp only
    cases PqRatchetState.decode bs <;> rfl
  · rfl

/-- Pure inverse bridge recovering `Proto.spqrDecodeState bs` from
`CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) bs`. -/
theorem spqrDecodeState_eq_map_decodeState_spqrDeps (F : ShaCompress) (K : MlKem)
    (bs : List (BitVec 8)) :
    spqrDecodeState bs =
      pbToPqRatchetState <$> CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) bs := by
  rw [decodeState_spqrDeps_eq_map_spqrDecodeState F K bs]
  cases spqrDecodeState bs with
  | error _ => rfl
  | ok st =>
    show Except.ok st = Except.ok (pbToPqRatchetState (pqRatchetStateToPb st))
    rw [pbToPqRatchetState_pqRatchetStateToPb]

/-! ## 2. Top-Level `PqRatchetState.decode` ↔ `mergeLoopBin` (`limit = 0`) Reduction -/

theorem pqRatchetDecode_toOption_eq_loopBin (bs : List (BitVec 8)) :
    (PqRatchetState.decode bs).toOption =
      mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT := by
  have h := mergeLoopBin_append_eq protoPrefixStep_pqRatchetState_mergeField
    bs.length bs [] bs.length (default : PqRatchetState) RECURSION_LIMIT
    (Nat.le_refl _) (Nat.le_refl _)
  simpa [PqRatchetState.decode, decodeTopLevelMessage, mergeTopLevelMessage, List.append_nil]
    using h.symm

theorem spqrDecodeState_ok_of_loopBin {bs : List (BitVec 8)} {st : PqRatchetState}
    (hne : bs ≠ [])
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      some st) :
    spqrDecodeState bs = .ok st := by
  have hopt := (pqRatchetDecode_toOption_eq_loopBin bs).trans hloop
  have hemp : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold spqrDecodeState
  rw [hemp]
  rcases hdec : PqRatchetState.decode bs with _ | st'
  · rw [hdec] at hopt; nomatch hopt
  · rw [hdec] at hopt; simp only [Except.toOption, Option.some.injEq] at hopt; rw [hopt]; rfl

theorem spqrDecodeState_err_of_loopBin {bs : List (BitVec 8)}
    (hne : bs ≠ [])
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT = none) :
    spqrDecodeState bs = .error .stateDecode := by
  have hopt := (pqRatchetDecode_toOption_eq_loopBin bs).trans hloop
  have hemp : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold spqrDecodeState
  rw [hemp]
  rcases hdec : PqRatchetState.decode bs with _ | _
  · rfl
  · rw [hdec] at hopt; nomatch hopt

theorem topLoopBin_step_ok {cur rest rest' : List (BitVec 8)}
    {curM nextM : PqRatchetState} {tag : BitVec 32} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hmf : PqRatchetState.mergeField curM tag wt rest RECURSION_LIMIT = .ok (nextM, rest')) :
    mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField rest'.length nextM rest' 0 RECURSION_LIMIT := by
  have hpos : 0 < cur.length := List.length_pos_iff.mpr hne
  have hlt1 := decodeKey_length_lt hdk
  have hle2 := (protoPrefixStep_pqRatchetState_mergeField curM tag wt RECURSION_LIMIT).length_le hmf
  obtain ⟨f', hf'⟩ : ∃ f', cur.length = f' + 1 := ⟨cur.length - 1, by omega⟩
  rw [hf', mergeLoopBin.eq_def]
  simp only [↓reduceIte, show ¬ (cur.length ≤ 0) by omega, hdk, hmf, Except.toOption]
  exact mergeLoopBin_fuel protoPrefixStep_pqRatchetState_mergeField
    rest'.length rest' 0 f' rest'.length nextM RECURSION_LIMIT
    (Nat.le_refl _) (by omega) (Nat.le_refl _)

theorem topLoopBin_err_of_dk {cur : List (BitVec 8)} {curM : PqRatchetState}
    (hne : cur ≠ []) (hdk : (decodeKey cur).toOption = none) :
    mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT = none := by
  have hpos : 0 < cur.length := List.length_pos_iff.mpr hne
  obtain ⟨f', hf'⟩ : ∃ f', cur.length = f' + 1 := ⟨cur.length - 1, by omega⟩
  rw [hf', mergeLoopBin.eq_def]
  simp [show ¬ (cur.length ≤ 0) by omega, hdk]

theorem topLoopBin_err_of_field {cur rest : List (BitVec 8)}
    {curM : PqRatchetState} {tag : BitVec 32} {wt : WireType} {e : DecodeErr}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hmf : PqRatchetState.mergeField curM tag wt rest RECURSION_LIMIT = .error e) :
    mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT = none := by
  have hpos : 0 < cur.length := List.length_pos_iff.mpr hne
  obtain ⟨f', hf'⟩ : ∃ f', cur.length = f' + 1 := ⟨cur.length - 1, by omega⟩
  rw [hf', mergeLoopBin.eq_def]
  simp [show ¬ (cur.length ≤ 0) by omega, hdk, hmf, Except.toOption]

/-! ## 3. `ChainEpochPBSliceOwn` Relocation & Singleton Append -/

theorem relocatable_chainEpochPBSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ (links : List ChainEpochPB),
      Relocatable (links.length * 112) (fun p => ChainEpochPBSliceOwn block p .full links)
  | [] => relocatable_emp
  | ep :: eps => by
    have h := relocatable_sepConj (relocatable_chainEpochPBOwn block ep)
      (relocatable_chainEpochPBSliceOwn block eps)
    rw [show 0x70 + eps.length * 112 = (ep :: eps).length * 112 by simp [List.length_cons]; omega,
        show BitVec.ofNat 64 0x70 = 0x70#64 from rfl] at h
    exact h

theorem chainEpochPBSliceOwn_append_singleton (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (links : List ChainEpochPB) (ep : ChainEpochPB) (ptr : BitVec 64),
      (ChainEpochPBSliceOwn block ptr dq links ∗
        ChainEpochPBOwn block (ptr + BitVec.ofNat 64 (links.length * 112)) dq ep) ⊢
        ChainEpochPBSliceOwn block ptr dq (links ++ [ep])
  | [], ep, ptr => by
    simp only [List.nil_append, List.length_nil, Nat.zero_mul,
      ChainEpochPBSliceOwn, emp_sepConj, sepConj_emp]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Entails.rfl
  | x :: xs, ep, ptr => by
    simp only [List.cons_append, ChainEpochPBSliceOwn, sepConj_assoc]
    have hmul : (x :: xs).length * 112 = 112 + xs.length * 112 := by
      simp only [List.length_cons]; omega
    have hptr : ptr + BitVec.ofNat 64 ((x :: xs).length * 112) =
        (ptr + 0x70#64) + BitVec.ofNat 64 (xs.length * 112) := by
      rw [hmul, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 112 = 0x70#64 from rfl]
    rw [hptr]
    exact sepConj_mono_right _ (chainEpochPBSliceOwn_append_singleton block dq xs ep (ptr + 0x70#64))

/-! ## 4. `ProstKindNonOwning` Bit-Twiddling & `PqRatchetStateResultOwn` Epilogues -/

/-- At `0x998..0x9a8` of `spqr::decode_state`, a non-owning `DecodeErrorKind` word
`w = 0x8000000000000000#64 + BitVec.ofNat 64 k` (`k < 11`) has MSB `1` (`slt 0 = true`) and
`w ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 k < 11`, so the String-drop branch `b.hs 0xa04`
is never taken. -/
theorem nonOwningKind_word_checks {k : Nat} (hk : k < 11) :
    let w := 0x8000000000000000#64 + BitVec.ofNat 64 k
    w.slt 0#64 = true ∧ w ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 k ∧
      (BitVec.ofNat 64 k).ult 11#64 = true := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (hsplit : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ (bs : List (BitVec 8)), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hsplit (Reaches.materialize_uninit addr len hk)

theorem pqRatchetStatePBOwn_default_of_niche_pts (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {t1 t2 t3 : List (BitVec 8)}
    (hb : ptr.toNat + 0x160 ≤ 2 ^ 64)
    (ht1 : t1.length = 40) (ht2 : t2.length = 72) (ht3 : t3.length = 216) :
    ((ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full t1) ∗
     (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x38#64) .full t2) ∗
     (ptsToU64 (ptr + 0x80#64) .full nicheMinus3Word ∗ ptsTo (ptr + 0x88#64) .full t3)) ⊢
      PqRatchetStatePBOwn block ptr .full
        { versionNegotiation := none, chain := none, inner := none } := by
  have hb30 : (ptr + 0x30#64).toNat + 0x50 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hb80 : (ptr + 0x80#64).toNat + 0xe0 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hvn : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full t1) ⊢
      OptVersionNegotiationPBOwn block ptr .full none := by
    unfold OptVersionNegotiationPBOwn
    refine Entails.trans ?_ (sepExists_intro _ t1)
    exact pure_sepConj_intro_left ⟨by omega, ht1⟩ Entails.rfl
  have hch : (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x38#64) .full t2) ⊢
      OptChainPBOwn block (ptr + 0x30#64) .full none := by
    unfold OptChainPBOwn
    rw [show ptr + 0x38#64 = (ptr + 0x30#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ t2)
    exact pure_sepConj_intro_left ⟨hb30, ht2⟩ Entails.rfl
  have hin : (ptsToU64 (ptr + 0x80#64) .full nicheMinus3Word ∗ ptsTo (ptr + 0x88#64) .full t3) ⊢
      OptPqRatchetInnerPBOwn block (ptr + 0x80#64) .full none := by
    unfold OptPqRatchetInnerPBOwn
    rw [show ptr + 0x88#64 = (ptr + 0x80#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ t3)
    exact pure_sepConj_intro_left ⟨hb80, ht3⟩ Entails.rfl
  unfold PqRatchetStatePBOwn
  exact pure_sepConj_intro_left hb (sepConj_mono hvn (sepConj_mono hch hin))

/-- Materializes uninitialized padding slices around the three niche sentinel words written by the
empty-slice fast path (`0x660..0x674`) or prologue (`0x4c..0x74`) of `spqr::decode_state`. -/
theorem reaches_pqRatchetStatePBOwn_default_of_niche_strs {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (hb : ptr.toNat + 0x160 ≤ 2 ^ 64)
    (hsplit : P ⊢
      (ptsToU64 ptr .full vecNoneNicheWord ∗
       ptsToUninit (ptr + 8#64) 40 ∗
       ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗
       ptsToUninit (ptr + 0x38#64) 72 ∗
       ptsToU64 (ptr + 0x80#64) .full nicheMinus3Word ∗
       ptsToUninit (ptr + 0x88#64) 216) ∗ R)
    (hk : Reaches onExit pc
      (PqRatchetStatePBOwn block ptr .full
        { versionNegotiation := none, chain := none, inner := none } ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_materialize_uninit (R :=
      ptsToU64 ptr .full vecNoneNicheWord ∗ ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗
      ptsToUninit (ptr + 0x38#64) 72 ∗ ptsToU64 (ptr + 0x80#64) .full nicheMinus3Word ∗
      ptsToUninit (ptr + 0x88#64) 216 ∗ R)
    (ptr + 8#64) 40 (Entails.trans hsplit (by sep_perm)) fun t1 ht1 => ?_
  refine reaches_materialize_uninit (R :=
      ptsTo (ptr + 8#64) .full t1 ∗ ptsToU64 ptr .full vecNoneNicheWord ∗
      ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗
      ptsToU64 (ptr + 0x80#64) .full nicheMinus3Word ∗
      ptsToUninit (ptr + 0x88#64) 216 ∗ R)
    (ptr + 0x38#64) 72 (by sep_perm) fun t2 ht2 => ?_
  refine reaches_materialize_uninit (R :=
      ptsTo (ptr + 0x38#64) .full t2 ∗ ptsTo (ptr + 8#64) .full t1 ∗
      ptsToU64 ptr .full vecNoneNicheWord ∗ ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗
      ptsToU64 (ptr + 0x80#64) .full nicheMinus3Word ∗ R)
    (ptr + 0x88#64) 216 (by sep_perm) fun t3 ht3 => ?_
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full t1) ∗
     (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x38#64) .full t2) ∗
     (ptsToU64 (ptr + 0x80#64) .full nicheMinus3Word ∗ ptsTo (ptr + 0x88#64) .full t3)) ∗ R) ?_) hk
  exact sepConj_mono_left _ (pqRatchetStatePBOwn_default_of_niche_pts block ptr hb ht1 ht2 ht3)

theorem pqRatchetStateResultOwn_err_stateDecode_of_pts (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) {errPad tail : List (BitVec 8)}
    (hb : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (herrPad : errPad.length = 23) (htail : tail.length = 320) :
    (ptsToU64 sretPtr .full nicheMinus2Word ∗
     (ptsToU8 (sretPtr + 8#64) .full 0#8 ∗ ptsTo (sretPtr + 9#64) .full errPad) ∗
     ptsTo (sretPtr + 0x20#64) .full tail) ⊢
      PqRatchetStateResultOwn block sretPtr .full (.error .stateDecode) := by
  have hjoin : (ptsToU8 (sretPtr + 8#64) .full 0#8 ∗ ptsTo (sretPtr + 9#64) .full errPad) =
      ptsTo (sretPtr + 8#64) .full (0#8 :: errPad) := by
    have h := ptsTo_append (addr := sretPtr + 8#64) (dq := .full) (bs1 := [0#8]) (bs2 := errPad)
      (by simp [herrPad])
    rw [show (sretPtr + 8#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = sretPtr + 9#64 by
      change (sretPtr + 8#64) + 1#64 = sretPtr + 9#64; rw [BitVec.add_assoc]; rfl] at h
    exact h.symm
  rw [hjoin]
  have hb8 : (sretPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have herr : ptsTo (sretPtr + 8#64) .full (0#8 :: errPad) ⊢
      SpqrErrorOwn (sretPtr + 8#64) .full .stateDecode := by
    unfold SpqrErrorOwn
    refine Entails.trans ?_ (sepExists_intro _ (0#8 :: errPad))
    dsimp only; rw [sepConj_emp]
    exact pure_sepConj_intro_left ⟨hb8, by simp [herrPad], rfl, trivial⟩ Entails.rfl
  unfold PqRatchetStateResultOwn
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left ⟨hb, htail⟩
    (sepConj_mono_right _ (sepConj_mono_left _ herr))

/-- Materializes `PqRatchetStateResultOwn block sretPtr .full (.error .stateDecode)` after writing
`nicheMinus2Word` at `sretPtr` and `0#8` at `sretPtr + 8` (`0x9d8..0x9dc` of `spqr::decode_state`). -/
theorem reaches_pqRatchetStateResultOwn_err_stateDecode {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (hb : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hsplit : P ⊢
      (ptsToU64 sretPtr .full nicheMinus2Word ∗
       ptsToU8 (sretPtr + 8#64) .full 0#8 ∗
       ptsToUninit (sretPtr + 9#64) 343) ∗ R)
    (hk : Reaches onExit pc
      (PqRatchetStateResultOwn block sretPtr .full (.error .stateDecode) ∗ R) post) :
    Reaches onExit pc P post := by
  have hsplit343 : ptsToUninit (sretPtr + 9#64) 343 =
      (ptsToUninit (sretPtr + 9#64) 23 ∗ ptsToUninit (sretPtr + 0x20#64) 320) := by
    have hm := (ptsToUninit_merge_step (base := sretPtr + 9#64) (m := 23) (n := 320) (by decide)).symm
    rw [show (23 + 320 : Nat) = 343 from rfl,
        show (sretPtr + 9#64) + BitVec.ofNat 64 23 = sretPtr + 0x20#64 by
          rw [BitVec.add_assoc]; rfl] at hm
    exact hm
  refine reaches_materialize_uninit (R :=
      ptsToU64 sretPtr .full nicheMinus2Word ∗ ptsToU8 (sretPtr + 8#64) .full 0#8 ∗
      ptsToUninit (sretPtr + 0x20#64) 320 ∗ R)
    (sretPtr + 9#64) 23 (Entails.trans hsplit (by rw [hsplit343]; sep_perm)) fun errPad herrPad => ?_
  refine reaches_materialize_uninit (R :=
      ptsTo (sretPtr + 9#64) .full errPad ∗ ptsToU64 sretPtr .full nicheMinus2Word ∗
      ptsToU8 (sretPtr + 8#64) .full 0#8 ∗ R)
    (sretPtr + 0x20#64) 320 (by sep_perm) fun tail htail => ?_
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 sretPtr .full nicheMinus2Word ∗
     (ptsToU8 (sretPtr + 8#64) .full 0#8 ∗ ptsTo (sretPtr + 9#64) .full errPad) ∗
     ptsTo (sretPtr + 0x20#64) .full tail) ∗ R) ?_) hk
  exact sepConj_mono_left _ (pqRatchetStateResultOwn_err_stateDecode_of_pts block sretPtr hb herrPad htail)

/-! ## 5. `spqr::decode_state` Dependencies, Stack Frame, Loop Registers, & `.ok` Unpack -/

@[expose] def optEncMax : Option PolynomialEncoder → Nat
  | none => 0
  | some e => Nat.max e.pts.length e.polys.length

@[expose] def optDecMax : Option PolynomialDecoder → Nat
  | none => 0
  | some d => d.pts.length

@[expose] def v1InnerMaxVecLen : V1State.InnerState → Nat
  | .keysUnsampled _ => 0
  | .keysSampled v => optEncMax v.sendingHdr
  | .headerSent v => Nat.max (optEncMax v.sendingEk) (optDecMax v.receivingCt1)
  | .ct1Received v => optEncMax v.sendingEk
  | .ekSentCt1Received v => optDecMax v.receivingCt2
  | .noHeaderReceived v => optDecMax v.receivingHdr
  | .headerReceived v => optDecMax v.receivingEk
  | .ct1Sampled v => Nat.max (optEncMax v.sendingCt1) (optDecMax v.receivingEk)
  | .ekReceivedCt1Sampled v => optEncMax v.sendingCt1
  | .ct1Acknowledged v => optDecMax v.receivingEk
  | .ct2Sampled v => optEncMax v.sendingCt2

@[expose] def v1MaxVecLen (v : V1State) : Nat :=
  match v.innerState with
  | none => 0
  | some s => v1InnerMaxVecLen s

@[expose] def pqMaxVecLen (st : PqRatchetState) : Nat :=
  match st.inner with
  | none => 0
  | some (.v1 v) => v1MaxVecLen v

@[expose] def pqChainLinksLen (st : PqRatchetState) : Nat :=
  match st.chain with
  | none => 0
  | some c => c.links.length

/-- All 52 `bl` call offsets inside `_RNvCs9vWyNfiRYgx_4spqr12decode_state`. -/
@[expose] def decodeStateCallOffs : List Nat :=
  [0x80, 0xec, 0x130, 0x158, 0x1c0, 0x1d8, 0x1ec, 0x214, 0x270, 0x314, 0x32c, 0x34c, 0x364,
   0x37c, 0x39c, 0x3d8, 0x3f4, 0x45c, 0x49c, 0x4d0, 0x4f0, 0x510, 0x554, 0x594, 0x5a8, 0x5bc,
   0x69c, 0x6b8, 0x6d0, 0x700, 0x790, 0x7b8, 0x7d4, 0x7f8, 0x814, 0x83c, 0x854, 0x8bc, 0x8f8,
   0x944, 0x96c, 0x980, 0x988, 0x9c0, 0x9d0, 0xa14, 0xa40, 0xa58, 0xa94, 0xac8, 0xae4, 0xb90]

structure SpqrDecodeStateDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  codec : SpqrProtoCodecDeps onExit pl ctx m
  maxEpochCap : Nat
  h_maxWire_le_vec : codec.maxWireLen ≤ codec.maxVecCap
  h_maxWire_le_epoch : codec.maxWireLen ≤ maxEpochCap
  h_maxEpochCap_req : 112 * rawVecGrowOneCap maxEpochCap ≤ MAX_MALLOC_REQ
  dropPqStack : Nat
  dropInnerStack : Nat
  v1MergeStack : Nat
  h_ro_cst8_0 : ctx ⊢ RODataAtomLoaded cst8_off0Atom pl
  h_code_ds : ctx ⊢ CodeAtomLoaded spqrDecodeStateAtom pl
  h_ven_ds : AtomNoVeneers pl spqrDecodeStateAtom.id decodeStateCallOffs
  h_code_cp : ctx ⊢ CodeAtomLoaded mergeChainParamsAtom pl
  h_ven_cp : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs
  h_code_ed : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl
  h_ven_ed : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  grow_epoch_fresh_ok : ∀ (selfPtr oldPtr : BitVec 64) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 112 pa sa codec.allocStack)
  grow_epoch_grow_ok : ∀ (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 112 oldCap bs pa sa codec.reallocStack)
  drop_pq_ok : ∀ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropPqRatchetStateAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa dropPqStack)
  drop_opt_inner_ok : ∀ (ptr : BitVec 64) (v : V1State) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropOptInnerStateAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full v) pa sa dropInnerStack)
  merge_v1_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → v1MaxVecLen v + bs.length ≤ codec.maxVecCap →
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeSpec V1StatePBOwn V1State.mergeField m.Heap m.Block wt 100 4
        msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (mergePhysNeed V1State.mergeField codec.stepPhys codec.errPhys 4 wt v bs 100)
        (mergeSlotsNeed V1State.mergeField codec.stepSlots codec.errSlots 4 wt v bs 100)
        v1MergeStack)
  merge_v1_vec_le : ∀ {wt : WireType} {v v' : V1State} {bs rest' : List (BitVec 8)},
    mergeMessage V1State.mergeField wt v bs 100 = .ok (v', rest') →
      v1MaxVecLen v' + rest'.length ≤ v1MaxVecLen v + bs.length

namespace SpqrDecodeStateDeps

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

@[expose] def growEpochPhys (d : SpqrDecodeStateDeps onExit pl ctx m) : Nat :=
  Nat.max 1081344 (reallocPhysCost (112 * rawVecGrowOneCap d.maxEpochCap))

@[expose] def growEpochSlots (_d : SpqrDecodeStateDeps onExit pl ctx m) : Nat := 36

@[expose] def topStepPhys (d : SpqrDecodeStateDeps onExit pl ctx m) : Nat :=
  d.codec.stepPhys + d.growEpochPhys

@[expose] def topStepSlots (d : SpqrDecodeStateDeps onExit pl ctx m) : Nat :=
  d.codec.stepSlots + d.growEpochSlots

@[expose] def physNeed (d : SpqrDecodeStateDeps onExit pl ctx m) (bsLen : Nat) : Nat :=
  d.topStepPhys * bsLen + 6 * d.codec.errPhys

@[expose] def slotsNeed (d : SpqrDecodeStateDeps onExit pl ctx m) (bsLen : Nat) : Nat :=
  d.topStepSlots * bsLen + 6 * d.codec.errSlots

@[expose] def calleeStack (d : SpqrDecodeStateDeps onExit pl ctx m) : Nat :=
  Nat.max (d.codec.levelStackNeed 0)
    (Nat.max d.dropPqStack (Nat.max d.dropInnerStack d.v1MergeStack))

@[expose] def stackNeed (d : SpqrDecodeStateDeps onExit pl ctx m) : Nat :=
  0x580 + d.calleeStack

theorem calleeStack_bounds (d : SpqrDecodeStateDeps onExit pl ctx m) :
    d.codec.levelStackNeed 0 ≤ d.calleeStack ∧
    d.codec.baseCalleeStack ≤ d.calleeStack ∧
    d.dropPqStack ≤ d.calleeStack ∧
    d.dropInnerStack ≤ d.calleeStack ∧
    d.v1MergeStack ≤ d.calleeStack := by
  have h0 : d.codec.baseCalleeStack ≤ d.codec.levelStackNeed 0 := by
    dsimp only [SpqrProtoCodecDeps.levelStackNeed]; omega
  unfold calleeStack; simp only [Nat.max_def]; split_ifs <;> omega

end SpqrDecodeStateDeps

/-- Saved callee-saved registers (`d8` at `+0x510`, `x29..x19` at `+0x520..+0x580`) for
`spqr::decode_state` (`sp = rb0.sp - 0x580`). -/
@[expose] def SavedFrameDecodeState (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp + 0x510#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (sp + 0x520#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp + 0x530#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp + 0x540#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp + 0x550#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp + 0x560#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp + 0x570#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Preservation of `d9..d15` across `spqr::decode_state` (which only saves/clobbers `d8`). -/
@[expose] def CsAboveD9 (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem CsAboveD9.refl (rb0 : MachineRegs) : CsAboveD9 rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CsAboveD9.of_sym_call {rb0 rb1 : MachineRegs} (rb2 : MachineRegs)
    (h1 : CsAboveD9 rb0 rb1) (hcs : CalleeSavedPreserved rb1 rb2) : CsAboveD9 rb0 rb2 := by
  rcases h1 with ⟨h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨hcs.d9_eq.trans h9, hcs.d10_eq.trans h10, hcs.d11_eq.trans h11, hcs.d12_eq.trans h12,
    hcs.d13_eq.trans h13, hcs.d14_eq.trans h14, hcs.d15_eq.trans h15⟩

/-- Callee-saved loop-invariant registers held across `0x7c`, `0x204`, and `0x500` of
`spqr::decode_state` (all preserved across `AbiCallOk` calls via `of_sym_call`). -/
@[expose] def DecodeStateCoreRegs (rb0 rb : MachineRegs) (sretPtr : BitVec 64) : Prop :=
  rb.sp = rb0.sp - 0x580#64 ∧
  rb.x29 = rb0.sp - 0x60#64 ∧
  rb.x19 = sretPtr ∧
  rb.x21 = 0x8000000000000006#64 ∧
  rb.x22 = (rb0.sp - 0x580#64) + 0x160#64 ∧
  rb.x23 = vecNoneNicheWord ∧
  rb.x24 = (rb0.sp - 0x580#64) + 0x1e0#64 ∧
  rb.x26 = nicheMinus2Word ∧
  rb.x28 = 1#64 ∧
  rb.simd.v8.truncate 64 = 1#64 ∧
  CsAboveD9 rb0 rb

theorem DecodeStateCoreRegs.of_sym_call {rb0 rb1 : MachineRegs} (rb2 : MachineRegs)
    {sretPtr : BitVec 64} (h : DecodeStateCoreRegs rb0 rb1 sretPtr)
    (hcs : CalleeSavedPreserved rb1 rb2) : DecodeStateCoreRegs rb0 rb2 sretPtr := by
  rcases h with ⟨hsp, hx29, hx19, hx21, hx22, hx23, hx24, hx26, hx28, hd8, hd9⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x29_eq.trans hx29, hcs.x19_eq.trans hx19,
    hcs.x21_eq.trans hx21, hcs.x22_eq.trans hx22, hcs.x23_eq.trans hx23,
    hcs.x24_eq.trans hx24, hcs.x26_eq.trans hx26, hcs.x28_eq.trans hx28,
    hcs.d8_eq.trans hd8, hd9.of_sym_call rb2 hcs⟩

/-! ## 6. Unified Two-Mode `SpqrDecodeStateDepsU` & `TopLoopBudgetU` -/

@[expose] def growEpochCostP (mode : BudgetMode) (linPhys : Nat) : Nat :=
  match mode with
  | .linear => linPhys
  | .canon => poolAllocPhys 448

@[expose] def growEpochCostS (mode : BudgetMode) (linSlots : Nat) : Nat :=
  match mode with
  | .linear => linSlots
  | .canon => poolAllocSlots6400 448

/-- Unified `RawVec<ChainEpoch>::grow_one` contract recording exact `newCap = 4` on fresh
(`links = []`) growth so `.canon` preserves `cap = 4` across `ChainFlexOwn`. -/
@[expose] def chainEpochGrowOneSpecU (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa growPhys growSlots stackNeed : Nat) : Carbon.AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + links.length * 112 ≤ 2 ^ 64 ∧ growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 links.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    (if links.length = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full links ∗ block bufPtr (links.length * 112)) ∗ heap pa sa
  post := fun _ _ =>
    ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜links.length < newCap ∧ (links.length = 0 → newCap = 4) ∧
        newCap * 112 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
        newPtr.toNat + newCap * 112 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      ChainEpochPBSliceOwn block newPtr .full links ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (links.length * 112)) ((newCap - links.length) * 112) ∗
      block newPtr (newCap * 112) ∗ heap pa' sa'

@[simp] theorem chainEpochGrowOneSpecU_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa gp gs sn : Nat) :
    (chainEpochGrowOneSpecU heap block hdrPtr bufPtr links pa sa gp gs sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainEpochGrowOneSpecU_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa gp gs sn : Nat) :
    (chainEpochGrowOneSpecU heap block hdrPtr bufPtr links pa sa gp gs sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Unified dependency bundle for `spqr::decode_state`, parameterized by `BudgetMode` and
`(heap, block)` so both `MallocngIface` (`.linear`) and pooled `DeserHeap0` (`.canon`) share
a single symbolic-execution proof. -/
structure SpqrDecodeStateDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mode : BudgetMode)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) where
  codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block
  maxEpochCap : Nat
  h_maxWire_le_vec : codec.maxWireLen ≤ codec.maxVecCap
  h_maxWire_le_epoch : codec.maxWireLen ≤ maxEpochCap
  h_maxEpochCap_req : mode = .linear → 112 * rawVecGrowOneCap maxEpochCap ≤ MAX_MALLOC_REQ
  growEpochPhys : Nat
  growEpochSlots : Nat
  growEpochStack : Nat
  dropPqStack : Nat
  dropInnerStack : Nat
  v1MergeStack : Nat
  h_canon_stacks : mode = .canon → growEpochStack ≤ 4992 ∧ v1MergeStack ≤ 6416
  h_lin_growEpochStack : mode = .linear →
    growEpochStack ≤ 112 + Nat.max codec.allocStack codec.reallocStack
  h_ro_cst8_0 : ctx ⊢ RODataAtomLoaded cst8_off0Atom pl
  h_code_ds : ctx ⊢ CodeAtomLoaded spqrDecodeStateAtom pl
  h_ven_ds : AtomNoVeneers pl spqrDecodeStateAtom.id decodeStateCallOffs
  h_code_cp : ctx ⊢ CodeAtomLoaded mergeChainParamsAtom pl
  h_ven_cp : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs
  h_code_ed : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl
  h_ven_ed : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  grow_epoch_ok : ∀ (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB) (pa sa : Nat),
    links.length ≤ maxEpochCap →
    (mode = .canon → links = []) →
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (chainEpochGrowOneSpecU heap block hdrPtr bufPtr links pa sa
        (growEpochCostP mode growEpochPhys) (growEpochCostS mode growEpochSlots) growEpochStack)
  drop_pq_ok : mode = .linear → ∀ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropPqRatchetStateAtom.id) ctx
      (dropGlueSpec heap ptr 0x160 (PqRatchetStatePBOwn block ptr .full st) pa sa dropPqStack)
  drop_opt_inner_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropOptInnerStateAtom.id) ctx
      (dropGlueSpec heap ptr 0xe0 (V1StatePBOwn block ptr .full v) pa sa dropInnerStack)
  merge_v1_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → v1MaxVecLen v + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () v bs 100).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField heap block wt 100 4
        msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon codec.stepPhys codec.errPhys 4 wt () v bs 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon codec.stepSlots codec.errSlots 4 wt () v bs 100)
        v1MergeStack)
  merge_v1_vec_le : ∀ {wt : WireType} {v v' : V1State} {bs rest' : List (BitVec 8)},
    mergeMessage V1State.mergeField wt v bs 100 = .ok (v', rest') →
      v1MaxVecLen v' + rest'.length ≤ v1MaxVecLen v + bs.length

namespace SpqrDecodeStateDepsU

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}

@[expose] def topStepPhys (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block) : Nat :=
  d.codec.stepPhys + d.growEpochPhys

@[expose] def topStepSlots (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block) : Nat :=
  d.codec.stepSlots + d.growEpochSlots

@[expose] def physNeedU (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs : List (BitVec 8)) : Nat :=
  match mode with
  | .linear => d.topStepPhys * bs.length + 6 * d.codec.errPhys
  | .canon =>
    match mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 with
    | some (_, p, _) => p
    | none => 0

@[expose] def slotsNeedU (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs : List (BitVec 8)) : Nat :=
  match mode with
  | .linear => d.topStepSlots * bs.length + 6 * d.codec.errSlots
  | .canon =>
    match mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 with
    | some (_, _, s) => s
    | none => 0

@[expose] def calleeStackU (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block) : Nat :=
  match mode with
  | .linear =>
    Nat.max (d.codec.levelStackNeed 0)
      (Nat.max d.dropPqStack (Nat.max d.dropInnerStack d.v1MergeStack))
  | .canon => 6416

@[expose] def stackNeedU (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block) : Nat :=
  0x580 + d.calleeStackU

theorem calleeStackU_bounds (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block) :
    d.codec.stackNeedU 0 5136 ≤ d.calleeStackU ∧
    d.codec.stackNeedU 0 5360 ≤ d.calleeStackU ∧
    d.codec.varintStack ≤ d.calleeStackU ∧
    d.codec.bytesStack ≤ d.calleeStackU ∧
    d.growEpochStack ≤ d.calleeStackU ∧
    d.v1MergeStack ≤ d.calleeStackU ∧
    (mode = .linear → d.codec.baseCalleeStack ≤ d.calleeStackU) ∧
    (mode = .linear → d.dropPqStack ≤ d.calleeStackU) ∧
    (mode = .linear → d.dropInnerStack ≤ d.calleeStackU) := by
  cases mode with
  | linear =>
    have h0 : d.codec.baseCalleeStack ≤ d.codec.levelStackNeed 0 := by
      dsimp only [SpqrProtoCodecDepsU.levelStackNeed]; omega
    have hb := d.codec.baseCalleeStack_bounds
    have hg := d.h_lin_growEpochStack rfl
    have hmax : 112 + Nat.max d.codec.allocStack d.codec.reallocStack ≤ d.codec.baseCalleeStack := by
      omega
    dsimp only [calleeStackU, SpqrProtoCodecDepsU.stackNeedU]
    simp only [Nat.max_def]; split_ifs <;> omega
  | canon =>
    have hc := d.codec.h_canon_stacks rfl
    have hds := d.h_canon_stacks rfl
    dsimp only [calleeStackU, SpqrProtoCodecDepsU.stackNeedU]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

end SpqrDecodeStateDepsU

/-- Unified top-level loop budget invariant for `spqr::decode_state`:
- `.linear`: legacy `O(bs.length)` worst-case inequalities;
- `.canon`: exact remaining canonical cost from `mergeLoopCanon ... pqRatchetStepCanon`. -/
@[expose] def TopLoopBudgetU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) : Prop :=
  match mode with
  | .linear =>
    d.physNeedU bs ≤ physAvail ∧ d.slotsNeedU bs ≤ slotsAvail ∧
    physAvail - d.topStepPhys * (bs.length - cur.length) ≤ curPhys ∧
    slotsAvail - d.topStepSlots * (bs.length - cur.length) ≤ curSlots
  | .canon =>
    ∃ totP totS remP remS,
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon cur.length () curM cur 0 100 =
        some ((), remP, remS) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + remP ≤ curPhys ∧ slotsAvail - totS + remS ≤ curSlots

theorem topLoopBudgetU_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hp : d.physNeedU bs ≤ physAvail) (hs : d.slotsNeedU bs ≤ slotsAvail)
    (hcan : mode = .canon →
      (mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100).isSome = true) :
    TopLoopBudgetU d bs physAvail slotsAvail default bs physAvail slotsAvail := by
  cases mode with
  | linear =>
    dsimp only [TopLoopBudgetU]
    exact ⟨hp, hs, by simp, by simp⟩
  | canon =>
    dsimp only [TopLoopBudgetU, SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp hs ⊢
    cases hml : mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 with
    | none => have hc := hcan rfl; rw [hml] at hc; cases hc
    | some r =>
      rcases r with ⟨u, totP, totS⟩
      cases u; rw [hml] at hp hs; dsimp only at hp hs
      exact ⟨totP, totS, totP, totS, rfl, rfl, hp, hs, by omega, by omega⟩

theorem topLoopBudgetU_exit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    {curM : PqRatchetState} {curPhys curSlots : Nat}
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM [] curPhys curSlots) :
    physAvail - d.physNeedU bs ≤ curPhys ∧ slotsAvail - d.slotsNeedU bs ≤ curSlots := by
  cases mode with
  | linear =>
    dsimp only [TopLoopBudgetU, SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU,
      List.length_nil, Nat.sub_zero] at hb ⊢
    exact ⟨by omega, by omega⟩
  | canon =>
    dsimp only [TopLoopBudgetU, SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hb ⊢
    rcases hb with ⟨totP, totS, remP, remS, htot, hrem, _, _, hcp, hcs⟩
    rw [htot]
    rw [List.length_nil, mergeLoopCanon.eq_def] at hrem
    cases hrem
    exact ⟨by omega, by omega⟩

theorem topLoopBudgetU_has_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState}
    (hne : cur ≠ [])
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    d.codec.varintPhys ≤ curPhys ∧ d.codec.varintSlots ≤ curSlots ∧
    (mode = .linear ∨ ∃ v r, CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint cur = .ok (v, r)) := by
  cases mode with
  | linear =>
    dsimp only [TopLoopBudgetU, SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hb
    have h1 := d.codec.errPhys_bounds.2.1; have h2 := d.codec.errSlots_bounds.2.1
    have hcur_le : bs.length - cur.length ≤ bs.length := Nat.sub_le _ _
    have hm1 := Nat.mul_le_mul_left d.topStepPhys hcur_le
    have hm2 := Nat.mul_le_mul_left d.topStepSlots hcur_le
    exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl
    dsimp only [TopLoopBudgetU] at hb
    rcases hb with ⟨_, _, _, _, _, hrem, _, _, _, _⟩
    have hpos : 0 < cur.length := List.length_pos_iff.mpr hne
    obtain ⟨f', hf'⟩ : ∃ f', cur.length = f' + 1 := ⟨cur.length - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hrem
    simp only [show ¬ (cur.length ≤ 0) by omega, ↓reduceIte] at hrem
    rcases hdv : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint cur with _ | ⟨v, r⟩
    · simp [decodeKey, hdv, Bind.bind, Except.bind, Except.toOption] at hrem
    · exact ⟨by omega, by omega, Or.inr ⟨v, r, rfl⟩⟩

theorem topLoopBudgetU_lin_of_dk_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState}
    (hne : cur ≠ []) (hdk : (decodeKey cur).toOption = none)
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    exfalso
    rcases hb with ⟨_, _, _, _, _, hrem, _, _, _, _⟩
    have hpos : 0 < cur.length := List.length_pos_iff.mpr hne
    obtain ⟨f', hf'⟩ : ∃ f', cur.length = f' + 1 := ⟨cur.length - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hrem
    simp [show ¬ (cur.length ≤ 0) by omega, hdk] at hrem

theorem topLoopBudgetU_lin_of_skip {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {tag : BitVec 32} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (ht1 : tag ≠ 1#32) (ht2 : tag ≠ 2#32) (ht3 : tag ≠ 3#32)
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    exfalso
    rcases hb with ⟨_, _, _, _, _, hrem, _, _, _, _⟩
    have hpos : 0 < cur.length := List.length_pos_iff.mpr hne
    obtain ⟨f', hf'⟩ : ∃ f', cur.length = f' + 1 := ⟨cur.length - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hrem
    have hsc : pqRatchetStepCanon () curM tag wt rest = none := by
      unfold pqRatchetStepCanon
      simp [beq_false_of_ne ht1, beq_false_of_ne ht2, beq_false_of_ne ht3]
    simp [show ¬ (cur.length ≤ 0) by omega, hdk, hsc, Except.toOption] at hrem

theorem topLoopBudgetU_step_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {tag : BitVec 32} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    ∃ totP totS cp cs rp rs nextM rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      pqRatchetStepCanon () curM tag wt rest = some ((), cp, cs) ∧
      PqRatchetState.mergeField curM tag wt rest 100 = .ok (nextM, rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length () nextM rest' 0 100 =
        some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (cp + rp) ≤ curPhys ∧ slotsAvail - totS + (cs + rs) ≤ curSlots := by
  rcases hb with ⟨totP, totS, remP, remS, htot, hrem, htP, htS, hcp, hcs⟩
  have hpos : 0 < cur.length := List.length_pos_iff.mpr hne
  obtain ⟨f', hf'⟩ : ∃ f', cur.length = f' + 1 := ⟨cur.length - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def] at hrem
  simp only [show ¬ (cur.length ≤ 0) by omega, ↓reduceIte, hdk, Except.toOption] at hrem
  rcases hsc : pqRatchetStepCanon () curM tag wt rest with _ | ⟨u, cp, cs⟩
  · simp [hsc] at hrem
  · cases u; simp only [hsc] at hrem
    rcases hmf : PqRatchetState.mergeField curM tag wt rest 100 with _ | ⟨nextM, rest'⟩
    · simp [hmf] at hrem
    · simp only [hmf] at hrem
      have hlt1 := decodeKey_length_lt hdk
      have hle2 := (protoPrefixStep_pqRatchetState_mergeField curM tag wt 100).length_le hmf
      rw [mergeLoopCanon_fuel protoPrefixStep_pqRatchetState_mergeField
        rest'.length rest' 0 f' rest'.length () nextM 100
        (Nat.le_refl _) (by omega) (Nat.le_refl _)] at hrem
      rcases hnext : mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon
          rest'.length () nextM rest' 0 100 with _ | ⟨u', rp, rs⟩
      · simp [hnext] at hrem
      · cases u'; simp only [hnext, Option.some.injEq, Prod.mk.injEq] at hrem
        rcases hrem with ⟨_, rfl, rfl⟩
        exact ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase
