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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` Arm `.ct1Sampled` Non-Chunk Paths (`StatesRecvArmCt1SampledStale`)

Proves the `.epochOutOfRange` (`msg.epoch > s.uc.epoch`), stale (`msg.epoch < s.uc.epoch`), and
ignored-payload (`msg.epoch = s.uc.epoch`, non-`.ek`/`.ekCt1Ack`) execution paths of arm
`.ct1Sampled` (`0x0424`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States Message MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  PointSliceOwn PolySliceOwn SortedSetSliceOwn PolyDecoderOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_ptsTo relocatable_ptsToU32 relocatable_pointSliceOwn relocatable_polySliceOwn
  relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own UnchunkedCt1SentOwn StatesOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
  dropGluePoly16Atom dropGlueSortedSet16Atom relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_toNat sp_sub_add_bnd_al8 add_ofNat_align8
  leBytes64_length leBytes128_length bs_split words64_split_8 bs_words1
  ptsTo_merge_zero ptsTo_merge_off
  DropVecSlot spqrByteVecOwn_to_dropVecSlot
  reaches_open_exists reaches_pure_focus reaches_reloc_focus
  reaches_mat_uninit_focus reaches_split_uninit_focus reaches_bupd_focus reaches_to_uninit
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  reaches_prep_epochOutOfRange_out pack_epochOutOfRange_result pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none
  checkSubCodeAtom reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  FrameSavedOwn SavedRegsOwn EpilogueStageOwn frameSaved_reclaim
  epilogueStateBytes states_recv_ok_epilogue
)

theorem le_max_chain {x a b : Nat} (h : x ≤ b) : x ≤ Nat.max a b :=
  Nat.le_trans h (Nat.le_max_right a b)

/-! ## 1. Sub-Atom Windows & Tail-Call Helper -/

theorem trunc64_zext128 (v : BitVec 128) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.truncate 64 v)) = BitVec.truncate 64 v := by
  ext i hi; simp

/-- Tail-call (`b <callee>` after frame pop) wrapper around `AbiCallOk.frame`. -/
theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P₀ P : SepProp} {spec : AbiSpec} (rb0 rb : MachineRegs) {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hperm : P₀ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry P₀
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

@[expose] def ct1SampledGtSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x424 }, align := 4
    bytes := [
      0x28#8, 0x04#8, 0x41#8, 0xf9#8, 0xf4#8, 0x02#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8, 0xe8#8, 0x97#8, 0x9f#8, 0x1a#8,
      0x08#8, 0x21#8, 0x9f#8, 0x5a#8, 0x08#8, 0x1d#8, 0x00#8, 0x72#8, 0x80#8, 0x7d#8, 0x00#8, 0x54#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
      0x21#8, 0xbb#8, 0x00#8, 0x54#8, 0x89#8, 0x00#8, 0x80#8, 0x52#8, 0x28#8, 0xc8#8, 0x40#8, 0xf9#8, 0x74#8, 0x0a#8, 0x00#8, 0xf9#8,
      0x69#8, 0x22#8, 0x00#8, 0x39#8, 0x09#8, 0x00#8, 0x80#8, 0x92#8, 0x69#8, 0x02#8, 0x00#8, 0xf9#8, 0xe8#8, 0x00#8, 0x00#8, 0xb4#8,
      0x20#8, 0xcc#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x28#8, 0xd4#8, 0x40#8, 0xf9#8, 0xe8#8, 0x00#8, 0x00#8, 0xb4#8,
      0x20#8, 0xd8#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x28#8, 0xe0#8, 0x40#8, 0xf9#8, 0xe8#8, 0x00#8, 0x00#8, 0xb4#8,
      0x20#8, 0xe4#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x28#8, 0xec#8, 0x40#8, 0xf9#8, 0xe8#8, 0x00#8, 0x00#8, 0xb4#8,
      0x20#8, 0xf0#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x28#8, 0xf8#8, 0x40#8, 0xf9#8, 0xe8#8, 0x00#8, 0x00#8, 0xb4#8,
      0x20#8, 0xfc#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x20#8, 0x20#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x42#8, 0x08#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x49#8, 0xa9#8,
      0xf6#8, 0x57#8, 0x48#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x47#8, 0xa9#8, 0xfa#8, 0x67#8, 0x46#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x45#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0x44#8, 0xa9#8, 0xe9#8, 0x23#8, 0x43#8, 0x6d#8, 0xeb#8, 0x2b#8, 0x42#8, 0x6d#8, 0xed#8, 0x33#8, 0x41#8, 0x6d#8,
      0xef#8, 0x3b#8, 0xca#8, 0x6c#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8 ]
    relocs := [
      { offset := 0x50, kind := .call26, target := .sym VerifiedLibraries.RustStd.rustDeallocSym false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .sym VerifiedLibraries.RustStd.rustDeallocSym false, addend := 0 },
      { offset := 0x90, kind := .call26, target := .sym VerifiedLibraries.RustStd.rustDeallocSym false, addend := 0 },
      { offset := 0xb0, kind := .call26, target := .sym VerifiedLibraries.RustStd.rustDeallocSym false, addend := 0 },
      { offset := 0xd0, kind := .call26, target := .sym VerifiedLibraries.RustStd.rustDeallocSym false, addend := 0 },
      { offset := 0xe0, kind := .call26, target := .atom dropGluePoly16Atom.id 0, addend := 0 },
      { offset := 0x114, kind := .jump26, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0 } ] }

set_option maxRecDepth 80000 in
theorem ct1SampledGtSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledGtSubAtom 0x424 = true := by decide

/-! ## 2. `PolyEncoderTag64Own` Body & `Relocatable 920` Tail of `States.ct1Sampled` -/

/-- `392`-byte (`0x188` B) body of `PolyEncoderTag64Own` after its leading 64-bit tag word. -/
@[expose] def PolyEncBodyOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) : SepProp :=
  ∃ₛ pad1 : List (BitVec 8),
    ⌜pad1.length = 4⌝ ∗
    (match enc.s with
     | .points pts => ⌜pts.length = 16⌝ ∗ PointSliceOwn block ptr .full pts
     | .polys polys => ⌜polys.length = 16⌝ ∗ PolySliceOwn block ptr .full polys) ∗
    ptsToU32 (ptr + 0x180#64) .full enc.idx ∗
    ptsTo (ptr + 0x184#64) .full pad1

@[expose] def polyEncTagWord (enc : PolyEncoder) : BitVec 64 :=
  match enc.s with
  | .points _ => 0#64
  | .polys _ => 1#64

theorem polyEncoderTag64Own_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ⌜ptr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr .full (polyEncTagWord enc) ∗
      PolyEncBodyOwn block (ptr + 8#64) enc := by
  unfold PolyEncoderTag64Own PolyEncBodyOwn polyEncTagWord
  apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hp1⟩
  have h188 : ptr + 0x188#64 = (ptr + 8#64) + 0x180#64 := by rw [BitVec.add_assoc]; rfl
  have h18c : ptr + 0x18c#64 = (ptr + 8#64) + 0x184#64 := by rw [BitVec.add_assoc]; rfl
  rw [h188, h18c]
  refine pure_sepConj_intro_left hbnd ?_
  cases enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full 0#64 ∗
      (⌜pts.length = 16⌝ ∗ PointSliceOwn block (ptr + 8#64) .full pts ∗
       ptsToU32 ((ptr + 8#64) + 0x180#64) .full enc.idx ∗
       ptsTo ((ptr + 8#64) + 0x184#64) .full pad1)) (sepConj_mono Entails.rfl ?_)
    apply pure_sepConj_elim_left; intro hpts
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    exact pure_sepConj_intro_left hp1
      (sepConj_mono (pure_sepConj_intro_left hpts Entails.rfl) Entails.rfl)
  | polys polys =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full 1#64 ∗
      (⌜polys.length = 16⌝ ∗ PolySliceOwn block (ptr + 8#64) .full polys ∗
       ptsToU32 ((ptr + 8#64) + 0x180#64) .full enc.idx ∗
       ptsTo ((ptr + 8#64) + 0x184#64) .full pad1)) (sepConj_mono Entails.rfl ?_)
    apply pure_sepConj_elim_left; intro hpolys
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    exact pure_sepConj_intro_left hp1
      (sepConj_mono (pure_sepConj_intro_left hpolys Entails.rfl) Entails.rfl)

theorem polyEncoderTag64Own_join (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (polyEncTagWord enc) ∗ PolyEncBodyOwn block (ptr + 8#64) enc) ⊢
      PolyEncoderTag64Own block ptr .full enc := by
  unfold PolyEncBodyOwn PolyEncoderTag64Own polyEncTagWord
  rw [sepConj_comm, Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro pad1
  have h188 : (ptr + 8#64) + 0x180#64 = ptr + 0x188#64 := by rw [BitVec.add_assoc]; rfl
  have h18c : (ptr + 8#64) + 0x184#64 = ptr + 0x18c#64 := by rw [BitVec.add_assoc]; rfl
  rw [h188, h18c]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜pad1.length = 4⌝ ∗
    (ptsToU64 ptr .full (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∗
     (match enc.s with
      | .points pts => ⌜pts.length = 16⌝ ∗ PointSliceOwn block (ptr + 8#64) .full pts
      | .polys polys => ⌜polys.length = 16⌝ ∗ PolySliceOwn block (ptr + 8#64) .full polys) ∗
     ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
     ptsTo (ptr + 0x18c#64) .full pad1)) ?_
  apply pure_sepConj_elim_left; intro hp1
  refine Entails.trans ?_ (sepExists_intro _ pad1)
  refine pure_sepConj_intro_left ⟨hbnd, hp1⟩ ?_
  cases enc.s <;> (dsimp only; sep_perm)

theorem relocatable_polyEncBodyOwn (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x188 (fun p => PolyEncBodyOwn block p enc) := by
  unfold PolyEncBodyOwn
  refine Relocatable.sepExists fun pad1 => Relocatable.pure_left (pad1.length = 4) fun hp1 => ?_
  cases enc.s with
  | points pts =>
    dsimp only
    refine Relocatable.congr
      (P := fun p => ⌜pts.length = 16⌝ ∗
        (PointSliceOwn block p .full pts ∗
         ptsToU32 (p + 0x180#64) .full enc.idx ∗ ptsTo (p + 0x184#64) .full pad1))
      (fun p _ => ⟨by sep_perm, by sep_perm⟩) ?_
    refine Relocatable.pure_left (pts.length = 16) fun hpts => ?_
    have hsl := relocatable_pointSliceOwn block pts; rw [hpts] at hsl
    have h2 := Relocatable.seq (Relocatable.seq hsl (relocatable_ptsToU32 enc.idx))
      (relocatable_ptsTo pad1 hp1)
    exact Relocatable.congr (fun p _ => ⟨by sep_perm, by sep_perm⟩) h2
  | polys polys =>
    dsimp only
    refine Relocatable.congr
      (P := fun p => ⌜polys.length = 16⌝ ∗
        (PolySliceOwn block p .full polys ∗
         ptsToU32 (p + 0x180#64) .full enc.idx ∗ ptsTo (p + 0x184#64) .full pad1))
      (fun p _ => ⟨by sep_perm, by sep_perm⟩) ?_
    refine Relocatable.pure_left (polys.length = 16) fun hpolys => ?_
    have hsl := relocatable_polySliceOwn block polys; rw [hpolys] at hsl
    have h2 := Relocatable.seq (Relocatable.seq hsl (relocatable_ptsToU32 enc.idx))
      (relocatable_ptsTo pad1 hp1)
    exact Relocatable.congr (fun p _ => ⟨by sep_perm, by sep_perm⟩) h2

/-- `920`-byte (`0x398` B) tail of `StatesOwn ... (.ct1Sampled s)` at `selfPtr + 8`. -/
@[expose] def Ct1SampledTailOwn {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    SepProp :=
  PolyEncBodyOwn block ptr s.sending_ct1 ∗
  UnchunkedCt1SentOwn block (ptr + 0x188#64) .full s.uc ∗
  PolyDecoderOwn block (ptr + 0x208#64) .full s.receiving_ek

theorem relocatable_ct1SampledTailOwn {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 920 (fun p => Ct1SampledTailOwn block p s) := by
  unfold Ct1SampledTailOwn
  have h := Relocatable.seq
    (Relocatable.seq (relocatable_polyEncBodyOwn block s.sending_ct1)
      (relocatable_unchunkedCt1SentOwn block s.uc))
    (relocatable_polyDecoderOwn block s.receiving_ek)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h
  · change ((PolyEncBodyOwn block p s.sending_ct1 ∗
      UnchunkedCt1SentOwn block (p + 0x188#64) .full s.uc) ∗
      PolyDecoderOwn block (p + 0x208#64) .full s.receiving_ek) ⊢ _; sep_perm
  · change _ ⊢ ((PolyEncBodyOwn block p s.sending_ct1 ∗
      UnchunkedCt1SentOwn block (p + 0x188#64) .full s.uc) ∗
      PolyDecoderOwn block (p + 0x208#64) .full s.receiving_ek); sep_perm

theorem pack_statesCt1Sampled {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (hbnd : outPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    (ptsToU64 outPtr .full (polyEncTagWord s.sending_ct1) ∗
     Ct1SampledTailOwn block (outPtr + 8#64) s) ⊢
      StatesOwn block outPtr .full (.ct1Sampled s) := by
  unfold Ct1SampledTailOwn StatesOwn
  have h190 : (outPtr + 8#64) + 0x188#64 = outPtr + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  have h210 : (outPtr + 8#64) + 0x208#64 = outPtr + 0x210#64 := by rw [BitVec.add_assoc]; rfl
  rw [h190, h210]
  refine pure_sepConj_intro_left hbnd ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (sepConj_mono (polyEncoderTag64Own_join block outPtr s.sending_ct1 (by omega)) Entails.rfl)

/-! ## 3. Branch 1 (`msg.epoch > s.uc.epoch`, `0x0448..0x0538`) -/

theorem dropVecSlot_zero (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    DropVecSlot block 0#64 ptr = emp := rfl

theorem dropVecSlot_ne_zero (block : BitVec 64 → Nat → SepProp) {cap : BitVec 64}
    (ptr : BitVec 64) (h : cap ≠ 0#64) :
    DropVecSlot block cap ptr = (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap.toNat ∗ block ptr cap.toNat) := by
  unfold DropVecSlot; simp only [h, ↓reduceIte]

private theorem ct1Sampled_gt_post_entails {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
    (rb rb' : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail physNeed slotsNeed stackNeed pa1 : Nat)
    (hpa1 : physAvail ≤ pa1) (hgt : s.uc.epoch < msg.epoch) :
    ((dropGlueSpec m.Heap (selfPtr + 528#64) 0x180
        (SortedSetSliceOwn m.Block (selfPtr + 528#64) .full s.receiving_ek.pts)
        pa1 slotsAvail 0).post rb rb' ∗
      (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
       ptsToUninit selfPtr 528 ∗ ptsToUninit (selfPtr + 912#64) 16 ∗
       MessageOwn msgPtr dqMsg msg ∗ LogFilterOff pl dqLog logVal)) ⊢
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb' := by
  unfold dropGlueSpec StatesRecvDefs.statesRecvSpec States.recv
  dsimp only
  have hs_ep : s.epoch = s.uc.epoch := rfl
  simp only [hs_ep, gt_iff_lt, hgt, ↓reduceIte]
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro pa2
  refine Entails.trans (by sep_perm : _ ⊢ ⌜pa1 ≤ pa2⌝ ∗
    (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
     (ptsToUninit selfPtr 528 ∗ ptsToUninit (selfPtr + 528#64) 384 ∗ ptsToUninit (selfPtr + 912#64) 16) ∗
     MessageOwn msgPtr dqMsg msg ∗ m.Heap pa2 slotsAvail ∗ LogFilterOff pl dqLog logVal)) ?_
  apply pure_sepConj_elim_left; intro hpa2
  have hself_all : (ptsToUninit selfPtr 528 ∗ ptsToUninit (selfPtr + 528#64) 384 ∗
      ptsToUninit (selfPtr + 912#64) 16) = ptsToUninit selfPtr 0x3a0 := by
    have e1 : (ptsToUninit (selfPtr + 528#64) 384 ∗ ptsToUninit (selfPtr + 912#64) 16) =
        ptsToUninit (selfPtr + 528#64) 400 := by
      have h912 : selfPtr + 912#64 = (selfPtr + 528#64) + 384#64 := by rw [BitVec.add_assoc]; rfl
      rw [h912, ← ptsToUninit_add (by decide)]
    rw [e1, ← ptsToUninit_add (by decide)]
  rw [hself_all]
  refine Entails.trans ?_ (sepExists_intro _ pa2)
  refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

private theorem ct1Sampled_gt_epilogue {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r6 : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail pa1 : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hr6_sp : r6.sp = rb.sp - 0x10a0#64) (hr6_x19 : r6.x19 = selfPtr)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (_hsets16 : s.receiving_ek.pts.length = 16)
    (hpa1 : physAvail ≤ pa1) (hgt : s.uc.epoch < msg.epoch)
    (hpl : SpqrRecvPlacement pl)
    (_hsub : CodeAtomLoaded ct1SampledGtSubAtom
        (shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424) ∗ ctx ⊢
      CodeAtomLoaded ct1SampledGtSubAtom
        (shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424))
    (hdrop_ss : AbiCallOk onExit
      ((shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424).atomAddr dropGlueSortedSet16Atom.id)
      (CodeAtomLoaded ct1SampledGtSubAtom
        (shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424) ∗ ctx)
      (dropGlueSpec m.Heap (selfPtr + 528#64) 0x180
        (SortedSetSliceOwn m.Block (selfPtr + 528#64) .full s.receiving_ek.pts)
        pa1 slotsAvail deps.dropSortedSet16SN)) :
    let plSub := shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424
    let stackNeed := statesRecvStackNeed deps contracts
    let physNeed := statesRecvPhysNeed deps contracts (.ct1Sampled s)
    let slotsNeed := statesRecvSlotsNeed deps contracts (.ct1Sampled s)
    Reaches onExit (plSub.atomAddr ct1SampledGtSubAtom.id + 0xe4#64)
      ((CodeAtomLoaded ct1SampledGtSubAtom plSub ∗ ctx) ∗ regsOwn r6 ∗
       StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0) ∗ SavedRegsOwn rb ∗
       ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
       StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
       ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 384 ∗
       ptsToUninit (selfPtr + 392#64) 136 ∗
       SortedSetSliceOwn m.Block (selfPtr + 528#64) .full s.receiving_ek.pts ∗
       ptsToUninit (selfPtr + 912#64) 16 ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb') := by
  dsimp only
  have hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts := by unfold statesRecvStackNeed; omega
  have hss_sn : deps.dropSortedSet16SN ≤ statesRecvStackNeed deps contracts := by
    have h1 : deps.dropSortedSet16SN ≤ StatesRecvArmHelpers.statesRecvMaxCalleeSN deps contracts := by
      unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
      repeat (first | apply Nat.le_max_left | apply le_max_chain)
    unfold statesRecvStackNeed; omega
  have hv114 : (shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424).veneerAt
      ct1SampledGtSubAtom.id 0x114 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x538 (by decide))
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := StatesRecvArmBase.spF_mod16 hsp16 hsp_bnd
  have hal_saved : ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 8 = 0 ∧
      ((rb.sp - 0x10a0#64) + 0x1000#64).toNat + 0xa0 ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 16 = 0 := by
    have hb := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x1000) (sz := 0xa0)
      (by decide) (by decide) (by decide) (by decide)
    have hsub_sp := sp_sub_toNat (sp := rb.sp) (frame := 0x10a0) hsp_bnd (by decide)
    have h4096 : (0x1000#64 : BitVec 64).toNat = 4096 := rfl
    have hlt : (rb.sp - 0x10a0#64).toNat + 4096 < 2 ^ 64 := by rw [hsub_sp]; have := rb.sp.isLt; omega
    exact ⟨hb.2, hb.1, by rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt hlt, hsub_sp]; omega⟩
  have hp210_bnd : (selfPtr + 528#64).toNat + 0x180 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 528) (n2 := 0x180) (by omega)
  have hr6 : r6 = { r6 with sp := rb.sp - 0x10a0#64, x19 := selfPtr } := by
    cases r6; dsimp only at hr6_sp hr6_x19 ⊢; subst hr6_sp; subst hr6_x19; rfl
  rw [hr6]
  unfold SavedRegsOwn
  sym_steps 11
  sym_step
  sym_step
  try rw [BitVec.add_zero]
  refine reaches_bupd_focus (frameSaved_reclaim rb (statesRecvStackNeed deps contracts) hsp_bnd hstk) ?_
    (hperm := by unfold FrameSavedOwn SavedRegsOwn; sep_frame; try exact Entails.rfl)
  have hself_lo : (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 384 ∗
      ptsToUninit (selfPtr + 392#64) 136) = ptsToUninit selfPtr 528 := by
    have e1 : (ptsToUninit (selfPtr + 8#64) 384 ∗ ptsToUninit (selfPtr + 392#64) 136) =
        ptsToUninit (selfPtr + 8#64) 520 := by
      have h392 : selfPtr + 392#64 = (selfPtr + 8#64) + 384#64 := by rw [BitVec.add_assoc]; rfl
      rw [h392, ← ptsToUninit_add (by decide)]
    rw [e1, ← ptsToUninit_add (by decide)]
  sep_rw [Entails.of_eq hself_lo]
  sym_bind_regs rCur
  refine reaches_of_abiCallOk_frame rb rCur hdrop_ss
    (P := (SortedSetSliceOwn m.Block (selfPtr + 528#64) .full s.receiving_ek.pts ∗ m.Heap pa1 slotsAvail) ∗
      (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
       ptsToUninit selfPtr 528 ∗ ptsToUninit (selfPtr + 912#64) 16 ∗
       MessageOwn msgPtr dqMsg msg ∗ LogFilterOff pl dqLog logVal))
    (F := StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
      ptsToUninit selfPtr 528 ∗ ptsToUninit (selfPtr + 912#64) 16 ∗
      MessageOwn msgPtr dqMsg msg ∗ LogFilterOff pl dqLog logVal)
    ?_ hsp16 rfl rfl ?_ hss_sn ?_ ?_
  · sep_frame; try exact Entails.rfl
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact trunc64_zext128 _
  · unfold dropGlueSpec; dsimp only
    exact sepConj_mono (pure_sepConj_intro_left ⟨rfl, hp210_bnd⟩ Entails.rfl) Entails.rfl
  · intro rb' _; exact ct1Sampled_gt_post_entails _ rb' outPtr selfPtr msgPtr dqMsg dqLog logVal
      s msg physAvail slotsAvail _ _ _ pa1 hpa1 hgt

/-- `0x0448..0x0538`: `msg.epoch > s.uc.epoch` writes `.epochOutOfRange msg.epoch`, drops 5
`SpqrByteVecOwn`s + `PolyEncBodyOwn`, pops the `0x10a0` frame, and tail-calls `drop_sorted_set16`. -/
theorem ct1Sampled_gt_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx1 : r.x1 = selfPtr)
    (hx20 : r.x20 = msg.epoch)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hgt : s.uc.epoch < msg.epoch) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    let physNeed := statesRecvPhysNeed deps contracts (.ct1Sampled s)
    let slotsNeed := statesRecvSlotsNeed deps contracts (.ct1Sampled s)
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0448#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit spF 0x1000 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb') := by
  dsimp only
  let spF := rb.sp - 0x10a0#64
  let stackNeed := statesRecvStackNeed deps contracts
  let physNeed := statesRecvPhysNeed deps contracts (.ct1Sampled s)
  let slotsNeed := statesRecvSlotsNeed deps contracts (.ct1Sampled s)
  let postGoal : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physNeed slotsNeed stackNeed).post rb rb'
  have hstk : 0x10a0 ≤ stackNeed := by unfold stackNeed statesRecvStackNeed; omega
  have hspF16 : spF.toNat % 16 = 0 := by
    have hlt := rb.sp.isLt; have hsub := sp_sub_toNat (sp := rb.sp) (frame := 0x10a0) hsp_bnd (by decide)
    dsimp only [spF]; omega
  have hsn_sub : stackNeed - 0x10a0 = StatesRecvArmHelpers.statesRecvMaxCalleeSN deps contracts := by
    unfold stackNeed statesRecvStackNeed; omega
  have hdealloc_sn : deps.deallocSN ≤ stackNeed - 0x10a0 := by
    rw [hsn_sub]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hpoly_sn : deps.dropPoly16SN ≤ stackNeed - 0x10a0 := by
    rw [hsn_sub]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hss_sn : deps.dropSortedSet16SN ≤ stackNeed := by
    have h1 : deps.dropSortedSet16SN ≤ StatesRecvArmHelpers.statesRecvMaxCalleeSN deps contracts := by
      unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
      repeat (first | apply Nat.le_max_left | apply le_max_chain)
    unfold stackNeed statesRecvStackNeed; omega
  refine reaches_with_subAtom statesRecvAtom ct1SampledGtSubAtom 0x0424 0x24 hcode rfl
    ct1SampledGtSubAtom_ok fun hsub liftSym liftAtom => ?_
  let plSub := shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424
  have hv50 : (shiftAtomPl pl statesRecvAtom.id ct1SampledGtSubAtom.id 0x0424).veneerAt
      ct1SampledGtSubAtom.id 0x50 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x474 (by decide))
  have hv70 : plSub.veneerAt ct1SampledGtSubAtom.id 0x70 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x494 (by decide))
  have hv90 : plSub.veneerAt ct1SampledGtSubAtom.id 0x90 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x4b4 (by decide))
  have hvb0 : plSub.veneerAt ct1SampledGtSubAtom.id 0xb0 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x4d4 (by decide))
  have hvd0 : plSub.veneerAt ct1SampledGtSubAtom.id 0xd0 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x4f4 (by decide))
  have hve0 : plSub.veneerAt ct1SampledGtSubAtom.id 0xe0 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x504 (by decide))
  have hv114 : plSub.veneerAt ct1SampledGtSubAtom.id 0x114 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x538 (by decide))
  unfold UnchunkedCt1SentOwn AuthenticatorOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_pure_focus (φ := (selfPtr + 400#64).toNat + 128 ≤ 2 ^ 64) fun _ => ?_
  refine reaches_pure_focus (φ := (selfPtr + 400#64).toNat + 48 ≤ 2 ^ 64) fun _ => ?_
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (selfPtr + 400#64) s.uc.auth.rootKey) ?_
  refine reaches_open_exists fun cap1 => ?_; refine reaches_open_exists fun ptr1 => ?_
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (selfPtr + 424#64) s.uc.auth.macKey) ?_
  refine reaches_open_exists fun cap2 => ?_; refine reaches_open_exists fun ptr2 => ?_
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (selfPtr + 448#64) s.uc.hdr) ?_
  refine reaches_open_exists fun cap3 => ?_; refine reaches_open_exists fun ptr3 => ?_
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (selfPtr + 472#64) s.uc.es) ?_
  refine reaches_open_exists fun cap4 => ?_; refine reaches_open_exists fun ptr4 => ?_
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (selfPtr + 496#64) s.uc.ct1) ?_
  refine reaches_open_exists fun cap5 => ?_; refine reaches_open_exists fun ptr5 => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_prep_epochOutOfRange_out outPtr fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_
  have hpack_out := pack_epochOutOfRange_result (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hp7 hp8 ht928
  have hr : r = { r with sp := rb.sp - 0x10a0#64, x19 := outPtr, x1 := selfPtr, x20 := msg.epoch } := by
    cases r; dsimp only [spF] at hrsp hx19 hx1 hx20 ⊢
    subst hrsp; subst hx19; subst hx1; subst hx20; rfl
  rw [hr]
  unfold FrameSavedOwn
  have hal_v : ∀ off : Nat, off % 8 = 0 → off + 8 ≤ 0x3a0 →
      (selfPtr + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (selfPtr + BitVec.ofNat 64 off).toNat + 8 ≤ 2 ^ 64 := fun off ho8 hhi =>
    ⟨add_ofNat_align8 hself_al ho8 (by omega), add_ofNat_bound (n1 := off) (n2 := 8) (by omega)⟩
  have hv1a := hal_v 400 (by decide) (by decide); have hv1b := hal_v 408 (by decide) (by decide)
  have hv2a := hal_v 424 (by decide) (by decide); have hv2b := hal_v 432 (by decide) (by decide)
  have hv3a := hal_v 448 (by decide) (by decide); have hv3b := hal_v 456 (by decide) (by decide)
  have hv4a := hal_v 472 (by decide) (by decide); have hv4b := hal_v 480 (by decide) (by decide)
  have hv5a := hal_v 496 (by decide) (by decide); have hv5b := hal_v 504 (by decide) (by decide)
  suffices hj1 : ∀ r1 : MachineRegs, r1.sp = rb.sp - 0x10a0#64 → r1.x1 = selfPtr →
      Reaches onExit (plSub.atomAddr ct1SampledGtSubAtom.id + 0x58#64)
        ((CodeAtomLoaded ct1SampledGtSubAtom plSub ∗ ctx) ∗ regsOwn r1 ∗
         StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0) ∗ SavedRegsOwn rb ∗ ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
         StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
         ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗ PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
         ptsToU64 (selfPtr + 400#64) .full cap1 ∗ ptsToU64 (selfPtr + 408#64) .full ptr1 ∗ ptsToUninit (selfPtr + 416#64) 8 ∗
         ptsToU64 (selfPtr + 424#64) .full cap2 ∗ ptsToU64 (selfPtr + 432#64) .full ptr2 ∗ ptsToUninit (selfPtr + 440#64) 8 ∗ DropVecSlot m.Block cap2 ptr2 ∗
         ptsToU64 (selfPtr + 448#64) .full cap3 ∗ ptsToU64 (selfPtr + 456#64) .full ptr3 ∗ ptsToUninit (selfPtr + 464#64) 8 ∗ DropVecSlot m.Block cap3 ptr3 ∗
         ptsToU64 (selfPtr + 472#64) .full cap4 ∗ ptsToU64 (selfPtr + 480#64) .full ptr4 ∗ ptsToUninit (selfPtr + 488#64) 8 ∗ DropVecSlot m.Block cap4 ptr4 ∗
         ptsToU64 (selfPtr + 496#64) .full cap5 ∗ ptsToU64 (selfPtr + 504#64) .full ptr5 ∗ ptsToUninit (selfPtr + 512#64) 8 ∗ DropVecSlot m.Block cap5 ptr5 ∗
         ptsToU64 (selfPtr + 520#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
         MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) postGoal by
    sym_steps 6; sym_branch hc1
    · have hc1' : cap1 = 0#64 := eq_of_beq hc1; subst hc1'; rw [dropVecSlot_zero]
      exact Reaches.mono_pre (by sep_rw [hpack_out]; sep_frame; try exact Entails.rfl) (hj1 _ rfl rfl)
    · rw [dropVecSlot_ne_zero m.Block ptr1 (fun h0 => by subst h0; simp at hc1)]
      refine reaches_pure_focus (φ := ptr1 ≠ 0#64) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro _; sym_steps 4
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr1 cap1.toNat physAvail slotsAvail)); sym_steps 1
      exact Reaches.mono_pre (by sep_rw [hpack_out]; sep_frame; try exact Entails.rfl) (hj1 _ rfl rfl)
  intro r1 hr1_sp hr1_x1
  suffices hj2 : ∀ r2 : MachineRegs, r2.sp = rb.sp - 0x10a0#64 → r2.x1 = selfPtr →
      Reaches onExit (plSub.atomAddr ct1SampledGtSubAtom.id + 0x78#64)
        ((CodeAtomLoaded ct1SampledGtSubAtom plSub ∗ ctx) ∗ regsOwn r2 ∗
         StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0) ∗ SavedRegsOwn rb ∗ ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
         StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
         ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗ PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
         ptsToU64 (selfPtr + 400#64) .full cap1 ∗ ptsToU64 (selfPtr + 408#64) .full ptr1 ∗ ptsToUninit (selfPtr + 416#64) 8 ∗
         ptsToU64 (selfPtr + 424#64) .full cap2 ∗ ptsToU64 (selfPtr + 432#64) .full ptr2 ∗ ptsToUninit (selfPtr + 440#64) 8 ∗
         ptsToU64 (selfPtr + 448#64) .full cap3 ∗ ptsToU64 (selfPtr + 456#64) .full ptr3 ∗ ptsToUninit (selfPtr + 464#64) 8 ∗ DropVecSlot m.Block cap3 ptr3 ∗
         ptsToU64 (selfPtr + 472#64) .full cap4 ∗ ptsToU64 (selfPtr + 480#64) .full ptr4 ∗ ptsToUninit (selfPtr + 488#64) 8 ∗ DropVecSlot m.Block cap4 ptr4 ∗
         ptsToU64 (selfPtr + 496#64) .full cap5 ∗ ptsToU64 (selfPtr + 504#64) .full ptr5 ∗ ptsToUninit (selfPtr + 512#64) 8 ∗ DropVecSlot m.Block cap5 ptr5 ∗
         ptsToU64 (selfPtr + 520#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
         MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) postGoal by
    have hr1 : r1 = { r1 with sp := rb.sp - 0x10a0#64, x1 := selfPtr } := by
      cases r1; dsimp only at hr1_sp hr1_x1 ⊢; subst hr1_sp; subst hr1_x1; rfl
    rw [hr1]; sym_steps 1; sym_branch hc2
    · have hc2' : cap2 = 0#64 := eq_of_beq hc2; subst hc2'; rw [dropVecSlot_zero]
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj2 _ rfl rfl)
    · rw [dropVecSlot_ne_zero m.Block ptr2 (fun h0 => by subst h0; simp at hc2)]
      refine reaches_pure_focus (φ := ptr2 ≠ 0#64) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro _; sym_steps 4
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr2 cap2.toNat physAvail slotsAvail)); sym_steps 1
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj2 _ rfl rfl)
  intro r2 hr2_sp hr2_x1
  suffices hj3 : ∀ r3 : MachineRegs, r3.sp = rb.sp - 0x10a0#64 → r3.x1 = selfPtr →
      Reaches onExit (plSub.atomAddr ct1SampledGtSubAtom.id + 0x98#64)
        ((CodeAtomLoaded ct1SampledGtSubAtom plSub ∗ ctx) ∗ regsOwn r3 ∗
         StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0) ∗ SavedRegsOwn rb ∗ ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
         StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
         ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗ PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
         ptsToU64 (selfPtr + 400#64) .full cap1 ∗ ptsToU64 (selfPtr + 408#64) .full ptr1 ∗ ptsToUninit (selfPtr + 416#64) 8 ∗
         ptsToU64 (selfPtr + 424#64) .full cap2 ∗ ptsToU64 (selfPtr + 432#64) .full ptr2 ∗ ptsToUninit (selfPtr + 440#64) 8 ∗
         ptsToU64 (selfPtr + 448#64) .full cap3 ∗ ptsToU64 (selfPtr + 456#64) .full ptr3 ∗ ptsToUninit (selfPtr + 464#64) 8 ∗
         ptsToU64 (selfPtr + 472#64) .full cap4 ∗ ptsToU64 (selfPtr + 480#64) .full ptr4 ∗ ptsToUninit (selfPtr + 488#64) 8 ∗ DropVecSlot m.Block cap4 ptr4 ∗
         ptsToU64 (selfPtr + 496#64) .full cap5 ∗ ptsToU64 (selfPtr + 504#64) .full ptr5 ∗ ptsToUninit (selfPtr + 512#64) 8 ∗ DropVecSlot m.Block cap5 ptr5 ∗
         ptsToU64 (selfPtr + 520#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
         MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) postGoal by
    have hr2 : r2 = { r2 with sp := rb.sp - 0x10a0#64, x1 := selfPtr } := by
      cases r2; dsimp only at hr2_sp hr2_x1 ⊢; subst hr2_sp; subst hr2_x1; rfl
    rw [hr2]; sym_steps 1; sym_branch hc3
    · have hc3' : cap3 = 0#64 := eq_of_beq hc3; subst hc3'; rw [dropVecSlot_zero]
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj3 _ rfl rfl)
    · rw [dropVecSlot_ne_zero m.Block ptr3 (fun h0 => by subst h0; simp at hc3)]
      refine reaches_pure_focus (φ := ptr3 ≠ 0#64) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro _; sym_steps 4
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr3 cap3.toNat physAvail slotsAvail)); sym_steps 1
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj3 _ rfl rfl)
  intro r3 hr3_sp hr3_x1
  suffices hj4 : ∀ r4 : MachineRegs, r4.sp = rb.sp - 0x10a0#64 → r4.x1 = selfPtr →
      Reaches onExit (plSub.atomAddr ct1SampledGtSubAtom.id + 0xb8#64)
        ((CodeAtomLoaded ct1SampledGtSubAtom plSub ∗ ctx) ∗ regsOwn r4 ∗
         StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0) ∗ SavedRegsOwn rb ∗ ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
         StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
         ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗ PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
         ptsToU64 (selfPtr + 400#64) .full cap1 ∗ ptsToU64 (selfPtr + 408#64) .full ptr1 ∗ ptsToUninit (selfPtr + 416#64) 8 ∗
         ptsToU64 (selfPtr + 424#64) .full cap2 ∗ ptsToU64 (selfPtr + 432#64) .full ptr2 ∗ ptsToUninit (selfPtr + 440#64) 8 ∗
         ptsToU64 (selfPtr + 448#64) .full cap3 ∗ ptsToU64 (selfPtr + 456#64) .full ptr3 ∗ ptsToUninit (selfPtr + 464#64) 8 ∗
         ptsToU64 (selfPtr + 472#64) .full cap4 ∗ ptsToU64 (selfPtr + 480#64) .full ptr4 ∗ ptsToUninit (selfPtr + 488#64) 8 ∗
         ptsToU64 (selfPtr + 496#64) .full cap5 ∗ ptsToU64 (selfPtr + 504#64) .full ptr5 ∗ ptsToUninit (selfPtr + 512#64) 8 ∗ DropVecSlot m.Block cap5 ptr5 ∗
         ptsToU64 (selfPtr + 520#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
         MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) postGoal by
    have hr3 : r3 = { r3 with sp := rb.sp - 0x10a0#64, x1 := selfPtr } := by
      cases r3; dsimp only at hr3_sp hr3_x1 ⊢; subst hr3_sp; subst hr3_x1; rfl
    rw [hr3]; sym_steps 1; sym_branch hc4
    · have hc4' : cap4 = 0#64 := eq_of_beq hc4; subst hc4'; rw [dropVecSlot_zero]
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj4 _ rfl rfl)
    · rw [dropVecSlot_ne_zero m.Block ptr4 (fun h0 => by subst h0; simp at hc4)]
      refine reaches_pure_focus (φ := ptr4 ≠ 0#64) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro _; sym_steps 4
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr4 cap4.toNat physAvail slotsAvail)); sym_steps 1
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj4 _ rfl rfl)
  intro r4 hr4_sp hr4_x1
  suffices hj5 : ∀ r5 : MachineRegs, r5.sp = rb.sp - 0x10a0#64 → r5.x1 = selfPtr →
      Reaches onExit (plSub.atomAddr ct1SampledGtSubAtom.id + 0xd8#64)
        ((CodeAtomLoaded ct1SampledGtSubAtom plSub ∗ ctx) ∗ regsOwn r5 ∗
         StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0) ∗ SavedRegsOwn rb ∗ ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗
         StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
         ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗ PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
         ptsToU64 (selfPtr + 400#64) .full cap1 ∗ ptsToU64 (selfPtr + 408#64) .full ptr1 ∗ ptsToUninit (selfPtr + 416#64) 8 ∗
         ptsToU64 (selfPtr + 424#64) .full cap2 ∗ ptsToU64 (selfPtr + 432#64) .full ptr2 ∗ ptsToUninit (selfPtr + 440#64) 8 ∗
         ptsToU64 (selfPtr + 448#64) .full cap3 ∗ ptsToU64 (selfPtr + 456#64) .full ptr3 ∗ ptsToUninit (selfPtr + 464#64) 8 ∗
         ptsToU64 (selfPtr + 472#64) .full cap4 ∗ ptsToU64 (selfPtr + 480#64) .full ptr4 ∗ ptsToUninit (selfPtr + 488#64) 8 ∗
         ptsToU64 (selfPtr + 496#64) .full cap5 ∗ ptsToU64 (selfPtr + 504#64) .full ptr5 ∗ ptsToUninit (selfPtr + 512#64) 8 ∗
         ptsToU64 (selfPtr + 520#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
         MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) postGoal by
    have hr4 : r4 = { r4 with sp := rb.sp - 0x10a0#64, x1 := selfPtr } := by
      cases r4; dsimp only at hr4_sp hr4_x1 ⊢; subst hr4_sp; subst hr4_x1; rfl
    rw [hr4]; sym_steps 1; sym_branch hc5
    · have hc5' : cap5 = 0#64 := eq_of_beq hc5; subst hc5'; rw [dropVecSlot_zero]
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj5 _ rfl rfl)
    · rw [dropVecSlot_ne_zero m.Block ptr5 (fun h0 => by subst h0; simp at hc5)]
      refine reaches_pure_focus (φ := ptr5 ≠ 0#64) ?_ (hperm := by sep_frame; try exact Entails.rfl)
      intro _; sym_steps 4
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr5 cap5.toNat physAvail slotsAvail)); sym_steps 1
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (hj5 _ rfl rfl)
  intro r5 hr5_sp hr5_x1
  have hr5 : r5 = { r5 with sp := rb.sp - 0x10a0#64, x1 := selfPtr } := by
    cases r5; dsimp only at hr5_sp hr5_x1 ⊢; subst hr5_sp; subst hr5_x1; rfl
  rw [hr5]
  unfold PolyEncBodyOwn
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro padEnc
  refine reaches_pure_focus (φ := padEnc.length = 4) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpEnc
  unfold PolyDecoderOwn
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro padDec
  refine reaches_pure_focus
    (φ := (selfPtr + 0x210#64).toNat + 0x190 ≤ 2 ^ 64 ∧ s.receiving_ek.pts.length = 16 ∧
      s.receiving_ek.ptsNeeded < 2 ^ 64 ∧ padDec.length = 7)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  intro ⟨_, hsets16, _, hpDec⟩
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hp8_bnd : (selfPtr + 8#64).toNat + 0x180 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 0x180) (by omega)
  have hp210_bnd : (selfPtr + 528#64).toNat + 0x180 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 528) (n2 := 0x180) (by omega)
  -- Reclaim `[selfPtr + 392 .. selfPtr + 528)` (`136` B) and `[selfPtr + 912 .. selfPtr + 928)` (`16` B)
  have hrec_mid :
      (ptsToU32 (selfPtr + 392#64) .full s.sending_ct1.idx ∗
       ptsTo (selfPtr + 396#64) .full padEnc ∗
       ptsToU64 (selfPtr + 400#64) .full cap1 ∗ ptsToU64 (selfPtr + 408#64) .full ptr1 ∗
       ptsToUninit (selfPtr + 416#64) 8 ∗
       ptsToU64 (selfPtr + 424#64) .full cap2 ∗ ptsToU64 (selfPtr + 432#64) .full ptr2 ∗
       ptsToUninit (selfPtr + 440#64) 8 ∗
       ptsToU64 (selfPtr + 448#64) .full cap3 ∗ ptsToU64 (selfPtr + 456#64) .full ptr3 ∗
       ptsToUninit (selfPtr + 464#64) 8 ∗
       ptsToU64 (selfPtr + 472#64) .full cap4 ∗ ptsToU64 (selfPtr + 480#64) .full ptr4 ∗
       ptsToUninit (selfPtr + 488#64) 8 ∗
       ptsToU64 (selfPtr + 496#64) .full cap5 ∗ ptsToU64 (selfPtr + 504#64) .full ptr5 ∗
       ptsToUninit (selfPtr + 512#64) 8 ∗
       ptsToU64 (selfPtr + 520#64) .full s.uc.epoch) ⊢ |==> ptsToUninit (selfPtr + 392#64) 136 := by
    have u0 := bupd_uninit_join_off selfPtr (o1 := 392) (o2 := 396) (n1 := 4) (n2 := 4) (n := 8)
      (ptsTo_uninit_of_full (selfPtr + 392#64) (leBytes32 s.sending_ct1.idx))
      (bupd_uninit_ptsTo (selfPtr + 396#64) padEnc hpEnc)
    have u1 := bupd_uninit_join_off selfPtr (o2 := 416) (n := 24)
      (bupd_uninit_join_off selfPtr (o1 := 400) (o2 := 408) (n := 16)
        (bupd_uninit_u64 _ cap1) (bupd_uninit_u64 _ ptr1))
      (bupd_intro (ptsToUninit (selfPtr + 416#64) 8))
    have u2 := bupd_uninit_join_off selfPtr (o2 := 440) (n := 24)
      (bupd_uninit_join_off selfPtr (o1 := 424) (o2 := 432) (n := 16)
        (bupd_uninit_u64 _ cap2) (bupd_uninit_u64 _ ptr2))
      (bupd_intro (ptsToUninit (selfPtr + 440#64) 8))
    have u3 := bupd_uninit_join_off selfPtr (o2 := 464) (n := 24)
      (bupd_uninit_join_off selfPtr (o1 := 448) (o2 := 456) (n := 16)
        (bupd_uninit_u64 _ cap3) (bupd_uninit_u64 _ ptr3))
      (bupd_intro (ptsToUninit (selfPtr + 464#64) 8))
    have u4 := bupd_uninit_join_off selfPtr (o2 := 488) (n := 24)
      (bupd_uninit_join_off selfPtr (o1 := 472) (o2 := 480) (n := 16)
        (bupd_uninit_u64 _ cap4) (bupd_uninit_u64 _ ptr4))
      (bupd_intro (ptsToUninit (selfPtr + 488#64) 8))
    have u5 := bupd_uninit_join_off selfPtr (o2 := 512) (n := 24)
      (bupd_uninit_join_off selfPtr (o1 := 496) (o2 := 504) (n := 16)
        (bupd_uninit_u64 _ cap5) (bupd_uninit_u64 _ ptr5))
      (bupd_intro (ptsToUninit (selfPtr + 512#64) 8))
    have ua := bupd_uninit_join_off selfPtr (o2 := 400) (n := 32) u0 u1
    have ub := bupd_uninit_join_off selfPtr (o2 := 424) (n := 56) ua u2
    have uc := bupd_uninit_join_off selfPtr (o2 := 448) (n := 80) ub u3
    have ud := bupd_uninit_join_off selfPtr (o2 := 472) (n := 104) uc u4
    have ue := bupd_uninit_join_off selfPtr (o2 := 496) (n := 128) ud u5
    have uf := bupd_uninit_join_off selfPtr (o2 := 520) (n := 136) ue
      (bupd_uninit_u64 (selfPtr + 520#64) s.uc.epoch)
    exact Entails.trans (by sep_perm) uf
  have hrec_end :
      (ptsToU64 (selfPtr + 912#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
       ptsToU8 (selfPtr + 920#64) .full (if s.receiving_ek.isComplete then 1#8 else 0#8) ∗
       ptsTo (selfPtr + 921#64) .full padDec) ⊢ |==> ptsToUninit (selfPtr + 912#64) 16 := by
    unfold Carbon.ptsToU8
    have u8 := bupd_uninit_join_off selfPtr (o1 := 920) (o2 := 921) (n1 := 1) (n2 := 7) (n := 8)
      (ptsTo_uninit_of_full (selfPtr + 920#64) [if s.receiving_ek.isComplete then 1#8 else 0#8])
      (bupd_uninit_ptsTo (selfPtr + 921#64) padDec hpDec)
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_off selfPtr (o1 := 912) (o2 := 920) (n := 16)
        (bupd_uninit_u64 (selfPtr + 912#64) (BitVec.ofNat 64 s.receiving_ek.ptsNeeded)) u8)
  refine reaches_bupd_focus hrec_mid ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus hrec_end ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (bupd_uninit_u64 selfPtr (polyEncTagWord s.sending_ct1)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  cases hs_enc : s.sending_ct1.s with
  | points pts =>
    dsimp only
    refine reaches_pure_focus (φ := pts.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
    intro hpts16; sym_steps 2
    sym_call (liftAtom (deps.drop_poly16_pts_ok (selfPtr + 8#64) pts physAvail slotsAvail hpts16) (by decide))
    refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
    refine reaches_pure_focus (φ := physAvail ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (ct1Sampled_gt_epilogue deps contracts rb _ outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail pa1 hsp16 hsp_bnd rfl rfl hself_bnd hsets16 hpa1 hgt hpl hsub
        (liftAtom (deps.drop_sorted_set16_ok (selfPtr + 528#64) s.receiving_ek.pts pa1 slotsAvail hsets16) (by decide)))
  | polys polys =>
    dsimp only
    refine reaches_pure_focus (φ := polys.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
    intro hpolys16; sym_steps 2
    sym_call (liftAtom (deps.drop_poly16_polys_ok (selfPtr + 8#64) polys physAvail slotsAvail hpolys16) (by decide))
    refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
    refine reaches_pure_focus (φ := physAvail ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (ct1Sampled_gt_epilogue deps contracts rb _ outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail pa1 hsp16 hsp_bnd rfl rfl hself_bnd hsets16 hpa1 hgt hpl hsub
        (liftAtom (deps.drop_sorted_set16_ok (selfPtr + 528#64) s.receiving_ek.pts pa1 slotsAvail hsets16) (by decide)))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale
