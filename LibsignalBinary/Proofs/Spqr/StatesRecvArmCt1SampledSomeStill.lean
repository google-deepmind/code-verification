/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck

/-!
# SPQR v1.6.0 `States::recv` Arm `.ct1Sampled` `stillSending` & `d1` Drop (`StatesRecvArmCt1SampledSomeStill`)

ARM64 separation-logic proofs for:
- `ct1Sampled_drop_d1_to_join` (`0x2664..0x2674 -> 0x278c`, shared `SortedSet16` decoder drop),
- `ct1Sampled_still_send_reaches` (`0x2584..0x2674 -> 0x278c`, `ack = false` -> `.ekReceivedCt1Sampled`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSomeStill

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsToUninit_add sepConj_mono
  sepExists_intro pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder MlKem Message States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1SentEkReceived)
open LibsignalBinary.Proofs.Spqr.Defs (PolyDecoderOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentEkReceivedOwn ChunkedEkReceivedCt1SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement LogFilterOff dropGlueSortedSet16Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 leBytes64_length leBytes128_length
  leBytes64_word64_exact leBytes128_word128_exact
  ptsTo_merge_zero ptsTo_merge_off
  reaches_open_exists reaches_pure_focus reaches_reloc_focus
  reaches_mat_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none
  checkSubCodeAtom reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn EpilogueStageOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale (
  le_max_chain PolyEncBodyOwn polyEncTagWord relocatable_polyEncBodyOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf (
  Ct1TailLayout decompose_tail_920
  readSlice_zero_pair64 readSlice_zero_pair128
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux (
  polyEncoderOwn_of_tag64 reaches_prep_polyDecoder JoinStackReadOwn
  regrid_20_30 regrid_a0_f0_str reaches_drop_subAtom reaches_bind_regs
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin (
  JoinMode ct1Sampled_join_reaches
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck (
  u_split_off b200_split_16_8_24 merge_b200_sp
)

/-! ## 1. Sub-Atom (`0x2584..0x2678`) & Shared `0x2664..0x2674 -> 0x278c` `d1` Drop -/

@[expose] def ct1SampledStillSendSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2584 }
    align := 4
    bytes := [
      0xe1#8, 0x2b#8, 0x80#8, 0x3d#8, 0xe1#8, 0xc3#8, 0xc3#8, 0x3d#8, 0xe8#8, 0xaf#8, 0x47#8, 0xf9#8, 0xe0#8, 0x3b#8, 0x80#8, 0x3d#8,
      0x74#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x83#8, 0xc6#8, 0x3c#8, 0xe1#8, 0x6b#8, 0x80#8, 0x3d#8, 0x21#8, 0x0b#8, 0xc0#8, 0x3d#8,
      0xea#8, 0x8b#8, 0x47#8, 0xf9#8, 0xa0#8, 0x03#8, 0x99#8, 0x3c#8, 0x20#8, 0x83#8, 0xc3#8, 0x3c#8, 0xeb#8, 0x8f#8, 0x47#8, 0xf9#8,
      0xa8#8, 0x03#8, 0x1a#8, 0xf8#8, 0x28#8, 0x07#8, 0x40#8, 0xf9#8, 0xe9#8, 0x97#8, 0x47#8, 0xf9#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8,
      0x21#8, 0x17#8, 0xc0#8, 0x3d#8, 0x20#8, 0x83#8, 0xc6#8, 0x3c#8, 0xea#8, 0x23#8, 0x1c#8, 0xa9#8, 0xfb#8, 0xa3#8, 0x47#8, 0xf9#8,
      0xfc#8, 0x93#8, 0x47#8, 0xf9#8, 0xe0#8, 0x07#8, 0x03#8, 0xad#8, 0x3a#8, 0x3f#8, 0x40#8, 0xf9#8, 0x21#8, 0x03#8, 0x44#8, 0xad#8,
      0x2a#8, 0x23#8, 0x41#8, 0xa9#8, 0xe0#8, 0x07#8, 0x02#8, 0xad#8, 0x21#8, 0x0b#8, 0x45#8, 0xad#8, 0xe8#8, 0x0f#8, 0x00#8, 0xf9#8,
      0x28#8, 0x27#8, 0x40#8, 0xf9#8, 0xe9#8, 0x2b#8, 0x02#8, 0xa9#8, 0x29#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x0f#8, 0x80#8, 0x3d#8,
      0x21#8, 0x03#8, 0x46#8, 0xad#8, 0xeb#8, 0x23#8, 0x1b#8, 0xa9#8, 0x28#8, 0x33#8, 0x40#8, 0xf9#8, 0xe0#8, 0x07#8, 0x0c#8, 0xad#8,
      0x21#8, 0x03#8, 0x47#8, 0xad#8, 0xe9#8, 0xa3#8, 0x00#8, 0xa9#8, 0xe8#8, 0xaf#8, 0x47#8, 0xf9#8, 0xe0#8, 0x07#8, 0x0b#8, 0xad#8,
      0x20#8, 0x07#8, 0x48#8, 0xad#8, 0xe8#8, 0xdb#8, 0x01#8, 0xf9#8, 0xe0#8, 0x07#8, 0x0a#8, 0xad#8, 0x20#8, 0x07#8, 0x49#8, 0xad#8,
      0xe1#8, 0x4f#8, 0x80#8, 0x3d#8, 0xe2#8, 0x83#8, 0x08#8, 0xad#8, 0x21#8, 0x0b#8, 0x4a#8, 0xad#8, 0xe0#8, 0xcf#8, 0xc3#8, 0x3d#8,
      0xe1#8, 0x8b#8, 0x07#8, 0xad#8, 0x01#8, 0x83#8, 0xc6#8, 0x3c#8, 0xe0#8, 0x1b#8, 0x83#8, 0x3d#8, 0x20#8, 0x0b#8, 0x4b#8, 0xad#8,
      0xe1#8, 0xeb#8, 0x80#8, 0x3d#8, 0xe0#8, 0x0b#8, 0x06#8, 0xad#8, 0x20#8, 0x63#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x2f#8, 0x80#8, 0x3d#8,
      0xe0#8, 0x43#8, 0x2a#8, 0x91#8, 0xf8#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf5#8, 0x03#8, 0x14#8, 0xaa#8,
      0x46#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0xe8, kind := .call26, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct1SampledStillSendSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledStillSendSubAtom 0x2584 = true := by decide

/-- Shared `0x2664..0x2674 -> 0x278c` continuation dropping `d1` at `spF + 0xa90` and entering
`ct1Sampled_join_reaches`. -/
theorem ct1Sampled_drop_d1_to_join {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (jm : JoinMode) (rb r : MachineRegs) (outPtr : BitVec 64)
    (dqLog : Dfrac) (logVal : BitVec 64) (d1 : PolyDecoder)
    (L : Ct1TailLayout) (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (pa sa : Nat) {rest postOut : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hr_sp : r.sp = rb.sp - 0x10a0#64) (hr_x19 : r.x19 = outPtr)
    (hr_x20 : r.x20 = jm.inTag) (hr_x21 : r.x21 = L.w08) (hr_x26 : r.x26 = L.w80)
    (hr_x27 : r.x27 = L.w1f8) (hr_x28 : r.x28 = L.w1d8)
    (hpack : ∀ (pa' : Nat) (fullBs : List (BitVec 8)),
      pa ≤ pa' → fullBs.length = 928 →
      fullBs.take (8 + jm.payloadBytes) = leBytes64 jm.outTag ++ L.toBytes.take jm.payloadBytes →
      (ptsTo outPtr .full fullBs ∗ OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
       LogFilterOff pl dqLog logVal ∗ m.Heap pa' sa ∗ rest) ⊢ |==> postOut) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2664#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 8 ∗ JoinStackReadOwn spF L ∗
       EpilogueStageOwn spF L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 b390 ∗
       ptsTo (spF + 0x3a0#64) .full L.b200 ∗
       ptsTo (spF + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
       ptsToU64 (spF + 0x538#64) .full L.w398 ∗
       ptsToUninit (spF + 0x540#64) 1360 ∗
       PolyDecoderOwn m.Block (spF + 0xa90#64) .full d1 ∗
       ptsToUninit (spF + 0xc20#64) 64 ∗
       ptsTo (spF + 0xc60#64) .full L.b1e8 ∗
       ptsToUninit (spF + 0xc70#64) 0x390 ∗
       FrameSavedOwn rb stackNeed ∗ m.Heap pa sa ∗ LogFilterOff pl dqLog logVal ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledStillSendSubAtom 0x2584 0xe0 hcode rfl
    ct1SampledStillSendSubAtom_ok fun _ _ liftAtom => ?_
  have hve8 : (shiftAtomPl pl statesRecvAtom.id ct1SampledStillSendSubAtom.id 0x2584).veneerAt
      ct1SampledStillSendSubAtom.id 0xe8 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x266c (by decide))
  have hds_sn : deps.dropSortedSet16SN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]; iterate 5 apply le_max_chain
    exact Nat.le_max_left _ _
  have ha90_bnd : ((rb.sp - 0x10a0#64) + 0xa90#64).toNat + 0x180 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xa90) (sz := 0x180)
      (by decide) (by decide) (by decide) (by decide)).1
  refine reaches_prep_polyDecoder ((rb.sp - 0x10a0#64) + 0xa90#64) d1 fun hsets16 => ?_
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x20 := jm.inTag,
      x21 := L.w08, x26 := L.w80, x27 := L.w1f8, x28 := L.w1d8 } := by
    cases r; dsimp only at hr_sp hr_x19 hr_x20 hr_x21 hr_x26 hr_x27 hr_x28 ⊢
    subst hr_sp; subst hr_x19; subst hr_x20; subst hr_x21; subst hr_x26; subst hr_x27; subst hr_x28; rfl
  rw [hr]
  unfold FrameSavedOwn
  sym_steps 2
  sym_call (liftAtom (deps.drop_sorted_set16_ok ((rb.sp - 0x10a0#64) + 2704#64) d1.pts pa sa hsets16) (by decide))
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa'
  refine reaches_pure_focus (φ := pa ≤ pa') ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa'
  sym_steps 2
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledStillSendSubAtom.id 0x2584).atomAddr
      ct1SampledStillSendSubAtom.id + 0x208#64 = pl.atomAddr statesRecvAtom.id + 0x278c#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  let spF := rb.sp - 0x10a0#64
  have h540_rec : (ptsToUninit (spF + 1344#64) 1360 ∗
      ptsToUninit (spF + 2704#64) 0x180 ∗
      ptsToUninit ((spF + 2704#64) + 0x180#64) 16 ∗
      ptsToUninit (spF + 3104#64) 64) ⊢ |==> ptsToUninit (spF + 0x540#64) 0x720 := by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have u1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 3088) (n1 := 384) (n2 := 16) (n := 400)
      (bupd_intro _) (bupd_intro _)
    have u2 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 3104) (n1 := 400) (n2 := 64) (n := 464)
      u1 (bupd_intro _)
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_off spF (o1 := 1344) (o2 := 2704) (n1 := 1360) (n2 := 464) (n := 0x720)
        (bupd_intro _) u2)
  refine reaches_bupd_focus h540_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledStillSendSubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledStillSendSubAtom.id 0x2584) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  refine Reaches.mono_pre
    (by unfold FrameSavedOwn; dsimp only [spF]; sep_cancel)
    (ct1Sampled_join_reaches deps contracts jm rb rCur outPtr dqLog logVal
      L b1d0 b1e0 w200 b210 b390 (rest := m.Heap pa' sa ∗ rest)
      hsp16 hsp_bnd hout_al hout_bnd h1e8 h200 hb1d0 hb1e0 hb210 hb390 hcode hpl
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (fun fullBs hfull hpref =>
        Entails.trans (by sep_perm) (hpack pa' fullBs hpa' hfull hpref)))

/-! ## 2. `0x2584..0x2674 -> 0x278c`: `stillSending` (`ack = false` -> `.ekReceivedCt1Sampled`) -/

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem pair64_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

private def StillEnc392Own (selfPtr : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsToU64 (selfPtr + 8#64) .full L.w10 ∗
  ptsTo (selfPtr + 16#64) .full (leBytes64 L.w18 ++ leBytes64 L.w20) ∗
  ptsTo (selfPtr + 32#64) .full (leBytes128 L.q28) ∗ ptsToU64 (selfPtr + 48#64) .full L.w38 ∗
  ptsTo (selfPtr + 56#64) .full (leBytes128 L.q40) ∗ ptsToU64 (selfPtr + 72#64) .full L.w50 ∗
  ptsTo (selfPtr + 80#64) .full (leBytes128 L.q58) ∗ ptsToU64 (selfPtr + 96#64) .full L.w68 ∗
  ptsTo (selfPtr + 104#64) .full (leBytes128 L.q70) ∗ ptsToU64 (selfPtr + 120#64) .full L.w80 ∗
  ptsTo (selfPtr + 128#64) .full (leBytes128 L.q88 ++ leBytes128 L.q98) ∗
  ptsTo (selfPtr + 160#64) .full (leBytes128 L.qa8 ++ leBytes128 L.qb8) ∗
  ptsTo (selfPtr + 192#64) .full (leBytes128 L.qc8 ++ leBytes128 L.qd8) ∗
  ptsTo (selfPtr + 224#64) .full (leBytes128 L.qe8 ++ leBytes128 L.qf8) ∗
  ptsTo (selfPtr + 256#64) .full (leBytes128 L.q108 ++ leBytes128 L.q118) ∗
  ptsTo (selfPtr + 288#64) .full (leBytes128 L.q128 ++ leBytes128 L.q138) ∗
  ptsTo (selfPtr + 320#64) .full (leBytes128 L.q148 ++ leBytes128 L.q158) ∗
  ptsTo (selfPtr + 352#64) .full (leBytes128 L.q168 ++ leBytes128 L.q178) ∗
  ptsTo (selfPtr + 384#64) .full (leBytes128 L.q188)

private def StillUc1128Own (spF : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (spF + 3808#64) .full (leBytes128 L.q198 ++ leBytes128 L.q1a8) ∗
  ptsTo (spF + 3840#64) .full (leBytes128 L.q1b8) ∗
  ptsToU64 (spF + 3856#64) .full L.w1c8 ∗ ptsToU64 (spF + 3864#64) .full L.w1d0 ∗
  ptsToU64 (spF + 3872#64) .full L.w1d8 ∗ ptsToU64 (spF + 3880#64) .full L.w1e0 ∗
  ptsTo (spF + 3888#64) .full L.b1e8 ∗ ptsToU64 (spF + 3904#64) .full L.w1f8 ∗
  ptsTo ((spF + 3808#64) + 104#64) .full (L.b200.take 16) ∗
  ptsToU64 (spF + 3928#64) .full (word64OfBytesLE ((L.b200.drop 16).take 8) 0)

private theorem still_split_layout (selfPtr spF tagW : BitVec 64) (L : Ct1TailLayout)
    (bsEnc bsUc1 rem392 : List (BitVec 8))
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376)
    (hEnc : bsEnc.length = 392) (hUc1 : bsUc1.length = 128) (_hrem : rem392.length = 392)
    (heq : ((leBytes64 tagW ++ bsEnc) ++ bsUc1) ++ rem392 = L.toBytes) :
    tagW = L.w08 ∧
    bsUc1.take 16 = leBytes128 L.q198 ∧
    (bsUc1.drop 16).take 16 = leBytes128 L.q1a8 ∧
    ptsTo (selfPtr + 8#64) .full bsEnc = StillEnc392Own selfPtr L ∧
    ptsTo (spF + 3808#64) .full bsUc1 = StillUc1128Own spF L ∧
    ptsTo (spF + 952#64) .full rem392 =
      (ptsTo (spF + 952#64) .full (L.b200.drop 24) ∗
       ptsTo (spF + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
       ptsToU64 (spF + 0x538#64) .full L.w398) ∧
    L.toBytes.take 528 = (leBytes64 tagW ++ bsEnc) ++ bsUc1 := by
  have hb200_sp := b200_split_16_8_24 L.b200
  let pEnc :=
    leBytes64 L.w10 ++ ((leBytes64 L.w18 ++ leBytes64 L.w20) ++
    (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++
    (leBytes64 L.w50 ++ (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++
    (leBytes64 L.w80 ++ ((leBytes128 L.q88 ++ leBytes128 L.q98) ++
    ((leBytes128 L.qa8 ++ leBytes128 L.qb8) ++ ((leBytes128 L.qc8 ++ leBytes128 L.qd8) ++
    ((leBytes128 L.qe8 ++ leBytes128 L.qf8) ++ ((leBytes128 L.q108 ++ leBytes128 L.q118) ++
    ((leBytes128 L.q128 ++ leBytes128 L.q138) ++ ((leBytes128 L.q148 ++ leBytes128 L.q158) ++
    ((leBytes128 L.q168 ++ leBytes128 L.q178) ++ leBytes128 L.q188)))))))))))))))))
  let mUc1 :=
    (leBytes128 L.q198 ++ leBytes128 L.q1a8) ++
    (leBytes128 L.q1b8 ++ (leBytes64 L.w1c8 ++ (leBytes64 L.w1d0 ++
    (leBytes64 L.w1d8 ++ (leBytes64 L.w1e0 ++ (L.b1e8 ++ (leBytes64 L.w1f8 ++
    (L.b200.take 16 ++ (L.b200.drop 16).take 8))))))))
  let s392 := L.b200.drop 24 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)
  have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
  have hd8 : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
  have hd24 : (L.b200.drop 24).length = 352 := by simp [h200]
  have hpEnc_len : pEnc.length = 392 := by
    dsimp only [pEnc]; simp only [List.length_append, leBytes64_length, leBytes128_length, Nat.reduceAdd]
  have hmUc1_len : mUc1.length = 128 := by
    dsimp only [mUc1]
    simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, ht16, hd8, Nat.reduceAdd]
  have h528 : L.toBytes.take 528 = (leBytes64 tagW ++ bsEnc) ++ bsUc1 := by
    rw [← heq, List.take_append_of_le_length (by simp [hEnc, hUc1]),
        List.take_of_length_le (by simp [hEnc, hUc1])]
  have hto : L.toBytes = ((leBytes64 L.w08 ++ pEnc) ++ mUc1) ++ s392 := by
    unfold Ct1TailLayout.toBytes; rw [hb200_sp]; dsimp only [pEnc, mUc1, s392]
    simp only [List.append_assoc]
  rw [hto] at heq
  have h528_eq : (leBytes64 tagW ++ bsEnc) ++ bsUc1 = (leBytes64 L.w08 ++ pEnc) ++ mUc1 := by
    have ht := congrArg (List.take 528) heq
    rwa [List.take_append_of_le_length (by simp [hEnc, hUc1]), List.take_of_length_le (by simp [hEnc, hUc1]),
         List.take_append_of_le_length (by simp [hpEnc_len, hmUc1_len]),
         List.take_of_length_le (by simp [hpEnc_len, hmUc1_len])] at ht
  have h400_eq : leBytes64 tagW ++ bsEnc = leBytes64 L.w08 ++ pEnc := by
    have ht := congrArg (List.take 400) h528_eq
    rwa [List.take_append_of_le_length (by simp [hEnc]), List.take_of_length_le (by simp [hEnc]),
         List.take_append_of_le_length (by simp [hpEnc_len]), List.take_of_length_le (by simp [hpEnc_len])] at ht
  have htag_bytes : leBytes64 tagW = leBytes64 L.w08 := by
    have ht := congrArg (List.take 8) h400_eq
    rwa [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
         List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at ht
  have htagW : tagW = L.w08 := by
    have hw := congrArg (fun l => word64OfBytesLE l 0) htag_bytes
    simpa [Carbon.Pure.word64OfBytesLE_leBytes64] using hw
  have hbsEnc : bsEnc = pEnc := List.append_cancel_left (htag_bytes ▸ h400_eq)
  have hbsUc1 : bsUc1 = mUc1 := List.append_cancel_left (h400_eq ▸ h528_eq)
  have hrem_eq : rem392 = s392 := List.append_cancel_left (h528_eq ▸ heq)
  have huc_t0 : bsUc1.take 16 = leBytes128 L.q198 := by
    rw [hbsUc1]; dsimp only [mUc1]; rw [List.append_assoc, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  have huc_t1 : (bsUc1.drop 16).take 16 = leBytes128 L.q1a8 := by
    have hd : ∀ (ys : List (BitVec 8)), (leBytes128 L.q198 ++ ys).drop 16 = ys := fun ys => by
      have h := @List.drop_left (BitVec 8) (leBytes128 L.q198) ys
      rwa [leBytes128_length] at h
    rw [hbsUc1]; dsimp only [mUc1]
    rw [List.append_assoc, hd, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  refine ⟨htagW, huc_t0, huc_t1, ?_, ?_, ?_, h528⟩
  · rw [hbsEnc]; unfold StillEnc392Own Carbon.ptsToU64
    rcases merge_r (base := selfPtr) (o1 := 352) (o2 := 384) (pair128_len L.q168 L.q178) (leBytes128_length L.q188) with ⟨e1, l1⟩
    rcases merge_r (base := selfPtr) (o1 := 320) (o2 := 352) (pair128_len L.q148 L.q158) l1 with ⟨e2, l2⟩
    rcases merge_r (base := selfPtr) (o1 := 288) (o2 := 320) (pair128_len L.q128 L.q138) l2 with ⟨e3, l3⟩
    rcases merge_r (base := selfPtr) (o1 := 256) (o2 := 288) (pair128_len L.q108 L.q118) l3 with ⟨e4, l4⟩
    rcases merge_r (base := selfPtr) (o1 := 224) (o2 := 256) (pair128_len L.qe8 L.qf8) l4 with ⟨e5, l5⟩
    rcases merge_r (base := selfPtr) (o1 := 192) (o2 := 224) (pair128_len L.qc8 L.qd8) l5 with ⟨e6, l6⟩
    rcases merge_r (base := selfPtr) (o1 := 160) (o2 := 192) (pair128_len L.qa8 L.qb8) l6 with ⟨e7, l7⟩
    rcases merge_r (base := selfPtr) (o1 := 128) (o2 := 160) (pair128_len L.q88 L.q98) l7 with ⟨e8, l8⟩
    rcases merge_r (base := selfPtr) (o1 := 120) (o2 := 128) (leBytes64_length L.w80) l8 with ⟨e9, l9⟩
    rcases merge_r (base := selfPtr) (o1 := 104) (o2 := 120) (leBytes128_length L.q70) l9 with ⟨e10, l10⟩
    rcases merge_r (base := selfPtr) (o1 := 96) (o2 := 104) (leBytes64_length L.w68) l10 with ⟨e11, l11⟩
    rcases merge_r (base := selfPtr) (o1 := 80) (o2 := 96) (leBytes128_length L.q58) l11 with ⟨e12, l12⟩
    rcases merge_r (base := selfPtr) (o1 := 72) (o2 := 80) (leBytes64_length L.w50) l12 with ⟨e13, l13⟩
    rcases merge_r (base := selfPtr) (o1 := 56) (o2 := 72) (leBytes128_length L.q40) l13 with ⟨e14, l14⟩
    rcases merge_r (base := selfPtr) (o1 := 48) (o2 := 56) (leBytes64_length L.w38) l14 with ⟨e15, l15⟩
    rcases merge_r (base := selfPtr) (o1 := 32) (o2 := 48) (leBytes128_length L.q28) l15 with ⟨e16, l16⟩
    rcases merge_r (base := selfPtr) (o1 := 16) (o2 := 32) (pair64_len L.w18 L.w20) l16 with ⟨e17, l17⟩
    rcases merge_r (base := selfPtr) (o1 := 8) (o2 := 16) (leBytes64_length L.w10) l17 with ⟨e18, _⟩
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  · rw [hbsUc1]; unfold StillUc1128Own Carbon.ptsToU64
    rw [leBytes64_word64_exact hd8]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rcases merge_r (base := spF) (o1 := 3912) (o2 := 3928) ht16 hd8 with ⟨u1, lu1⟩
    rcases merge_r (base := spF) (o1 := 3904) (o2 := 3912) (leBytes64_length L.w1f8) lu1 with ⟨u2, lu2⟩
    rcases merge_r (base := spF) (o1 := 3888) (o2 := 3904) h1e8 lu2 with ⟨u3, lu3⟩
    rcases merge_r (base := spF) (o1 := 3880) (o2 := 3888) (leBytes64_length L.w1e0) lu3 with ⟨u4, lu4⟩
    rcases merge_r (base := spF) (o1 := 3872) (o2 := 3880) (leBytes64_length L.w1d8) lu4 with ⟨u5, lu5⟩
    rcases merge_r (base := spF) (o1 := 3864) (o2 := 3872) (leBytes64_length L.w1d0) lu5 with ⟨u6, lu6⟩
    rcases merge_r (base := spF) (o1 := 3856) (o2 := 3864) (leBytes64_length L.w1c8) lu6 with ⟨u7, lu7⟩
    rcases merge_r (base := spF) (o1 := 3840) (o2 := 3856) (leBytes128_length L.q1b8) lu7 with ⟨u8, lu8⟩
    rcases merge_r (base := spF) (o1 := 3808) (o2 := 3840) (pair128_len L.q198 L.q1a8) lu8 with ⟨u9, _⟩
    rw [u1, u2, u3, u4, u5, u6, u7, u8, u9]
  · rw [hrem_eq]; dsimp only [s392]; unfold Carbon.ptsToU64
    rcases merge_r (base := spF) (o1 := 0x518) (o2 := 0x538) (pair128_len L.q378a L.q378b) (leBytes64_length L.w398) with ⟨r1, lr1⟩
    rcases merge_r (base := spF) (o1 := 952) (o2 := 0x518) hd24 lr1 with ⟨r2, _⟩
    rw [r1, r2]

private def StillLowUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 16 ∗ ptsToUninit (spF + 24#64) 8 ∗
  ptsToUninit (spF + 32#64) 16 ∗ ptsToUninit (spF + 48#64) 16 ∗
  ptsToUninit (spF + 64#64) 32 ∗ ptsToUninit (spF + 96#64) 32 ∗ ptsToUninit (spF + 128#64) 32 ∗
  ptsToUninit (spF + 160#64) 16 ∗ ptsToUninit (spF + 176#64) 16 ∗
  ptsToUninit (spF + 192#64) 32 ∗ ptsToUninit (spF + 224#64) 16 ∗
  ptsToUninit (spF + 240#64) 32 ∗ ptsToUninit (spF + 272#64) 32 ∗ ptsToUninit (spF + 304#64) 16 ∗
  ptsToUninit (spF + 320#64) 32 ∗ ptsToUninit (spF + 352#64) 32 ∗ ptsToUninit (spF + 384#64) 32 ∗
  ptsToUninit (spF + 416#64) 16

private theorem stillLowUninit_eq (spF : BitVec 64) :
    ptsToUninit spF 0x1b0 = StillLowUninit spF := by
  unfold StillLowUninit
  rw [show (0x1b0 : Nat) = 8 + 424 from rfl, ptsToUninit_add (by decide)]
  rw [u_split_off spF (o1 := 8) (o2 := 24) (n1 := 16) (n2 := 408), u_split_off spF (o1 := 24) (o2 := 32) (n1 := 8) (n2 := 400),
      u_split_off spF (o1 := 32) (o2 := 48) (n1 := 16) (n2 := 384), u_split_off spF (o1 := 48) (o2 := 64) (n1 := 16) (n2 := 368),
      u_split_off spF (o1 := 64) (o2 := 96) (n1 := 32) (n2 := 336), u_split_off spF (o1 := 96) (o2 := 128) (n1 := 32) (n2 := 304),
      u_split_off spF (o1 := 128) (o2 := 160) (n1 := 32) (n2 := 272), u_split_off spF (o1 := 160) (o2 := 176) (n1 := 16) (n2 := 256),
      u_split_off spF (o1 := 176) (o2 := 192) (n1 := 16) (n2 := 240), u_split_off spF (o1 := 192) (o2 := 224) (n1 := 32) (n2 := 208),
      u_split_off spF (o1 := 224) (o2 := 240) (n1 := 16) (n2 := 192), u_split_off spF (o1 := 240) (o2 := 272) (n1 := 32) (n2 := 160),
      u_split_off spF (o1 := 272) (o2 := 304) (n1 := 32) (n2 := 128), u_split_off spF (o1 := 304) (o2 := 320) (n1 := 16) (n2 := 112),
      u_split_off spF (o1 := 320) (o2 := 352) (n1 := 32) (n2 := 80), u_split_off spF (o1 := 352) (o2 := 384) (n1 := 32) (n2 := 48),
      u_split_off spF (o1 := 384) (o2 := 416) (n1 := 32) (n2 := 16)]

set_option maxHeartbeats 400000 in
theorem ct1Sampled_still_send_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (d1 : PolyDecoder) (uc1 : Ct1SentEkReceived (spqrAuthApi F))
    (bsUc1 : List (BitVec 8)) (Huc1 : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail pa sa : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx29 : r.x29 = (rb.sp - 0x10a0#64) + 0x1040#64)
    (hx19 : r.x19 = outPtr) (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hx24 : r.x24 = (rb.sp - 0x10a0#64) + 0xee0#64) (hx25 : r.x25 = selfPtr)
    (hv0 : leBytes128 r.simd.v0 = bsUc1.take 16)
    (hv1 : leBytes128 r.simd.v1 = (bsUc1.drop 16).take 16)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hUc1 : bsUc1.length = 128)
    (hrecUc1 : ∀ dst : BitVec 64, dst.toNat + 0x80 ≤ 2 ^ 64 →
      (ptsTo dst .full bsUc1 ∗ Huc1) ⊢ UnchunkedCt1SentEkReceivedOwn m.Block dst .full uc1)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ pa)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ sa)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg =
      .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc1, sending_ct1 := s.sending_ct1 } }) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2584#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0x1b0 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (spF + 0x3a0#64) 0x6f0 ∗
       PolyDecoderOwn m.Block (spF + 0xa90#64) .full d1 ∗
       ptsToUninit (spF + 0xc20#64) 0x2c0 ∗
       ptsTo (spF + 0xee0#64) .full bsUc1 ∗ Huc1 ∗
       ptsToUninit (spF + 0xf60#64) 0xa0 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x210 ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap pa sa ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
          stackNeed).post rb rb') := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledStillSendSubAtom 0x2584 0 hcode rfl
    ct1SampledStillSendSubAtom_ok fun _ _ _ => ?_
  have hp8_bnd : (selfPtr + 8#64).toNat + 0x188 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 0x188) (by omega)
  refine reaches_reloc_focus (relocatable_polyEncBodyOwn m.Block s.sending_ct1) hp8_bnd
    fun bsEnc Henc hEnc hrecEnc => ?_
  rw [stillLowUninit_eq (rb.sp - 0x10a0#64)]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3a0) (o2 := 0x3b0) (n1 := 16) (n2 := 1760),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3b0) (o2 := 0x3b8) (n1 := 8) (n2 := 1752),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3b8) (o2 := 0x540) (n1 := 392) (n2 := 1360)]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc20) (o2 := 0xc60) (n1 := 64) (n2 := 640),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc60) (o2 := 0xc70) (n1 := 16) (n2 := 624)]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0xf60) (o2 := 0xfd0) (n1 := 112) (n2 := 48),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xfd0) (o2 := 0xfe0) (n1 := 16) (n2 := 32),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xfe0) (o2 := 0xfe8) (n1 := 8) (n2 := 24)]
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 952#64) 392 fun rem392 hrem => ?_
  rcases decompose_tail_920 (((leBytes64 (polyEncTagWord s.sending_ct1) ++ bsEnc) ++ bsUc1) ++ rem392)
      (by simp [hEnc, hUc1, hrem]) with ⟨L, h1e8, h200, htail_eq⟩
  rcases still_split_layout selfPtr (rb.sp - 0x10a0#64) (polyEncTagWord s.sending_ct1)
      L bsEnc bsUc1 rem392 h1e8 h200 hEnc hUc1 hrem htail_eq with
    ⟨htagW, huc_t0, huc_t1, henc_chunks, huc1_chunks, hrem_chunks, htake528⟩
  rw [henc_chunks, show (rb.sp - 0x10a0#64) + 0xee0#64 = (rb.sp - 0x10a0#64) + 3808#64 from rfl,
      huc1_chunks, hrem_chunks]
  have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
  have hd8 : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
      x19 := outPtr, x21 := L.w08, x24 := (rb.sp - 0x10a0#64) + 3808#64, x25 := selfPtr } := by
    rw [htagW] at hx21
    cases r; dsimp only at hrsp hx29 hx19 hx21 hx24 hx25 ⊢
    subst hrsp; subst hx29; subst hx19; subst hx21; subst hx24; subst hx25; rfl
  rw [hr]
  unfold StillEnc392Own StillUc1128Own StillLowUninit EpilogueStageOwn
  sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 432 440 (leBytes64 w1b0) (leBytes64 w1b8) rfl (by simp))]
  sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 448 456 (leBytes64 w1c0) (leBytes64 w1c8) rfl (by simp))]
  sym_steps 28
  sym_steps 28
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledStillSendSubAtom.id 0x2584).atomAddr
      ct1SampledStillSendSubAtom.id + 0xe0#64 = pl.atomAddr statesRecvAtom.id + 0x2664#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc, hv0, hv1, huc_t0, huc_t1,
      show Carbon.Pure.readSlice (L.b200.take 16) 0 16 = L.b200.take 16 by simp [Carbon.Pure.readSlice],
      leBytes128_word128_exact h1e8, leBytes128_word128_exact ht16, leBytes64_word64_exact hd8]
  let spF := rb.sp - 0x10a0#64
  sep_rw [Entails.of_eq (ptsTo_merge_off spF 432 440 (leBytes64 L.w1d0) (leBytes64 L.w50) rfl (by simp)).symm]
  sep_rw [Entails.of_eq (ptsTo_merge_off spF 448 456 (leBytes64 L.w1c8) (leBytes64 L.w10) rfl (by simp)).symm]
  sep_rw [Entails.of_eq (regrid_20_30 spF L.w1e0 L.w18)]
  sep_rw [Entails.of_eq (regrid_a0_f0_str spF L.q1a8 L.q188 L.q168 L.q178 L.q198)]
  sep_rw [Entails.of_eq (merge_b200_sp spF L.b200 h200)]
  have hself_rec : (ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
      StillEnc392Own selfPtr L ∗ ptsToUninit (selfPtr + 0x190#64) 0x210) ⊢
      |==> ptsToUninit selfPtr 0x3a0 := by
    rw [← henc_chunks]
    have u1 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 400) (n1 := 392) (n2 := 528) (n := 920)
      (bupd_uninit_ptsTo (selfPtr + 8#64) bsEnc hEnc) (bupd_intro _)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0)
      (bupd_uninit_u64 selfPtr (polyEncTagWord s.sending_ct1)) u1
  have hc70_rec : (ptsToUninit (spF + 3184#64) 624 ∗ StillUc1128Own spF L ∗
      ptsToUninit (spF + 3936#64) 112 ∗ ptsTo (spF + 4048#64) .full (L.b200.take 16) ∗
      ptsTo (spF + 4064#64) .full ((L.b200.drop 16).take 8) ∗ ptsToUninit (spF + 4072#64) 24) ⊢
      |==> ptsToUninit (spF + 0xc70#64) 0x390 := by
    rw [← huc1_chunks]
    have s1 := bupd_uninit_join_off spF (o1 := 4064) (o2 := 4072) (n1 := 8) (n2 := 24) (n := 32)
      (bupd_uninit_ptsTo (spF + 4064#64) ((L.b200.drop 16).take 8) hd8) (bupd_intro _)
    have s2 := bupd_uninit_join_off spF (o1 := 4048) (o2 := 4064) (n1 := 16) (n2 := 32) (n := 48)
      (bupd_uninit_ptsTo (spF + 4048#64) (L.b200.take 16) ht16) s1
    have s3 := bupd_uninit_join_off spF (o1 := 3936) (o2 := 4048) (n1 := 112) (n2 := 48) (n := 160)
      (bupd_intro _) s2
    have s4 := bupd_uninit_join_off spF (o1 := 3808) (o2 := 3936) (n1 := 128) (n2 := 160) (n := 288)
      (bupd_uninit_ptsTo (spF + 3808#64) bsUc1 hUc1) s3
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_off spF (o1 := 3184) (o2 := 3808) (n1 := 624) (n2 := 288) (n := 0x390) (bupd_intro _) s4)
  refine reaches_bupd_focus hself_rec ?_
    (hperm := by unfold StillEnc392Own Carbon.ptsToU64; sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus hc70_rec ?_
    (hperm := by unfold StillUc1128Own Carbon.ptsToU64; sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledStillSendSubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledStillSendSubAtom.id 0x2584) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  refine Reaches.mono_pre
    (by unfold JoinStackReadOwn EpilogueStageOwn Carbon.ptsToU64; dsimp only [spF]; sep_cancel)
    (ct1Sampled_drop_d1_to_join deps contracts .ekRecvCt1Sampled
      rb rCur outPtr dqLog logVal d1 L b1d0 b1e0 w200 b210 b390 pa sa
      (rest := Henc ∗ Huc1 ∗ ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg)
      hsp16 hsp_bnd hout_al hout_bnd h1e8 h200 hb1d0 hb1e0 hb210 hb390 hcode hpl
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (fun pa' fullBs hpa' hfull hpref => ?_))
  dsimp only [JoinMode.outTag, JoinMode.payloadBytes] at hpref
  rw [htake528] at hpref
  have hst : (ptsTo outPtr .full fullBs ∗ (Henc ∗ Huc1)) ⊢
      StatesOwn m.Block outPtr .full (.ekReceivedCt1Sampled { uc := uc1, sending_ct1 := s.sending_ct1 }) := by
    refine pack_tagged_statesOwn m.Block outPtr 10#64 528
      (.ekReceivedCt1Sampled { uc := uc1, sending_ct1 := s.sending_ct1 })
      fullBs ((leBytes64 (polyEncTagWord s.sending_ct1) ++ bsEnc) ++ bsUc1) (Henc ∗ Huc1)
      hfull (by decide) (by simp [hEnc, hUc1]) hpref ?_
    rw [← ptsTo_merge_off outPtr 8 408 (leBytes64 (polyEncTagWord s.sending_ct1) ++ bsEnc) bsUc1
          (by simp [hEnc]) (by simp [hEnc, hUc1]),
        ← ptsTo_merge_off outPtr 8 16 (leBytes64 (polyEncTagWord s.sending_ct1)) bsEnc
          rfl (by simp [hEnc])]
    have he := hrecEnc (outPtr + 16#64) (add_ofNat_bound (n1 := 16) (n2 := 392) (by omega))
    have henc_own : (ptsToU64 (outPtr + 8#64) .full (polyEncTagWord s.sending_ct1) ∗
        (ptsTo (outPtr + 16#64) .full bsEnc ∗ Henc)) ⊢
        Defs.PolyEncoderOwn m.Block (outPtr + 8#64) .full s.sending_ct1 := by
      have hp := polyEncoderOwn_of_tag64 m.Block (outPtr + 8#64) s.sending_ct1
        (add_ofNat_bound (n1 := 8) (n2 := 400) (by omega))
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp
      exact Entails.trans (sepConj_mono Entails.rfl he) hp
    have hu := hrecUc1 (outPtr + 408#64) (add_ofNat_bound (n1 := 408) (n2 := 128) (by omega))
    unfold StatesOwn ChunkedEkReceivedCt1SampledOwn; dsimp only
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ (fullBs.drop 536))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hfull]⟩ ?_
    refine Entails.trans
      (by unfold Carbon.ptsToU64; sep_perm : _ ⊢
        ptsToU64 outPtr .full 10#64 ∗
        ((ptsToU64 (outPtr + 8#64) .full (polyEncTagWord s.sending_ct1) ∗
          (ptsTo (outPtr + 16#64) .full bsEnc ∗ Henc)) ∗
         (ptsTo (outPtr + 408#64) .full bsUc1 ∗ Huc1)) ∗
        ptsTo (outPtr + 536#64) .full (fullBs.drop 536)) ?_
    exact sepConj_mono Entails.rfl
      (sepConj_mono
        (pure_sepConj_intro_left (add_ofNat_bound (n1 := 8) (n2 := 0x210) (by omega))
          (sepConj_mono henc_own hu))
        Entails.rfl)
  rw [hrecv_eq]; unfold StatesRecvResultOwn; dsimp only
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ pa')
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨by omega, hsa⟩ ?_
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo outPtr .full fullBs ∗ (Henc ∗ Huc1)) ∗
      (OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
       ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap pa' sa ∗ LogFilterOff pl dqLog logVal)) ?_
  exact Entails.trans (sepConj_mono hst Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSomeStill
