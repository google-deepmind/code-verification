/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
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
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSomeStill

/-!
# SPQR v1.6.0 `States::recv` Arm `.ct1Sampled` `done` Tail (`StatesRecvArmCt1SampledSome`)

ARM64 separation-logic proof for `0x1f24..0x202c -> 0x2664 -> 0x278c` (`decoded_message == Some(ek)`,
`ack = true` -> `.ct2Sampled`, deallocating `mac` and `ct2` and dropping `s.sending_ct1` + `d1`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSome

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
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder MlKem Message States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct2Sent)
open LibsignalBinary.Proofs.Spqr.Defs (PolyEncoderOwn PolyDecoderOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt2SentOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement LogFilterOff dropGluePoly16Atom
  relocatable_unchunkedCt2SentOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 leBytes64_length leBytes128_length
  bs_words1 ptsTo_merge_off DropVecSlot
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
  le_max_chain PolyEncBodyOwn polyEncTagWord
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf (
  Ct1TailLayout decompose_tail_920
  readSlice_zero_pair64 readSlice_zero_pair128
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux (
  reaches_prep_polyEncBody JoinStackReadOwn
  regrid_08_20 regrid_a0_f0 reaches_drop_subAtom reaches_bind_regs
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin (JoinMode)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck (u_split_off)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSomeStill (ct1Sampled_drop_d1_to_join)

/-! ## 1. Sub-Atom (`0x1f24..0x2030`) & `enc2 ++ uc2` Layout Helpers -/

@[expose] def ct1SampledSomeAckTailSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x1f24 }
    align := 4
    bytes := [
      0xe1#8, 0xcf#8, 0xc1#8, 0x3d#8, 0xc0#8, 0x82#8, 0xc3#8, 0x3c#8, 0xe2#8, 0xf7#8, 0xc1#8, 0x3d#8, 0xe8#8, 0x8f#8, 0x43#8, 0xf9#8,
      0xe9#8, 0x97#8, 0x43#8, 0xf9#8, 0xf5#8, 0x8b#8, 0x43#8, 0xf9#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8, 0xe1#8, 0xdb#8, 0xc1#8, 0x3d#8,
      0xc0#8, 0x82#8, 0xc6#8, 0x3c#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0xe8#8, 0x93#8, 0x43#8, 0xf9#8, 0xf6#8, 0xc7#8, 0x43#8, 0xf9#8,
      0xe0#8, 0x07#8, 0x03#8, 0xad#8, 0xe1#8, 0xe7#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xeb#8, 0xc1#8, 0x3d#8, 0xe8#8, 0x17#8, 0x00#8, 0xf9#8,
      0xe8#8, 0xa3#8, 0x43#8, 0xf9#8, 0xe0#8, 0x07#8, 0x02#8, 0xad#8, 0xe0#8, 0xef#8, 0xc1#8, 0x3d#8, 0xe1#8, 0xf3#8, 0xc1#8, 0x3d#8,
      0xe8#8, 0x07#8, 0x00#8, 0xf9#8, 0xea#8, 0xaf#8, 0x43#8, 0xf9#8, 0xe0#8, 0x0f#8, 0x80#8, 0x3d#8, 0xe0#8, 0xfb#8, 0xc1#8, 0x3d#8,
      0xe8#8, 0xbb#8, 0x43#8, 0xf9#8, 0xe0#8, 0x0b#8, 0x0c#8, 0xad#8, 0xe2#8, 0xff#8, 0xc1#8, 0x3d#8, 0xe0#8, 0x03#8, 0xc2#8, 0x3d#8,
      0xe8#8, 0x27#8, 0x01#8, 0xa9#8, 0xe8#8, 0x6b#8, 0x44#8, 0xf9#8, 0xe0#8, 0x0b#8, 0x0b#8, 0xad#8, 0xe2#8, 0x0b#8, 0xc2#8, 0x3d#8,
      0xe0#8, 0x07#8, 0xc2#8, 0x3d#8, 0xea#8, 0xa3#8, 0x1b#8, 0xa9#8, 0xe0#8, 0x0b#8, 0x0a#8, 0xad#8, 0xe0#8, 0x13#8, 0xc2#8, 0x3d#8,
      0xe0#8, 0x4f#8, 0x80#8, 0x3d#8, 0xe0#8, 0x0f#8, 0xc2#8, 0x3d#8, 0xe1#8, 0x83#8, 0x08#8, 0xad#8, 0xe1#8, 0x1b#8, 0xc2#8, 0x3d#8,
      0xe0#8, 0x17#8, 0xc2#8, 0x3d#8, 0xe0#8, 0x87#8, 0x07#8, 0xad#8, 0xe1#8, 0x23#8, 0xc2#8, 0x3d#8, 0xe0#8, 0x1f#8, 0xc2#8, 0x3d#8,
      0xe0#8, 0x07#8, 0x06#8, 0xad#8, 0xe0#8, 0x2b#8, 0xc2#8, 0x3d#8, 0xe1#8, 0x27#8, 0xc2#8, 0x3d#8, 0xe0#8, 0x3b#8, 0x80#8, 0x3d#8,
      0xe0#8, 0x33#8, 0xc2#8, 0x3d#8, 0xe0#8, 0x6b#8, 0x80#8, 0x3d#8, 0xe0#8, 0x2f#8, 0xc2#8, 0x3d#8, 0xe0#8, 0x07#8, 0x05#8, 0xad#8,
      0xb4#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
      0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x23#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x94#8, 0x00#8, 0x80#8, 0x52#8, 0xfa#8, 0x03#8, 0x16#8, 0xaa#8, 0x8e#8, 0x01#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0xe0, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0xf4, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0xfc, kind := .call26, target := .atom dropGluePoly16Atom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct1SampledSomeAckTailSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledSomeAckTailSubAtom 0x1f24 = true := by decide

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

private def DoneEnc2Uc2Own (spF : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsToU64 (spF + 1808#64) .full L.w08 ∗ ptsToU64 (spF + 1816#64) .full L.w10 ∗
  ptsToU64 (spF + 1824#64) .full L.w18 ∗ ptsToU64 (spF + 1832#64) .full L.w20 ∗
  ptsTo (spF + 1840#64) .full (leBytes128 L.q28) ∗ ptsToU64 (spF + 1856#64) .full L.w38 ∗
  ptsTo ((spF + 1808#64) + 56#64) .full (leBytes128 L.q40) ∗
  ptsToU64 (spF + 1880#64) .full L.w50 ∗ ptsTo (spF + 1888#64) .full (leBytes128 L.q58) ∗
  ptsToU64 (spF + 1904#64) .full L.w68 ∗
  ptsTo ((spF + 1808#64) + 104#64) .full (leBytes128 L.q70) ∗
  ptsToU64 (spF + 1928#64) .full L.w80 ∗
  ptsTo (spF + 1936#64) .full (leBytes128 L.q88) ∗ ptsTo (spF + 1952#64) .full (leBytes128 L.q98) ∗
  ptsTo (spF + 1968#64) .full (leBytes128 L.qa8) ∗ ptsTo (spF + 1984#64) .full (leBytes128 L.qb8) ∗
  ptsTo (spF + 2000#64) .full (leBytes128 L.qc8) ∗ ptsTo (spF + 2016#64) .full (leBytes128 L.qd8) ∗
  ptsTo (spF + 2032#64) .full (leBytes128 L.qe8) ∗ ptsTo (spF + 2048#64) .full (leBytes128 L.qf8) ∗
  ptsTo (spF + 2064#64) .full (leBytes128 L.q108) ∗ ptsTo (spF + 2080#64) .full (leBytes128 L.q118) ∗
  ptsTo (spF + 2096#64) .full (leBytes128 L.q128) ∗ ptsTo (spF + 2112#64) .full (leBytes128 L.q138) ∗
  ptsTo (spF + 2128#64) .full (leBytes128 L.q148) ∗ ptsTo (spF + 2144#64) .full (leBytes128 L.q158) ∗
  ptsTo (spF + 2160#64) .full (leBytes128 L.q168) ∗ ptsTo (spF + 2176#64) .full (leBytes128 L.q178) ∗
  ptsTo (spF + 2192#64) .full (leBytes128 L.q188) ∗
  ptsTo (spF + 2208#64) .full (leBytes128 L.q198) ∗ ptsTo (spF + 2224#64) .full (leBytes128 L.q1a8) ∗
  ptsTo (spF + 2240#64) .full (leBytes128 L.q1b8) ∗ ptsToU64 (spF + 2256#64) .full L.w1c8

private theorem w64_inj {a b : BitVec 64} (h : leBytes64 a = leBytes64 b) : a = b := by
  have hw := congrArg (fun l => word64OfBytesLE l 0) h
  simpa [Carbon.Pure.word64OfBytesLE_leBytes64] using hw

private theorem done_split_layout (spF w1b0 x28 w20 x27 : BitVec 64)
    (bc60 b3a0 b518 : List (BitVec 8)) (w538 : BitVec 64)
    (L : Ct1TailLayout) (bs456 : List (BitVec 8))
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376)
    (hc60 : bc60.length = 16) (h3a0 : b3a0.length = 376) (h518 : b518.length = 32)
    (h456 : bs456.length = 456)
    (heq : bs456 ++ (leBytes64 w1b0 ++ (leBytes64 x28 ++ (leBytes64 w20 ++
      (bc60 ++ (leBytes64 x27 ++ (b3a0 ++ (b518 ++ leBytes64 w538))))))) = L.toBytes) :
    ptsTo (spF + 1808#64) .full bs456 = DoneEnc2Uc2Own spF L ∧
    L.w1d0 = w1b0 ∧ L.w1d8 = x28 ∧ L.w1e0 = w20 ∧ L.b1e8 = bc60 ∧
    L.w1f8 = x27 ∧ L.b200 = b3a0 ∧
    leBytes128 L.q378a ++ leBytes128 L.q378b = b518 ∧ L.w398 = w538 ∧
    L.toBytes.take 456 = bs456 := by
  let p456 :=
    leBytes64 L.w08 ++ (leBytes64 L.w10 ++ (leBytes64 L.w18 ++ (leBytes64 L.w20 ++
    (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++ (leBytes64 L.w50 ++
    (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++ (leBytes64 L.w80 ++
    (leBytes128 L.q88 ++ (leBytes128 L.q98 ++ (leBytes128 L.qa8 ++ (leBytes128 L.qb8 ++
    (leBytes128 L.qc8 ++ (leBytes128 L.qd8 ++ (leBytes128 L.qe8 ++ (leBytes128 L.qf8 ++
    (leBytes128 L.q108 ++ (leBytes128 L.q118 ++ (leBytes128 L.q128 ++ (leBytes128 L.q138 ++
    (leBytes128 L.q148 ++ (leBytes128 L.q158 ++ (leBytes128 L.q168 ++ (leBytes128 L.q178 ++
    (leBytes128 L.q188 ++ (leBytes128 L.q198 ++ (leBytes128 L.q1a8 ++ (leBytes128 L.q1b8 ++
    leBytes64 L.w1c8)))))))))))))))))))))))))))))))
  let s464 := leBytes64 L.w1d0 ++ (leBytes64 L.w1d8 ++ (leBytes64 L.w1e0 ++
    (L.b1e8 ++ (leBytes64 L.w1f8 ++ (L.b200 ++
      ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398))))))
  have hp456_len : p456.length = 456 := by
    dsimp only [p456]; simp only [List.length_append, leBytes64_length, leBytes128_length, Nat.reduceAdd]
  have ht456 : L.toBytes.take 456 = bs456 := by
    rw [← heq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hto : L.toBytes = p456 ++ s464 := by
    unfold Ct1TailLayout.toBytes; dsimp only [p456, s464]; simp only [List.append_assoc]
  rw [hto] at heq
  have hbs456 : bs456 = p456 := by
    have ht := congrArg (List.take 456) heq
    rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
         List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
  have hs464 : leBytes64 w1b0 ++ (leBytes64 x28 ++ (leBytes64 w20 ++
      (bc60 ++ (leBytes64 x27 ++ (b3a0 ++ (b518 ++ leBytes64 w538)))))) = s464 :=
    List.append_cancel_left (hbs456 ▸ heq)
  dsimp only [s464] at hs464
  have e1b : leBytes64 w1b0 = leBytes64 L.w1d0 := by
    have h := congrArg (List.take 8) hs464
    rwa [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
         List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h
  have r1 := List.append_cancel_left (e1b ▸ hs464)
  have e2b : leBytes64 x28 = leBytes64 L.w1d8 := by
    have h := congrArg (List.take 8) r1
    rwa [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
         List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h
  have r2 := List.append_cancel_left (e2b ▸ r1)
  have e3b : leBytes64 w20 = leBytes64 L.w1e0 := by
    have h := congrArg (List.take 8) r2
    rwa [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
         List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h
  have r3 := List.append_cancel_left (e3b ▸ r2)
  have e4b : bc60 = L.b1e8 := by
    have h := congrArg (List.take 16) r3
    rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
         List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h
  have r4 := List.append_cancel_left (e4b ▸ r3)
  have e5b : leBytes64 x27 = leBytes64 L.w1f8 := by
    have h := congrArg (List.take 8) r4
    rwa [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
         List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h
  have r5 := List.append_cancel_left (e5b ▸ r4)
  have e6b : b3a0 = L.b200 := by
    have h := congrArg (List.take 376) r5
    rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
         List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h
  have r6 := List.append_cancel_left (e6b ▸ r5)
  have e7b : b518 = leBytes128 L.q378a ++ leBytes128 L.q378b := by
    have h := congrArg (List.take 32) r6
    rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
         List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h
  have e8b := List.append_cancel_left (e7b ▸ r6)
  refine ⟨?_, (w64_inj e1b).symm, (w64_inj e2b).symm, (w64_inj e3b).symm, e4b.symm,
    (w64_inj e5b).symm, e6b.symm, e7b.symm, (w64_inj e8b).symm, ht456⟩
  rw [hbs456]; unfold DoneEnc2Uc2Own Carbon.ptsToU64
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rcases merge_r (base := spF) (o1 := 2240) (o2 := 2256) (leBytes128_length L.q1b8) (leBytes64_length L.w1c8) with ⟨c1, lc1⟩
  rcases merge_r (base := spF) (o1 := 2224) (o2 := 2240) (leBytes128_length L.q1a8) lc1 with ⟨c2, lc2⟩
  rcases merge_r (base := spF) (o1 := 2208) (o2 := 2224) (leBytes128_length L.q198) lc2 with ⟨c3, lc3⟩
  rcases merge_r (base := spF) (o1 := 2192) (o2 := 2208) (leBytes128_length L.q188) lc3 with ⟨c4, lc4⟩
  rcases merge_r (base := spF) (o1 := 2176) (o2 := 2192) (leBytes128_length L.q178) lc4 with ⟨c5, lc5⟩
  rcases merge_r (base := spF) (o1 := 2160) (o2 := 2176) (leBytes128_length L.q168) lc5 with ⟨c6, lc6⟩
  rcases merge_r (base := spF) (o1 := 2144) (o2 := 2160) (leBytes128_length L.q158) lc6 with ⟨c7, lc7⟩
  rcases merge_r (base := spF) (o1 := 2128) (o2 := 2144) (leBytes128_length L.q148) lc7 with ⟨c8, lc8⟩
  rcases merge_r (base := spF) (o1 := 2112) (o2 := 2128) (leBytes128_length L.q138) lc8 with ⟨c9, lc9⟩
  rcases merge_r (base := spF) (o1 := 2096) (o2 := 2112) (leBytes128_length L.q128) lc9 with ⟨c10, lc10⟩
  rcases merge_r (base := spF) (o1 := 2080) (o2 := 2096) (leBytes128_length L.q118) lc10 with ⟨c11, lc11⟩
  rcases merge_r (base := spF) (o1 := 2064) (o2 := 2080) (leBytes128_length L.q108) lc11 with ⟨c12, lc12⟩
  rcases merge_r (base := spF) (o1 := 2048) (o2 := 2064) (leBytes128_length L.qf8) lc12 with ⟨c13, lc13⟩
  rcases merge_r (base := spF) (o1 := 2032) (o2 := 2048) (leBytes128_length L.qe8) lc13 with ⟨c14, lc14⟩
  rcases merge_r (base := spF) (o1 := 2016) (o2 := 2032) (leBytes128_length L.qd8) lc14 with ⟨c15, lc15⟩
  rcases merge_r (base := spF) (o1 := 2000) (o2 := 2016) (leBytes128_length L.qc8) lc15 with ⟨c16, lc16⟩
  rcases merge_r (base := spF) (o1 := 1984) (o2 := 2000) (leBytes128_length L.qb8) lc16 with ⟨c17, lc17⟩
  rcases merge_r (base := spF) (o1 := 1968) (o2 := 1984) (leBytes128_length L.qa8) lc17 with ⟨c18, lc18⟩
  rcases merge_r (base := spF) (o1 := 1952) (o2 := 1968) (leBytes128_length L.q98) lc18 with ⟨c19, lc19⟩
  rcases merge_r (base := spF) (o1 := 1936) (o2 := 1952) (leBytes128_length L.q88) lc19 with ⟨c20, lc20⟩
  rcases merge_r (base := spF) (o1 := 1928) (o2 := 1936) (leBytes64_length L.w80) lc20 with ⟨c21, lc21⟩
  rcases merge_r (base := spF) (o1 := 1912) (o2 := 1928) (leBytes128_length L.q70) lc21 with ⟨c22, lc22⟩
  rcases merge_r (base := spF) (o1 := 1904) (o2 := 1912) (leBytes64_length L.w68) lc22 with ⟨c23, lc23⟩
  rcases merge_r (base := spF) (o1 := 1888) (o2 := 1904) (leBytes128_length L.q58) lc23 with ⟨c24, lc24⟩
  rcases merge_r (base := spF) (o1 := 1880) (o2 := 1888) (leBytes64_length L.w50) lc24 with ⟨c25, lc25⟩
  rcases merge_r (base := spF) (o1 := 1864) (o2 := 1880) (leBytes128_length L.q40) lc25 with ⟨c26, lc26⟩
  rcases merge_r (base := spF) (o1 := 1856) (o2 := 1864) (leBytes64_length L.w38) lc26 with ⟨c27, lc27⟩
  rcases merge_r (base := spF) (o1 := 1840) (o2 := 1856) (leBytes128_length L.q28) lc27 with ⟨c28, lc28⟩
  rcases merge_r (base := spF) (o1 := 1832) (o2 := 1840) (leBytes64_length L.w20) lc28 with ⟨c29, lc29⟩
  rcases merge_r (base := spF) (o1 := 1824) (o2 := 1832) (leBytes64_length L.w18) lc29 with ⟨c30, lc30⟩
  rcases merge_r (base := spF) (o1 := 1816) (o2 := 1824) (leBytes64_length L.w10) lc30 with ⟨c31, lc31⟩
  rcases merge_r (base := spF) (o1 := 1808) (o2 := 1816) (leBytes64_length L.w08) lc31 with ⟨c32, _⟩
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16,
      c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32]

private def DoneLowUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 16 ∗
  ptsToUninit (spF + 32#64) 8 ∗ ptsToUninit (spF + 40#64) 8 ∗ ptsToUninit (spF + 48#64) 16 ∗
  ptsToUninit (spF + 64#64) 32 ∗ ptsToUninit (spF + 96#64) 32 ∗ ptsToUninit (spF + 128#64) 32 ∗
  ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 192#64) 32 ∗ ptsToUninit (spF + 224#64) 16 ∗
  ptsToUninit (spF + 240#64) 32 ∗ ptsToUninit (spF + 272#64) 32 ∗ ptsToUninit (spF + 304#64) 16 ∗
  ptsToUninit (spF + 320#64) 32 ∗ ptsToUninit (spF + 352#64) 32 ∗ ptsToUninit (spF + 384#64) 32 ∗
  ptsToUninit (spF + 416#64) 16

private theorem doneLowUninit_eq (spF : BitVec 64) :
    ptsToUninit spF 0x1b0 = DoneLowUninit spF := by
  unfold DoneLowUninit
  rw [show (0x1b0 : Nat) = 8 + 424 from rfl, ptsToUninit_add (by decide)]
  rw [u_split_off spF (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 416), u_split_off spF (o1 := 16) (o2 := 32) (n1 := 16) (n2 := 400),
      u_split_off spF (o1 := 32) (o2 := 40) (n1 := 8) (n2 := 392), u_split_off spF (o1 := 40) (o2 := 48) (n1 := 8) (n2 := 384),
      u_split_off spF (o1 := 48) (o2 := 64) (n1 := 16) (n2 := 368), u_split_off spF (o1 := 64) (o2 := 96) (n1 := 32) (n2 := 336),
      u_split_off spF (o1 := 96) (o2 := 128) (n1 := 32) (n2 := 304), u_split_off spF (o1 := 128) (o2 := 160) (n1 := 32) (n2 := 272),
      u_split_off spF (o1 := 160) (o2 := 192) (n1 := 32) (n2 := 240), u_split_off spF (o1 := 192) (o2 := 224) (n1 := 32) (n2 := 208),
      u_split_off spF (o1 := 224) (o2 := 240) (n1 := 16) (n2 := 192), u_split_off spF (o1 := 240) (o2 := 272) (n1 := 32) (n2 := 160),
      u_split_off spF (o1 := 272) (o2 := 304) (n1 := 32) (n2 := 128), u_split_off spF (o1 := 304) (o2 := 320) (n1 := 16) (n2 := 112),
      u_split_off spF (o1 := 320) (o2 := 352) (n1 := 32) (n2 := 80), u_split_off spF (o1 := 352) (o2 := 384) (n1 := 32) (n2 := 48),
      u_split_off spF (o1 := 384) (o2 := 416) (n1 := 32) (n2 := 16)]

/-! ## 2. `0x1f24..0x202c -> 0x2664 -> 0x278c`: `done` (`ack = true` -> `.ct2Sampled`) -/

set_option maxHeartbeats 400000 in
theorem ct1Sampled_some_ack_tail {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (d1 : PolyDecoder)
    (uc2 : Ct2Sent (spqrAuthApi F)) (enc2 : PolyEncoder)
    (capMac ptrMac capCt2 ptrCt2 : BitVec 64)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail pa sa : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx20 : r.x20 = capMac) (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx24 : r.x24 = capCt2) (hx25 : r.x25 = selfPtr)
    (hx26 : r.x26 = ptrMac) (hx27 : r.x27 = ptrCt2)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ pa)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ sa)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg =
      .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1f24#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0x1b0 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       PolyEncoderOwn m.Block (spF + 0x710#64) .full enc2 ∗
       UnchunkedCt2SentOwn m.Block (spF + 0x8a0#64) .full uc2 ∗
       ptsToUninit (spF + 0x8d8#64) 0x1b8 ∗
       PolyDecoderOwn m.Block (spF + 0xa90#64) .full d1 ∗
       ptsToUninit (spF + 0xc20#64) 0x3e0 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x210 ∗
       DropVecSlot m.Block capMac ptrMac ∗ DropVecSlot m.Block capCt2 ptrCt2 ∗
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
  refine reaches_with_subAtom statesRecvAtom ct1SampledSomeAckTailSubAtom 0x1f24 0 hcode rfl
    ct1SampledSomeAckTailSubAtom_ok fun _ liftSym liftAtom => ?_
  have hve0 : (shiftAtomPl pl statesRecvAtom.id ct1SampledSomeAckTailSubAtom.id 0x1f24).veneerAt
      ct1SampledSomeAckTailSubAtom.id 0xe0 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2004 (by decide))
  have hvf4 : (shiftAtomPl pl statesRecvAtom.id ct1SampledSomeAckTailSubAtom.id 0x1f24).veneerAt
      ct1SampledSomeAckTailSubAtom.id 0xf4 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2018 (by decide))
  have hvfc : (shiftAtomPl pl statesRecvAtom.id ct1SampledSomeAckTailSubAtom.id 0x1f24).veneerAt
      ct1SampledSomeAckTailSubAtom.id 0xfc = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2020 (by decide))
  have hde_sn : deps.deallocSN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hdp_sn : deps.dropPoly16SN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hp8_bnd : (selfPtr + 8#64).toNat + 0x180 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 0x180) (by omega)
  have h710_bnd : ((rb.sp - 0x10a0#64) + 0x710#64).toNat + 0x190 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x710) (sz := 0x190) (by decide) (by decide) (by decide) (by decide)).1
  have h8a0_bnd : ((rb.sp - 0x10a0#64) + 0x8a0#64).toNat + 0x38 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x8a0) (sz := 0x38) (by decide) (by decide) (by decide) (by decide)).1
  refine reaches_reloc_focus (relocatable_polyEncoderOwn m.Block enc2) h710_bnd
    fun bsEnc2 Henc2 hEnc2 hrecEnc2 => ?_
  refine reaches_reloc_focus (relocatable_unchunkedCt2SentOwn m.Block uc2) h8a0_bnd
    fun bsUc2 Huc2 hUc2 hrecUc2 => ?_
  rw [doneLowUninit_eq (rb.sp - 0x10a0#64)]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3a0) (o2 := 0x518) (n1 := 376) (n2 := 504),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x518) (o2 := 0x538) (n1 := 32) (n2 := 472),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x538) (o2 := 0x540) (n1 := 8) (n2 := 464)]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc20) (o2 := 0xc60) (n1 := 64) (n2 := 928),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc60) (o2 := 0xc70) (n1 := 16) (n2 := 912)]
  unfold DoneLowUninit
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 32#64) 8 fun bs20 hbs20 => ?_
  rcases bs_words1 hbs20 with ⟨w20, rfl⟩
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 928#64) 376 fun b3a0 hb3a0 => ?_
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 1304#64) 32 fun b518 hb518 => ?_
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 1336#64) 8 fun bs538 hbs538 => ?_
  rcases bs_words1 hbs538 with ⟨w538, rfl⟩
  refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 3168#64) 16 fun bc60 hbc60 => ?_
  rcases decompose_tail_920
      ((bsEnc2 ++ bsUc2) ++ (leBytes64 w1b0 ++ (leBytes64 r.x28 ++ (leBytes64 w20 ++
        (bc60 ++ (leBytes64 ptrCt2 ++ (b3a0 ++ (b518 ++ leBytes64 w538))))))))
      (by simp [hEnc2, hUc2, hbc60, hb3a0, hb518]) with ⟨L, h1e8, h200, htail_eq⟩
  rcases done_split_layout (rb.sp - 0x10a0#64) w1b0 r.x28 w20 ptrCt2 bc60 b3a0 b518 w538
      L (bsEnc2 ++ bsUc2) h1e8 h200 hbc60 hb3a0 hb518 (by simp [hEnc2, hUc2]) htail_eq with
    ⟨h456_chunks, hw1d0, hw1d8, hw1e0, hb1e8_eq, hw1f8, hb200_eq, hb518_eq, hw398, htake456⟩
  subst hw1d0; subst hw1e0; subst hb1e8_eq; subst hw1f8; subst hb200_eq; subst hw398
  rw [← hb518_eq]
  have hm456 := ptsTo_merge_off (rb.sp - 0x10a0#64) 1808 2208 bsEnc2 bsUc2 (by simp [hEnc2]) (by simp [hEnc2, hUc2])
  sep_rw [Entails.of_eq hm456]
  rw [h456_chunks]
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x20 := capMac,
      x22 := (rb.sp - 0x10a0#64) + 1808#64, x24 := capCt2, x25 := selfPtr,
      x26 := ptrMac, x27 := L.w1f8, x28 := L.w1d8 } := by
    cases r; dsimp only at hrsp hx19 hx20 hx22 hx24 hx25 hx26 hx27 hw1d8 ⊢
    subst hrsp; subst hx19; subst hx20; subst hx22; subst hx24; subst hx25; subst hx26; subst hx27; subst hw1d8; rfl
  rw [hr]
  unfold DoneEnc2Uc2Own EpilogueStageOwn FrameSavedOwn
  sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 440 448 (leBytes64 w1b8) (leBytes64 w1c0) rfl (by simp))]
  sym_steps 26
  sym_steps 26
  sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 440 448 (leBytes64 L.w50) (leBytes64 L.w1c8) rfl (by simp)).symm]
  sep_rw [Entails.of_eq (regrid_08_20 (rb.sp - 0x10a0#64) L.w38 L.w68 L.w20)]
  sep_rw [Entails.of_eq (regrid_a0_f0 (rb.sp - 0x10a0#64) L.q1a8 L.q188 L.q168 L.q178 L.q198)]
  -- Step 1ff4..2008: dealloc mac (capMac in x20, ptrMac in x26)
  let plSub := shiftAtomPl pl statesRecvAtom.id ct1SampledSomeAckTailSubAtom.id 0x1f24
  let postGoal := fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
    (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
      (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail
      (statesRecvPhysNeed deps contracts (.ct1Sampled s))
      (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
      (statesRecvStackNeed deps contracts)).post rb rb'
  let fRest :=
    StatesRecvArmBase.SavedRegsOwn rb ∗ ptsToUninit outPtr 960 ∗
    ptsToUninit (rb.sp - 0x10a0#64) 8 ∗ JoinStackReadOwn (rb.sp - 0x10a0#64) L ∗
    EpilogueStageOwn (rb.sp - 0x10a0#64) L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 b390 ∗
    ptsTo ((rb.sp - 0x10a0#64) + 0x3a0#64) .full L.b200 ∗
    ptsTo ((rb.sp - 0x10a0#64) + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
    ptsToU64 ((rb.sp - 0x10a0#64) + 0x538#64) .full L.w398 ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 1344#64) 464 ∗
    DoneEnc2Uc2Own (rb.sp - 0x10a0#64) L ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 2264#64) 440 ∗
    PolyDecoderOwn m.Block ((rb.sp - 0x10a0#64) + 0xa90#64) .full d1 ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 3104#64) 64 ∗
    ptsTo ((rb.sp - 0x10a0#64) + 3168#64) .full L.b1e8 ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 3184#64) 912 ∗
    ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
    PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
    ptsToUninit (selfPtr + 0x190#64) 0x210 ∗
    Henc2 ∗ Huc2 ∗ MessageOwn msgPtr dqMsg msg ∗ LogFilterOff pl dqLog logVal
  suffices h2008 : ∀ r1 : MachineRegs,
      r1.sp = rb.sp - 0x10a0#64 → r1.x19 = outPtr → r1.x21 = L.w08 → r1.x22 = L.w80 →
      r1.x24 = capCt2 → r1.x25 = selfPtr → r1.x27 = L.w1f8 → r1.x28 = L.w1d8 →
      Reaches onExit (plSub.atomAddr ct1SampledSomeAckTailSubAtom.id + 0xe4#64)
        ((CodeAtomLoaded ct1SampledSomeAckTailSubAtom plSub ∗ ctx) ∗ regsOwn r1 ∗
         StackBelow (rb.sp - 0x10a0#64) (statesRecvStackNeed deps contracts - 0x10a0) ∗
         DropVecSlot m.Block capCt2 L.w1f8 ∗ m.Heap pa sa ∗ fRest) postGoal by
    by_cases hc1 : capMac = 0#64
    · subst hc1
      have hd : DropVecSlot m.Block 0#64 ptrMac = Carbon.emp := rfl; rw [hd]
      sym_steps 1
      exact Reaches.mono_pre
        (by dsimp only [plSub, fRest]; unfold JoinStackReadOwn EpilogueStageOwn DoneEnc2Uc2Own Carbon.ptsToU64
            sep_frame; try exact Entails.rfl)
        (h2008 _ rfl rfl rfl rfl rfl rfl rfl rfl)
    · simp only [DropVecSlot, hc1, ↓reduceIte]
      refine reaches_pure_focus (φ := ptrMac ≠ 0#64) (fun _ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      have hbeq1 : (capMac == 0#64) = false := beq_false_of_ne hc1
      sym_steps 4
      sym_call (liftSym (deps.dealloc_no_refund_ok ptrMac capMac.toNat pa sa))
      exact Reaches.mono_pre
        (by dsimp only [plSub, fRest]; unfold DropVecSlot JoinStackReadOwn EpilogueStageOwn DoneEnc2Uc2Own Carbon.ptsToU64
            sep_frame; try exact Entails.rfl)
        (h2008 _ rfl rfl rfl rfl rfl rfl rfl rfl)
  intro r1 hr1_sp hr1_19 hr1_21 hr1_22 hr1_24 hr1_25 hr1_27 hr1_28
  have hr1 : r1 = { r1 with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x21 := L.w08, x22 := L.w80,
      x24 := capCt2, x25 := selfPtr, x27 := L.w1f8, x28 := L.w1d8 } := by
    cases r1; dsimp only at hr1_sp hr1_19 hr1_21 hr1_22 hr1_24 hr1_25 hr1_27 hr1_28 ⊢
    subst hr1_sp; subst hr1_19; subst hr1_21; subst hr1_22; subst hr1_24; subst hr1_25; subst hr1_27; subst hr1_28; rfl
  rw [hr1]; dsimp only [plSub]
  suffices h201c : ∀ r2 : MachineRegs,
      r2.sp = rb.sp - 0x10a0#64 → r2.x19 = outPtr → r2.x21 = L.w08 → r2.x22 = L.w80 →
      r2.x25 = selfPtr → r2.x27 = L.w1f8 → r2.x28 = L.w1d8 →
      Reaches onExit (plSub.atomAddr ct1SampledSomeAckTailSubAtom.id + 0xf8#64)
        ((CodeAtomLoaded ct1SampledSomeAckTailSubAtom plSub ∗ ctx) ∗ regsOwn r2 ∗
         StackBelow (rb.sp - 0x10a0#64) (statesRecvStackNeed deps contracts - 0x10a0) ∗
         m.Heap pa sa ∗ fRest) postGoal by
    by_cases hc2 : capCt2 = 0#64
    · subst hc2
      have hd : DropVecSlot m.Block 0#64 L.w1f8 = Carbon.emp := rfl; rw [hd]
      sym_steps 1
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (h201c _ rfl rfl rfl rfl rfl rfl rfl)
    · simp only [DropVecSlot, hc2, ↓reduceIte]
      refine reaches_pure_focus (φ := L.w1f8 ≠ 0#64) (fun _ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      have hbeq2 : (capCt2 == 0#64) = false := beq_false_of_ne hc2
      sym_steps 4
      sym_call (liftSym (deps.dealloc_no_refund_ok L.w1f8 capCt2.toNat pa sa))
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (h201c _ rfl rfl rfl rfl rfl rfl rfl)
  intro r2 hr2_sp hr2_19 hr2_21 hr2_22 hr2_25 hr2_27 hr2_28
  have hr2 : r2 = { r2 with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x21 := L.w08, x22 := L.w80,
      x25 := selfPtr, x27 := L.w1f8, x28 := L.w1d8 } := by
    cases r2; dsimp only at hr2_sp hr2_19 hr2_21 hr2_22 hr2_25 hr2_27 hr2_28 ⊢
    subst hr2_sp; subst hr2_19; subst hr2_21; subst hr2_22; subst hr2_25; subst hr2_27; subst hr2_28; rfl
  rw [hr2]; dsimp only [plSub, fRest]
  refine reaches_prep_polyEncBody selfPtr s.sending_ct1 ?_
  -- Step 201c..2020: drop PolyEncBodyOwn at selfPtr + 8
  suffices h2024 : ∀ (r3 : MachineRegs) (pa1 : Nat),
      r3.sp = rb.sp - 0x10a0#64 → r3.x19 = outPtr → r3.x21 = L.w08 → r3.x22 = L.w80 →
      r3.x27 = L.w1f8 → r3.x28 = L.w1d8 → pa ≤ pa1 →
      Reaches onExit (plSub.atomAddr ct1SampledSomeAckTailSubAtom.id + 0x100#64)
        ((CodeAtomLoaded ct1SampledSomeAckTailSubAtom plSub ∗ ctx) ∗ regsOwn r3 ∗
         StackBelow (rb.sp - 0x10a0#64) (statesRecvStackNeed deps contracts - 0x10a0) ∗
         StatesRecvArmBase.SavedRegsOwn rb ∗ ptsToUninit outPtr 960 ∗
         ptsToUninit (rb.sp - 0x10a0#64) 8 ∗ JoinStackReadOwn (rb.sp - 0x10a0#64) L ∗
         EpilogueStageOwn (rb.sp - 0x10a0#64) L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 b390 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 0x3a0#64) .full L.b200 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 0x538#64) .full L.w398 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 1344#64) 464 ∗
         DoneEnc2Uc2Own (rb.sp - 0x10a0#64) L ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 2264#64) 440 ∗
         PolyDecoderOwn m.Block ((rb.sp - 0x10a0#64) + 0xa90#64) .full d1 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 3104#64) 64 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 3168#64) .full L.b1e8 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 3184#64) 912 ∗
         ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
         ptsToUninit (selfPtr + 8#64) 0x180 ∗ ptsToUninit (selfPtr + 392#64) 8 ∗
         ptsToUninit (selfPtr + 0x190#64) 0x210 ∗
         Henc2 ∗ Huc2 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 sa ∗ LogFilterOff pl dqLog logVal)
        postGoal by
    cases hs_enc : s.sending_ct1.s with
    | points pts =>
      dsimp only
      refine reaches_pure_focus (φ := pts.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
      intro hpts16; sym_steps 1
      sym_call (liftAtom (deps.drop_poly16_pts_ok (selfPtr + 8#64) pts pa sa hpts16) (by decide))
      refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
      refine reaches_pure_focus (φ := pa ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
      exact Reaches.mono_pre (by dsimp only [plSub]; sep_frame; try exact Entails.rfl) (h2024 _ pa1 rfl rfl rfl rfl rfl rfl hpa1)
    | polys polys =>
      dsimp only
      refine reaches_pure_focus (φ := polys.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
      intro hpolys16; sym_steps 1
      sym_call (liftAtom (deps.drop_poly16_polys_ok (selfPtr + 8#64) polys pa sa hpolys16) (by decide))
      refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
      refine reaches_pure_focus (φ := pa ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
      exact Reaches.mono_pre (by dsimp only [plSub]; sep_frame; try exact Entails.rfl) (h2024 _ pa1 rfl rfl rfl rfl rfl rfl hpa1)
  intro r3 pa1 hr3_sp hr3_19 hr3_21 hr3_22 hr3_27 hr3_28 hpa1
  have hr3 : r3 = { r3 with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x21 := L.w08, x22 := L.w80,
      x27 := L.w1f8, x28 := L.w1d8 } := by
    cases r3; dsimp only at hr3_sp hr3_19 hr3_21 hr3_22 hr3_27 hr3_28 ⊢
    subst hr3_sp; subst hr3_19; subst hr3_21; subst hr3_22; subst hr3_27; subst hr3_28; rfl
  rw [hr3]; dsimp only [plSub, postGoal]
  sym_steps 3
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledSomeAckTailSubAtom.id 0x1f24).atomAddr
      ct1SampledSomeAckTailSubAtom.id + 0x740#64 = pl.atomAddr statesRecvAtom.id + 0x2664#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  let spF := rb.sp - 0x10a0#64
  have hself_rec : (ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
      ptsToUninit (selfPtr + 8#64) 0x180 ∗ ptsToUninit (selfPtr + 392#64) 8 ∗
      ptsToUninit (selfPtr + 0x190#64) 0x210) ⊢ |==> ptsToUninit selfPtr 0x3a0 := by
    have u1 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 392) (n1 := 0x180) (n2 := 8) (n := 392)
      (bupd_intro _) (bupd_intro _)
    have u2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 400) (n1 := 392) (n2 := 528) (n := 920)
      u1 (bupd_intro _)
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0)
        (bupd_uninit_u64 selfPtr (polyEncTagWord s.sending_ct1)) u2)
  have h540_rec : (ptsToUninit (spF + 1344#64) 464 ∗ DoneEnc2Uc2Own spF L ∗
      ptsToUninit (spF + 2264#64) 440) ⊢ |==> ptsToUninit (spF + 0x540#64) 1360 := by
    rw [← h456_chunks]
    have s1 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2264) (n1 := 456) (n2 := 440) (n := 896)
      (bupd_uninit_ptsTo (spF + 1808#64) (bsEnc2 ++ bsUc2) (by simp [hEnc2, hUc2])) (bupd_intro _)
    exact bupd_uninit_join_off spF (o1 := 1344) (o2 := 1808) (n1 := 464) (n2 := 896) (n := 1360)
      (bupd_intro _) s1
  refine reaches_bupd_focus hself_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus h540_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledSomeAckTailSubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledSomeAckTailSubAtom.id 0x1f24) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  refine Reaches.mono_pre
    (by unfold FrameSavedOwn Carbon.ptsToU64; dsimp only [spF]; sep_cancel)
    (ct1Sampled_drop_d1_to_join deps contracts .ct2Sampled
      rb rCur outPtr dqLog logVal d1 L b1d0 b1e0 w200 b210 b390 pa1 sa
      (rest := Henc2 ∗ Huc2 ∗ ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg)
      hsp16 hsp_bnd hout_al hout_bnd h1e8 h200 hb1d0 hb1e0 hb210 hb390 hcode hpl
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (fun pa2 fullBs hpa2 hfull hpref => ?_))
  dsimp only [JoinMode.outTag, JoinMode.payloadBytes] at hpref
  rw [htake456] at hpref
  have hst : (ptsTo outPtr .full fullBs ∗ (Henc2 ∗ Huc2)) ⊢
      StatesOwn m.Block outPtr .full (.ct2Sampled { uc := uc2, sending_ct2 := enc2 }) := by
    refine pack_tagged_statesOwn m.Block outPtr 12#64 456
      (.ct2Sampled { uc := uc2, sending_ct2 := enc2 }) fullBs (bsEnc2 ++ bsUc2) (Henc2 ∗ Huc2)
      hfull (by decide) (by simp [hEnc2, hUc2]) hpref ?_
    rw [← ptsTo_merge_off outPtr 8 408 bsEnc2 bsUc2 (by simp [hEnc2]) (by simp [hEnc2, hUc2])]
    have he := hrecEnc2 (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 400) (by omega))
    have hu := hrecUc2 (outPtr + 408#64) (add_ofNat_bound (n1 := 408) (n2 := 56) (by omega))
    unfold StatesOwn ChunkedCt2SampledOwn; dsimp only
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ (fullBs.drop 464))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hfull]⟩ ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToU64 outPtr .full 12#64 ∗
        ((ptsTo (outPtr + 8#64) .full bsEnc2 ∗ Henc2) ∗
         (ptsTo (outPtr + 408#64) .full bsUc2 ∗ Huc2)) ∗
        ptsTo (outPtr + 464#64) .full (fullBs.drop 464)) ?_
    exact sepConj_mono Entails.rfl
      (sepConj_mono
        (pure_sepConj_intro_left (add_ofNat_bound (n1 := 8) (n2 := 0x1c8) (by omega))
          (sepConj_mono he hu))
        Entails.rfl)
  rw [hrecv_eq]; unfold StatesRecvResultOwn; dsimp only
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ pa2)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨by omega, hsa⟩ ?_
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo outPtr .full fullBs ∗ (Henc2 ∗ Huc2)) ∗
      (OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
       ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap pa2 sa ∗ LogFilterOff pl dqLog logVal)) ?_
  exact Entails.trans (sepConj_mono hst Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSome
