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

/-!
# SPQR v1.6.0 `States::recv` Arm `.ct1Sampled` Incomplete-Decode Branch (`StatesRecvArmCt1SampledNone`)

ARM64 separation-logic proof for `0x2174..0x2288 -> 0x278c` (`decoded_message == None`, dispatching
`ack = false` to `0x2678` and proving `ack = true` -> `.ct1Acknowledged`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNone

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsToUninit_add sepConj_assoc sepConj_mono
  sepExists_intro pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder MlKem Message States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (PolyDecoderOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound relocatable_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt1SentOwn StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement LogFilterOff dropGluePoly16Atom
  relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 leBytes64_length leBytes128_length
  leBytes64_word64_exact leBytes128_word128_exact ptsTo_merge_off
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
  regrid_a0_f0 reaches_drop_subAtom reaches_bind_regs
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin (
  JoinMode ct1Sampled_join_reaches
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck (
  u_split_off b200_split_16_8_24 merge_b200_sp ct1Sampled_none_noack_reaches
)

/-! ## 1. Sub-Atom Window (`0x2174..0x228c`) & `ack = true` Layout Helpers -/

@[expose] def ct1SampledNoneAckSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2174 }
    align := 4
    bytes := [
      0x3a#8, 0x28#8, 0x00#8, 0x36#8, 0xe1#8, 0xa7#8, 0xc2#8, 0x3d#8, 0xe0#8, 0xab#8, 0xc2#8, 0x3d#8, 0x20#8, 0x23#8, 0x00#8, 0x91#8,
      0xe2#8, 0xb7#8, 0xc2#8, 0x3d#8, 0xe9#8, 0xf7#8, 0x45#8, 0xf9#8, 0xeb#8, 0xeb#8, 0x45#8, 0xf9#8, 0xe0#8, 0x07#8, 0x02#8, 0xad#8,
      0xe0#8, 0xaf#8, 0xc2#8, 0x3d#8, 0xe1#8, 0xb3#8, 0xc2#8, 0x3d#8, 0xe9#8, 0x13#8, 0x00#8, 0xf9#8, 0xe8#8, 0xef#8, 0x45#8, 0xf9#8,
      0xea#8, 0xf3#8, 0x45#8, 0xf9#8, 0xe0#8, 0x0f#8, 0x80#8, 0x3d#8, 0xe0#8, 0xbb#8, 0xc2#8, 0x3d#8, 0xfb#8, 0x03#8, 0x46#8, 0xf9#8,
      0xe8#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe8#8, 0x43#8, 0x2a#8, 0x91#8, 0x3a#8, 0x07#8, 0x41#8, 0xf9#8, 0x08#8, 0xe1#8, 0x05#8, 0x91#8,
      0xe0#8, 0x0b#8, 0x0c#8, 0xad#8, 0xe2#8, 0xbf#8, 0xc2#8, 0x3d#8, 0xe0#8, 0xc3#8, 0xc2#8, 0x3d#8, 0x38#8, 0x27#8, 0x59#8, 0xa9#8,
      0xe0#8, 0x0b#8, 0x0b#8, 0xad#8, 0xe2#8, 0xcb#8, 0xc2#8, 0x3d#8, 0xe0#8, 0xc7#8, 0xc2#8, 0x3d#8, 0xeb#8, 0x27#8, 0x1c#8, 0xa9#8,
      0x2b#8, 0x27#8, 0x5a#8, 0xa9#8, 0xe0#8, 0x0b#8, 0x0a#8, 0xad#8, 0xe0#8, 0xd3#8, 0xc2#8, 0x3d#8, 0x22#8, 0x7b#8, 0xc0#8, 0x3d#8,
      0xe0#8, 0x4f#8, 0x80#8, 0x3d#8, 0xe0#8, 0xcf#8, 0xc2#8, 0x3d#8, 0xe9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x29#8, 0xef#8, 0x40#8, 0xf9#8,
      0xe1#8, 0x83#8, 0x08#8, 0xad#8, 0xe1#8, 0xdb#8, 0xc2#8, 0x3d#8, 0xe0#8, 0xd7#8, 0xc2#8, 0x3d#8, 0xeb#8, 0x17#8, 0x00#8, 0xf9#8,
      0x2b#8, 0xe3#8, 0x40#8, 0xf9#8, 0xe0#8, 0x87#8, 0x07#8, 0xad#8, 0xe1#8, 0xe3#8, 0xc2#8, 0x3d#8, 0xe0#8, 0xdf#8, 0xc2#8, 0x3d#8,
      0xe9#8, 0xdf#8, 0x00#8, 0xf9#8, 0x29#8, 0xfb#8, 0x40#8, 0xf9#8, 0xe0#8, 0x07#8, 0x06#8, 0xad#8, 0xe0#8, 0xeb#8, 0xc2#8, 0x3d#8,
      0xe1#8, 0xe7#8, 0xc2#8, 0x3d#8, 0xeb#8, 0xa7#8, 0x00#8, 0xa9#8, 0xe0#8, 0x3b#8, 0x80#8, 0x3d#8, 0xe0#8, 0xf3#8, 0xc2#8, 0x3d#8,
      0xe0#8, 0x6b#8, 0x80#8, 0x3d#8, 0xe0#8, 0xef#8, 0xc2#8, 0x3d#8, 0xe0#8, 0x07#8, 0x05#8, 0xad#8, 0x21#8, 0x6f#8, 0xc0#8, 0x3d#8,
      0x80#8, 0x33#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8, 0xe0#8, 0xff#8, 0xc2#8, 0x3d#8, 0x01#8, 0x01#8, 0xc0#8, 0x3d#8,
      0xe8#8, 0x0f#8, 0x46#8, 0xf9#8, 0xe0#8, 0x1b#8, 0x83#8, 0x3d#8, 0x80#8, 0x3f#8, 0xc0#8, 0x3d#8, 0xfc#8, 0x03#8, 0x0a#8, 0xaa#8,
      0xe1#8, 0xeb#8, 0x80#8, 0x3d#8, 0xe0#8, 0x0b#8, 0x03#8, 0xad#8, 0xe8#8, 0xdb#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x55#8, 0x00#8, 0x80#8, 0x52#8, 0x41#8, 0x01#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x10c, kind := .call26, target := .atom dropGluePoly16Atom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct1SampledNoneAckSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledNoneAckSubAtom 0x2174 = true := by decide

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem pair64_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

private def AckUc128Own (selfPtr : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (selfPtr + 400#64) .full (leBytes64 L.w08 ++ leBytes64 L.w10) ∗
  ptsTo (selfPtr + 416#64) .full (leBytes64 L.w18 ++ leBytes64 L.w20) ∗
  ptsTo (selfPtr + 432#64) .full (leBytes128 L.q28) ∗
  ptsTo (selfPtr + 448#64) .full (leBytes64 L.w38) ∗
  ptsTo ((selfPtr + 264#64) + 192#64) .full (leBytes128 L.q40) ∗
  ptsTo (selfPtr + 472#64) .full (leBytes64 L.w50) ∗
  ptsTo (selfPtr + 480#64) .full (leBytes128 L.q58) ∗
  ptsTo (selfPtr + 496#64) .full (leBytes64 L.w68) ∗
  ptsTo ((selfPtr + 264#64) + 240#64) .full (leBytes128 L.q70) ∗
  ptsTo (selfPtr + 520#64) .full (leBytes64 L.w80)

private def AckD1400Own (spF : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (spF + 2704#64) .full (leBytes128 L.q88) ∗ ptsTo (spF + 2720#64) .full (leBytes128 L.q98) ∗
  ptsTo (spF + 2736#64) .full (leBytes128 L.qa8) ∗ ptsTo (spF + 2752#64) .full (leBytes128 L.qb8) ∗
  ptsTo (spF + 2768#64) .full (leBytes128 L.qc8) ∗ ptsTo (spF + 2784#64) .full (leBytes128 L.qd8) ∗
  ptsTo (spF + 2800#64) .full (leBytes128 L.qe8) ∗ ptsTo (spF + 2816#64) .full (leBytes128 L.qf8) ∗
  ptsTo (spF + 2832#64) .full (leBytes128 L.q108) ∗ ptsTo (spF + 2848#64) .full (leBytes128 L.q118) ∗
  ptsTo (spF + 2864#64) .full (leBytes128 L.q128) ∗ ptsTo (spF + 2880#64) .full (leBytes128 L.q138) ∗
  ptsTo (spF + 2896#64) .full (leBytes128 L.q148) ∗ ptsTo (spF + 2912#64) .full (leBytes128 L.q158) ∗
  ptsTo (spF + 2928#64) .full (leBytes128 L.q168) ∗ ptsTo (spF + 2944#64) .full (leBytes128 L.q178) ∗
  ptsTo (spF + 2960#64) .full (leBytes128 L.q188) ∗ ptsTo (spF + 2976#64) .full (leBytes128 L.q198) ∗
  ptsTo (spF + 2992#64) .full (leBytes128 L.q1a8) ∗ ptsTo (spF + 3008#64) .full (leBytes128 L.q1b8) ∗
  ptsToU64 (spF + 3024#64) .full L.w1c8 ∗ ptsToU64 (spF + 3032#64) .full L.w1d0 ∗
  ptsToU64 (spF + 3040#64) .full L.w1d8 ∗ ptsToU64 (spF + 3048#64) .full L.w1e0 ∗
  ptsTo (spF + 3056#64) .full L.b1e8 ∗ ptsToU64 (spF + 3072#64) .full L.w1f8 ∗
  ptsTo ((spF + 2704#64) + 376#64) .full (L.b200.take 16) ∗
  ptsToU64 (spF + 3096#64) .full (word64OfBytesLE ((L.b200.drop 16).take 8) 0)

private theorem ack_split_layout (selfPtr spF : BitVec 64) (L : Ct1TailLayout)
    (bsUc bsD1 rem392 : List (BitVec 8))
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376)
    (hUc : bsUc.length = 128) (hD1 : bsD1.length = 400) (_hrem : rem392.length = 392)
    (heq : (bsUc ++ bsD1) ++ rem392 = L.toBytes) :
    ptsTo (selfPtr + 400#64) .full bsUc = AckUc128Own selfPtr L ∧
    ptsTo (spF + 2704#64) .full bsD1 = AckD1400Own spF L ∧
    ptsTo (spF + 952#64) .full rem392 =
      (ptsTo (spF + 952#64) .full (L.b200.drop 24) ∗
       ptsTo (spF + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
       ptsToU64 (spF + 0x538#64) .full L.w398) ∧
    L.toBytes.take 528 = bsUc ++ bsD1 := by
  have hb200_sp := b200_split_16_8_24 L.b200
  let p128 :=
    (leBytes64 L.w08 ++ leBytes64 L.w10) ++
    ((leBytes64 L.w18 ++ leBytes64 L.w20) ++
    (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++
    (leBytes64 L.w50 ++ (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++
    leBytes64 L.w80))))))))
  let m400 :=
    leBytes128 L.q88 ++ (leBytes128 L.q98 ++ (leBytes128 L.qa8 ++ (leBytes128 L.qb8 ++
    (leBytes128 L.qc8 ++ (leBytes128 L.qd8 ++ (leBytes128 L.qe8 ++ (leBytes128 L.qf8 ++
    (leBytes128 L.q108 ++ (leBytes128 L.q118 ++ (leBytes128 L.q128 ++ (leBytes128 L.q138 ++
    (leBytes128 L.q148 ++ (leBytes128 L.q158 ++ (leBytes128 L.q168 ++ (leBytes128 L.q178 ++
    (leBytes128 L.q188 ++ (leBytes128 L.q198 ++ (leBytes128 L.q1a8 ++ (leBytes128 L.q1b8 ++
    (leBytes64 L.w1c8 ++ (leBytes64 L.w1d0 ++ (leBytes64 L.w1d8 ++ (leBytes64 L.w1e0 ++
    (L.b1e8 ++ (leBytes64 L.w1f8 ++ (L.b200.take 16 ++ (L.b200.drop 16).take 8))))))))))))))))))))))))))
  let s392 := L.b200.drop 24 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)
  have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
  have hd8 : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
  have hd24 : (L.b200.drop 24).length = 352 := by simp [h200]
  have hp128_len : p128.length = 128 := by
    dsimp only [p128]; simp only [List.length_append, leBytes64_length, leBytes128_length, Nat.reduceAdd]
  have hm400_len : m400.length = 400 := by
    dsimp only [m400]
    simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, ht16, hd8, Nat.reduceAdd]
  have hto : L.toBytes = (p128 ++ m400) ++ s392 := by
    unfold Ct1TailLayout.toBytes; rw [hb200_sp]; dsimp only [p128, m400, s392]
    simp only [List.append_assoc]
  have h528 : L.toBytes.take 528 = bsUc ++ bsD1 := by
    rw [← heq, List.take_append_of_le_length (by simp [hUc, hD1]),
        List.take_of_length_le (by simp [hUc, hD1])]
  rw [hto] at heq
  have h528_pm : bsUc ++ bsD1 = p128 ++ m400 := by
    have ht := congrArg (List.take 528) heq
    rwa [List.take_append_of_le_length (by simp [hUc, hD1]), List.take_of_length_le (by simp [hUc, hD1]),
         List.take_append_of_le_length (by simp [hp128_len, hm400_len]),
         List.take_of_length_le (by simp [hp128_len, hm400_len])] at ht
  have hbsUc : bsUc = p128 := by
    have ht := congrArg (List.take 128) h528_pm
    rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
         List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
  have hbsD1 : bsD1 = m400 := List.append_cancel_left (hbsUc ▸ h528_pm)
  have hrem_eq : rem392 = s392 := List.append_cancel_left (h528_pm ▸ heq)
  refine ⟨?_, ?_, ?_, h528⟩
  · rw [hbsUc]; unfold AckUc128Own
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rcases merge_r (base := selfPtr) (o1 := 504) (o2 := 520) (leBytes128_length L.q70) (leBytes64_length L.w80) with ⟨u1, lu1⟩
    rcases merge_r (base := selfPtr) (o1 := 496) (o2 := 504) (leBytes64_length L.w68) lu1 with ⟨u2, lu2⟩
    rcases merge_r (base := selfPtr) (o1 := 480) (o2 := 496) (leBytes128_length L.q58) lu2 with ⟨u3, lu3⟩
    rcases merge_r (base := selfPtr) (o1 := 472) (o2 := 480) (leBytes64_length L.w50) lu3 with ⟨u4, lu4⟩
    rcases merge_r (base := selfPtr) (o1 := 456) (o2 := 472) (leBytes128_length L.q40) lu4 with ⟨u5, lu5⟩
    rcases merge_r (base := selfPtr) (o1 := 448) (o2 := 456) (leBytes64_length L.w38) lu5 with ⟨u6, lu6⟩
    rcases merge_r (base := selfPtr) (o1 := 432) (o2 := 448) (leBytes128_length L.q28) lu6 with ⟨u7, lu7⟩
    rcases merge_r (base := selfPtr) (o1 := 416) (o2 := 432) (pair64_len L.w18 L.w20) lu7 with ⟨u8, lu8⟩
    rcases merge_r (base := selfPtr) (o1 := 400) (o2 := 416) (pair64_len L.w08 L.w10) lu8 with ⟨u9, _⟩
    rw [u1, u2, u3, u4, u5, u6, u7, u8, u9]
  · rw [hbsD1]; unfold AckD1400Own Carbon.ptsToU64
    rw [leBytes64_word64_exact hd8]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rcases merge_r (base := spF) (o1 := 3080) (o2 := 3096) ht16 hd8 with ⟨d1, ld1⟩
    rcases merge_r (base := spF) (o1 := 3072) (o2 := 3080) (leBytes64_length L.w1f8) ld1 with ⟨d2, ld2⟩
    rcases merge_r (base := spF) (o1 := 3056) (o2 := 3072) h1e8 ld2 with ⟨d3, ld3⟩
    rcases merge_r (base := spF) (o1 := 3048) (o2 := 3056) (leBytes64_length L.w1e0) ld3 with ⟨d4, ld4⟩
    rcases merge_r (base := spF) (o1 := 3040) (o2 := 3048) (leBytes64_length L.w1d8) ld4 with ⟨d5, ld5⟩
    rcases merge_r (base := spF) (o1 := 3032) (o2 := 3040) (leBytes64_length L.w1d0) ld5 with ⟨d6, ld6⟩
    rcases merge_r (base := spF) (o1 := 3024) (o2 := 3032) (leBytes64_length L.w1c8) ld6 with ⟨d7, ld7⟩
    rcases merge_r (base := spF) (o1 := 3008) (o2 := 3024) (leBytes128_length L.q1b8) ld7 with ⟨d8, ld8⟩
    rcases merge_r (base := spF) (o1 := 2992) (o2 := 3008) (leBytes128_length L.q1a8) ld8 with ⟨d9, ld9⟩
    rcases merge_r (base := spF) (o1 := 2976) (o2 := 2992) (leBytes128_length L.q198) ld9 with ⟨d10, ld10⟩
    rcases merge_r (base := spF) (o1 := 2960) (o2 := 2976) (leBytes128_length L.q188) ld10 with ⟨d11, ld11⟩
    rcases merge_r (base := spF) (o1 := 2944) (o2 := 2960) (leBytes128_length L.q178) ld11 with ⟨d12, ld12⟩
    rcases merge_r (base := spF) (o1 := 2928) (o2 := 2944) (leBytes128_length L.q168) ld12 with ⟨d13, ld13⟩
    rcases merge_r (base := spF) (o1 := 2912) (o2 := 2928) (leBytes128_length L.q158) ld13 with ⟨d14, ld14⟩
    rcases merge_r (base := spF) (o1 := 2896) (o2 := 2912) (leBytes128_length L.q148) ld14 with ⟨d15, ld15⟩
    rcases merge_r (base := spF) (o1 := 2880) (o2 := 2896) (leBytes128_length L.q138) ld15 with ⟨d16, ld16⟩
    rcases merge_r (base := spF) (o1 := 2864) (o2 := 2880) (leBytes128_length L.q128) ld16 with ⟨d17, ld17⟩
    rcases merge_r (base := spF) (o1 := 2848) (o2 := 2864) (leBytes128_length L.q118) ld17 with ⟨d18, ld18⟩
    rcases merge_r (base := spF) (o1 := 2832) (o2 := 2848) (leBytes128_length L.q108) ld18 with ⟨d19, ld19⟩
    rcases merge_r (base := spF) (o1 := 2816) (o2 := 2832) (leBytes128_length L.qf8) ld19 with ⟨d20, ld20⟩
    rcases merge_r (base := spF) (o1 := 2800) (o2 := 2816) (leBytes128_length L.qe8) ld20 with ⟨d21, ld21⟩
    rcases merge_r (base := spF) (o1 := 2784) (o2 := 2800) (leBytes128_length L.qd8) ld21 with ⟨d22, ld22⟩
    rcases merge_r (base := spF) (o1 := 2768) (o2 := 2784) (leBytes128_length L.qc8) ld22 with ⟨d23, ld23⟩
    rcases merge_r (base := spF) (o1 := 2752) (o2 := 2768) (leBytes128_length L.qb8) ld23 with ⟨d24, ld24⟩
    rcases merge_r (base := spF) (o1 := 2736) (o2 := 2752) (leBytes128_length L.qa8) ld24 with ⟨d25, ld25⟩
    rcases merge_r (base := spF) (o1 := 2720) (o2 := 2736) (leBytes128_length L.q98) ld25 with ⟨d26, ld26⟩
    rcases merge_r (base := spF) (o1 := 2704) (o2 := 2720) (leBytes128_length L.q88) ld26 with ⟨d27, _⟩
    rw [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
        d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27]
  · rw [hrem_eq]; dsimp only [s392]; unfold Carbon.ptsToU64
    rcases merge_r (base := spF) (o1 := 0x518) (o2 := 0x538) (pair128_len L.q378a L.q378b) (leBytes64_length L.w398) with ⟨r1, lr1⟩
    rcases merge_r (base := spF) (o1 := 952) (o2 := 0x518) hd24 lr1 with ⟨r2, _⟩
    rw [r1, r2]

private def AckLowUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 16 ∗ ptsToUninit (spF + 24#64) 8 ∗
  ptsToUninit (spF + 32#64) 8 ∗ ptsToUninit (spF + 40#64) 8 ∗ ptsToUninit (spF + 48#64) 16 ∗
  ptsToUninit (spF + 64#64) 32 ∗ ptsToUninit (spF + 96#64) 32 ∗ ptsToUninit (spF + 128#64) 32 ∗
  ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 192#64) 32 ∗ ptsToUninit (spF + 224#64) 16 ∗
  ptsToUninit (spF + 240#64) 32 ∗ ptsToUninit (spF + 272#64) 32 ∗ ptsToUninit (spF + 304#64) 16 ∗
  ptsToUninit (spF + 320#64) 32 ∗ ptsToUninit (spF + 352#64) 32 ∗ ptsToUninit (spF + 384#64) 32 ∗
  ptsToUninit (spF + 416#64) 16

private theorem ackLowUninit_eq (spF : BitVec 64) :
    ptsToUninit spF 0x1b0 = AckLowUninit spF := by
  unfold AckLowUninit
  rw [show (0x1b0 : Nat) = 8 + 424 from rfl, ptsToUninit_add (by decide)]
  rw [u_split_off spF (o1 := 8) (o2 := 24) (n1 := 16) (n2 := 408), u_split_off spF (o1 := 24) (o2 := 32) (n1 := 8) (n2 := 400),
      u_split_off spF (o1 := 32) (o2 := 40) (n1 := 8) (n2 := 392), u_split_off spF (o1 := 40) (o2 := 48) (n1 := 8) (n2 := 384),
      u_split_off spF (o1 := 48) (o2 := 64) (n1 := 16) (n2 := 368), u_split_off spF (o1 := 64) (o2 := 96) (n1 := 32) (n2 := 336),
      u_split_off spF (o1 := 96) (o2 := 128) (n1 := 32) (n2 := 304), u_split_off spF (o1 := 128) (o2 := 160) (n1 := 32) (n2 := 272),
      u_split_off spF (o1 := 160) (o2 := 192) (n1 := 32) (n2 := 240), u_split_off spF (o1 := 192) (o2 := 224) (n1 := 32) (n2 := 208),
      u_split_off spF (o1 := 224) (o2 := 240) (n1 := 16) (n2 := 192), u_split_off spF (o1 := 240) (o2 := 272) (n1 := 32) (n2 := 160),
      u_split_off spF (o1 := 272) (o2 := 304) (n1 := 32) (n2 := 128), u_split_off spF (o1 := 304) (o2 := 320) (n1 := 16) (n2 := 112),
      u_split_off spF (o1 := 320) (o2 := 352) (n1 := 32) (n2 := 80), u_split_off spF (o1 := 352) (o2 := 384) (n1 := 32) (n2 := 48),
      u_split_off spF (o1 := 384) (o2 := 416) (n1 := 32) (n2 := 16)]

/-! ## 2. `0x2174..0x2288 -> 0x278c`: Unified `decoded_message == None` Branch (`ack : Bool`) -/

set_option maxHeartbeats 400000 in
theorem ct1Sampled_none_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ack : Bool) (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (d1 : PolyDecoder)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail pa sa : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx29 : r.x29 = (rb.sp - 0x10a0#64) + 0x1040#64)
    (hx19 : r.x19 = outPtr) (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hx25 : r.x25 = selfPtr) (hx26 : r.x26 = if ack then 1#64 else 0#64)
    (hx28 : r.x28 = selfPtr + 0x108#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ pa)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ sa)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg =
      if ack then
        .ok { key := none, state := .ct1Acknowledged { uc := s.uc, receiving_ek := d1 } }
      else
        .ok { key := none, state := .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := d1 } }) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2174#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0x1b0 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (spF + 0x3a0#64) 0x6f0 ∗
       PolyDecoderOwn m.Block (spF + 0xa90#64) .full d1 ∗
       ptsToUninit (spF + 0xc20#64) 0x3e0 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
       ptsToUninit (selfPtr + 0x210#64) 0x190 ∗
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
  refine reaches_with_subAtom statesRecvAtom ct1SampledNoneAckSubAtom 0x2174 0 hcode rfl
    ct1SampledNoneAckSubAtom_ok fun _ _ liftAtom => ?_
  cases ack with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hx26 hrecv_eq
    have hr : r = { r with x26 := 0#64 } := by
      cases r; dsimp only at hx26 ⊢; subst hx26; rfl
    rw [hr]
    sym_steps 1
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneAckSubAtom.id 0x2174).atomAddr
        ct1SampledNoneAckSubAtom.id + 0x504#64 = pl.atomAddr statesRecvAtom.id + 0x2678#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    refine reaches_drop_subAtom ct1SampledNoneAckSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneAckSubAtom.id 0x2174) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    exact Reaches.mono_pre (by sep_perm)
      (ct1Sampled_none_noack_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg d1 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 physAvail slotsAvail pa sa
        hsp16 hsp_bnd (by rw [hrCur]; exact hrsp) (by rw [hrCur]; exact hx29)
        (by rw [hrCur]; exact hx19) (by rw [hrCur]; exact hx21)
        (by rw [hrCur]; exact hx25) (by rw [hrCur]; exact hx28)
        hout_al hout_bnd hself_bnd hb1d0 hb1e0 hb210 hb390 hpa hsa hcode hpl hrecv_eq)
  | true =>
    simp only [↓reduceIte] at hx26 hrecv_eq
    have hv10c : (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneAckSubAtom.id 0x2174).veneerAt
        ct1SampledNoneAckSubAtom.id 0x10c = none :=
      shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2280 (by decide))
    have hdp_sn : deps.dropPoly16SN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
      unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
      rw [Nat.add_sub_cancel_left]; iterate 4 apply le_max_chain
      exact Nat.le_max_left _ _
    have hp8_bnd : (selfPtr + 8#64).toNat + 0x180 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 0x180) (by omega)
    have h190_bnd : (selfPtr + 0x190#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega)
    have ha90_bnd : ((rb.sp - 0x10a0#64) + 0xa90#64).toNat + 0x190 ≤ 2 ^ 64 :=
      (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xa90) (sz := 0x190) (by decide) (by decide) (by decide) (by decide)).1
    refine reaches_reloc_focus (relocatable_unchunkedCt1SentOwn m.Block s.uc) h190_bnd
      fun bsUc Huc hUc hrecUc => ?_
    refine reaches_reloc_focus (relocatable_polyDecoderOwn m.Block d1) ha90_bnd
      fun bsD1 Hd1 hD1 hrecD1 => ?_
    rw [ackLowUninit_eq (rb.sp - 0x10a0#64)]
    rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3a0) (o2 := 0x3b0) (n1 := 16) (n2 := 1760),
        u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3b0) (o2 := 0x3b8) (n1 := 8) (n2 := 1752),
        u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3b8) (o2 := 0x540) (n1 := 392) (n2 := 1360)]
    rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc20) (o2 := 0xc60) (n1 := 64) (n2 := 928),
        u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc60) (o2 := 0xc70) (n1 := 16) (n2 := 912)]
    refine reaches_mat_uninit_focus ((rb.sp - 0x10a0#64) + 952#64) 392 fun rem392 hrem => ?_
    rcases decompose_tail_920 ((bsUc ++ bsD1) ++ rem392) (by simp [hUc, hD1, hrem]) with
      ⟨L, h1e8, h200, htail_eq⟩
    rcases ack_split_layout selfPtr (rb.sp - 0x10a0#64) L bsUc bsD1 rem392 h1e8 h200 hUc hD1 hrem htail_eq with
      ⟨huc_chunks, hd1_chunks, hrem_chunks, htake528⟩
    rw [show selfPtr + 0x190#64 = selfPtr + 400#64 from rfl, huc_chunks,
        show (rb.sp - 0x10a0#64) + 0xa90#64 = (rb.sp - 0x10a0#64) + 2704#64 from rfl, hd1_chunks, hrem_chunks]
    refine reaches_prep_polyEncBody selfPtr s.sending_ct1 ?_
    have hr : r = { r with
        sp := rb.sp - 0x10a0#64, x19 := outPtr, x25 := selfPtr, x26 := 1#64, x28 := selfPtr + 0x108#64 } := by
      cases r; dsimp only at hrsp hx19 hx25 hx26 hx28 ⊢
      subst hrsp; subst hx19; subst hx25; subst hx26; subst hx28; rfl
    rw [hr]
    unfold AckUc128Own AckD1400Own AckLowUninit EpilogueStageOwn FrameSavedOwn
    sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 448 456 (leBytes64 w1c0) (leBytes64 w1c8) rfl (by simp))]
    have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
    have hd8 : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
    sym_steps 30
    sym_steps 37
    rw [show Carbon.Pure.readSlice (L.b200.take 16) 0 16 = L.b200.take 16 by simp [Carbon.Pure.readSlice]]
    rw [leBytes128_word128_exact h1e8, leBytes128_word128_exact ht16, leBytes64_word64_exact hd8]
    sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 448 456 (leBytes64 L.w1c8) (leBytes64 L.w10) rfl (by simp)).symm]
    sep_rw [Entails.of_eq (merge_b200_sp (rb.sp - 0x10a0#64) L.b200 h200)]
    sep_rw [Entails.of_eq (regrid_a0_f0 (rb.sp - 0x10a0#64) L.q1a8 L.q188 L.q168 L.q178 L.q198)]
    suffices hafter_drop : ∀ (r1 : MachineRegs) (pa1 : Nat),
        r1.sp = rb.sp - 0x10a0#64 → r1.x19 = outPtr → r1.x24 = L.w08 →
        r1.x26 = L.w80 → r1.x27 = L.w1f8 → r1.x28 = L.w1d8 → pa ≤ pa1 →
        let plSub := shiftAtomPl pl statesRecvAtom.id ct1SampledNoneAckSubAtom.id 0x2174
        Reaches onExit (plSub.atomAddr ct1SampledNoneAckSubAtom.id + 0x110#64)
          ((CodeAtomLoaded ct1SampledNoneAckSubAtom plSub ∗ ctx) ∗ regsOwn r1 ∗
           StackBelow (rb.sp - 0x10a0#64) (statesRecvStackNeed deps contracts - 0x10a0) ∗
           StatesRecvArmBase.SavedRegsOwn rb ∗ ptsToUninit outPtr 960 ∗
           ptsToUninit (rb.sp - 0x10a0#64) 8 ∗ JoinStackReadOwn (rb.sp - 0x10a0#64) L ∗
           EpilogueStageOwn (rb.sp - 0x10a0#64) L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 b390 ∗
           ptsTo ((rb.sp - 0x10a0#64) + 0x3a0#64) .full L.b200 ∗
           ptsTo ((rb.sp - 0x10a0#64) + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
           ptsToU64 ((rb.sp - 0x10a0#64) + 0x538#64) .full L.w398 ∗
           ptsToUninit ((rb.sp - 0x10a0#64) + 1344#64) 1360 ∗ AckD1400Own (rb.sp - 0x10a0#64) L ∗
           ptsToUninit ((rb.sp - 0x10a0#64) + 3104#64) 64 ∗
           ptsTo ((rb.sp - 0x10a0#64) + 3168#64) .full L.b1e8 ∗
           ptsToUninit ((rb.sp - 0x10a0#64) + 3184#64) 912 ∗
           ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
           ptsToUninit (selfPtr + 8#64) 0x180 ∗ ptsToUninit (selfPtr + 392#64) 8 ∗
           AckUc128Own selfPtr L ∗ ptsToUninit (selfPtr + 0x210#64) 0x190 ∗
           Huc ∗ Hd1 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 sa ∗ LogFilterOff pl dqLog logVal)
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
            (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
              (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
              physAvail slotsAvail
              (statesRecvPhysNeed deps contracts (.ct1Sampled s))
              (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
              (statesRecvStackNeed deps contracts)).post rb rb') by
      cases hs_enc : s.sending_ct1.s with
      | points pts =>
        dsimp only
        refine reaches_pure_focus (φ := pts.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
        intro hpts16
        sym_call (liftAtom (deps.drop_poly16_pts_ok (selfPtr + 8#64) pts pa sa hpts16) (by decide))
        refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
        refine reaches_pure_focus (φ := pa ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
        exact Reaches.mono_pre
          (by unfold JoinStackReadOwn EpilogueStageOwn AckUc128Own AckD1400Own Carbon.ptsToU64; sep_frame; try exact Entails.rfl)
          (hafter_drop _ pa1 rfl rfl rfl rfl rfl rfl hpa1)
      | polys polys =>
        dsimp only
        refine reaches_pure_focus (φ := polys.length = 16) ?_ (hperm := by sep_frame; try exact Entails.rfl)
        intro hpolys16
        sym_call (liftAtom (deps.drop_poly16_polys_ok (selfPtr + 8#64) polys pa sa hpolys16) (by decide))
        refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
        refine reaches_pure_focus (φ := pa ≤ pa1) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa1
        exact Reaches.mono_pre
          (by unfold JoinStackReadOwn EpilogueStageOwn AckUc128Own AckD1400Own Carbon.ptsToU64; sep_frame; try exact Entails.rfl)
          (hafter_drop _ pa1 rfl rfl rfl rfl rfl rfl hpa1)
    intro r1 pa1 hr1_sp hr1_x19 hr1_x24 hr1_x26 hr1_x27 hr1_x28 hpa1
    have hr1 : r1 = { r1 with
        sp := rb.sp - 0x10a0#64, x19 := outPtr, x24 := L.w08, x26 := L.w80, x27 := L.w1f8, x28 := L.w1d8 } := by
      cases r1; dsimp only at hr1_sp hr1_x19 hr1_x24 hr1_x26 hr1_x27 hr1_x28 ⊢
      subst hr1_sp; subst hr1_x19; subst hr1_x24; subst hr1_x26; subst hr1_x27; subst hr1_x28; rfl
    rw [hr1]; dsimp only
    sym_steps 2
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneAckSubAtom.id 0x2174).atomAddr
        ct1SampledNoneAckSubAtom.id + 0x618#64 = pl.atomAddr statesRecvAtom.id + 0x278c#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    let spF := rb.sp - 0x10a0#64
    have hself_rec : (ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
        ptsToUninit (selfPtr + 8#64) 0x180 ∗ ptsToUninit (selfPtr + 392#64) 8 ∗
        AckUc128Own selfPtr L ∗ ptsToUninit (selfPtr + 0x210#64) 0x190) ⊢
        |==> ptsToUninit selfPtr 0x3a0 := by
      rw [← huc_chunks]
      have u1 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 392) (n1 := 0x180) (n2 := 8) (n := 392)
        (bupd_intro _) (bupd_intro _)
      have u2 := bupd_uninit_join_off selfPtr (o1 := 400) (o2 := 528) (n1 := 128) (n2 := 400) (n := 528)
        (bupd_uninit_ptsTo (selfPtr + 400#64) bsUc hUc) (bupd_intro _)
      have u3 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 400) (n1 := 392) (n2 := 528) (n := 920) u1 u2
      exact Entails.trans (by sep_perm)
        (bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0)
          (bupd_uninit_u64 selfPtr (polyEncTagWord s.sending_ct1)) u3)
    have h540_rec : (ptsToUninit (spF + 1344#64) 1360 ∗ AckD1400Own spF L ∗
        ptsToUninit (spF + 3104#64) 64) ⊢ |==> ptsToUninit (spF + 0x540#64) 0x720 := by
      rw [← hd1_chunks]
      have s1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 3104) (n1 := 400) (n2 := 64) (n := 464)
        (bupd_uninit_ptsTo (spF + 2704#64) bsD1 hD1) (bupd_intro _)
      exact bupd_uninit_join_off spF (o1 := 1344) (o2 := 2704) (n1 := 1360) (n2 := 464) (n := 0x720)
        (bupd_intro _) s1
    refine reaches_bupd_focus hself_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus h540_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_drop_subAtom ct1SampledNoneAckSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneAckSubAtom.id 0x2174) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    refine Reaches.mono_pre ?_
      (ct1Sampled_join_reaches deps contracts .ct1Ack
        rb rCur outPtr dqLog logVal L b1d0 b1e0 w200 b210 b390
        (rest := Huc ∗ Hd1 ∗ ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 sa)
        hsp16 hsp_bnd hout_al hout_bnd h1e8 h200 hb1d0 hb1e0 hb210 hb390 hcode hpl
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (fun fullBs hfull hpref => ?_))
    · unfold JoinStackReadOwn EpilogueStageOwn FrameSavedOwn Carbon.ptsToU64; dsimp only [spF]; sep_cancel
    · dsimp only [JoinMode.outTag, JoinMode.payloadBytes] at hpref
      rw [htake528] at hpref
      have hst : (ptsTo outPtr .full fullBs ∗ (Huc ∗ Hd1)) ⊢
          StatesOwn m.Block outPtr .full (.ct1Acknowledged { uc := s.uc, receiving_ek := d1 }) := by
        refine pack_tagged_statesOwn m.Block outPtr 11#64 528
          (.ct1Acknowledged { uc := s.uc, receiving_ek := d1 }) fullBs (bsUc ++ bsD1) (Huc ∗ Hd1)
          hfull (by decide) (by simp [hUc, hD1]) hpref ?_
        rw [← ptsTo_merge_off outPtr 8 136 bsUc bsD1 (by simp [hUc]) (by simp [hUc, hD1])]
        have hu := hrecUc (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 128) (by omega))
        have hd := hrecD1 (outPtr + 0x88#64) (add_ofNat_bound (n1 := 0x88) (n2 := 400) (by omega))
        unfold StatesOwn; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ (fullBs.drop 536))
        refine pure_sepConj_intro_left ⟨by omega, by simp [hfull]⟩ ?_
        refine Entails.trans
          (by sep_perm : _ ⊢
            ptsToU64 outPtr .full 11#64 ∗ (ptsTo (outPtr + 8#64) .full bsUc ∗ Huc) ∗
            (ptsTo (outPtr + 0x88#64) .full bsD1 ∗ Hd1) ∗ ptsTo (outPtr + 0x218#64) .full (fullBs.drop 536)) ?_
        exact sepConj_mono Entails.rfl (sepConj_mono hu (sepConj_mono hd Entails.rfl))
      rw [hrecv_eq]; unfold StatesRecvResultOwn; dsimp only
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ pa1)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine pure_sepConj_intro_left ⟨by omega, hsa⟩ ?_
      refine Entails.trans
        (by sep_perm : _ ⊢
          (ptsTo outPtr .full fullBs ∗ (Huc ∗ Hd1)) ∗
          (OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
           ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
           m.Heap pa1 sa ∗ LogFilterOff pl dqLog logVal)) ?_
      exact Entails.trans (sepConj_mono hst Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNone
