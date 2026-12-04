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

/-!
# SPQR v1.6.0 `States::recv` Arm `.ct1Sampled` `None` + `!ack` Path (`StatesRecvArmCt1SampledNoneNoAck`)

ARM64 separation-logic proof for `0x2678..0x2788 -> 0x278c` (`decoded_message == None`, `ack = false`
returning `.ct1Sampled`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck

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
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder MlKem Message States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym PolyDecoderOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound relocatable_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt1SentOwn StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement LogFilterOff relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 leBytes64_length leBytes128_length
  leBytes64_word64_exact leBytes128_word128_exact
  ptsTo_merge_zero ptsTo_merge_off
  reaches_pure_focus reaches_reloc_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none
  checkSubCodeAtom reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale (
  PolyEncBodyOwn polyEncTagWord Ct1SampledTailOwn
  relocatable_polyEncBodyOwn pack_statesCt1Sampled
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf (
  Ct1TailLayout decompose_tail_920
  readSlice_zero_pair64 readSlice_zero_pair128
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux (
  orr_eight_eq_add JoinStackReadOwn
  regrid_08_20 regrid_a0_f0 reaches_drop_subAtom reaches_bind_regs
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin (
  JoinMode ct1Sampled_join_reaches
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Sub-Atom Window (`0x2678..0x278c`) & Layout Helpers -/

@[expose] def ct1SampledNoneNoAckSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x2678 }
    align := 4
    bytes := [
      0xe8#8, 0x43#8, 0x1c#8, 0x91#8, 0xe1#8, 0x43#8, 0x2a#8, 0x91#8, 0x02#8, 0x32#8, 0x80#8, 0x52#8, 0x00#8, 0x41#8, 0x00#8, 0x91#8,
      0xf4#8, 0x43#8, 0x2a#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x21#8, 0x83#8, 0xc2#8, 0x3c#8, 0x20#8, 0x13#8, 0xc0#8, 0x3d#8,
      0x81#8, 0x02#8, 0x7d#8, 0xb2#8, 0x22#8, 0x83#8, 0xcc#8, 0x3c#8, 0x38#8, 0xa3#8, 0x40#8, 0xa9#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8,
      0x02#8, 0x31#8, 0x80#8, 0x52#8, 0x21#8, 0x83#8, 0xc5#8, 0x3c#8, 0x20#8, 0x1f#8, 0xc0#8, 0x3d#8, 0x3a#8, 0x43#8, 0x40#8, 0xf9#8,
      0x3b#8, 0xff#8, 0x40#8, 0xf9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0x28#8, 0x1f#8, 0x40#8, 0xf9#8, 0xe0#8, 0x07#8, 0x03#8, 0xad#8,
      0x21#8, 0x83#8, 0xc8#8, 0x3c#8, 0x20#8, 0x83#8, 0xc9#8, 0x3c#8, 0xe8#8, 0x07#8, 0x00#8, 0xf9#8, 0x28#8, 0x2b#8, 0x40#8, 0xf9#8,
      0xe0#8, 0x07#8, 0x02#8, 0xad#8, 0x20#8, 0x83#8, 0xca#8, 0x3c#8, 0x21#8, 0x83#8, 0xcb#8, 0x3c#8, 0xe8#8, 0xdf#8, 0x00#8, 0xf9#8,
      0x28#8, 0x37#8, 0x40#8, 0xf9#8, 0xe0#8, 0x0f#8, 0x80#8, 0x3d#8, 0x20#8, 0x83#8, 0xcd#8, 0x3c#8, 0x29#8, 0xab#8, 0x41#8, 0xa9#8,
      0xe0#8, 0x0b#8, 0x0c#8, 0xad#8, 0x22#8, 0x83#8, 0xce#8, 0x3c#8, 0x20#8, 0x83#8, 0xcf#8, 0x3c#8, 0xe0#8, 0x0b#8, 0x0b#8, 0xad#8,
      0x80#8, 0x0b#8, 0x40#8, 0xad#8, 0xe9#8, 0x17#8, 0x00#8, 0xf9#8, 0x29#8, 0xa3#8, 0x07#8, 0x91#8, 0xe8#8, 0x2b#8, 0x01#8, 0xa9#8,
      0xe8#8, 0x93#8, 0x43#8, 0xf9#8, 0xe0#8, 0x0b#8, 0x0a#8, 0xad#8, 0x80#8, 0x0b#8, 0x41#8, 0xad#8, 0xa8#8, 0x03#8, 0x1a#8, 0xf8#8,
      0xe8#8, 0xdb#8, 0x01#8, 0xf9#8, 0xe1#8, 0x83#8, 0x08#8, 0xad#8, 0x80#8, 0x07#8, 0x42#8, 0xad#8, 0xe2#8, 0x4f#8, 0x80#8, 0x3d#8,
      0x82#8, 0x13#8, 0x45#8, 0xad#8, 0xe0#8, 0x87#8, 0x07#8, 0xad#8, 0x80#8, 0x07#8, 0x43#8, 0xad#8, 0xe4#8, 0x6b#8, 0x80#8, 0x3d#8,
      0xe0#8, 0x07#8, 0x06#8, 0xad#8, 0x83#8, 0x07#8, 0x44#8, 0xad#8, 0x20#8, 0x83#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x3b#8, 0x80#8, 0x3d#8,
      0x21#8, 0x01#8, 0xc0#8, 0x3d#8, 0x2a#8, 0xa7#8, 0x5c#8, 0xa9#8, 0xe2#8, 0x0f#8, 0x05#8, 0xad#8, 0xa0#8, 0x03#8, 0x99#8, 0x3c#8,
      0xe1#8, 0x1b#8, 0x83#8, 0x3d#8, 0xe9#8, 0xdb#8, 0x00#8, 0xf9#8, 0x3c#8, 0xa7#8, 0x5d#8, 0xa9#8, 0xea#8, 0xe3#8, 0x00#8, 0xf9#8,
      0xe0#8, 0xeb#8, 0x80#8, 0x3d#8, 0xe9#8, 0x13#8, 0x00#8, 0xf9#8, 0xe9#8, 0x83#8, 0x0e#8, 0x91#8, 0x20#8, 0x61#8, 0x00#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8
    ]
    relocs := [
      { offset := 0x14, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x110, kind := .call26, target := .sym extMemcpySym false, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct1SampledNoneNoAckSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledNoneNoAckSubAtom 0x2678 = true := by decide

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem pair64_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

theorem u_split_off (base : BitVec 64) {o1 o2 n1 n2 n : Nat}
    (ho : o1 + n1 = o2 := by decide) (hn : n1 + n2 = n := by decide) (h64 : n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 o1) n =
      (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) := by
  subst ho; subst hn; rw [ptsToUninit_add h64, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem b200_split_16_8_24 (b200 : List (BitVec 8)) :
    b200 = b200.take 16 ++ ((b200.drop 16).take 8 ++ b200.drop 24) :=
  calc b200 = b200.take 16 ++ b200.drop 16 := (List.take_append_drop 16 b200).symm
  _ = b200.take 16 ++ ((b200.drop 16).take 8 ++ (b200.drop 16).drop 8) := by
    rw [List.take_append_drop 8 (b200.drop 16)]
  _ = b200.take 16 ++ ((b200.drop 16).take 8 ++ b200.drop 24) := by rw [List.drop_drop]

theorem merge_b200_sp (spF : BitVec 64) (b200 : List (BitVec 8)) (h200 : b200.length = 376) :
    (ptsTo (spF + 0x3a0#64) .full (b200.take 16) ∗
     ptsTo (spF + 0x3b0#64) .full ((b200.drop 16).take 8) ∗
     ptsTo (spF + 0x3b8#64) .full (b200.drop 24)) =
      ptsTo (spF + 0x3a0#64) .full b200 := by
  rw [ptsTo_merge_off spF 0x3b0 0x3b8 ((b200.drop 16).take 8) (b200.drop 24) (by simp [h200]) (by simp [h200]),
      ptsTo_merge_off spF 0x3a0 0x3b0 (b200.take 16) _ (by simp [h200]) (by simp [h200]),
      ← b200_split_16_8_24 b200]

theorem polyEncTagWord_cases (enc : CryptoVerification.LibsignalSpqrV1.PolyEncoder) :
    polyEncTagWord enc = 0#64 ∨ polyEncTagWord enc = 1#64 := by
  unfold polyEncTagWord; cases enc.s <;> simp

private def NoAckSelf520Own (selfPtr : BitVec 64) (L : Ct1TailLayout) : SepProp :=
  ptsTo (selfPtr + 8#64) .full (leBytes64 L.w08 ++ leBytes64 L.w10) ∗
  ptsTo (selfPtr + 24#64) .full (leBytes64 L.w18 ++ leBytes64 L.w20) ∗
  ptsTo (selfPtr + 40#64) .full (leBytes128 L.q28) ∗ ptsTo (selfPtr + 56#64) .full (leBytes64 L.w38) ∗
  ptsTo (selfPtr + 64#64) .full (leBytes128 L.q40) ∗ ptsTo (selfPtr + 80#64) .full (leBytes64 L.w50) ∗
  ptsTo (selfPtr + 88#64) .full (leBytes128 L.q58) ∗ ptsTo (selfPtr + 104#64) .full (leBytes64 L.w68) ∗
  ptsTo (selfPtr + 112#64) .full (leBytes128 L.q70) ∗ ptsTo (selfPtr + 128#64) .full (leBytes64 L.w80) ∗
  ptsTo (selfPtr + 136#64) .full (leBytes128 L.q88) ∗ ptsTo (selfPtr + 152#64) .full (leBytes128 L.q98) ∗
  ptsTo (selfPtr + 168#64) .full (leBytes128 L.qa8) ∗ ptsTo (selfPtr + 184#64) .full (leBytes128 L.qb8) ∗
  ptsTo (selfPtr + 200#64) .full (leBytes128 L.qc8) ∗ ptsTo (selfPtr + 216#64) .full (leBytes128 L.qd8) ∗
  ptsTo (selfPtr + 232#64) .full (leBytes128 L.qe8) ∗ ptsTo (selfPtr + 248#64) .full (leBytes128 L.qf8) ∗
  ptsTo (selfPtr + 264#64) .full (leBytes128 L.q108 ++ leBytes128 L.q118) ∗
  ptsTo ((selfPtr + 264#64) + 32#64) .full (leBytes128 L.q128 ++ leBytes128 L.q138) ∗
  ptsTo ((selfPtr + 264#64) + 64#64) .full (leBytes128 L.q148 ++ leBytes128 L.q158) ∗
  ptsTo ((selfPtr + 264#64) + 96#64) .full (leBytes128 L.q168 ++ leBytes128 L.q178) ∗
  ptsTo ((selfPtr + 264#64) + 128#64) .full (leBytes128 L.q188 ++ leBytes128 L.q198) ∗
  ptsTo ((selfPtr + 264#64) + 160#64) .full (leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ∗
  ptsTo (selfPtr + 456#64) .full (leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ∗
  ptsTo (selfPtr + 472#64) .full (leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ∗
  ptsTo (selfPtr + 488#64) .full L.b1e8 ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 L.w1f8) ∗
  ptsTo (selfPtr + 512#64) .full (L.b200.take 16)

private theorem noAck_split_layout (selfPtr : BitVec 64) (L : Ct1TailLayout)
    (bs520 bsD1 : List (BitVec 8))
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376)
    (h520 : bs520.length = 520) (_hD1 : bsD1.length = 400)
    (heq : bs520 ++ bsD1 = L.toBytes) :
    ptsTo (selfPtr + 8#64) .full bs520 = NoAckSelf520Own selfPtr L ∧
    bsD1 = (L.b200.drop 16).take 8 ++
      (L.b200.drop 24 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)) := by
  have hb200_sp := b200_split_16_8_24 L.b200
  let p520 :=
    (leBytes64 L.w08 ++ leBytes64 L.w10) ++
    ((leBytes64 L.w18 ++ leBytes64 L.w20) ++
    (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++
    (leBytes64 L.w50 ++ (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++
    (leBytes64 L.w80 ++ (leBytes128 L.q88 ++ (leBytes128 L.q98 ++ (leBytes128 L.qa8 ++
    (leBytes128 L.qb8 ++ (leBytes128 L.qc8 ++ (leBytes128 L.qd8 ++ (leBytes128 L.qe8 ++
    (leBytes128 L.qf8 ++ ((leBytes128 L.q108 ++ leBytes128 L.q118) ++
    ((leBytes128 L.q128 ++ leBytes128 L.q138) ++
    ((leBytes128 L.q148 ++ leBytes128 L.q158) ++
    ((leBytes128 L.q168 ++ leBytes128 L.q178) ++
    ((leBytes128 L.q188 ++ leBytes128 L.q198) ++
    ((leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ++
    ((leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ++
    ((leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ++
    (L.b1e8 ++ (leBytes64 L.w1f8 ++ L.b200.take 16)))))))))))))))))))))))))))
  let s400 := (L.b200.drop 16).take 8 ++
    (L.b200.drop 24 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398))
  have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
  have hp520_len : p520.length = 520 := by
    dsimp only [p520]
    simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, ht16, Nat.reduceAdd]
  have hto : L.toBytes = p520 ++ s400 := by
    unfold Ct1TailLayout.toBytes; rw [hb200_sp]; dsimp only [p520, s400]; simp only [List.append_assoc]
  rw [hto] at heq
  have hbs520 : bs520 = p520 := by
    have ht := congrArg (List.take 520) heq
    rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
         List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
  have hbsD1 : bsD1 = s400 := List.append_cancel_left (hbs520 ▸ heq)
  refine ⟨?_, hbsD1⟩
  rw [hbs520]; unfold NoAckSelf520Own
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rcases merge_r (base := selfPtr) (o1 := 504) (o2 := 512) (leBytes64_length L.w1f8) ht16 with ⟨e1, l1⟩
  rcases merge_r (base := selfPtr) (o1 := 488) (o2 := 504) h1e8 l1 with ⟨e2, l2⟩
  rcases merge_r (base := selfPtr) (o1 := 472) (o2 := 488) (pair64_len L.w1d8 L.w1e0) l2 with ⟨e3, l3⟩
  rcases merge_r (base := selfPtr) (o1 := 456) (o2 := 472) (pair64_len L.w1c8 L.w1d0) l3 with ⟨e4, l4⟩
  rcases merge_r (base := selfPtr) (o1 := 424) (o2 := 456) (pair128_len L.q1a8 L.q1b8) l4 with ⟨e5, l5⟩
  rcases merge_r (base := selfPtr) (o1 := 392) (o2 := 424) (pair128_len L.q188 L.q198) l5 with ⟨e6, l6⟩
  rcases merge_r (base := selfPtr) (o1 := 360) (o2 := 392) (pair128_len L.q168 L.q178) l6 with ⟨e7, l7⟩
  rcases merge_r (base := selfPtr) (o1 := 328) (o2 := 360) (pair128_len L.q148 L.q158) l7 with ⟨e8, l8⟩
  rcases merge_r (base := selfPtr) (o1 := 296) (o2 := 328) (pair128_len L.q128 L.q138) l8 with ⟨e9, l9⟩
  rcases merge_r (base := selfPtr) (o1 := 264) (o2 := 296) (pair128_len L.q108 L.q118) l9 with ⟨e10, l10⟩
  rcases merge_r (base := selfPtr) (o1 := 248) (o2 := 264) (leBytes128_length L.qf8) l10 with ⟨e11, l11⟩
  rcases merge_r (base := selfPtr) (o1 := 232) (o2 := 248) (leBytes128_length L.qe8) l11 with ⟨e12, l12⟩
  rcases merge_r (base := selfPtr) (o1 := 216) (o2 := 232) (leBytes128_length L.qd8) l12 with ⟨e13, l13⟩
  rcases merge_r (base := selfPtr) (o1 := 200) (o2 := 216) (leBytes128_length L.qc8) l13 with ⟨e14, l14⟩
  rcases merge_r (base := selfPtr) (o1 := 184) (o2 := 200) (leBytes128_length L.qb8) l14 with ⟨e15, l15⟩
  rcases merge_r (base := selfPtr) (o1 := 168) (o2 := 184) (leBytes128_length L.qa8) l15 with ⟨e16, l16⟩
  rcases merge_r (base := selfPtr) (o1 := 152) (o2 := 168) (leBytes128_length L.q98) l16 with ⟨e17, l17⟩
  rcases merge_r (base := selfPtr) (o1 := 136) (o2 := 152) (leBytes128_length L.q88) l17 with ⟨e18, l18⟩
  rcases merge_r (base := selfPtr) (o1 := 128) (o2 := 136) (leBytes64_length L.w80) l18 with ⟨e19, l19⟩
  rcases merge_r (base := selfPtr) (o1 := 112) (o2 := 128) (leBytes128_length L.q70) l19 with ⟨e20, l20⟩
  rcases merge_r (base := selfPtr) (o1 := 104) (o2 := 112) (leBytes64_length L.w68) l20 with ⟨e21, l21⟩
  rcases merge_r (base := selfPtr) (o1 := 88) (o2 := 104) (leBytes128_length L.q58) l21 with ⟨e22, l22⟩
  rcases merge_r (base := selfPtr) (o1 := 80) (o2 := 88) (leBytes64_length L.w50) l22 with ⟨e23, l23⟩
  rcases merge_r (base := selfPtr) (o1 := 64) (o2 := 80) (leBytes128_length L.q40) l23 with ⟨e24, l24⟩
  rcases merge_r (base := selfPtr) (o1 := 56) (o2 := 64) (leBytes64_length L.w38) l24 with ⟨e25, l25⟩
  rcases merge_r (base := selfPtr) (o1 := 40) (o2 := 56) (leBytes128_length L.q28) l25 with ⟨e26, l26⟩
  rcases merge_r (base := selfPtr) (o1 := 24) (o2 := 40) (pair64_len L.w18 L.w20) l26 with ⟨e27, l27⟩
  rcases merge_r (base := selfPtr) (o1 := 8) (o2 := 24) (pair64_len L.w08 L.w10) l27 with ⟨e28, _⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
      e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28]

private def NoAckLowUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 16 ∗
  ptsToUninit (spF + 32#64) 8 ∗ ptsToUninit (spF + 40#64) 8 ∗ ptsToUninit (spF + 48#64) 16 ∗
  ptsToUninit (spF + 64#64) 32 ∗ ptsToUninit (spF + 96#64) 32 ∗ ptsToUninit (spF + 128#64) 32 ∗
  ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 192#64) 32 ∗ ptsToUninit (spF + 224#64) 16 ∗
  ptsToUninit (spF + 240#64) 32 ∗ ptsToUninit (spF + 272#64) 32 ∗ ptsToUninit (spF + 304#64) 16 ∗
  ptsToUninit (spF + 320#64) 32 ∗ ptsToUninit (spF + 352#64) 32 ∗ ptsToUninit (spF + 384#64) 32 ∗
  ptsToUninit (spF + 416#64) 16

private theorem noAckLowUninit_eq (spF : BitVec 64) :
    ptsToUninit spF 0x1b0 = NoAckLowUninit spF := by
  unfold NoAckLowUninit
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

/-! ## 2. `0x2678..0x2788 -> 0x278c`: `ack = false` (`stillReceivingStillSending`) -/

set_option maxHeartbeats 400000 in
theorem ct1Sampled_none_noack_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (d1 : PolyDecoder)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail pa sa : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx29 : r.x29 = (rb.sp - 0x10a0#64) + 0x1040#64)
    (hx19 : r.x19 = outPtr) (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hx25 : r.x25 = selfPtr) (hx28 : r.x28 = selfPtr + 0x108#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ pa)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ sa)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg =
      .ok { key := none, state := .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := d1 } }) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2678#64)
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
  refine reaches_with_subAtom statesRecvAtom ct1SampledNoneNoAckSubAtom 0x2678 0 hcode rfl
    ct1SampledNoneNoAckSubAtom_ok fun _ liftSym _ => ?_
  have hv14 : (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneNoAckSubAtom.id 0x2678).veneerAt
      ct1SampledNoneNoAckSubAtom.id 0x14 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x268c (by decide))
  have hv110 : (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneNoAckSubAtom.id 0x2678).veneerAt
      ct1SampledNoneNoAckSubAtom.id 0x110 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x2788 (by decide))
  have hmc_sn : 16 ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]; exact Nat.le_max_left _ _
  have ha90_16 : ((rb.sp - 0x10a0#64) + 2704#64).toNat % 16 = 0 := by
    have hsub := StatesRecvArmHelpers.sp_sub_toNat hsp_bnd (by decide)
    have hlt : rb.sp.toNat < 18446744073709551616 := rb.sp.isLt
    have hmod : (2704#64 : BitVec 64).toNat = 2704 := rfl
    have hm2 : ((rb.sp - 0x10a0#64).toNat + 2704) % 2 ^ 64 = (rb.sp - 0x10a0#64).toNat + 2704 :=
      Nat.mod_eq_of_lt (by rw [hsub]; change rb.sp.toNat - 4256 + 2704 < 18446744073709551616; omega)
    rw [BitVec.toNat_add, hmod, hm2, hsub]; omega
  have horr_a90 : ((rb.sp - 0x10a0#64) + 2704#64) ||| 8#64 = (rb.sp - 0x10a0#64) + 2712#64 := by
    rw [orr_eight_eq_add ha90_16, BitVec.add_assoc]; rfl
  have hp8_bnd : (selfPtr + 8#64).toNat + 0x188 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 0x188) (by omega)
  have h190_bnd : (selfPtr + 0x190#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega)
  have ha90_bnd : ((rb.sp - 0x10a0#64) + 0xa90#64).toNat + 0x190 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xa90) (sz := 0x190) (by decide) (by decide) (by decide) (by decide)).1
  have h720_bnd : ((rb.sp - 0x10a0#64) + 0x720#64).toNat + 400 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x720) (sz := 400) (by decide) (by decide) (by decide) (by decide)).1
  have h3b8_bnd : ((rb.sp - 0x10a0#64) + 0x3b8#64).toNat + 392 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x3b8) (sz := 392) (by decide) (by decide) (by decide) (by decide)).1
  have ha98_bnd : ((rb.sp - 0x10a0#64) + 2712#64).toNat + 392 ≤ 2 ^ 64 :=
    (sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 2712) (sz := 392) (by decide) (by decide) (by decide) (by decide)).1
  refine reaches_reloc_focus (relocatable_polyEncBodyOwn m.Block s.sending_ct1) hp8_bnd
    fun bsEnc Henc hEnc hrecEnc => ?_
  refine reaches_reloc_focus (relocatable_unchunkedCt1SentOwn m.Block s.uc) h190_bnd
    fun bsUc Huc hUc hrecUc => ?_
  refine reaches_reloc_focus (relocatable_polyDecoderOwn m.Block d1) ha90_bnd
    fun bsD1 Hd1 hD1 hrecD1 => ?_
  rcases decompose_tail_920 ((bsEnc ++ bsUc) ++ bsD1) (by simp [hEnc, hUc, hD1]) with
    ⟨L, h1e8, h200, htail_eq⟩
  rcases noAck_split_layout selfPtr L (bsEnc ++ bsUc) bsD1 h1e8 h200 (by simp [hEnc, hUc]) hD1 htail_eq
    with ⟨hself_chunks, hbsD1_eq⟩
  have hm_self := ptsTo_merge_off selfPtr 8 400 bsEnc bsUc (by simp [hEnc]) (by simp [hEnc, hUc])
  sep_rw [Entails.of_eq hm_self]
  rw [hself_chunks]
  rw [noAckLowUninit_eq (rb.sp - 0x10a0#64)]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3a0) (o2 := 0x3b0) (n1 := 16) (n2 := 1760),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3b0) (o2 := 0x3b8) (n1 := 8) (n2 := 1752),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x3b8) (o2 := 0x540) (n1 := 392) (n2 := 1360),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x540) (o2 := 0x720) (n1 := 480) (n2 := 880),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0x720) (o2 := 0x8b0) (n1 := 400) (n2 := 480)]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc20) (o2 := 0xc60) (n1 := 64) (n2 := 928),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc60) (o2 := 0xc70) (n1 := 16) (n2 := 912),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc70) (o2 := 0xfd0) (n1 := 864) (n2 := 48),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xfd0) (o2 := 0xfe0) (n1 := 16) (n2 := 32),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xfe0) (o2 := 0xfe8) (n1 := 8) (n2 := 24)]
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64, x19 := outPtr,
      x21 := polyEncTagWord s.sending_ct1, x25 := selfPtr, x28 := selfPtr + 0x108#64 } := by
    cases r; dsimp only at hrsp hx29 hx19 hx21 hx25 hx28 ⊢
    subst hrsp; subst hx29; subst hx19; subst hx21; subst hx25; subst hx28; rfl
  rw [hr]
  unfold NoAckSelf520Own NoAckLowUninit EpilogueStageOwn FrameSavedOwn
  sym_steps 5
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_call (liftSym (deps.memcpy_ok .full bsD1))
  let d1Tail392 := L.b200.drop 24 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)
  have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
  have hd8_len : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
  have hd392_len : d1Tail392.length = 392 := by
    dsimp only [d1Tail392]; simp [h200]
  have hsplit_720 : ptsTo ((rb.sp - 0x10a0#64) + 1824#64) .full bsD1 =
      (ptsTo ((rb.sp - 0x10a0#64) + 1824#64) .full ((L.b200.drop 16).take 8) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 1832#64) .full d1Tail392) := by
    rw [hbsD1_eq]; exact (ptsTo_merge_off (rb.sp - 0x10a0#64) 1824 1832 _ d1Tail392 (by omega) (by omega)).symm
  have hsplit_a90 : ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full bsD1 =
      (ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full ((L.b200.drop 16).take 8) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 2712#64) .full d1Tail392) := by
    rw [hbsD1_eq]; exact (ptsTo_merge_off (rb.sp - 0x10a0#64) 2704 2712 _ d1Tail392 (by omega) (by omega)).symm
  rw [hsplit_720, hsplit_a90]
  sym_steps 20; rw [horr_a90]
  sym_steps 20
  sym_steps 22
  sym_call (liftSym (deps.memcpy_ok .full d1Tail392))
  rw [leBytes64_word64_exact hd8_len, leBytes128_word128_exact h1e8, leBytes128_word128_exact ht16]
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneNoAckSubAtom.id 0x2678).atomAddr
      ct1SampledNoneNoAckSubAtom.id + 0x114#64 = pl.atomAddr statesRecvAtom.id + 0x278c#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  let spF := rb.sp - 0x10a0#64
  have hsplit_3b8 : ptsTo (spF + 952#64) .full d1Tail392 =
      (ptsTo (spF + 952#64) .full (L.b200.drop 24) ∗
       ptsTo (spF + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
       ptsToU64 (spF + 0x538#64) .full L.w398) := by
    dsimp only [d1Tail392]; unfold Carbon.ptsToU64
    rcases merge_r (base := spF) (o1 := 0x518) (o2 := 0x538) (pair128_len L.q378a L.q378b) (leBytes64_length L.w398) with ⟨r1, lr1⟩
    rcases merge_r (base := spF) (o1 := 952) (o2 := 0x518) (by simp [h200] : (L.b200.drop 24).length = 352) lr1 with ⟨r2, _⟩
    rw [r1, r2]
  rw [hsplit_3b8]
  sep_rw [Entails.of_eq (merge_b200_sp spF L.b200 h200)]
  sep_rw [Entails.of_eq (regrid_08_20 spF L.w38 L.w68 L.w20)]
  sep_rw [Entails.of_eq (regrid_a0_f0 spF L.q1a8 L.q188 L.q168 L.q178 L.q198)]
  have hself_rec : (ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
      NoAckSelf520Own selfPtr L ∗ ptsToUninit (selfPtr + 0x210#64) 0x190) ⊢
      |==> ptsToUninit selfPtr 0x3a0 := by
    rw [← hself_chunks]
    have u1 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 528) (n1 := 520) (n2 := 400) (n := 920)
      (bupd_uninit_ptsTo (selfPtr + 8#64) (bsEnc ++ bsUc) (by simp [hEnc, hUc])) (bupd_intro _)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0)
      (bupd_uninit_u64 selfPtr _) u1
  have h540_rec : (ptsToUninit (spF + 1344#64) 480 ∗
      ptsTo (spF + 1824#64) .full ((L.b200.drop 16).take 8) ∗
      ptsTo (spF + 1832#64) .full d1Tail392 ∗
      ptsToUninit (spF + 2224#64) 480 ∗
      ptsTo (spF + 2704#64) .full ((L.b200.drop 16).take 8) ∗
      ptsTo (spF + 2712#64) .full d1Tail392 ∗
      ptsToUninit (spF + 3104#64) 64) ⊢ |==> ptsToUninit (spF + 0x540#64) 0x720 := by
    have u720 := bupd_uninit_join_off spF (o1 := 1824) (o2 := 1832) (n1 := 8) (n2 := 392) (n := 400)
      (bupd_uninit_ptsTo _ _ hd8_len) (bupd_uninit_ptsTo _ _ hd392_len)
    have ua90 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2712) (n1 := 8) (n2 := 392) (n := 400)
      (bupd_uninit_ptsTo _ _ hd8_len) (bupd_uninit_ptsTo _ _ hd392_len)
    have s1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 3104) (n1 := 400) (n2 := 64) (n := 464) ua90 (bupd_intro _)
    have s2 := bupd_uninit_join_off spF (o1 := 2224) (o2 := 2704) (n1 := 480) (n2 := 464) (n := 944) (bupd_intro _) s1
    have s3 := bupd_uninit_join_off spF (o1 := 1824) (o2 := 2224) (n1 := 400) (n2 := 944) (n := 1344) u720 s2
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_off spF (o1 := 1344) (o2 := 1824) (n1 := 480) (n2 := 1344) (n := 0x720) (bupd_intro _) s3)
  have hc70_rec : (ptsToUninit (spF + 3184#64) 864 ∗
      ptsTo (spF + 4048#64) .full (L.b200.take 16) ∗
      ptsTo (spF + 4064#64) .full ((L.b200.drop 16).take 8) ∗
      ptsToUninit (spF + 4072#64) 24) ⊢ |==> ptsToUninit (spF + 0xc70#64) 0x390 := by
    have s1 := bupd_uninit_join_off spF (o1 := 4064) (o2 := 4072) (n1 := 8) (n2 := 24) (n := 32)
      (bupd_uninit_ptsTo _ _ hd8_len) (bupd_intro _)
    have s2 := bupd_uninit_join_off spF (o1 := 4048) (o2 := 4064) (n1 := 16) (n2 := 32) (n := 48)
      (bupd_uninit_ptsTo _ _ ht16) s1
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_off spF (o1 := 3184) (o2 := 4048) (n1 := 864) (n2 := 48) (n := 0x390) (bupd_intro _) s2)
  refine reaches_bupd_focus hself_rec ?_
    (hperm := by unfold NoAckSelf520Own; sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus h540_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus hc70_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledNoneNoAckSubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledNoneNoAckSubAtom.id 0x2678) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  refine Reaches.mono_pre ?_
    (ct1Sampled_join_reaches deps contracts
      (.ct1Sampled (polyEncTagWord s.sending_ct1) (polyEncTagWord_cases s.sending_ct1))
      rb rCur outPtr dqLog logVal L b1d0 b1e0 w200 b210 b390
      (rest := Henc ∗ Huc ∗ Hd1 ∗ ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa sa)
      hsp16 hsp_bnd hout_al hout_bnd h1e8 h200 hb1d0 hb1e0 hb210 hb390 hcode hpl
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (fun fullBs hfull hpref => ?_))
  · unfold JoinStackReadOwn EpilogueStageOwn FrameSavedOwn Carbon.ptsToU64; dsimp only [spF]; sep_cancel
  · have hfull_eq : fullBs = leBytes64 (polyEncTagWord s.sending_ct1) ++ ((bsEnc ++ bsUc) ++ bsD1) := by
      have ht : fullBs.take 928 = fullBs := List.take_of_length_le (by omega)
      dsimp only [JoinMode.outTag, JoinMode.payloadBytes] at hpref
      rw [ht, ← htail_eq, List.take_of_length_le (by simp [hEnc, hUc, hD1])] at hpref
      exact hpref
    rw [hfull_eq, ← ptsTo_merge_zero outPtr 8 _ _ rfl (by simp [hEnc, hUc, hD1]),
        ← ptsTo_merge_off outPtr 8 528 (bsEnc ++ bsUc) bsD1 (by simp [hEnc, hUc]) (by simp [hEnc, hUc, hD1]),
        ← ptsTo_merge_off outPtr 8 400 bsEnc bsUc (by simp [hEnc]) (by simp [hEnc, hUc])]
    have hst : (ptsToU64 outPtr .full (polyEncTagWord s.sending_ct1) ∗
        (ptsTo (outPtr + 8#64) .full bsEnc ∗ Henc) ∗
        (ptsTo (outPtr + 400#64) .full bsUc ∗ Huc) ∗
        (ptsTo (outPtr + 528#64) .full bsD1 ∗ Hd1)) ⊢
        StatesOwn m.Block outPtr .full
          (.ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := d1 }) := by
      have he := hrecEnc (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 392) (by omega))
      have hu := hrecUc (outPtr + 400#64) (add_ofNat_bound (n1 := 400) (n2 := 128) (by omega))
      have hd := hrecD1 (outPtr + 528#64) (add_ofNat_bound (n1 := 528) (n2 := 400) (by omega))
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono he (sepConj_mono hu hd))) ?_
      refine Entails.trans ?_
        (pack_statesCt1Sampled m.Block outPtr
          { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := d1 }
          (by omega))
      unfold Ct1SampledTailOwn
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
    rw [hrecv_eq]; unfold StatesRecvResultOwn; dsimp only
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
    refine Entails.trans
      (by unfold Carbon.ptsToU64; sep_perm : _ ⊢
        (ptsToU64 outPtr .full (polyEncTagWord s.sending_ct1) ∗
         (ptsTo (outPtr + 8#64) .full bsEnc ∗ Henc) ∗
         (ptsTo (outPtr + 400#64) .full bsUc ∗ Huc) ∗
         (ptsTo (outPtr + 528#64) .full bsD1 ∗ Hd1)) ∗
        (OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
         ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
         m.Heap pa sa ∗ LogFilterOff pl dqLog logVal)) ?_
    exact Entails.trans (sepConj_mono hst Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck
