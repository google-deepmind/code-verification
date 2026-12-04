/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm4b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm4c
import GeneratedLean.SpqrAtoms
import VerifiedLibraries.RustStd

/-!
# SPQR v1.6.0 `States::from_pb` Arm 4 (`ekSentCt1Received`, `0x00e8`)

Proves `exec_arm4_ekSentCt1Received` (jump-table Arm 4, entry offset `0x00e8`, 266 arm-local insns)
for `States::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left bupd_intro
  ptsTo_append ptsTo_uninit_of_full)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State States PolynomialDecoder
  CIPHERTEXT2_SIZE AUTHENTICATOR_MACSIZE pbToProtoPolyDecoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  OptPolyDecoderPBOwn ChunkedEkSentCt1ReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom ekSentCt1RecvFromPbAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbDeps OptAuthMaxOk V1StateAuthMaxOk
  ofNat64_ne_nicheMinus1 add_ofNat_bound leBytes64_length ptsTo_leBytes64_pair)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (jump_join cmn_minus1_beq_iff pure_sepConj_eq_exists
  reaches_bupd_in reaches_rw_in open_byteVec_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr
  flatMap_leBytes32_len statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optCallAuthPhys optCallAuthSlots optDecPhys
  optDecSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed CsStatesFrame
  StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step csStatesFrame_after_call
  spqrErrWitness_stateDecode)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (ekSentCt1RecvFromPbPhysNeed
  ekSentCt1RecvFromPbSlotsNeed ekSentCt1RecvFromPbStackNeed
  ekSentCt1RecvFromPbSpec_frameX16 ekSentCt1RecvFromPbSpec_frameX30
  ek_sent_ct1_received_from_pb_atom_ok)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a (bupd_join_zero word64_readSlice_at
  ptsNeeded_beq_iff merge_copy_rest88 OptDecState exec_drop_optDec_10dc)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm4b (split_uninit_off bupd_join_off u0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm4c (
  states_from_pb_arm4_valid pack_dec_flat40 exec_arm4_bad_ptsNeeded exec_arm4_post_uc_08c8)

attribute [local simp] ekSentCt1RecvFromPbSpec_frameX16 ekSentCt1RecvFromPbSpec_frameX30

private def arm4EntryWords : List (BitVec 32) :=
  [0xa947239b#32, 0x3cc18380#32, 0xa940df95#32, 0xf9401796#32, 0x3dc00f82#32, 0xf9402380#32, 0x3cc48381#32,
   0xb100077f#32, 0xf9402f98#32, 0xf9404394#32, 0xfd404788#32, 0xf9404b99#32, 0xf81f83a8#32, 0x54003b80#32,
   0xb9408b88#32, 0x7101411f#32, 0x54003b20#32, 0xb10006bf#32, 0x54000300#32, 0xf9401f81#32, 0xf9401399#32,
   0xb100043f#32, 0x54000140#32, 0xf9402b9a#32, 0xb4000061#32, 0x52800022#32]
private def arm4EntryAtom : CodeAtom :=
  { id := { unit := "_spqr_arm4Entry_loc", idx := 0 }, align := 4,
    bytes := arm4EntryWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm4Entry {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm4EntryAtom (shiftStatesAt pl 0xe8#64) :=
  statesCodeAtomLoaded_subslice (off := 0xe8) (nw := 26) (by omega) rfl rfl
    (flatMap_leBytes32_len arm4EntryWords) (by decide) (by omega) (by decide)

private def arm4CopyUcWords : List (BitVec 32) :=
  [0xb10006bf#32, 0x54004240#32, 0x3d8173e1#32, 0x3cc60381#32, 0x911603e1#32, 0xf902dfe0#32, 0x911dc3e0#32,
   0x3c8a81a2#32, 0xf902d3f6#32, 0xf902ebf8#32, 0x3c8d81a1#32, 0xf902c3f5#32, 0xf902c7f7#32, 0x3d8167e0#32]

private def arm4CopyUcAtom : CodeAtom :=
  { id := { unit := "_spqr_arm4CopyUc", idx := 0 }, align := 4,
    bytes := arm4CopyUcWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm4CopyUc {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm4CopyUcAtom (shiftStatesAt pl 0x88c#64) :=
  statesCodeAtomLoaded_subslice (off := 0x88c) (nw := 14) (by omega) rfl rfl
    (flatMap_leBytes32_len arm4CopyUcWords) (by decide) (by omega) (by decide)

/-! ## 1. `OptProtoAuthenticatorOwn` 48-Byte Relocation Helpers -/

private structure OptAuthFlat where
  bs48  : List (BitVec 8)
  capRk : Nat
  bufRk : BitVec 64
  capMk : Nat
  bufMk : BitVec 64

private def optAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option ProtoAuthenticator) (af : OptAuthFlat) : SepProp :=
  match opt with
  | none => emp
  | some a =>
    (if af.capRk = 0 then emp else ptsTo af.bufRk .full a.rootKey ∗
      ptsToUninit (af.bufRk + BitVec.ofNat 64 a.rootKey.length) (af.capRk - a.rootKey.length) ∗
      m.Block af.bufRk af.capRk) ∗
    (if af.capMk = 0 then emp else ptsTo af.bufMk .full a.macKey ∗
      ptsToUninit (af.bufMk + BitVec.ofNat 64 a.macKey.length) (af.capMk - a.macKey.length) ∗
      m.Block af.bufMk af.capMk)

private def OptAuthValid (opt : Option ProtoAuthenticator) (af : OptAuthFlat) : Prop :=
  match opt with
  | none => ∃ tail40 : List (BitVec 8), tail40.length = 40 ∧ af.bs48 = leBytes64 vecNoneNicheWord ++ tail40
  | some a =>
    a.rootKey.length ≤ af.capRk ∧ af.capRk < 2 ^ 63 ∧ af.bufRk ≠ 0#64 ∧ af.bufRk.toNat + af.capRk ≤ 2 ^ 64 ∧
    a.macKey.length ≤ af.capMk ∧ af.capMk < 2 ^ 63 ∧ af.bufMk ≠ 0#64 ∧ af.bufMk.toNat + af.capMk ≤ 2 ^ 64 ∧
    af.bs48 = leBytes64 (BitVec.ofNat 64 af.capRk) ++ leBytes64 af.bufRk ++
      leBytes64 (BitVec.ofNat 64 a.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 af.capMk) ++
      leBytes64 af.bufMk ++ leBytes64 (BitVec.ofNat 64 a.macKey.length)

private theorem optAuthValid_len {opt : Option ProtoAuthenticator} {af : OptAuthFlat}
    (h : OptAuthValid opt af) : af.bs48.length = 48 := by
  cases opt with
  | none => rcases h with ⟨t, ht, hbs⟩; simp [hbs, ht]
  | some a => rcases h with ⟨_, _, _, _, _, _, _, _, hbs⟩; simp [hbs]

private theorem unpack_optAuth48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (src : BitVec 64) (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn m.Block src .full opt ⊢
      ∃ₛ af : OptAuthFlat, ⌜OptAuthValid opt af⌝ ∗ ptsTo src .full af.bs48 ∗ optAuthHeap m opt af := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, optAuthHeap, OptAuthValid]
    apply sepExists_elim; intro t
    apply Carbon.pure_sepConj_elim_left; intro ⟨_, ht⟩
    let af : OptAuthFlat := ⟨leBytes64 vecNoneNicheWord ++ t, 0, 0#64, 0, 0#64⟩
    refine Entails.trans ?_ (sepExists_intro _ af)
    refine pure_sepConj_intro_left ⟨t, ht, rfl⟩ ?_
    have hm : (ptsToU64 src .full vecNoneNicheWord ∗ ptsTo (src + 8#64) .full t) =
        ptsTo src .full af.bs48 := by
      dsimp only [af]; unfold ptsToU64
      exact (ptsTo_append (addr := src) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := t) (by simp [ht])).symm
    rw [hm]; sep_perm
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, SpqrByteVecOwn, optAuthHeap, OptAuthValid]
    apply Carbon.pure_sepConj_elim_left; intro _
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro capRk
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufRk
    rw [sepConj_assoc]; apply Carbon.pure_sepConj_elim_left; intro ⟨_, hrk_le, hrk63, hrk_ne, hrk_bnd⟩
    conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro capMk; apply sepExists_elim; intro bufMk
    apply sepExists_elim; intro ⟨_, hmk_le, hmk63, hmk_ne, hmk_bnd⟩
    simp only [↓reduceIte]
    let bs := leBytes64 (BitVec.ofNat 64 capRk) ++ leBytes64 bufRk ++ leBytes64 (BitVec.ofNat 64 a.rootKey.length) ++
      leBytes64 (BitVec.ofNat 64 capMk) ++ leBytes64 bufMk ++ leBytes64 (BitVec.ofNat 64 a.macKey.length)
    let af : OptAuthFlat := ⟨bs, capRk, bufRk, capMk, bufMk⟩
    have hm : (ptsToU64 src .full (BitVec.ofNat 64 capRk) ∗ ptsToU64 (src + 8#64) .full bufRk ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (src + 24#64) .full (BitVec.ofNat 64 capMk) ∗ ptsToU64 ((src + 24#64) + 8#64) .full bufMk ∗
        ptsToU64 ((src + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length)) = ptsTo src .full bs := by
      symm; dsimp only [bs]; unfold ptsToU64; simp only [List.append_assoc]
      iterate 5 rw [ptsTo_append (by simp), leBytes64_length]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ af)
    refine pure_sepConj_intro_left ⟨hrk_le, hrk63, hrk_ne, hrk_bnd, hmk_le, hmk63, hmk_ne, hmk_bnd, rfl⟩ ?_
    dsimp only [af]; rw [← hm]; sep_perm

private theorem repack_optAuth48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (opt : Option ProtoAuthenticator) (af : OptAuthFlat)
    (hbnd : dst.toNat + 0x30 ≤ 2 ^ 64) (hv : OptAuthValid opt af) :
    (ptsTo dst .full af.bs48 ∗ optAuthHeap m opt af) ⊢ OptProtoAuthenticatorOwn m.Block dst .full opt := by
  cases opt with
  | none =>
    rcases hv with ⟨t, ht, hbs⟩
    dsimp only [OptProtoAuthenticatorOwn, optAuthHeap]; rw [hbs]
    rw [ptsTo_append (by simp [ht]), leBytes64_length]
    refine Entails.trans ?_ (sepExists_intro _ t)
    exact pure_sepConj_intro_left ⟨hbnd, ht⟩ (by unfold ptsToU64; sep_perm)
  | some a =>
    rcases hv with ⟨hrk_le, hrk63, hrk_ne, hrk_bnd, hmk_le, hmk63, hmk_ne, hmk_bnd, hbs⟩
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, SpqrByteVecOwn, optAuthHeap]
    simp only [↓reduceIte]; rw [hbs]; simp only [List.append_assoc]
    iterate 5 rw [ptsTo_append (by simp), leBytes64_length]
    have hb0 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
    have hb24 : (dst + 24#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hbnd (by decide)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans (show _ ⊢
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 af.capRk)) ∗ ptsTo (dst + 8#64) .full (leBytes64 af.bufRk) ∗
        ptsTo ((dst + 8#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
        (if af.capRk = 0 then emp else ptsTo af.bufRk .full a.rootKey ∗
          ptsToUninit (af.bufRk + BitVec.ofNat 64 a.rootKey.length) (af.capRk - a.rootKey.length) ∗
          m.Block af.bufRk af.capRk)) ∗
      (ptsTo (((dst + 8#64) + 8#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 af.capMk)) ∗
        ptsTo ((((dst + 8#64) + 8#64) + 8#64) + 8#64) .full (leBytes64 af.bufMk) ∗
        ptsTo (((((dst + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        (if af.capMk = 0 then emp else ptsTo af.bufMk .full a.macKey ∗
          ptsToUninit (af.bufMk + BitVec.ofNat 64 a.macKey.length) (af.capMk - a.macKey.length) ∗
          m.Block af.bufMk af.capMk)) by sep_perm) ?_
    refine Carbon.sepConj_mono ?_ ?_
    · refine Entails.trans ?_ (sepExists_intro _ af.capRk)
      refine Entails.trans ?_ (sepExists_intro _ af.bufRk)
      refine pure_sepConj_intro_left ⟨hb0, hrk_le, hrk63, hrk_ne, hrk_bnd⟩ ?_
      unfold ptsToU64; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl
    · refine Entails.trans ?_ (sepExists_intro _ af.capMk)
      refine Entails.trans ?_ (sepExists_intro _ af.bufMk)
      refine pure_sepConj_intro_left ⟨hb24, hmk_le, hmk63, hmk_ne, hmk_bnd⟩ ?_
      unfold ptsToU64; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl

/-! ## 2. Entry Step `0x00e8..0x088c` (Valid `ptsNeeded`) -/

private theorem word64_append_0 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 0 = word64OfBytesLE xs 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at h
  rfl
private theorem word64_append_8 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 8 = word64OfBytesLE ys 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at h
  rfl
private theorem word64_readSlice16_0_any (a : BitVec 64) (rest : List (BitVec 8)) (_h : 8 ≤ rest.length) :
    word64OfBytesLE (readSlice (leBytes64 a ++ rest) 0 16) 0 = a := by
  unfold readSlice; rw [List.drop_zero, List.take_append,
    List.take_of_length_le (by simp), word64_append_0 (leBytes64 a) _ (by simp)]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 a
private theorem word64_readSlice16_8 (a b : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16) 8 = b := by
  unfold readSlice; rw [List.drop_zero, ← List.append_assoc, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp), word64_append_8 (leBytes64 a) (leBytes64 b) (by simp)]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 b
private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := hk rb rfl

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

private theorem step_arm4_to_088c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr wCapDk wBufDk : BitVec 64)
    (rest88 : List (BitVec 8)) (pb : V1State) (v : V1State.Chunked.EkSentCt1Received)
    (frame : SepProp) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hr88 : rest88.length = 88)
    (hpts : ∀ d, v.receivingCt2 = some d → d.ptsNeeded.toNat = (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2)
    (hcont : ∀ (rbM : MachineRegs) (w918 : BitVec 64),
      CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x13 = (rb0.sp - 0x980#64) + 0x500#64 → rbM.x19 = sretPtr →
      rbM.x28 = pbPtr → rbM.x29 = (rb0.sp - 0x980#64) + 0x920#64 →
      rbM.x21 = wCapDk → rbM.x23 = wBufDk →
      rbM.simd.v0 = word128OfBytesLE (readSlice rest88 0 16) 0 →
      rbM.x22 = word64OfBytesLE (readSlice rest88 16 8) 0 →
      rbM.simd.v2 = word128OfBytesLE (readSlice rest88 24 16) 0 →
      rbM.x0 = word64OfBytesLE (readSlice rest88 40 8) 0 →
      rbM.simd.v1 = word128OfBytesLE (readSlice rest88 48 16) 0 →
      rbM.x24 = word64OfBytesLE (readSlice rest88 64 8) 0 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x088c#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full w918 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (leBytes64 wCapDk ++ leBytes64 wBufDk) ∗
          ptsTo (pbPtr + 24#64) .full rest88 ∗ ptsToUninit (pbPtr + 0x70#64) 112 ∗
          OptDecState m v.receivingCt2 rbM.x27 w918 rbM.x20 (rbM.simd.v8.truncate 64) rbM.x25 ∗
          frame ∗ m.Heap physAvail slotsAvail)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps))) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x00e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (leBytes64 wCapDk ++ leBytes64 wBufDk) ∗
        ptsTo (pbPtr + 24#64) .full rest88 ∗
        OptPolyDecoderPBOwn m.Block (pbPtr + 0x70#64) .full v.receivingCt2 ∗
        ptsToUninit (pbPtr + 0x98#64) 72 ∗ frame ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16; have _hpb_al := hb.hpb_al
  have hent_code : ctx ⊢ CodeAtomLoaded arm4EntryAtom (shiftStatesAt pl 0xe8#64) :=
    Entails.trans hcode codeAtomLoaded_arm4Entry
  clear hcode
  have hrb_e : rb =
      { rb with sp := rb0.sp - 0x980#64, x13 := (rb0.sp - 0x980#64) + 0x500#64,
                x19 := sretPtr, x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    rcases hr with ⟨_, hsp, hx13, hx19, _, _, _, hx28, hx29⟩
    cases rb; subst hsp hx13 hx19 hx28 hx29; rfl
  conv in regsOwn _ => rw [hrb_e]
  rw [← shiftStatesAt_addr pl (id := arm4EntryAtom.id) 0xe8#64 0#64 0xe8#64]
  cases hdec : v.receivingCt2 with
  | none =>
    dsimp only [OptPolyDecoderPBOwn]
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail32 => Reaches.exists_left fun ⟨_, htail32⟩ => ?_
    set dec40 := leBytes64 vecNoneNicheWord ++ tail32
    have hl : dec40.length = 40 := by simp [dec40, htail32]
    have hm40 : (ptsToU64 (pbPtr + 0x70#64) .full vecNoneNicheWord ∗ ptsTo ((pbPtr + 0x70#64) + 8#64) .full tail32) =
        ptsTo (pbPtr + 0x70#64) .full dec40 := by
      dsimp only [dec40]; unfold ptsToU64
      exact (ptsTo_append (addr := pbPtr + 0x70#64) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail32) (by simp [htail32])).symm
    refine reaches_rw_in (Entails.of_eq hm40) (by sep_frame; exact Entails.rfl) ?_
    have hw27 : word64OfBytesLE (readSlice dec40 0 16) 0 = vecNoneNicheWord :=
      word64_readSlice16_0_any _ tail32 (by omega)
    have hrec_dec : (ptsTo (pbPtr + 0x70#64) .full dec40 ∗ ptsToUninit (pbPtr + 0x98#64) 72) ⊢
        |==> ptsToUninit (pbPtr + 0x70#64) 112 :=
      bupd_join_off pbPtr 0x70 40 72 0x98 112 (by rw [← hl]; exact ptsTo_uninit_of_full _ _) (u0 pbPtr 0x98 72)
    sym_steps to 0x34; rw [hw27]; sym_branch _hbr
    rw [shiftStatesAt_addr pl (id := arm4EntryAtom.id) 0xe8#64 0x7a4#64 0x088c#64]
    refine reaches_bupd_in hrec_dec (by sep_frame; exact Entails.rfl) ?_
    have hopt : emp ⊢ OptDecState m none vecNoneNicheWord (word64OfBytesLE (readSlice dec40 0 16) 8)
        (word64OfBytesLE (readSlice dec40 16 8) 0)
        ((BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dec40 24 8) 0)).truncate 64)
        (word64OfBytesLE (readSlice dec40 32 8) 0) := by
      dsimp only [OptDecState]; exact Carbon.pure_intro rfl
    refine jump_join (hcont _ (word64OfBytesLE (readSlice dec40 0 16) 8) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    · exact csStatesFrame_step hr.csF _
    · rw [hdec]; unfold ptsToU64; sep_rw [← emp_sepConj (m.Heap physAvail slotsAvail)]; sep_rw [hopt]
      sep_perm
  | some d =>
    set dpb := pbToProtoPolyDecoder d
    have hp := hpts d hdec
    dsimp only [OptPolyDecoderPBOwn]
    refine reaches_rw_in (pack_dec_flat40 m (pbPtr + 0x70#64) d) (by sep_frame; exact Entails.rfl) ?_
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.exists_left fun buf0 => Reaches.exists_left fun pad7 =>
      Reaches.exists_left fun ⟨hle0, hc0_24, hne0, hal0, hb0, hpad7⟩ => ?_
    set dec40 := leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
      (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys) ++ ([if dpb.isComplete then 1#8 else 0#8] ++ pad7)
    have hl : dec40.length = 40 := by simp [dec40, hpad7]
    have hd_cap : word64OfBytesLE (readSlice dec40 0 16) 0 = BitVec.ofNat 64 cap0 := by
      dsimp only [dec40]; simp only [List.append_assoc]; exact word64_readSlice16_0_any _ _ (by simp [hpad7])
    have hd_buf : word64OfBytesLE (readSlice dec40 0 16) 8 = buf0 := by
      dsimp only [dec40]; simp only [List.append_assoc]; exact word64_readSlice16_8 _ _ _
    have hd_len : word64OfBytesLE (readSlice dec40 16 8) 0 = BitVec.ofNat 64 dpb.pts.length :=
      word64_readSlice_at (leBytes64 _ ++ leBytes64 _) _ _ 16 (by simp)
    have hd_ptsN : word32OfBytesLE (readSlice dec40 24 4) 0 = dpb.ptsNeeded := by
      dsimp only [dec40]; unfold readSlice
      have h24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)).length = 24 := by simp
      rw [List.append_assoc (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)),
        ← h24, List.drop_left, List.append_assoc (leBytes32 dpb.ptsNeeded),
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), Carbon.Pure.word32OfBytesLE_leBytes32]
    have hd_d8 : leBytes64 ((BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dec40 24 8) 0)).truncate 64) =
        leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys := by
      have htr : (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dec40 24 8) 0)).truncate 64 =
          word64OfBytesLE (readSlice dec40 24 8) 0 := by ext i hi; simp
      have hrs : readSlice dec40 24 8 = leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys := by
        dsimp only [dec40]; unfold readSlice
        have h24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)).length = 24 := by simp
        rw [List.append_assoc (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)),
          ← h24, List.drop_left, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [htr, hrs, Carbon.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
    have hd_x25 : leBytes64 (word64OfBytesLE (readSlice dec40 32 8) 0) =
        [if dpb.isComplete then 1#8 else 0#8] ++ pad7 := by
      have hrs : readSlice dec40 32 8 = [if dpb.isComplete then 1#8 else 0#8] ++ pad7 := by
        dsimp only [dec40]; unfold readSlice
        have h32 : (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
            (leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys)).length = 32 := by simp
        rw [← h32, List.drop_left, List.take_of_length_le (by simp [hpad7])]
      rw [hrs, Carbon.Pure.leBytes64_word64OfBytesLE (by simp [hpad7]), List.drop_zero, List.take_of_length_le (by simp [hpad7])]
    have hrec_dec : (ptsTo (pbPtr + 0x70#64) .full dec40 ∗ ptsToUninit (pbPtr + 0x98#64) 72) ⊢
        |==> ptsToUninit (pbPtr + 0x70#64) 112 :=
      bupd_join_off pbPtr 0x70 40 72 0x98 112 (by rw [← hl]; exact ptsTo_uninit_of_full _ _) (u0 pbPtr 0x98 72)
    sym_steps to 0x34; rw [hd_cap, hd_buf, hd_len]; sym_branch hbr1
    · exfalso; exact ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr1)
    · sym_steps to 0x40; rw [hd_ptsN]; sym_branch hbr2
      · rw [shiftStatesAt_addr pl (id := arm4EntryAtom.id) 0xe8#64 0x7a4#64 0x088c#64]
        refine reaches_bupd_in hrec_dec (by sep_frame; exact Entails.rfl) ?_
        have hopt :
            (if cap0 = 0 then emp
             else SpqrByteVecSliceOwn m.Block buf0 .full dpb.pts ∗
               ptsToUninit (buf0 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗
               m.Block buf0 (cap0 * 24)) ⊢
            OptDecState m (some d) (BitVec.ofNat 64 cap0) buf0
              (BitVec.ofNat 64 dpb.pts.length)
              ((BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dec40 24 8) 0)).truncate 64)
              (word64OfBytesLE (readSlice dec40 32 8) 0) := by
          dsimp only [OptDecState]
          refine Entails.trans ?_ (sepExists_intro _ cap0); refine Entails.trans ?_ (sepExists_intro _ pad7)
          exact pure_sepConj_intro_left ⟨hp, hle0, hc0_24, hne0, hal0, hb0, hpad7, rfl, rfl, hd_d8, hd_x25⟩ Entails.rfl
        refine jump_join (hcont _ buf0 ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        · exact csStatesFrame_step hr.csF _
        · rw [hdec]; sep_rw [hopt]; sep_perm
      · exfalso
        have hp32 : dpb.ptsNeeded = 80#32 :=
          BitVec.eq_of_toNat_eq (by dsimp only [dpb, pbToProtoPolyDecoder]; rw [hp]; decide)
        rw [hp32] at hbr2; simp at hbr2

/-! ## 3. Main Arm 4 Deliverable (`exec_arm4_ekSentCt1Received`) -/

theorem exec_arm4_ekSentCt1Received {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.EkSentCt1Received)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (heks : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ekSentCt1Received v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x00e8#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedEkSentCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0x98#64) 72 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [ChunkedEkSentCt1ReceivedPBOwn]
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun _ => ?_
  have h8_70 : (pbPtr + 8#64) + 0x68#64 = pbPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
  rw [h8_70]
  by_cases hpts : ∀ d, v.receivingCt2 = some d → d.ptsNeeded.toNat = (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2
  · have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have _hpb_al := hb.hpb_al
    have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by dsimp only [statesSubStackNeed]; omega
    have hf_valid := states_from_pb_arm4_valid F pb v hpb hpts
    have hrec_pb88 : ∀ (w0 w1 : BitVec 64) (r88 : List (BitVec 8)), r88.length = 88 →
        (ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
          ptsTo (pbPtr + 24#64) .full r88 ∗ ptsToUninit (pbPtr + 0x70#64) 112) ⊢ |==> ptsToUninit pbPtr 0xe0 :=
      fun w0 w1 r88 h88 => by
        have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp
        exact bupd_join_zero pbPtr 8 216 0xe0 (bupd_intro _) (bupd_join_off pbPtr 8 16 200 24 216
          (by rw [← h16]; exact ptsTo_uninit_of_full _ _)
          (bupd_join_off pbPtr 24 88 112 0x70 200 (by rw [← h88]; exact ptsTo_uninit_of_full _ _) (u0 pbPtr 0x70 112)))
    cases huc : v.uc with
    | none =>
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        rw [hf_valid]; simp [huc]
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail96 => Reaches.exists_left fun ⟨_, htail96⟩ => ?_
      set wBuf0 := word64OfBytesLE (tail96.take 8) 0
      set rest88 := tail96.drop 8
      have ht96_sp : (ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗ ptsTo ((pbPtr + 8#64) + 8#64) .full tail96) =
          (ptsTo (pbPtr + 8#64) .full (leBytes64 vecNoneNicheWord ++ leBytes64 wBuf0) ∗ ptsTo (pbPtr + 24#64) .full rest88) := by
        have ht8 : leBytes64 wBuf0 = tail96.take 8 := by
          dsimp only [wBuf0]; rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [htail96]),
            List.drop_zero, List.take_of_length_le (by simp [htail96])]
        have hsp96 : tail96 = leBytes64 wBuf0 ++ rest88 := by rw [ht8]; exact (List.take_append_drop 8 tail96).symm
        have hl88 : rest88.length = 88 := by simp [rest88, htail96]
        unfold ptsToU64
        rw [hsp96, ptsTo_append (addr := (pbPtr + 8#64) + 8#64) (bs1 := leBytes64 wBuf0) (bs2 := rest88) (by simp [hl88]),
          leBytes64_length]
        have hp16 := (ptsTo_append (addr := pbPtr + 8#64) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := leBytes64 wBuf0) (by simp)).symm
        simp only [leBytes64_length] at hp16
        rw [← sepConj_assoc, hp16]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine reaches_rw_in (Entails.of_eq ht96_sp) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_
        (step_arm4_to_088c deps rb0 rb pbPtr sretPtr vecNoneNicheWord wBuf0 rest88 pb v emp
          physAvail slotsAvail hcode hb hr (by simp [rest88, htail96]) hpts ?_)
      · sep_rw [← emp_sepConj (m.Heap physAvail slotsAvail)]; sep_perm
      intro rbM w918 hcsM hspM _hx13M hx19M _hx28M hx29M hx21M _ _ _ _ _ _ _
      have hrbM : rbM =
          { rbM with sp := rb0.sp - 0x980#64, x19 := sretPtr,
                     x21 := vecNoneNicheWord, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
        cases rbM; subst hspM hx19M hx21M hx29M; rfl
      conv in regsOwn _ => rw [hrbM]
      sym_steps to 0x0890; sym_branch _hbr; sym_steps to 0x10dc
      refine reaches_bupd_in (hrec_pb88 vecNoneNicheWord wBuf0 rest88 (by simp [rest88, htail96]))
        (by sep_frame; exact Entails.rfl) ?_
      refine jump_join (exec_drop_optDec_10dc deps rb0 _ pbPtr sretPtr w918 v.receivingCt2 pb .stateDecode
        physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
        physAvail slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr_pb
        ?_ rfl rfl rfl (by omega) (by omega)) (by dsimp only; sep_rw [spqrErrWitness_stateDecode rbM.x22 rbM.x24]; sep_perm)
      exact csStatesFrame_step hcsM _
    | some u =>
      have _hv8c4 := hpl.ven_states_from_pb 0x08c4 (by decide)
      have hmax_u : OptAuthMaxOk u.auth := by
        have hm := hb.hmax; unfold V1StateAuthMaxOk at hm; simp [hpb, huc] at hm; exact hm
      have hphys_eq : statesFromPbPhysNeed deps pb = ekSentCt1RecvFromPbPhysNeed deps u + optDecPhys deps v.receivingCt2 := by
        unfold statesFromPbPhysNeed ekSentCt1RecvFromPbPhysNeed optCallAuthPhys; simp [hpb, huc]; cases u.auth <;> rfl
      have hslots_eq : statesFromPbSlotsNeed deps pb = ekSentCt1RecvFromPbSlotsNeed deps u + optDecSlots deps v.receivingCt2 := by
        unfold statesFromPbSlotsNeed ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots; simp [hpb, huc]; cases u.auth <;> rfl
      have hpa_u : ekSentCt1RecvFromPbPhysNeed deps u ≤ physAvail := by have := hb.hphys; omega
      have hsa_u : ekSentCt1RecvFromPbSlotsNeed deps u ≤ slotsAvail := by have := hb.hslots; omega
      have hsn_u : ekSentCt1RecvFromPbStackNeed deps ≤ statesSubStackNeed deps := by
        unfold ekSentCt1RecvFromPbStackNeed statesSubStackNeed
        exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (by simp [max_def])))
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
      conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun _ => ?_
      refine open_byteVec_in m (pbPtr + 8#64) u.dk (by sep_frame; exact Entails.rfl)
        fun capDk bufDk _ hdk_le hdk63 hdk_ne hdk_bnd => ?_
      refine open_byteVec_in m ((pbPtr + 8#64) + 0x18#64) u.ct1 (by sep_frame; exact Entails.rfl)
        fun capCt1 bufCt1 _ hct_le hct63 hct_ne hct_bnd => ?_
      refine reaches_rw_in (unpack_optAuth48 m ((pbPtr + 8#64) + 0x30#64) u.auth) (by sep_frame; exact Entails.rfl) ?_
      conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun af => Reaches.exists_left fun haf => ?_
      have haf48 := optAuthValid_len haf
      have hm_dk : (ptsToU64 (pbPtr + 8#64) .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 ((pbPtr + 8#64) + 8#64) .full bufDk) =
          ptsTo (pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capDk) ++ leBytes64 bufDk) :=
        (ptsTo_leBytes64_pair (pbPtr + 8#64) .full _ _).symm
      refine reaches_rw_in (Entails.of_eq hm_dk) (by sep_frame; exact Entails.rfl) ?_
      set rest88 := leBytes64 (BitVec.ofNat 64 u.dk.length) ++ leBytes64 (BitVec.ofNat 64 capCt1) ++
        leBytes64 bufCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++ af.bs48 ++ leBytes64 u.epoch
      have hr88 : rest88.length = 88 := by simp [rest88, haf48]
      have hr_pts : (ptsToU64 ((pbPtr + 8#64) + 16#64) .full (BitVec.ofNat 64 u.dk.length) ∗
          ptsToU64 ((pbPtr + 8#64) + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
          ptsToU64 (((pbPtr + 8#64) + 0x18#64) + 8#64) .full bufCt1 ∗
          ptsToU64 (((pbPtr + 8#64) + 0x18#64) + 16#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
          ptsTo ((pbPtr + 8#64) + 0x30#64) .full af.bs48 ∗
          ptsToU64 ((pbPtr + 8#64) + 0x60#64) .full u.epoch) = ptsTo (pbPtr + 24#64) .full rest88 := by
        symm; dsimp only [rest88]; unfold ptsToU64; simp only [List.append_assoc]
        rw [ptsTo_append (by simp [haf48]), leBytes64_length, ptsTo_append (by simp [haf48]), leBytes64_length,
          ptsTo_append (by simp [haf48]), leBytes64_length, ptsTo_append (by simp [haf48]), leBytes64_length,
          ptsTo_append (by simp [haf48]), haf48]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine reaches_rw_in (Entails.of_eq hr_pts) (by sep_frame; exact Entails.rfl) ?_
      set ucHeap :=
        (if capDk = 0 then emp else ptsTo bufDk .full u.dk ∗
          ptsToUninit (bufDk + BitVec.ofNat 64 u.dk.length) (capDk - u.dk.length) ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsTo bufCt1 .full u.ct1 ∗
          ptsToUninit (bufCt1 + BitVec.ofNat 64 u.ct1.length) (capCt1 - u.ct1.length) ∗ m.Block bufCt1 capCt1) ∗
        optAuthHeap m u.auth af
      refine Reaches.mono_pre ?_
        (step_arm4_to_088c deps rb0 rb pbPtr sretPtr (BitVec.ofNat 64 capDk) bufDk rest88 pb v ucHeap
          physAvail slotsAvail hcode hb hr (by simp [rest88, haf48]) hpts ?_)
      · dsimp only [ucHeap]; sep_perm
      intro rbM w918 hcsM hspM hx13M hx19M hx28M hx29M hx21M hx23M hv0M hx22M hv2M hx0M hv1M hx24M
      set sp0 := rb0.sp - 0x980#64
      rw [show ptsToUninit sp0 0x910 = ptsToUninit (sp0 + 0#64) 0x910 by rw [BitVec.add_zero],
        split_uninit_off sp0 0 0x580 0x390 0x910, split_uninit_off sp0 0x580 8 0x388 0x390,
        split_uninit_off sp0 0x588 8 0x380 0x388, split_uninit_off sp0 0x590 0x10 0x370 0x380,
        split_uninit_off sp0 0x5a0 8 0x368 0x370, split_uninit_off sp0 0x5a8 0x10 0x358 0x368,
        split_uninit_off sp0 0x5b8 8 0x350 0x358, split_uninit_off sp0 0x5c0 0x10 0x340 0x350,
        split_uninit_off sp0 0x5d0 8 0x338 0x340, split_uninit_off sp0 0x5d8 0x10 0x328 0x338,
        split_uninit_off sp0 0x5e8 0x188 0x1a0 0x328, split_uninit_off sp0 0x770 0x68 0x138 0x1a0,
        show sp0 + 0#64 = sp0 by rw [BitVec.add_zero]]
      have hcopy_code : ctx ⊢ CodeAtomLoaded arm4CopyUcAtom (shiftStatesAt pl 0x88c#64) :=
        Entails.trans hcode codeAtomLoaded_arm4CopyUc
      have hcode_keep := hcode; clear hcode
      have hrbM : rbM =
          { rbM with sp := sp0, x0 := word64OfBytesLE (readSlice rest88 40 8) 0,
                     x13 := sp0 + 0x500#64, x19 := sretPtr, x21 := BitVec.ofNat 64 capDk,
                     x22 := word64OfBytesLE (readSlice rest88 16 8) 0, x23 := bufDk,
                     x24 := word64OfBytesLE (readSlice rest88 64 8) 0, x28 := pbPtr, x29 := sp0 + 0x920#64,
                     simd := { rbM.simd with v0 := word128OfBytesLE (readSlice rest88 0 16) 0,
                                             v1 := word128OfBytesLE (readSlice rest88 48 16) 0,
                                             v2 := word128OfBytesLE (readSlice rest88 24 16) 0 } } := by
        dsimp only [sp0] at *; cases rbM; cases ‹Carbon.SimdRegs›
        subst hspM hx0M hx13M hx19M hx21M hx22M hx23M hx24M hx28M hx29M hv0M hv1M hv2M; rfl
      conv in regsOwn _ => rw [hrbM]
      rw [← shiftStatesAt_addr pl (id := arm4CopyUcAtom.id) 0x88c#64 0#64 0x88c#64]
      sym_steps to 0x04; sym_branch hbr_dk
      · exfalso; exact ofNat64_ne_nicheMinus1 hdk63 ((cmn_minus1_beq_iff _).mp hbr_dk)
      · sym_steps to 0x38
        rw [shiftStatesAt_addr pl (id := arm4CopyUcAtom.id) 0x88c#64 0x38#64 0x08c4#64]
        clear hcopy_code; have hcode := hcode_keep
        refine reaches_bupd_in (hrec_pb88 (BitVec.ofNat 64 capDk) bufDk rest88 (by simp [rest88, haf48]))
          (by sep_frame; exact Entails.rfl) ?_
        have hm_rest := merge_copy_rest88 (sp0 + 0x580#64) rest88 (by simp [rest88, haf48])
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_rest ⊢
        have h580_bnd : (sp0 + 0x580#64).toNat + 0x68 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
        have h770_bnd : (sp0 + 0x770#64).toNat + 0x68 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
        have hpack_uc : (ptsToU64 (sp0 + 1408#64) .full (BitVec.ofNat 64 capDk) ∗
            ptsToU64 (sp0 + 1416#64) .full bufDk ∗
            (ptsTo (sp0 + 1424#64) .full (leBytes128 (word128OfBytesLE (readSlice rest88 0 16) 0)) ∗
              ptsToU64 (sp0 + 1440#64) .full (word64OfBytesLE (readSlice rest88 16 8) 0) ∗
              ptsTo (sp0 + 1448#64) .full (leBytes128 (word128OfBytesLE (readSlice rest88 24 16) 0)) ∗
              ptsToU64 (sp0 + 1464#64) .full (word64OfBytesLE (readSlice rest88 40 8) 0) ∗
              ptsTo (sp0 + 1472#64) .full (leBytes128 (word128OfBytesLE (readSlice rest88 48 16) 0)) ∗
              ptsToU64 (sp0 + 1488#64) .full (word64OfBytesLE (readSlice rest88 64 8) 0) ∗
              ptsTo (sp0 + 1496#64) .full (leBytes128 (word128OfBytesLE (readSlice rest88 72 16) 0))) ∗
            ucHeap) ⊢ UnchunkedEkSentCt1ReceivedPBOwn m.Block (sp0 + 0x580#64) .full u := by
          rw [hm_rest]; dsimp only [rest88, ucHeap]; simp only [List.append_assoc]
          rw [ptsTo_append (by simp [haf48]), leBytes64_length, ptsTo_append (by simp [haf48]), leBytes64_length,
            ptsTo_append (by simp [haf48]), leBytes64_length, ptsTo_append (by simp [haf48]), leBytes64_length,
            ptsTo_append (by simp [haf48]), haf48]
          have ha_pack := repack_optAuth48 m (sp0 + 1456#64) u.auth af (add_ofNat_bound hsp0_bnd (by decide)) haf
          dsimp only [UnchunkedEkSentCt1ReceivedPBOwn, SpqrByteVecOwn]
          simp only [↓reduceIte, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          refine pure_sepConj_intro_left h580_bnd ?_
          refine Entails.trans (show _ ⊢
            (ptsToU64 (sp0 + 1408#64) .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 (sp0 + 1416#64) .full bufDk ∗
              ptsTo (sp0 + 1424#64) .full (leBytes64 (BitVec.ofNat 64 u.dk.length)) ∗
              (if capDk = 0 then emp else ptsTo bufDk .full u.dk ∗
                ptsToUninit (bufDk + BitVec.ofNat 64 u.dk.length) (capDk - u.dk.length) ∗ m.Block bufDk capDk)) ∗
            ((ptsTo (sp0 + 1432#64) .full (leBytes64 (BitVec.ofNat 64 capCt1)) ∗
                ptsTo (sp0 + 1440#64) .full (leBytes64 bufCt1) ∗
                ptsTo (sp0 + 1448#64) .full (leBytes64 (BitVec.ofNat 64 u.ct1.length)) ∗
                (if capCt1 = 0 then emp else ptsTo bufCt1 .full u.ct1 ∗
                  ptsToUninit (bufCt1 + BitVec.ofNat 64 u.ct1.length) (capCt1 - u.ct1.length) ∗ m.Block bufCt1 capCt1)) ∗
              ((ptsTo (sp0 + 1456#64) .full af.bs48 ∗ optAuthHeap m u.auth af) ∗
                ptsTo (sp0 + 1504#64) .full (leBytes64 u.epoch))) by sep_perm) ?_
          refine Carbon.sepConj_mono ?_ (Carbon.sepConj_mono ?_ (Carbon.sepConj_mono ha_pack Entails.rfl))
          · refine Entails.trans ?_ (sepExists_intro _ capDk); refine Entails.trans ?_ (sepExists_intro _ bufDk)
            exact pure_sepConj_intro_left ⟨by omega, hdk_le, hdk63, hdk_ne, hdk_bnd⟩ Entails.rfl
          · refine Entails.trans ?_ (sepExists_intro _ capCt1); refine Entails.trans ?_ (sepExists_intro _ bufCt1)
            exact pure_sepConj_intro_left ⟨add_ofNat_bound hsp0_bnd (by decide), hct_le, hct63, hct_ne, hct_bnd⟩ Entails.rfl
        refine reaches_rw_in hpack_uc (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
        sym_call (ek_sent_ct1_received_from_pb_atom_ok m deps (sp0 + 0x770#64) (sp0 + 0x580#64) u
          physAvail slotsAvail (ekSentCt1RecvFromPbPhysNeed deps u) (ekSentCt1RecvFromPbSlotsNeed deps u)
          (statesSubStackNeed deps) hpl heks (Or.inl hmax_u))
        have hcs_ek := ‹CalleeSavedPreserved _ _›
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 => ?_
        refine Reaches.mono_pre
          (show _ ⊢ ⌜physAvail - ekSentCt1RecvFromPbPhysNeed deps u ≤ pa1 ∧
              slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u ≤ sa1⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_)
        refine with_cur_rb fun rbAfter hrbAfter => ?_
        have hm770 : (ptsToUninit sp0 0x580 ∗ ptsToUninit (sp0 + 1408#64) 0x68 ∗ ptsToUninit (sp0 + 1512#64) 0x188) =
            ptsToUninit sp0 0x770 := by
          have h1 := split_uninit_off sp0 0x580 0x68 0x188 0x1f0
          have h2 := split_uninit_off sp0 0 0x580 0x1f0 0x770
          rw [BitVec.add_zero] at h2
          simp only [Nat.reduceAdd] at h1 h2 ⊢
          rw [← h1, ← h2]
        refine reaches_rw_in (Entails.of_eq hm770) (by sep_frame; exact Entails.rfl) ?_
        have hopt_eq : OptDecState m v.receivingCt2 rbM.x27 w918 rbM.x20 (rbM.simd.v8.truncate 64) rbM.x25 =
            OptDecState m v.receivingCt2 rbAfter.x27 w918 rbAfter.x20 (rbAfter.simd.v8.truncate 64) rbAfter.x25 := by
          have hd8 : rbM.simd.v8.truncate 64 = rbAfter.simd.v8.truncate 64 := by
            subst hrbAfter; exact hcs_ek.d8_eq.symm
          have hx27_e : rbM.x27 = rbAfter.x27 := by subst hrbAfter; rfl
          have hx20_e : rbM.x20 = rbAfter.x20 := by subst hrbAfter; rfl
          have hx25_e : rbM.x25 = rbAfter.x25 := by subst hrbAfter; rfl
          rw [hx27_e, hx20_e, hd8, hx25_e]
        exact jump_join (exec_arm4_post_uc_08c8 deps rb0 rbAfter pbPtr sretPtr w918 pb v u
          physAvail slotsAvail pa1 sa1 hpl hcode hb hpb huc hpts
          (by subst hrbAfter; exact csStatesFrame_after_call (csStatesFrame_step hcsM _) hcs_ek)
          (by subst hrbAfter; rfl) (by subst hrbAfter; rfl) (by subst hrbAfter; rfl) hpa1 hsa1)
          (by rw [hopt_eq]; dsimp only [sp0]; sep_perm)
  · obtain ⟨d, hnot⟩ := Classical.not_forall.mp hpts
    obtain ⟨hd, hbad⟩ := Classical.not_imp.mp hnot
    dsimp only [OptPolyDecoderPBOwn]; simp only [hd]
    exact Reaches.mono_pre (by sep_perm)
      (exec_arm4_bad_ptsNeeded deps rb0 rb pbPtr sretPtr pb v d physAvail slotsAvail hpl hcode hb hr hpb hd hbad)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm4
