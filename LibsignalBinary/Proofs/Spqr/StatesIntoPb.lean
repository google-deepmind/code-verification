/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import GeneratedLean.VDec.SpqrV5StatesIntoPbDecomp
meta import Lean
meta import ProofLib.Arm64.Sep.Tactics

/-!
# SPQR `States::into_pb` ProofLib V5 Verification & Top-Level `AbiCallOk` Contracts (`StatesIntoPb`)

Verifies `spqr::v1::chunked::states::serialize::States::into_pb` (`615` ARM64 instructions,
acyclic `sret` `x8`/`x0`) via ProofLib V5 (`ProofLib.Arm64.V5`, Tier-0 `MidProg` `wpProgCall`
and `wpBlockTerm`) over `GeneratedLean.VDec.SpqrV5StatesIntoPbDecomp.spqrStatesIntoPb_l2`,
lifted to `AtomSep.AbiCallOk`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.StatesIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepImp_intro sepImp_mp
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  pers_eq_self pers_dup_box
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open AtomSep.Pure (leBytes128_append leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States ProtoPolynomialEncoder ProtoPolynomialDecoder
  spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrStatesIntoPbSym extMemcpySym
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  AuthenticatorOwn PolyEncoderOwn PolyDecoderOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  StatesOwn statesIntoPbSpec polyEncoderIntoPbCallSpec polyDecoderIntoPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU32
  relocatable_vecHdr24 relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (
  statesIntoPbAtom statesIntoPbJtAtom polyEncoderIntoPbAtom polyDecoderIntoPbAtom
  SpqrStatesIntoPbPlacement optAllocPhysCost optAllocSlotsCost
  statesIntoPbPhysNeed statesIntoPbSlotsNeed statesIntoPbStackNeed
  statesIntoPbCt1Bounded StatesIntoPbDeps
)
open LibsignalBinary.Generated.Spqr (
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
)
open GeneratedLean.VDec.SpqrV5StatesIntoPbDecomp (
  spqrStatesIntoPb_cc spqrStatesIntoPb_ccTable spqrStatesIntoPb_hints
  spqrStatesIntoPb_l2 spqrStatesIntoPb_lowerSoundWith
)
open ProofLib.V4 (
  Op Val W MemW BlockId AllocaId V4Fn V4Block CorePureOp Term
  evalCorePureOp envGet envGetList wpOps wpTerm wpBlockTerm wpFnTerm
  wpOp_load_intro wpOp_store_erased_eq wpOp_pure_erased_eq
  wpBlockTerm_eq_step wpBlockStep
)
open ProofLib.V4.Tactics (
  val_decodeLE_w64 val_decodeLE_w128 val_encodeLE_w64 val_encodeLE_w128
  wpBlockTerm_enter_erased wpOps_nil_erased
  wpTerm_ret_erased wpTerm_br_erased wpTerm_condBr_split_erased
)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg arm64V4Arch
  FrameChunksAbLayout frameChunksAb allocaRes allocaRes_singleton
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (
  MidProg progArch wpProgCall wpTerm_switch_erased wpProgCall_unfold wpProgCall_enter
)
open ProofLib.Arm64.V5 (
  Arm64ProgLinked Arm64ExtSound
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  aapcs64GprVals matchGprList_0_elim
  abiCallOk_of_wpProgCall_sret_first
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1
  Arm64ExtCallee.lowerCallsBridge
)

/-! ## 1. Arithmetic, Proto `Relocatable`, `leBytes64List`, & PB Packing Helpers -/

private theorem sepEx {α : Type*} {P : SepProp} {Φ : α → SepProp} (a : α) (h : P ⊢ Φ a) :
    P ⊢ ∃ₛ x, Φ x :=
  Entails.trans h (sepExists_intro Φ a)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left h Entails.rfl

private theorem pers_dup_self (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ ctx ∗ ctx := by
  have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
  exact Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _))
    (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))

private theorem add_bound_le {p : BitVec 64} {total k m : Nat}
    (hbnd : p.toNat + total ≤ 2 ^ 64) (hle : k + m ≤ total := by omega) :
    (p + BitVec.ofNat 64 k).toNat + m ≤ 2 ^ 64 := by
  by_cases hm : m = 0
  · subst hm; exact Nat.le_of_lt (p + BitVec.ofNat 64 k).isLt
  · have hp := p.isLt
    have hk64 : k < 2 ^ 64 := by omega
    have hsum : p.toNat + k < 2 ^ 64 := by omega
    have hmod : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    rw [BitVec.toNat_add, hmod, Nat.mod_eq_of_lt hsum]
    omega

private theorem add_align8_le {p : BitVec 64} {k total : Nat}
    (hal : p.toNat % 8 = 0) (hbnd : p.toNat + total ≤ 2 ^ 64)
    (hk8 : k % 8 = 0 := by decide) (hlt : k < total := by omega) :
    (p + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hp := p.isLt
  have hk64 : k < 2 ^ 64 := by omega
  have hsum : p.toNat + k < 2 ^ 64 := by omega
  have hmod : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  rw [BitVec.toNat_add, hmod, Nat.mod_eq_of_lt hsum]
  omega

private theorem relocatable_sepExists_bound_pure {α : Type} {n : Nat}
    {φ : α → Prop} {Body : α → BitVec 64 → SepProp}
    (hbody : ∀ x, φ x → Relocatable n (Body x)) :
    Relocatable n (fun p => ∃ₛ x, ⌜p.toNat + n ≤ 2 ^ 64 ∧ φ x⌝ ∗ Body x p) := by
  have hcore : Relocatable n (fun p => ∃ₛ x, ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ ⌜φ x⌝ ∗ Body x p) :=
    Relocatable.sepExists fun x =>
      Relocatable.bound_left (Relocatable.pure_left (φ x) fun h => hbody x h)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply sepExists_elim; intro x
    apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; intro hφ
    exact sepEx x (pure_intro_left ⟨hbnd, hφ⟩)
  · apply sepExists_elim; intro x
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hφ⟩
    exact sepEx x (Entails.trans (pure_intro_left hφ) (pure_intro_left hbnd))

private theorem relocatable_spqrNestedByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrNestedByteVecOwn block p .full vecs) := by
  unfold SpqrNestedByteVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let R : SepProp :=
    if cap = 0 then emp
    else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
         block bufPtr (cap * 24)
       else emp)
  let φ : Prop :=
    vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64
  have hcore := Relocatable.bound_left (Relocatable.pure_left φ fun _ =>
    Relocatable.frame_const R (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr
      (BitVec.ofNat 64 vecs.length)))
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply pure_sepConj_elim_left; intro hp'
    apply pure_sepConj_elim_left; intro hrest
    refine Entails.trans ?_ (pure_intro_left ⟨hp', hrest⟩)
    dsimp only [R]; sep_perm
  · dsimp only [R]
    apply pure_sepConj_elim_left; rintro ⟨hp', hrest⟩
    exact Entails.trans (by sep_perm) (Entails.trans (pure_intro_left hrest) (pure_intro_left hp'))

private theorem relocatable_protoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialEncoder) :
    Relocatable 0x38 (fun p => ProtoPolyEncoderOwn block p .full pb) := by
  unfold ProtoPolyEncoderOwn
  refine relocatable_sepExists_bound_pure fun pad hpad => ?_
  have h56 := Relocatable.seq
    (Relocatable.seq
      (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
        (relocatable_spqrNestedByteVecOwn block pb.polys))
      (relocatable_ptsToU32 pb.idx))
    (relocatable_ptsTo pad hpad)
  exact Relocatable.congr (fun p _ => ⟨by sep_perm, by sep_perm⟩) h56

private theorem relocatable_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialDecoder) :
    Relocatable 0x28 (fun p => ProtoPolyDecoderOwn block p .full pb) := by
  unfold ProtoPolyDecoderOwn
  refine relocatable_sepExists_bound_pure fun pad hpad => ?_
  have h40 := Relocatable.seq
    (Relocatable.seq
      (Relocatable.seq
        (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
          (relocatable_ptsToU32 pb.ptsNeeded))
        (relocatable_ptsToU32 pb.polys))
      (relocatable_ptsToU8 (if pb.isComplete then 1#8 else 0#8)))
    (relocatable_ptsTo pad hpad)
  exact Relocatable.congr (fun p _ => ⟨by sep_perm, by sep_perm⟩) h40

private theorem leBytes128_eq_extractLsb' (v : BitVec 128) :
    leBytes128 v = leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64) := by
  have hv : v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_append]
    by_cases h : i < 64
    · rw [dite_eq_left h, BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hi]
    · rw [dite_eq_right h, BitVec.getElem_extractLsb', show 64 + (i - 64) = i by omega,
          BitVec.getLsbD_eq_getElem hi]
  conv => lhs; rw [hv]
  exact leBytes128_append _ _

private def leBytes64List (ws : List (BitVec 64)) : List (BitVec 8) :=
  ws.flatMap leBytes64

private theorem leBytes64List_length (ws : List (BitVec 64)) :
    (leBytes64List ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [leBytes64List] at ih ⊢; omega

private theorem leBytes64List_append (xs ys : List (BitVec 64)) :
    leBytes64List (xs ++ ys) = leBytes64List xs ++ leBytes64List ys :=
  List.flatMap_append

private theorem ptsTo_leBytes64List_cons (a : BitVec 64) (w : BitVec 64) (ws : List (BitVec 64))
    (h64 : 8 + ws.length * 8 ≤ 2 ^ 64) :
    ptsTo a .full (leBytes64List (w :: ws)) =
      (ptsToU64 a .full w ∗ ptsTo (a + 8#64) .full (leBytes64List ws)) := by
  change ptsTo a .full (leBytes64 w ++ leBytes64List ws) = _
  rw [ptsTo_append (by simp [leBytes64List_length]; exact h64)]
  rfl

private theorem ptsTo_leBytes64List_singleton (a : BitVec 64) (w : BitVec 64) :
    ptsTo a .full (leBytes64List [w]) = ptsToU64 a .full w := by
  change ptsTo a .full (leBytes64 w ++ []) = _
  rw [List.append_nil]; rfl

private theorem words64_split_8 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 + n) :
    ∃ (w : BitVec 64) (rest : List (BitVec 8)),
      rest.length = n ∧ bs = leBytes64 w ++ rest := by
  refine ⟨word64OfBytesLE (bs.take 8) 0, bs.drop 8, by simp; omega, ?_⟩
  have htake : (bs.take 8).length = 8 := by simp; omega
  have hw : leBytes64 (word64OfBytesLE (bs.take 8) 0) = bs.take 8 := by
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [hw, List.take_append_drop]

private theorem bs_to_u64s : ∀ (n : Nat) {bs : List (BitVec 8)}, bs.length = n * 8 →
    ∃ ws : List (BitVec 64), ws.length = n ∧ bs = leBytes64List ws
  | 0, bs, h => ⟨[], rfl, by simp [leBytes64List, List.eq_nil_of_length_eq_zero h]⟩
  | n + 1, bs, h => by
    have h' : bs.length = 8 + n * 8 := by omega
    rcases words64_split_8 h' with ⟨w, rest, hrest, rfl⟩
    rcases bs_to_u64s n hrest with ⟨ws, hlen, rfl⟩
    exact ⟨w :: ws, by simp [hlen], rfl⟩

private theorem bs_words3 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64, bs = leBytes64List [w0, w1, w2] := by
  rcases bs_to_u64s 3 h with ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, hbs⟩

private theorem bs_words5 {bs : List (BitVec 8)} (h : bs.length = 40) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64, bs = leBytes64List [w0, w1, w2, w3, w4] := by
  rcases bs_to_u64s 5 h with ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, w3, w4, hbs⟩

private theorem bs_words6 {bs : List (BitVec 8)} (h : bs.length = 48) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64, bs = leBytes64List [w0, w1, w2, w3, w4, w5] := by
  rcases bs_to_u64s 6 h with
    ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, w3, w4, w5, hbs⟩

private theorem bs_words7 {bs : List (BitVec 8)} (h : bs.length = 56) :
    ∃ w0 w1 w2 w3 w4 w5 w6 : BitVec 64, bs = leBytes64List [w0, w1, w2, w3, w4, w5, w6] := by
  rcases bs_to_u64s 7 h with
    ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | _⟩⟩⟩⟩⟩⟩⟩, hlen, hbs⟩ <;> simp at hlen
  exact ⟨w0, w1, w2, w3, w4, w5, w6, hbs⟩

private def u64sOff (a : BitVec 64) (off : Nat) : List (BitVec 64) → SepProp
  | [] => emp
  | [w] => ptsToU64 (a + BitVec.ofNat 64 off) .full w
  | w :: ws => ptsToU64 (a + BitVec.ofNat 64 off) .full w ∗ u64sOff a (off + 8) ws

private theorem ptsTo_split_u64_3 (a w0 w1 w2 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_leBytes64List_cons _ _ _ (by simp),
      ptsTo_leBytes64List_singleton]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_u64_5 (a w0 w1 w2 w3 w4 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2, w3, w4]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_leBytes64List_cons _ _ _ (by simp),
      ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_u64_6 (a w0 w1 w2 w3 w4 w5 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2, w3, w4, w5]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_u64_7 (a w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    ptsTo a .full (leBytes64List [w0, w1, w2, w3, w4, w5, w6]) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5 ∗
       ptsToU64 (a + 48#64) .full w6) := by
  rw [ptsTo_leBytes64List_cons _ _ _ (by simp), ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private abbrev Init19 := Fin 19 → BitVec 64

private def init152 (a : BitVec 64) (u : Init19) : SepProp :=
  u64sOff a 8
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9,
     u 10, u 11, u 12, u 13, u 14, u 15, u 16, u 17, u 18]

private theorem ptsTo_split_init152 (a : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 152) :
    ptsTo (a + 8#64) .full bs ⊢ ∃ₛ u : Init19, init152 a u := by
  rcases bs_to_u64s 19 h with ⟨ws, hlen, rfl⟩
  rcases ws with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6,
    _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14,
    _ | ⟨u15, _ | ⟨u16, _ | ⟨u17, _ | ⟨u18, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  let u : Init19 :=
    ![u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]
  refine sepEx u (Entails.of_eq ?_)
  change ptsTo (a + 8#64) .full (leBytes64List
    ([u0, u1, u2, u3, u4, u5, u6] ++ [u7, u8, u9, u10, u11, u12] ++
      [u13, u14, u15, u16, u17, u18])) = _
  rw [leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]),
      leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]),
      ptsTo_split_u64_7, ptsTo_split_u64_6, ptsTo_split_u64_6]
  simp only [init152, u64sOff, u, leBytes64List_length, List.length_append, List.length_cons,
    List.length_nil, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  sep_perm

private theorem ptsTo_merge_u64_28 (a : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64) :
    u64sOff a 0
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27] =
    ptsTo a .full (leBytes64List
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27]) := by
  change _ = ptsTo a .full (leBytes64List
    ([w0, w1, w2, w3, w4, w5, w6] ++ ([w7, w8, w9, w10, w11, w12, w13] ++
      ([w14, w15, w16, w17, w18, w19, w20] ++ [w21, w22, w23, w24, w25, w26, w27]))))
  rw [leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]), ptsTo_split_u64_7,
      leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]), ptsTo_split_u64_7,
      leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]), ptsTo_split_u64_7,
      ptsTo_split_u64_7]
  simp only [u64sOff, leBytes64List_length, List.length_cons, List.length_nil,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, BitVec.add_zero]
  sep_perm

private theorem optProtoAuthenticatorOwn_some_intoPb {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) :
    OptProtoAuthenticatorOwn block ptr dq (some ((spqrAuthApi F).into_pb auth)) =
      AuthenticatorOwn block ptr dq auth := rfl

private theorem optPolyEncoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (enc : PolyEncoder) :
    OptPolyEncoderPBOwn block ptr dq (some (spqrPolyApi.encoder_into_pb enc)) =
      ProtoPolyEncoderOwn block ptr dq enc.intoPb := rfl

private theorem optPolyDecoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (dec : PolyDecoder) :
    OptPolyDecoderPBOwn block ptr dq (some (spqrPolyApi.decoder_into_pb dec)) =
      ProtoPolyDecoderOwn block ptr dq dec.intoPb := rfl

private theorem pack_u64 {a w : BitVec 64} {ws : List (BitVec 64)} {P R G : SepProp}
    (hperm : P ⊢ ptsTo a .full (leBytes64List (w :: ws)) ∗ R := by sep_frame; exact Entails.rfl)
    (h64 : 8 + ws.length * 8 ≤ 2 ^ 64 := by simp)
    (hnext : (ptsToU64 a .full w ∗ ptsTo (a + 8#64) .full (leBytes64List ws) ∗ R) ⊢ G) :
    P ⊢ G := by
  refine Entails.trans hperm ?_
  rw [ptsTo_leBytes64List_cons a w ws h64, sepConj_assoc]
  exact hnext

private theorem pack_rec {a : BitVec 64} {xs ws : List (BitVec 64)} {bs : List (BitVec 8)}
    {P H R G : SepProp} {Q : BitVec 64 → SepProp} {sz : Nat}
    (hbs : bs = leBytes64List xs)
    (hrec : ∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst)
    (hperm : P ⊢ ptsTo a .full (leBytes64List (xs ++ ws)) ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hsz : xs.length * 8 = sz := by simp)
    (h64 : xs.length * 8 + ws.length * 8 ≤ 2 ^ 64 := by simp)
    (hbnd : a.toNat + sz ≤ 2 ^ 64)
    (hnext : (Q a ∗ ptsTo (a + BitVec.ofNat 64 sz) .full (leBytes64List ws) ∗ R) ⊢ G) :
    P ⊢ G := by
  refine Entails.trans hperm ?_
  rw [leBytes64List_append, ptsTo_append (by simp [leBytes64List_length]; exact h64),
      leBytes64List_length, hsz, ← hbs]
  refine Entails.trans (by sep_perm :
      (ptsTo a .full bs ∗ ptsTo (a + BitVec.ofNat 64 sz) .full (leBytes64List ws)) ∗ H ∗ R ⊢
      (ptsTo a .full bs ∗ H) ∗ (ptsTo (a + BitVec.ofNat 64 sz) .full (leBytes64List ws) ∗ R)) ?_
  exact Entails.trans (sepConj_mono_left _ (hrec a hbnd)) hnext

private theorem pack_rec_last {a : BitVec 64} {xs : List (BitVec 64)} {bs : List (BitVec 8)}
    {P H R G : SepProp} {Q : BitVec 64 → SepProp} {sz : Nat}
    (hbs : bs = leBytes64List xs)
    (hrec : ∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst)
    (hperm : P ⊢ ptsTo a .full (leBytes64List xs) ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hbnd : a.toNat + sz ≤ 2 ^ 64)
    (hnext : (Q a ∗ R) ⊢ G) : P ⊢ G := by
  refine Entails.trans hperm ?_
  rw [← hbs]
  refine Entails.trans (by sep_perm : (ptsTo a .full bs ∗ H ∗ R) ⊢ (ptsTo a .full bs ∗ H) ∗ R) ?_
  exact Entails.trans (sepConj_mono_left _ (hrec a hbnd)) hnext

private theorem pack_pb_tagged_inner_l {P T A B E : SepProp} {φ0 φ1 φ2 : Prop}
    (h : P ⊢ T ∗ ((A ∗ B) ∗ E)) (h0 : φ0) (h1 : φ1) (h2 : φ2) :
    P ⊢ ⌜φ0⌝ ∗ T ∗ ((⌜φ1⌝ ∗ (⌜φ2⌝ ∗ A) ∗ B) ∗ E) := by
  refine Entails.trans ?_ (pure_intro_left h0)
  exact Entails.trans h
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (pure_intro_left h2)) (pure_intro_left h1))))

private theorem pack_pb_tagged_l {P T A B : SepProp} {a : BitVec 64} {tail : List (BitVec 8)}
    {n : Nat} {φ0 φ1 φ2 : Prop}
    (h : P ⊢ T ∗ ((A ∗ B) ∗ ptsTo a .full tail))
    (h0 : φ0 ∧ tail.length = n) (h1 : φ1) (h2 : φ2) :
    P ⊢ ∃ₛ t : List (BitVec 8),
      ⌜φ0 ∧ t.length = n⌝ ∗ T ∗ ((⌜φ1⌝ ∗ (⌜φ2⌝ ∗ A) ∗ B) ∗ ptsTo a .full t) :=
  sepEx tail (pack_pb_tagged_inner_l h h0 h1 h2)

private theorem pack_pb_tagged_r {P T A B : SepProp} {a : BitVec 64} {tail : List (BitVec 8)}
    {n : Nat} {φ0 φ1 φ2 : Prop}
    (h : P ⊢ T ∗ ((A ∗ B) ∗ ptsTo a .full tail))
    (h0 : φ0 ∧ tail.length = n) (h1 : φ1) (h2 : φ2) :
    P ⊢ ∃ₛ t : List (BitVec 8),
      ⌜φ0 ∧ t.length = n⌝ ∗ T ∗ ((⌜φ1⌝ ∗ A ∗ (⌜φ2⌝ ∗ B)) ∗ ptsTo a .full t) := by
  refine sepEx tail (Entails.trans ?_ (pure_intro_left h0))
  exact Entails.trans h
    (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ (pure_intro_left h2)) (pure_intro_left h1))))

private theorem pack_pb_tagged_1 {P T A : SepProp} {a : BitVec 64} {tail : List (BitVec 8)}
    {n : Nat} {φ0 φ1 : Prop}
    (h : P ⊢ T ∗ (A ∗ ptsTo a .full tail))
    (h0 : φ0 ∧ tail.length = n) (h1 : φ1) :
    P ⊢ ∃ₛ t : List (BitVec 8),
      ⌜φ0 ∧ t.length = n⌝ ∗ T ∗ ((⌜φ1⌝ ∗ A) ∗ ptsTo a .full t) := by
  refine sepEx tail (Entails.trans ?_ (pure_intro_left h0))
  exact Entails.trans h (sepConj_mono_right _ (sepConj_mono_left _ (pure_intro_left h1)))

/-! ## 2. ProofLib V5 Word-Cell `wpOps` Rules, Uninit Carving, & Mixed-Width Stepper -/

private theorem v5_conseq {P P' G : SepProp} (h : P ⊢ P') (hnext : P' ⊢ G) : P ⊢ G :=
  Entails.trans h hnext

private theorem v5_exists_left {α : Type*} {P : α → SepProp} {G : SepProp}
    (h : ∀ x, P x ⊢ G) : (∃ₛ x, P x) ⊢ G :=
  sepExists_elim h

private theorem v5_pure_left {φ : Prop} {P G : SepProp}
    (h : φ → P ⊢ G) : (⌜φ⌝ ∗ P) ⊢ G :=
  pure_sepConj_elim_left h

private theorem v5_drop_pure {φ : Prop} {P R G : SepProp}
    (h : P ⊢ ⌜φ⌝ ∗ R) (hn : R ⊢ G) : P ⊢ G :=
  Entails.trans h (pure_sepConj_elim_left fun _ => hn)

private theorem v5_bupd_conseq {P Q G : SepProp} [hElim : AtomSep.IPM.ElimBupd G]
    (h : P ⊢ |==> Q) (hnext : Q ⊢ G) : P ⊢ G :=
  Entails.trans h (Entails.trans (bupd_mono hnext) hElim.elim_bupd)

private theorem bupd_carve_u64 {P R : SepProp} {a target v : BitVec 64}
    (ha : a = target) (hent : P ⊢ ptsToU64 a .full v ∗ R) :
    P ⊢ |==> (ptsToUninit target 8 ∗ R) := by
  subst ha
  exact Entails.trans hent
    (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full a (leBytes64 v))) (bupd_frame_r _ R))

private theorem bupd_carve_uninit_exact {P R : SepProp} {a target : BitVec 64} {n : Nat}
    (ha : a = target) (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target n ∗ R) := by
  subst ha; exact Entails.trans hent (bupd_intro _)

private theorem bupd_carve_uninit_left {P R : SepProp} {a target aHi : BitVec 64} {n w nHi : Nat}
    (ha : a = target) (hn : w + nHi = n) (h64 : w + nHi ≤ 2 ^ 64)
    (hHi : target + BitVec.ofNat 64 w = aHi)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit aHi nHi ∗ R)) := by
  subst ha; subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64, hHi, sepConj_assoc]
  exact Entails.rfl

private theorem bupd_carve_uninit_right {P R : SepProp} {a target : BitVec 64} {n nLo w : Nat}
    (hn : nLo + w = n) (h64 : nLo + w ≤ 2 ^ 64)
    (hMid : a + BitVec.ofNat 64 nLo = target)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit a nLo ∗ R)) := by
  subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64, hMid]
  sep_perm

private theorem bupd_carve_uninit_mid {P R : SepProp} {a target aHi : BitVec 64} {n nLo w nHi : Nat}
    (hn : nLo + (w + nHi) = n) (h64a : nLo + (w + nHi) ≤ 2 ^ 64) (h64b : w + nHi ≤ 2 ^ 64)
    (hMid : a + BitVec.ofNat 64 nLo = target)
    (hHi : target + BitVec.ofNat 64 w = aHi)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit a nLo ∗ ptsToUninit aHi nHi ∗ R)) := by
  subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64a, hMid, ptsToUninit_add h64b, hHi]
  sep_perm

private theorem bupd_carve_join {P R1 R2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 n : Nat}
    (hn : n1 + n2 = n) (h64 : n1 + n2 ≤ 2 ^ 64)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2)
    (h1 : P ⊢ |==> (ptsToUninit a1 n1 ∗ R1))
    (h2 : R1 ⊢ |==> (ptsToUninit a2 n2 ∗ R2)) :
    P ⊢ |==> (ptsToUninit a1 n ∗ R2) := by
  subst hn
  have hstep : (ptsToUninit a1 n1 ∗ R1) ⊢ |==> (ptsToUninit a1 (n1 + n2) ∗ R2) := by
    refine Entails.trans (sepConj_mono_right _ h2) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [ptsToUninit_add h64, ha2, sepConj_assoc]
    exact Entails.rfl
  exact Entails.trans h1 (Entails.trans (bupd_mono hstep) (Entails.of_eq (bupd_trans _)))

private theorem ptsTo_to_uninit_of_len {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by
  rw [← hlen]; exact ptsTo_uninit_of_full a bs

private theorem v5_bupd_ptsTo_uninit {G P R : SepProp} [AtomSep.IPM.ElimBupd G]
    {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo a .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsToUninit a n ∗ R) ⊢ G) :
    P ⊢ G :=
  v5_bupd_conseq
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_to_uninit_of_len hlen))
      (bupd_frame_r _ R)))
    hnext

private theorem v5_reloc_focus {G : SepProp}
    {sz : Nat} {Q : BitVec 64 → SepProp} {ptr : BitVec 64} {P R : SepProp}
    (hrel : Relocatable sz Q)
    (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hperm : P ⊢ Q ptr ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst) →
      (ptsTo ptr .full bs ∗ H ∗ R) ⊢ G) :
    P ⊢ G := by
  refine Entails.trans (Entails.trans hperm (sepConj_mono_left R (hrel ptr hbnd))) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H
  let φ := bs.length = sz ∧
    ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst
  refine Entails.trans
    (by sep_perm : ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ (ptsTo ptr .full bs ∗ H ∗ R))
    (pure_sepConj_elim_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec)

private theorem v5_reloc_reconstruct {G : SepProp} {Q : SepProp} {a : BitVec 64}
    {bs : List (BitVec 8)} {H P R : SepProp}
    (hrec : (ptsTo a .full bs ∗ H) ⊢ Q)
    (hperm : P ⊢ ptsTo a .full bs ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (Q ∗ R) ⊢ G) :
    P ⊢ G :=
  Entails.trans (Entails.trans hperm (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (sepConj_mono_left R hrec))) hnext

/-! ### `progArch arm64V4Arch` Erased `wpOps` / `wpBlockTerm` Stepping Lemmas -/

section ProgArchRules

variable {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}

private theorem v5_wpOps_pure_eq {pOp : CorePureOp} {argVars : List Nat} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp} {v : Val}
    (hv : evalCorePureOp ext.symAddr ab cfg.tlsBase pOp (envGetList env argVars) = v)
    (hnext : P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest (v :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.pure pOp argVars :: rest) env k := by
  dsimp only [wpOps]
  have hEq := wpOp_pure_erased_eq
    (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    (envCtx := ext) (cfg := cfg) (ab := ab) (onExit := fun o _ => onExit o)
    (pop := pOp) (args := argVars) (env := env)
    (k := fun env' => wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest env' k)
  rw [hEq]
  change P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    .erased ext cfg ab (fun o _ => onExit o) rest
    (evalCorePureOp ext.symAddr ab cfg.tlsBase pOp (envGetList env argVars) :: env) k
  rw [hv]; exact hnext

private theorem v5_wpOps_load64_u64 {addrVar : Nat} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P R : SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = a)
    (hent : P ⊢ ptsToU64 a dq v ∗ R)
    (hnext : (ptsToU64 a dq v ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 v :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans hent ?_
  have hIntro := wpOp_load_intro
    (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    .erased ext cfg ab (fun o _ => onExit o) .w64 addrVar env
    (fun env' => wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest env' k)
    dq (leBytes64 v) (by simp) (P := R)
    (by
      rw [hAddr, val_decodeLE_w64]
      change (R ∗ ptsToU64 a dq v) ⊢ _
      exact Entails.trans (by sep_perm) hnext)
  rw [hAddr] at hIntro
  change (emp ∗ (ptsToU64 a dq v ∗ R)) ⊢ _ at hIntro
  rw [emp_sepConj] at hIntro
  exact hIntro

private theorem v5_wpOps_load128_u64 {addrVar : Nat} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P R : SepProp} {c1 c2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 64}
    (h1 : (envGet env addrVar).as64 = c1) (h2 : c1 + 8#64 = c2)
    (hent : P ⊢ ptsToU64 c1 dq v1 ∗ ptsToU64 c2 dq v2 ∗ R)
    (hnext : (ptsToU64 c1 dq v1 ∗ ptsToU64 c2 dq v2 ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.v128 (v2 ++ v1) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.load .w128 addrVar :: rest) env k := by
  have hmerge : ptsTo c1 dq (leBytes128 (v2 ++ v1)) = (ptsToU64 c1 dq v1 ∗ ptsToU64 c2 dq v2) := by
    rw [leBytes128_append, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, h2]; rfl
  refine Entails.trans hent (Entails.trans (by rw [← sepConj_assoc, ← hmerge]; exact Entails.rfl) ?_)
  have hIntro := wpOp_load_intro
    (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    .erased ext cfg ab (fun o _ => onExit o) .w128 addrVar env
    (fun env' => wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest env' k)
    dq (leBytes128 (v2 ++ v1)) (by simp) (P := R)
    (by
      rw [h1, val_decodeLE_w128]
      change (R ∗ ptsTo c1 dq (leBytes128 (v2 ++ v1))) ⊢ _
      rw [hmerge]
      exact Entails.trans (by sep_perm) hnext)
  rw [h1] at hIntro
  change (emp ∗ (ptsTo c1 dq (leBytes128 (v2 ++ v1)) ∗ R)) ⊢ _ at hIntro
  rw [emp_sepConj] at hIntro
  exact hIntro

private theorem ptsTo_discarded_subslice (base : BitVec 64) (bs : List (BitVec 8))
    (off len : Nat) (hsub : off + len ≤ bs.length) (hlen64 : bs.length ≤ 2 ^ 64 := by decide) :
    ptsTo base .discarded bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len) := by
  let pre := bs.take off
  let mid := (bs.drop off).take len
  let suf := bs.drop (off + len)
  have hpre_len : pre.length = off := by simp [pre]; omega
  have hmid_len : mid.length = len := by simp [mid]; omega
  have hbs_eq : bs = pre ++ (mid ++ suf) := by
    simp only [pre, mid, suf]
    rw [← List.append_assoc]
    have hdrop : (bs.drop off).take len ++ bs.drop (off + len) = bs.drop off := by
      simp
    rw [List.append_assoc, hdrop, List.take_append_drop]
  have hlen_parts : pre.length + (mid.length + suf.length) = bs.length := by
    have h := congrArg List.length hbs_eq
    simp only [List.length_append] at h
    exact h.symm
  have hsplit : ptsTo base .discarded bs =
      (ptsTo base .discarded pre ∗
       ptsTo (base + BitVec.ofNat 64 off) .discarded mid ∗
       ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) .discarded suf) := by
    conv => lhs; rw [hbs_eq]
    rw [ptsTo_append (by simp only [List.length_append]; omega), hpre_len,
        ptsTo_append (by omega), hmid_len]
  rw [hsplit]
  exact Entails.trans (sepConj_elim_right _ _) (AtomSep.IPM.IpmLogic.sepConj_elim_left _ _)

private theorem v5_wpOps_store64_bupd {addrVar valVar : Nat} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P R : SepProp} {a newV : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 newV)
    (hcarve : P ⊢ |==> (ptsToUninit a 8 ∗ R))
    (hnext : (ptsToU64 a .full newV ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.store .w64 addrVar valVar :: rest) env k := by
  dsimp only [wpOps]
  have hEq := wpOp_store_erased_eq
    (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    (envCtx := ext) (cfg := cfg) (ab := ab) (onExit := fun o _ => onExit o)
    (w := .w64) (addr := addrVar) (val := valVar) (env := env)
    (k := fun env' => wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest env' k)
  rw [hEq]
  rw [hAddr, hVal, val_encodeLE_w64]
  exact Entails.trans hcarve (bupd_mono (AtomSep.sepConj_mono
    (AtomSep.sepOr_intro_left _ _)
    (sepImp_intro (by
      change (R ∗ ptsToU64 a .full newV) ⊢ _
      exact Entails.trans (by sep_perm) hnext))))

private theorem v5_wpOps_store128_bupd {addrVar valVar : Nat} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P R : SepProp} {c1 c2 lo hi : BitVec 64} {v128 : BitVec 128}
    (hAddr : (envGet env addrVar).as64 = c1)
    (ha2 : c1 + 8#64 = c2)
    (hVal : envGet env valVar = .v128 v128)
    (hv : leBytes128 v128 = leBytes64 lo ++ leBytes64 hi)
    (hcarve : P ⊢ |==> (ptsToUninit c1 16 ∗ R))
    (hnext : (ptsToU64 c1 .full lo ∗ ptsToU64 c2 .full hi ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.store .w128 addrVar valVar :: rest) env k := by
  dsimp only [wpOps]
  have hEq := wpOp_store_erased_eq
    (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    (envCtx := ext) (cfg := cfg) (ab := ab) (onExit := fun o _ => onExit o)
    (w := .w128) (addr := addrVar) (val := valVar) (env := env)
    (k := fun env' => wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest env' k)
  rw [hEq]
  rw [hAddr, hVal, val_encodeLE_w128]
  refine Entails.trans hcarve (bupd_mono (AtomSep.sepConj_mono
    (AtomSep.sepOr_intro_left _ _)
    (sepImp_intro ?_)))
  change (R ∗ ptsTo c1 .full (leBytes128 v128)) ⊢ _
  rw [hv, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ha2]
  exact Entails.trans (by sep_perm) hnext

private theorem v5_wpOps_undef {ty : ProofLib.V4.Ty} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hCont : ∀ v : Val, v.ty = ty → P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest (v :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.undef ty :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_undef_erased
    (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o)) hCont

private theorem v5_wpOps_load_materialize {w : ProofLib.V4.MemW} {addrVar : Nat} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P R : SepProp} {addr : BitVec 64} {len : Nat}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k :=
  Entails.trans hperm
    ((ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad P_prog ext cfg ab
      (fun o _ => onExit o) w addrVar rest env k).elim_uninit addr len R hCont)

private theorem v5_wpOps_nil_br {bid tgt : BlockId} {argVars : List Nat} {env : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.br tgt argVars) env') :=
  wpOps_nil_erased (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    (wpTerm_br_erased (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o)) h)

private theorem v5_wpOps_nil_condBr {bid tId fId : BlockId} {condVar : Nat}
    {tArgs fArgs : List Nat} {env : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp} {P : SepProp}
    (hT : (envGet env condVar).asBool = true → P ⊢ jump tId (envGetList env tArgs))
    (hF : (envGet env condVar).asBool = false → P ⊢ jump fId (envGetList env fArgs)) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.condBr condVar tId tArgs fId fArgs) env') :=
  wpOps_nil_erased (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    (wpTerm_condBr_split_erased
      (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o)) hT hF)

private theorem v5_wpOps_nil_ret {bid : BlockId} {retVars : List Nat} {env : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp} {P : SepProp}
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.ret retVars) env') :=
  wpOps_nil_erased (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    (wpTerm_ret_erased (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o)) h)

private theorem v5_wpOps_nil_switch {bid tgt : BlockId} {scrutVar : Nat}
    {arms : List (BlockId × List Nat)} {defTgt : Option (BlockId × List Nat)}
    {argVars : List Nat} {idx : Nat} {vals env : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp} {P : SepProp}
    (hScrut : (envGet env scrutVar).asNat = idx)
    (hTarget : (arms[idx]? <|> defTgt) = some (tgt, argVars))
    (hVals : envGetList env argVars = vals)
    (hJump : P ⊢ jump tgt vals) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.switch scrutVar arms defTgt) env') :=
  wpOps_nil_erased (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
    (wpTerm_switch_erased (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      hScrut hTarget hVals hJump)

private theorem v5_wpBlock_bupd_of_ops {fn : V4Fn} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    [hElim : AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) blk.ops args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
          .erased ext bid
          (wpBlockTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
            .erased ext cfg fn ab post tailPost (fun o _ => onExit o))
          post tailPost blk.term env'))] :
    (|==> wpBlockTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg fn ab post tailPost (fun o _ => onExit o) bid args) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg fn ab post tailPost (fun o _ => onExit o) bid args := by
  have heq :
      wpBlockTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg fn ab post tailPost (fun o _ => onExit o) bid args =
      wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) blk.ops args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
          .erased ext bid
          (wpBlockTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
            .erased ext cfg fn ab post tailPost (fun o _ => onExit o))
          post tailPost blk.term env') := by
    have hstep := wpBlockTerm_eq_step
      (A := progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := fn) (ab := ab)
      (post := post) (tailPost := tailPost) (onExit := fun o _ => onExit o)
      (blkId := bid) (args := args)
    rw [hstep]
    simp only [wpBlockStep, hBlk, (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o)).emitLeak_erased]
    exact emp_sepConj _
  rw [heq]
  exact hElim.elim_bupd

private theorem v5_wpBlock_elimBupd_of_ops {fn : V4Fn} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    [hElim : AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) blk.ops args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
          .erased ext bid
          (wpBlockTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
            .erased ext cfg fn ab post tailPost (fun o _ => onExit o))
          post tailPost blk.term env'))] :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg fn ab post tailPost (fun o _ => onExit o) bid args) :=
  ⟨v5_wpBlock_bupd_of_ops hBlk⟩

private theorem v5_wpOps_nil_br_vals {bid tgt : BlockId} {argVars : List Nat} {env vals : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp} {P : SepProp}
    (hVals : envGetList env argVars = vals)
    (h : P ⊢ jump tgt vals) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.br tgt argVars) env') := by
  rw [← hVals] at h
  exact v5_wpOps_nil_br h

private theorem v5_wpOps_nil_condBr_vals {bid tId fId : BlockId} {condVar : Nat}
    {tArgs fArgs : List Nat} {env : List Val} {cond : Bool} {tVals fVals : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp} {P : SepProp}
    (hCond : (envGet env condVar).asBool = cond)
    (hTvals : envGetList env tArgs = tVals) (hFvals : envGetList env fArgs = fVals)
    (hT : cond = true → P ⊢ jump tId tVals)
    (hF : cond = false → P ⊢ jump fId fVals) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.condBr condVar tId tArgs fId fArgs) env') :=
  v5_wpOps_nil_condBr
    (fun h => by rw [hTvals]; exact hT (hCond.symm.trans h))
    (fun h => by rw [hFvals]; exact hF (hCond.symm.trans h))

private theorem v5_wpOps_nil_ret_vals {bid : BlockId} {retVars : List Nat} {env vals : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp} {P : SepProp}
    (hVals : envGetList env retVars = vals)
    (h : P ⊢ post vals) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.ret retVars) env') := by
  rw [← hVals] at h
  exact v5_wpOps_nil_ret h

private theorem v5_wpTerm_ret_elim_bupd {bid : BlockId} {retVars : List Nat} {env : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    [hPost : AtomSep.IPM.ElimBupd (post (envGetList env retVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext bid jump post tailPost (.ret retVars) env) := by
  constructor
  dsimp only [wpTerm]
  exact hPost.elim_bupd

end ProgArchRules

local instance instElimBupdProgWpOpsPure
    {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExitFull : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {pOp : CorePureOp} {argVars : List Nat} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    [hRest : AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExitFull)
        .erased ext cfg ab onExitFull rest
        (evalCorePureOp ext.symAddr ab cfg.tlsBase pOp (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExitFull)
        .erased ext cfg ab onExitFull (.pure pOp argVars :: rest) env k) := by
  constructor
  dsimp only [wpOps]
  have hEq := wpOp_pure_erased_eq
    (A := progArch arm64V4Arch .erased P_prog ext cfg onExitFull)
    (envCtx := ext) (cfg := cfg) (ab := ab) (onExit := onExitFull)
    (pop := pOp) (args := argVars) (env := env)
    (k := fun env' => wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExitFull)
      .erased ext cfg ab onExitFull rest env' k)
  rw [hEq]
  exact hRest.elim_bupd

local instance instElimBupdAtomSepBupd (P : SepProp) :
    AtomSep.IPM.ElimBupd (|==> P) :=
  ⟨AtomSep.IPM.IpmLogic.bupd_idemp P⟩

local instance instElimBupdProgWpTermRet
    {A : ProofLib.V4.V4Arch SepProp} {ext : A.EnvCtx}
    {bid : BlockId} {retVars : List Nat} {env : List Val}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    [hPost : AtomSep.IPM.ElimBupd (post (envGetList env retVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm A .erased ext bid jump post tailPost (.ret retVars) env) :=
  ⟨by dsimp only [wpTerm]; exact hPost.elim_bupd⟩

/-! ### Fast O(depth) Separation-Logic Tree Pulling & Reassociation (Zero `SepTree`) -/

private theorem sep_pull_here_r {x a : SepProp} : x ∗ a = a ∗ x :=
  AtomSep.sepConj_comm x a

private theorem sep_pull_right {x Q a R : SepProp} (h : Q = a ∗ R) : x ∗ Q = a ∗ (x ∗ R) := by
  rw [h, ← sepConj_assoc, AtomSep.sepConj_comm x a, sepConj_assoc]

private theorem sep_pull_left {Q y a R : SepProp} (h : Q = a ∗ R) : Q ∗ y = a ∗ (R ∗ y) := by
  rw [h, sepConj_assoc]

private theorem sep_congr_r {a P Q : SepProp} (h : P = Q) : a ∗ P = a ∗ Q :=
  congrArg (AtomSep.sepConj a) h

private inductive FastSepTree where
  | leaf (p : SepProp)
  | node (l r : FastSepTree)

private def FastSepTree.eval : FastSepTree → SepProp
  | .leaf p => p
  | .node l r => l.eval ∗ r.eval

private def FastSepTree.flatAcc : FastSepTree → List SepProp → List SepProp
  | .leaf p, acc => p :: acc
  | .node l r, acc => l.flatAcc (r.flatAcc acc)

private def fastSepListEval : List SepProp → SepProp
  | [] => emp
  | [p] => p
  | p :: ps => p ∗ fastSepListEval ps

private theorem fastSepListEval_cons (p : SepProp) (ps : List SepProp) :
    fastSepListEval (p :: ps) = p ∗ fastSepListEval ps := by
  cases ps with
  | nil => exact (sepConj_emp p).symm
  | cons _ _ => rfl

private theorem fastSepTree_eval_flatAcc (t : FastSepTree) (acc : List SepProp) :
    fastSepListEval (t.flatAcc acc) = t.eval ∗ fastSepListEval acc := by
  induction t generalizing acc with
  | leaf p => exact fastSepListEval_cons p acc
  | node l r ihl ihr =>
    dsimp only [FastSepTree.flatAcc, FastSepTree.eval]
    rw [ihl, ihr, sepConj_assoc]

private theorem fastSepTree_reassoc {t1 t2 : FastSepTree}
    (h : t1.flatAcc [] = t2.flatAcc []) : t1.eval = t2.eval := by
  have h1 := fastSepTree_eval_flatAcc t1 []
  have h2 := fastSepTree_eval_flatAcc t2 []
  rw [h] at h1
  have h3 : t1.eval ∗ emp = t2.eval ∗ emp := h1.symm.trans h2
  rwa [sepConj_emp, sepConj_emp] at h3

/-! ### Compact V5 Mixed-Width (`ptsToU64` + `ptsToUninit` + `w128`) Stepper -/

section V5Stepper
open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def valTy : Expr := mkConst ``ProofLib.V4.Val
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp
private meta def fullC : Expr := mkConst ``AtomSep.Dfrac.full
private meta def w64C : Expr := mkConst ``ProofLib.V4.W.w64

private meta def mkBv64OfNat (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)

private meta def mkSepConj (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkPtsToU64 (a dq v : Expr) : Expr := mkApp3 (mkConst ``AtomSep.ptsToU64) a dq v
private meta def mkPtsToUninit (a : Expr) (n : Nat) : Expr :=
  mkApp2 (mkConst ``AtomSep.ptsToUninit) a (mkNatLit n)
private meta def mkValCons (v env : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) valTy v env
private meta def mkValI64 (v : Expr) : Expr :=
  mkApp2 (mkConst ``ProofLib.V4.Val.int) w64C v
private meta def mkEqRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let check (e : Expr) : MetaM (Option Nat) := do
    match e.cleanupAnnotations with
    | .lit (.natVal n) => return some n
    | e =>
      if e.isConstOf ``Nat.zero then return some 0
      else if e.isAppOfArity ``Nat.succ 1 then return (← getNatLit? e.appArg!).map (· + 1)
      else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
      else if e.isAppOfArity ``HAdd.hAdd 6 then
        match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
        | some a, some b => return some (a + b)
        | _, _ => return none
      else if e.isAppOfArity ``Nat.add 2 then
        match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
        | some a, some b => return some (a + b)
        | _, _ => return none
      else return none
  if let some n ← check e then return some n
  let e' := (← whnf e).cleanupAnnotations
  if e' == e then return none
  check e'

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else acc.push e

private meta partial def getEnvElem? (env : Expr) (idx : Nat) : Option Expr :=
  let env := env.cleanupAnnotations
  if env.isAppOfArity ``List.cons 3 then
    if idx == 0 then some (env.getArg! 1) else getEnvElem? (env.getArg! 2) (idx - 1)
  else none

private meta partial def getNatList? (e : Expr) : MetaM (Option (List Nat)) := do
  let mut e := e.cleanupAnnotations
  if !e.isAppOfArity ``List.nil 1 && !e.isAppOfArity ``List.cons 3 then
    e := (← whnf e).cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then return some []
  else if e.isAppOfArity ``List.cons 3 then
    let some h ← getNatLit? (e.getArg! 1) | return none
    let some t ← getNatList? (e.getArg! 2) | return none
    return some (h :: t)
  else return none

private meta def mkValListExpr (vals : List Expr) : Expr :=
  vals.foldr mkValCons (mkApp (mkConst ``List.nil [Level.zero]) valTy)

private meta def mkBv64Canon (root : Expr) (off : Nat) : MetaM Expr :=
  if off == 0 then pure root else mkAppM ``HAdd.hAdd #[root, mkBv64OfNat off]

private meta def mkLePow64Proof (n : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])

private meta def getBv64Lit? (e : Expr) : MetaM (Option UInt64) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``OfNat.ofNat 3 then
    return (← getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then return (← getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then return (← getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else return none
  else return none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × UInt64 × Bool × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k ← getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kOut := if isAdd then k0 + k else k0 - k
      let hres := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kOut.toNat)
      let cname := if isAdd then ``AtomSep.bv64_canon_add else ``AtomSep.bv64_canon_sub
      return (root, kOut, isC,
        mkApp7 (mkConst cname) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kOut.toNat) h1 hres)
    else return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    if let some decl := (← getLCtx).find? fid then
      if let some val := decl.value? then
        let (root, k0, isC, hVal) ← canonBv64 val (fuel - 1)
        if k0 != 0 || !isC then return (root, k0, isC, hVal)
  return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private meta def proveBv64Eq (lhs rhs : Expr) : MetaM Expr := do
  if lhs == rhs then return mkEqRefl bv64Ty lhs
  if ← withReducible (isDefEq lhs rhs) then return mkEqRefl bv64Ty lhs
  let (rL, oL, _, hL) ← canonBv64 lhs
  let (rR, oR, _, hR) ← canonBv64 rhs
  if oL == oR then
    if ← withReducible (isDefEq rL rR) then
      return mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
        lhs rhs rL rR (mkNatLit oL.toNat) hL hR (mkEqRefl bv64Ty rL)
  throwError "v5_w64: cannot prove `{lhs} = {rhs}`"

private meta def proveAddOff (base target : Expr) (k : Nat) : MetaM Expr := do
  proveBv64Eq (← mkAppM ``HAdd.hAdd #[base, mkBv64OfNat k]) target

private meta partial def sepDepth (e : Expr) : Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    1 + Nat.max (sepDepth (e.getArg! 0)) (sepDepth (e.getArg! 1))
  else 0

private meta partial def rawFastSepTree (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    mkApp2 (mkConst ``FastSepTree.node) (rawFastSepTree (e.getArg! 0)) (rawFastSepTree (e.getArg! 1))
  else mkApp (mkConst ``FastSepTree.leaf) e

private meta partial def balFastSepTree (atoms : Array Expr) (lo hi : Nat) : Expr × Expr :=
  if lo + 1 ≥ hi then
    let a := atoms[lo]!
    (mkApp (mkConst ``FastSepTree.leaf) a, a)
  else
    let mid := (lo + hi) / 2
    let (tl, el) := balFastSepTree atoms lo mid
    let (tr, er) := balFastSepTree atoms mid hi
    (mkApp2 (mkConst ``FastSepTree.node) tl tr, mkSepConj el er)

private meta def mkSepListExpr (atoms : Array Expr) : Expr :=
  atoms.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) sepPropTy a acc)
    (mkApp (mkConst ``List.nil [Level.zero]) sepPropTy)

private meta def balanceSepTree (P : Expr) : Expr × Expr :=
  let atoms := collectSepAtoms P
  if atoms.size ≤ 1 then (P, mkEqRefl sepPropTy P)
  else
    let t1 := rawFastSepTree P
    let (t2, Pbal) := balFastSepTree atoms 0 atoms.size
    let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
    let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr atoms))
    (Pbal, hEq)

private meta partial def pullSingleAtomEqAux (useDefEq : Bool) (P target : Expr) :
    MetaM (Option (Option Expr × Expr)) := do
  let P := P.cleanupAnnotations
  if P == target then
    return some (none, mkEqRefl sepPropTy P)
  if P.isAppOfArity ``AtomSep.sepConj 2 then
    let l := P.getArg! 0; let r := P.getArg! 1
    match ← pullSingleAtomEqAux useDefEq l target with
    | some (none, _) => return some (some r, mkEqRefl sepPropTy P)
    | some (some lRem, hL) =>
      return some (some (mkSepConj lRem r),
        mkApp5 (mkConst ``sep_pull_left) l r target lRem hL)
    | none =>
      match ← pullSingleAtomEqAux useDefEq r target with
      | some (none, _) => return some (some l, mkApp2 (mkConst ``sep_pull_here_r) l r)
      | some (some rRem, hR) =>
        return some (some (mkSepConj l rRem),
          mkApp5 (mkConst ``sep_pull_right) l r target rRem hR)
      | none => return none
  else if useDefEq then
    if ← withReducible (isDefEq P target) then
      return some (none, mkEqRefl sepPropTy P)
    else return none
  else return none

private meta def pullSingleAtomEq (P target : Expr) : MetaM (Option (Option Expr × Expr)) := do
  if let some res ← pullSingleAtomEqAux false P target then return some res
  pullSingleAtomEqAux true P target

private meta def eqTransOpt (a b c : Expr) (hab? : Option Expr) (hbc : Expr) : Expr :=
  match hab? with
  | none => hbc
  | some hab =>
    if hbc.isAppOfArity ``Eq.refl 2 then hab
    else mkEqTrans sepPropTy a b c hab hbc

private meta def pullAtomFront (P a : Expr) : MetaM (Expr × Expr) := do
  let (P0, hBal?) := if sepDepth P > 12 then
    let (Pb, hb) := balanceSepTree P; (Pb, some hb)
  else (P, none)
  if let some (rem?, hPull) ← pullSingleAtomEq P0 a then
    match rem? with
    | some R =>
      let hFull := eqTransOpt P P0 (mkSepConj a R) hBal? hPull
      return (R, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a R) hFull)
    | none =>
      let hFull := eqTransOpt P P0 a hBal? hPull
      let empE := mkConst ``AtomSep.emp
      let hEmp := mkApp (mkConst ``AtomSep.sepConj_emp) a
      let hEq := mkEqTrans sepPropTy P a (mkSepConj a empE) hFull
        (mkApp4 (mkConst ``Eq.symm [Level.one]) sepPropTy (mkSepConj a empE) a hEmp)
      return (empE, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a empE) hEq)
  let pullRes ← AtomSep.pullAtomsToFront P a (dupPersistent := false)
  let R := pullRes.frameExpr
  return (R, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a R) pullRes.eqProof)

private meta def pullPairFront (P a1 a2 : Expr) : MetaM (Expr × Expr) := do
  let (P0, hBal?) := if sepDepth P > 12 then
    let (Pb, hb) := balanceSepTree P; (Pb, some hb)
  else (P, none)
  if let some (some R1, h1) ← pullSingleAtomEq P0 a1 then
    if let some (some R2, h2) ← pullSingleAtomEq R1 a2 then
      let rhsP := mkSepConj a1 (mkSepConj a2 R2)
      let hStep := if h2.isAppOfArity ``Eq.refl 2 then h1
        else mkEqTrans sepPropTy P0 (mkSepConj a1 R1) rhsP h1
          (mkApp4 (mkConst ``sep_congr_r) a1 R1 (mkSepConj a2 R2) h2)
      let hFull := eqTransOpt P P0 rhsP hBal? hStep
      return (R2, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhsP hFull)
  let pair := mkSepConj a1 a2
  let pullRes ← AtomSep.pullAtomsToFront P pair (dupPersistent := false)
  let frameR := pullRes.frameExpr; let rhsP := mkSepConj a1 (mkSepConj a2 frameR)
  let eqFull := mkEqTrans sepPropTy P (mkSepConj pair frameR) rhsP pullRes.eqProof
    (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 a2 frameR)
  return (frameR, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhsP eqFull)

private meta partial def collectQTargets (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Option (Array Expr × Option Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if e.isMVar then
    return some (acc, some e)
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let l := e.getArg! 0; let r := e.getArg! 1
    let some (acc1, mvL) ← collectQTargets l acc | return none
    if mvL.isSome then return none
    collectQTargets r acc1
  else
    return some (acc.push e, none)

private meta partial def rawFastSepTreeWithStop (e : Expr) (stopLeaf? : Option Expr) : Expr :=
  let e := e.cleanupAnnotations
  match stopLeaf? with
  | some s =>
    if e == s then mkApp (mkConst ``FastSepTree.leaf) e
    else if e.isAppOfArity ``AtomSep.sepConj 2 then
      mkApp2 (mkConst ``FastSepTree.node)
        (rawFastSepTreeWithStop (e.getArg! 0) stopLeaf?)
        (rawFastSepTreeWithStop (e.getArg! 1) stopLeaf?)
    else mkApp (mkConst ``FastSepTree.leaf) e
  | none => rawFastSepTree e

private meta partial def mkRightAssocSep (xs : List Expr) : Expr :=
  match xs with
  | [] => mkConst ``AtomSep.emp
  | [a] => a
  | a :: rest => mkSepConj a (mkRightAssocSep rest)

private meta partial def pullSeqEq (cur : Expr) (targets : List Expr) (tailMv? : Option Expr) :
    MetaM (Option (Expr × Expr × Option Expr)) := do
  match targets with
  | [] =>
    match tailMv? with
    | some mv =>
      if ← isDefEq mv cur then
        return some (cur, mkEqRefl sepPropTy cur, some cur)
      else return none
    | none => return none
  | [t] =>
    match tailMv? with
    | none =>
      let some (none, hEq) ← pullSingleAtomEq cur t | return none
      return some (t, hEq, none)
    | some mv =>
      let some (some rem, hEq) ← pullSingleAtomEq cur t | return none
      if ← isDefEq mv rem then
        return some (mkSepConj t rem, hEq, some rem)
      else return none
  | t :: rest =>
    let some (some rem, h1) ← pullSingleAtomEq cur t | return none
    let some (rhsRest, h2, remLeaf?) ← pullSeqEq rem rest tailMv? | return none
    let rhs := mkSepConj t rhsRest
    let hFull := if h2.isAppOfArity ``Eq.refl 2 then h1
      else mkEqTrans sepPropTy cur (mkSepConj t rem) rhs h1
        (mkApp4 (mkConst ``sep_congr_r) t rem rhsRest h2)
    return some (rhs, hFull, remLeaf?)

private meta def proveFastSepPermEq? (P Q : Expr) : MetaM (Option Expr) := do
  let P := (← instantiateMVars P).cleanupAnnotations
  let Q := (← instantiateMVars Q).cleanupAnnotations
  if P == Q then return some (mkEqRefl sepPropTy P)
  let some (qTargets, tailMv?) ← collectQTargets Q | return none
  if tailMv?.isNone then
    let pAtoms := collectSepAtoms P
    if pAtoms == qTargets && pAtoms.size > 0 then
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      return some (mkApp3 (mkConst ``fastSepTree_reassoc) (rawFastSepTree P) (rawFastSepTree Q)
        (mkEqRefl listSepTy (mkSepListExpr pAtoms)))
  let (P0, hBal?) := if sepDepth P > 12 && qTargets.size ≥ 2 then
    let (Pb, hb) := balanceSepTree P; (Pb, some hb)
  else (P, none)
  let some (rhsRA, hSeq, remLeaf?) ← pullSeqEq P0 qTargets.toList tailMv? | return none
  let h1 := eqTransOpt P P0 rhsRA hBal? hSeq
  let Q' := (← instantiateMVars Q).cleanupAnnotations
  if rhsRA == Q' then return some h1
  let flatArr := match remLeaf? with | some r => qTargets.push r | none => qTargets
  let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
  let t1 := rawFastSepTreeWithStop rhsRA remLeaf?
  let t2 := rawFastSepTreeWithStop Q' remLeaf?
  let hRe := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr flatArr))
  return some (mkEqTrans sepPropTy P rhsRA Q' h1 hRe)

private meta def fastSepPermTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      let Q' ← instantiateMVars Q
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q' hEq)
      setGoals []
      return
  else if ty.isAppOfArity ``Eq 3 then
    let P := ty.getArg! 1; let Q := ty.getArg! 2
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign hEq
      setGoals []
      return
  evalTactic (← `(tactic| first | (sep_frame; exact Entails.rfl) | sep_perm))

private meta def mkPureSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for decl in #[``ProofLib.V4.evalCorePureOp, ``ProofLib.V4.argAt, ``ProofLib.V4.envGet,
      ``ProofLib.V4.envGetList, ``ProofLib.V4.Val.asInt,
      ``ProofLib.V4.Val.as64, ``ProofLib.V4.Val.as128, ``ProofLib.V4.Val.asBool,
      ``ProofLib.V4.Val.asNat, ``ProofLib.V4.W.bits, ``ProofLib.V4.W.bytes,
      ``ProofLib.V4.evalBinOp, ``ProofLib.V4.evalUnOp, ``ProofLib.V4.evalCmpPred] do
    thms ← thms.addDeclToUnfold decl
  for lem in #[``BitVec.add_zero, ``BitVec.sub_zero, ``BitVec.zero_or, ``BitVec.or_zero] do
    thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private meta def extractEnvVal (env valIdxExpr : Expr) (projName : Name) : MetaM Expr := do
  let raw := match ← getNatLit? valIdxExpr with
    | some idx => (getEnvElem? env idx).getD (mkApp2 (mkConst ``ProofLib.V4.envGet) env valIdxExpr)
    | none => mkApp2 (mkConst ``ProofLib.V4.envGet) env valIdxExpr
  return (← Meta.dsimp (mkApp (mkConst projName) raw) (← mkPureSimpCtx)).1

private meta def canonizeAddrExpr (e : Expr) : MetaM (Expr × Nat × Expr × Expr) := do
  let (root, off, _, _) ← canonBv64 e
  let canonE ← mkBv64Canon root off.toNat
  return (root, off.toNat, canonE, ← proveBv64Eq e canonE)

private meta def matchEntails? (tgt : Expr) : Option (Expr × Expr) :=
  let tgt := tgt.cleanupAnnotations
  if tgt.isAppOfArity ``AtomSep.Entails 2 then some (tgt.getArg! 0, tgt.getArg! 1)
  else none

/-- Extract `(P_prog, ext, cfg, onExit)` from `progArch arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o)`. -/
private meta def matchProgArch? (archE : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let mut a := archE.cleanupAnnotations
  if !a.isAppOfArity ``ProofLib.Core.V5.progArch 7 then
    a := (← withReducible (whnf a)).cleanupAnnotations
  if a.isAppOfArity ``ProofLib.Core.V5.progArch 7 then
    let P_prog := a.getArg! 3
    let ext := a.getArg! 4
    let cfg := a.getArg! 5
    let onExitFn := (a.getArg! 6).cleanupAnnotations
    match onExitFn with
    | .lam _ _ (.lam _ _ (.app f (.bvar 1)) _) _ => return some (P_prog, ext, cfg, f)
    | _ => return none
  else return none

private meta def matchWpOps? (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``ProofLib.V4.wpOps 10 then
    match ← matchProgArch? (e.getArg! 1) with
    | some (P_prog, ext, cfg, onExit) =>
        return some (P_prog, ext, cfg, onExit, e.getArg! 5, e.getArg! 7, e.getArg! 8, e.getArg! 9)
    | none => return none
  else return none

private meta def matchWpBlock? (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``ProofLib.V4.wpBlockTerm 12 then
    match ← matchProgArch? (e.getArg! 1) with
    | some (P_prog, ext, cfg, onExit) =>
        return some (P_prog, ext, cfg, onExit, e.getArg! 5, e.getArg! 6, e.getArg! 7, e.getArg! 8,
          e.getArg! 10, e.getArg! 11)
    | none => return none
  else return none

private meta def mkOnExitLam (onExit : Expr) : MetaM Expr := do
  let divW := mkApp2 (mkConst ``ProofLib.V4.V4Arch.DivW) sepPropTy (mkConst ``ProofLib.Arm64.V4.arm64V4Arch)
  withLocalDeclD `o (mkConst ``AsmCore.Process.ProcessOutcome) fun o =>
    withLocalDeclD `es (mkApp (mkConst ``List [Level.zero])
        (mkApp (mkConst ``AsmCore.Effect) divW)) fun es =>
      mkLambdaFVars #[o, es] (mkApp onExit o)

private meta def mkProgArchExpr (P_prog ext cfg onExit : Expr) : MetaM (Expr × Expr) := do
  let onExitLam ← mkOnExitLam onExit
  let arch := mkAppN (mkConst ``ProofLib.Core.V5.progArch)
    #[sepPropTy, mkConst ``ProofLib.Arm64.V4.arm64V4Arch, mkConst ``ProofLib.V4.LeakModel.erased,
      P_prog, ext, cfg, onExitLam]
  return (arch, onExitLam)

private meta def mkWpOpsGoal (P P_prog ext cfg onExit ab ops env k : Expr) : MetaM Expr := do
  let (arch, onExitLam) ← mkProgArchExpr P_prog ext cfg onExit
  let rhs := mkAppN (mkConst ``ProofLib.V4.wpOps)
    #[sepPropTy, arch, mkConst ``ProofLib.V4.LeakModel.erased, ext, cfg, ab, onExitLam, ops, env, k]
  return mkApp2 (mkConst ``AtomSep.Entails) P rhs

private meta def mkWpBlockGoal (P P_prog ext cfg onExit fn ab post tailPost bid args : Expr) :
    MetaM Expr := do
  let (arch, onExitLam) ← mkProgArchExpr P_prog ext cfg onExit
  let rhs := mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
    #[sepPropTy, arch, mkConst ``ProofLib.V4.LeakModel.erased, ext, cfg, fn, ab, post, tailPost,
      onExitLam, bid, args]
  return mkApp2 (mkConst ``AtomSep.Entails) P rhs

private meta def splitV128 (val128 : Expr) : MetaM (Expr × Expr × Expr) := do
  let v := val128.cleanupAnnotations
  if v.isAppOfArity ``HAppend.hAppend 6 then
    let hi := v.getArg! 4; let lo := v.getArg! 5
    return (lo, hi, mkApp2 (mkConst ``AtomSep.Pure.leBytes128_append) hi lo)
  let loE := mkApp (mkApp3 (mkConst ``BitVec.extractLsb') (mkNatLit 128) (mkNatLit 0) (mkNatLit 64)) v
  let hiE := mkApp (mkApp3 (mkConst ``BitVec.extractLsb') (mkNatLit 128) (mkNatLit 64) (mkNatLit 64)) v
  return (loE, hiE, mkApp (mkConst ``leBytes128_eq_extractLsb') v)

private meta def findU64Cell (atoms : Array Expr) (root : Expr) (off : Nat) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  for a in atoms do
    let a := a.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToU64 3 then
      let cAddr := a.getArg! 0
      let (cRoot, cOff, _, _) ← canonBv64 cAddr
      if cOff.toNat == off then
        if ← withReducible (isDefEq cRoot root) then
          return some (a, cAddr, a.getArg! 1, a.getArg! 2)
  return none

private meta partial def carveUninitCore (P root : Expr) (off w : Nat) : MetaM (Expr × Expr) := do
  let targetAddr ← mkBv64Canon root off
  let atoms := collectSepAtoms P
  for a in atoms do
    let a := a.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
      let slabAddr := a.getArg! 0
      let some slabLen ← getNatLit? (a.getArg! 1) | continue
      let (sRoot, sOffBv, _, _) ← canonBv64 slabAddr
      let sOff := sOffBv.toNat
      if sOff ≤ off && off + w ≤ sOff + slabLen then
        if ← withReducible (isDefEq sRoot root) then
          let (R0, hent) ← pullAtomFront P a
          let nLo := off - sOff; let nHi := (sOff + slabLen) - (off + w)
          if nLo == 0 && nHi == 0 then
            return (R0, mkAppN (mkConst ``bupd_carve_uninit_exact)
              #[P, R0, slabAddr, targetAddr, mkNatLit w, ← proveBv64Eq slabAddr targetAddr, hent])
          else if nLo == 0 then
            let aHi ← mkBv64Canon root (off + w)
            let hn ← mkDecideProof (← mkEq (mkNatLit (w + nHi)) (mkNatLit slabLen))
            return (mkSepConj (mkPtsToUninit aHi nHi) R0,
              mkAppN (mkConst ``bupd_carve_uninit_left)
                #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit w, mkNatLit nHi,
                  ← proveBv64Eq slabAddr targetAddr, hn, ← mkLePow64Proof (w + nHi),
                  ← proveAddOff targetAddr aHi w, hent])
          else if nHi == 0 then
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + w)) (mkNatLit slabLen))
            return (mkSepConj (mkPtsToUninit slabAddr nLo) R0,
              mkAppN (mkConst ``bupd_carve_uninit_right)
                #[P, R0, slabAddr, targetAddr, mkNatLit slabLen, mkNatLit nLo, mkNatLit w,
                  hn, ← mkLePow64Proof (nLo + w), ← proveAddOff slabAddr targetAddr nLo, hent])
          else
            let aHi ← mkBv64Canon root (off + w)
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + (w + nHi))) (mkNatLit slabLen))
            return (mkSepConj (mkPtsToUninit slabAddr nLo) (mkSepConj (mkPtsToUninit aHi nHi) R0),
              mkAppN (mkConst ``bupd_carve_uninit_mid)
                #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit nLo, mkNatLit w,
                  mkNatLit nHi, hn, ← mkLePow64Proof (nLo + (w + nHi)), ← mkLePow64Proof (w + nHi),
                  ← proveAddOff slabAddr targetAddr nLo, ← proveAddOff targetAddr aHi w, hent])
  if w == 8 then
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``AtomSep.ptsToU64 3 then
        let cAddr := a.getArg! 0
        if ← withReducible (isDefEq (a.getArg! 1) fullC) then
          let (cRoot, cOffBv, _, _) ← canonBv64 cAddr
          if cOffBv.toNat == off then
            if ← withReducible (isDefEq cRoot root) then
              let (R0, hent) ← pullAtomFront P a
              return (R0, mkAppN (mkConst ``bupd_carve_u64)
                #[P, R0, cAddr, targetAddr, a.getArg! 2, ← proveBv64Eq cAddr targetAddr, hent])
  if w > 8 then
    let mut stepW := 8
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
        let some slabLen ← getNatLit? (a.getArg! 1) | continue
        let (sRoot, sOffBv, _, _) ← canonBv64 (a.getArg! 0)
        let sOff := sOffBv.toNat
        if sOff ≤ off && off < sOff + slabLen then
          if ← withReducible (isDefEq sRoot root) then
            let avail := (sOff + slabLen) - off
            if avail < w && avail > stepW then stepW := avail
    let (R1, h1) ← carveUninitCore P root off stepW
    let (R2, h2) ← carveUninitCore R1 root (off + stepW) (w - stepW)
    let a2 ← mkBv64Canon root (off + stepW)
    let hn ← mkDecideProof (← mkEq (mkNatLit (stepW + (w - stepW))) (mkNatLit w))
    return (R2, mkAppN (mkConst ``bupd_carve_join)
      #[P, R1, R2, targetAddr, a2, mkNatLit stepW, mkNatLit (w - stepW), mkNatLit w,
        hn, ← mkLePow64Proof (stepW + (w - stepW)), ← proveAddOff targetAddr a2 stepW, h1, h2])
  throwError "v5_w64: cannot carve `ptsToUninit ({root} + {off}) {w}` from `{P}`"

private meta def stepW64Core : TacticM Unit := do
  let mvarId ← getMainGoal
  let some (P, rhs) := matchEntails? (← instantiateMVars (← mvarId.getType))
    | throwError "v5_w64_step: goal is not `P ⊢ wpOps ...`"
  let some (P_prog, ext, cfg, onExit, ab, opsE, env, k) ← matchWpOps? rhs
    | throwError "v5_w64_step: goal RHS is not `wpOps`"
  let ops := opsE.cleanupAnnotations
  if !ops.isAppOfArity ``List.cons 3 then throwError "v5_w64_step: empty ops"
  let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
  let atoms := collectSepAtoms P
  let commit (newEnv newP : Expr) (mkPrf : Expr → Expr) : TacticM Unit := do
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (← mkWpOpsGoal newP P_prog ext cfg onExit ab rest newEnv k)
    mvarId.assign (mkPrf nextMVar); setGoals [nextMVar.mvarId!]
  let loadAt (addrIdx : Expr) := do
    let targetAddr ← extractEnvVal env addrIdx ``ProofLib.V4.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    return (targetAddr, root, off)
  if op.isAppOfArity ``ProofLib.V4.Op.load 2 then
    let w := (op.getArg! 0).cleanupAnnotations
    let addrIdx := op.getArg! 1
    if w.isConstOf ``ProofLib.V4.MemW.w64 then
      let (targetAddr, root, off) ← loadAt addrIdx
      let some (atom, cAddr, dq, v) ← findU64Cell atoms root off
        | throwError "v5_w64_step: no `ptsToU64` at `{targetAddr}`"
      let (frameR, hent) ← pullAtomFront P atom
      let hAddr ← proveBv64Eq targetAddr cAddr
      commit (mkValCons (mkValI64 v) env) (mkSepConj atom frameR) fun nextMVar =>
        mkAppN (mkConst ``v5_wpOps_load64_u64)
          #[P_prog, ext, cfg, onExit, ab, addrIdx, rest, env, k, P, frameR, cAddr, dq, v, hAddr, hent, nextMVar]
      return
    if w.isConstOf ``ProofLib.V4.MemW.w128 then
      let (targetAddr, root, off) ← loadAt addrIdx
      let some (a1, c1, dq1, v1) ← findU64Cell atoms root off
        | throwError "v5_w64_step: no u64 (1/2) at `{targetAddr}`"
      let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8)
        | throwError "v5_w64_step: no u64 (2/2)"
      let h1 ← proveBv64Eq targetAddr c1; let h2 ← proveAddOff c1 c2 8
      let (frameR, hent) ← pullPairFront P a1 a2
      let rhsP := mkSepConj a1 (mkSepConj a2 frameR)
      let newEnv := mkValCons (mkApp (mkConst ``ProofLib.V4.Val.v128) (← mkAppM ``HAppend.hAppend #[v2, v1])) env
      commit newEnv rhsP fun nextMVar =>
        mkAppN (mkConst ``v5_wpOps_load128_u64)
          #[P_prog, ext, cfg, onExit, ab, addrIdx, rest, env, k, P, frameR, c1, c2, dq1, v1, v2,
            h1, h2, hent, nextMVar]
      return
    throwError "v5_w64_step: unsupported load `{op}`"
  if op.isAppOfArity ``ProofLib.V4.Op.store 3 then
    let w := (op.getArg! 0).cleanupAnnotations
    let addrIdx := op.getArg! 1; let valIdx := op.getArg! 2
    if w.isConstOf ``ProofLib.V4.MemW.w64 then
      let newV ← extractEnvVal env valIdx ``ProofLib.V4.Val.as64
      let (root, off, canonAddr, haddr) ← canonizeAddrExpr (← extractEnvVal env addrIdx ``ProofLib.V4.Val.as64)
      let (frameR, hcarve) ← carveUninitCore P root off 8
      commit env (mkSepConj (mkPtsToU64 canonAddr fullC newV) frameR) fun nextMVar =>
        mkAppN (mkConst ``v5_wpOps_store64_bupd)
          #[P_prog, ext, cfg, onExit, ab, addrIdx, valIdx, rest, env, k, P, frameR, canonAddr, newV,
            haddr, mkEqRefl valTy (mkValI64 newV), hcarve, nextMVar]
      return
    if w.isConstOf ``ProofLib.V4.MemW.w128 then
      let v128 ← extractEnvVal env valIdx ``ProofLib.V4.Val.as128
      let (lo, hi, hv) ← splitV128 v128
      let (root, off, c1, haddr) ← canonizeAddrExpr (← extractEnvVal env addrIdx ``ProofLib.V4.Val.as64)
      let c2 ← mkBv64Canon root (off + 8); let ha2 ← proveAddOff c1 c2 8
      let (frameR, hcarve) ← carveUninitCore P root off 16
      let newP := mkSepConj (mkPtsToU64 c1 fullC lo) (mkSepConj (mkPtsToU64 c2 fullC hi) frameR)
      commit env newP fun nextMVar =>
        mkAppN (mkConst ``v5_wpOps_store128_bupd)
          #[P_prog, ext, cfg, onExit, ab, addrIdx, valIdx, rest, env, k, P, frameR,
            c1, c2, lo, hi, v128, haddr, ha2,
            mkEqRefl valTy (mkApp (mkConst ``ProofLib.V4.Val.v128) v128), hv, hcarve, nextMVar]
      return
    throwError "v5_w64_step: unsupported store `{op}`"
  throwError "v5_w64_step: stopping at `{op}`"

private meta partial def synthWpOpsElimBupd (wpOpsE : Expr) : MetaM Expr := do
  if let some (P_prog, ext, cfg, onExit, ab, opsE, env, k) ← matchWpOps? wpOpsE then
    let ops := (← whnf opsE).cleanupAnnotations
    let (arch, onExitLam) ← mkProgArchExpr P_prog ext cfg onExit
    if ops.isAppOfArity ``List.nil 1 then
      let kEnv := (k.beta #[env]).cleanupAnnotations
      let hK ← do
        if kEnv.isAppOfArity ``ProofLib.V4.wpTerm 10 then
          let term := (kEnv.getArg! 8).cleanupAnnotations
          if term.isAppOfArity ``ProofLib.V4.Term.ret 1 then
            let post := kEnv.getArg! 6
            let retVars := term.getArg! 0
            let postVal := mkApp post (mkApp2 (mkConst ``ProofLib.V4.envGetList) env retVars)
            let hPost := mkApp (mkConst ``instElimBupdAtomSepBupd)
              (← do
                let w ← whnf postVal
                if w.isAppOfArity ``AtomSep.bupd 1 then pure (w.getArg! 0)
                else pure postVal)
            pure (mkAppN (mkConst ``instElimBupdProgWpTermRet)
              #[kEnv.getArg! 1, kEnv.getArg! 3, kEnv.getArg! 4, retVars, env,
                kEnv.getArg! 5, post, kEnv.getArg! 7, hPost])
          else synthInstance (mkApp (mkConst ``AtomSep.IPM.ElimBupd) kEnv)
        else synthInstance (mkApp (mkConst ``AtomSep.IPM.ElimBupd) kEnv)
      return mkAppN (mkConst ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsNil)
        #[P_prog, ext, cfg, ab, onExitLam, env, k, hK]
    if ops.isAppOfArity ``List.cons 3 then
      let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
      if op.isAppOfArity ``ProofLib.V4.Op.load 2 then
        return mkAppN (mkConst ``ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad)
          #[P_prog, ext, cfg, ab, onExitLam, op.getArg! 0, op.getArg! 1, rest, env, k]
      if op.isAppOfArity ``ProofLib.V4.Op.store 3 then
        return mkAppN (mkConst ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore)
          #[P_prog, ext, cfg, ab, onExitLam, op.getArg! 0, op.getArg! 1, op.getArg! 2, rest, env, k]
      if op.isAppOfArity ``ProofLib.V4.Op.call 3 then
        return mkAppN (mkConst ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall)
          #[P_prog, ext, cfg, ab, onExitLam, op.getArg! 0, op.getArg! 1, op.getArg! 2, rest, env, k]
      if op.isAppOfArity ``ProofLib.V4.Op.pure 2 then
        let pOp := op.getArg! 0; let argVars := op.getArg! 1
        let symAddr := mkApp (mkConst ``ProofLib.Arm64.V4.Arm64EnvCtx.symAddr) ext
        let tlsBase := mkApp (mkConst ``ProofLib.Arm64.V4.Arm64CallCfg.tlsBase) cfg
        let val := mkApp5 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pOp
          (mkApp2 (mkConst ``ProofLib.V4.envGetList) env argVars)
        let restWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
          #[sepPropTy, arch, mkConst ``ProofLib.V4.LeakModel.erased, ext, cfg, ab, onExitLam,
            rest, mkValCons val env, k]
        let hRest ← synthWpOpsElimBupd restWp
        return mkAppN (mkConst ``instElimBupdProgWpOpsPure)
          #[P_prog, ext, cfg, ab, onExitLam, pOp, argVars, rest, env, k, hRest]
  synthInstance (mkApp (mkConst ``AtomSep.IPM.ElimBupd) wpOpsE)

private meta def synthesizeElimBupd (rhs : Expr) : MetaM Expr := do
  let instTy := mkApp (mkConst ``AtomSep.IPM.ElimBupd) rhs
  if let some inst := (← trySynthInstance instTy).toOption then
    return inst
  if (← matchWpOps? rhs).isSome then
    return ← synthWpOpsElimBupd rhs
  -- Fallback: if `rhs` is `wpBlockTerm`, derive `ElimBupd` from its block body `wpOps`
  if let some (P_prog, ext, cfg, onExit, fn, ab, post, tailPost, bid, args) ← matchWpBlock? rhs then
    if let some (blk, hBlk) ← withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536))
        (ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fn bid false) then
      let (arch, onExitLam) ← mkProgArchExpr P_prog ext cfg onExit
      let revArgs := mkApp2 (mkConst ``List.reverse [Level.zero]) valTy args
      let kBody ← withLocalDeclD `env' (mkApp (mkConst ``List [Level.zero]) valTy) fun env' => do
        let jump ← withLocalDeclD `nb (mkConst ``Nat) fun nb =>
          withLocalDeclD `na (mkApp (mkConst ``List [Level.zero]) valTy) fun na =>
            mkLambdaFVars #[nb, na] (mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
              #[sepPropTy, arch, mkConst ``ProofLib.V4.LeakModel.erased, ext, cfg, fn, ab,
                post, tailPost, onExitLam, nb, na])
        mkLambdaFVars #[env'] (mkAppN (mkConst ``ProofLib.V4.wpTerm)
          #[sepPropTy, arch, mkConst ``ProofLib.V4.LeakModel.erased, ext, bid, jump,
            post, tailPost, blk.getArg! 2, env'])
      let wpOpsE := mkAppN (mkConst ``ProofLib.V4.wpOps)
        #[sepPropTy, arch, mkConst ``ProofLib.V4.LeakModel.erased, ext, cfg, ab, onExitLam,
          blk.getArg! 1, revArgs, kBody]
      let opsElim ← synthWpOpsElimBupd wpOpsE
      return mkAppN (mkConst ``v5_wpBlock_elimBupd_of_ops)
        #[P_prog, ext, cfg, onExit, ab, fn, post, tailPost, bid, args, blk, hBlk, opsElim]
  synthInstance instTy

private meta def carveUninitTac (r o l : TSyntax `term) : TacticM Unit := withMainContext do
  let rootE ← elabTerm r (some bv64Ty)
  let some off ← getNatLit? (← elabTerm o (some (mkConst ``Nat)))
    | throwError "v5_carve_uninit: offset must be Nat literal"
  let some len ← getNatLit? (← elabTerm l (some (mkConst ``Nat)))
    | throwError "v5_carve_uninit: length must be Nat literal"
  let mvarId ← getMainGoal
  let some (P, rhs) := matchEntails? (← instantiateMVars (← mvarId.getType))
    | throwError "v5_carve_uninit: expected `P ⊢ G`"
  let (R, hcarve) ← carveUninitCore P rootE off len
  let newP := mkSepConj (mkPtsToUninit (← mkBv64Canon rootE off) len) R
  let hElim ← synthesizeElimBupd rhs
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) newP rhs)
  mvarId.assign (mkAppN (mkConst ``v5_bupd_conseq) #[P, newP, rhs, hElim, hcarve, nextMVar])
  setGoals [nextMVar.mvarId!]

private meta partial def reverseExprList? (e : Expr) (acc : List Expr := []) : Option (List Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.cons 3 then reverseExprList? (e.getArg! 2) (e.getArg! 1 :: acc)
  else none

private meta def stepNilTerm : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let some (P, rhs) := matchEntails? (← instantiateMVars (← mvarId.getType)) | return
  let some (P_prog, ext, cfg, onExit, ab, opsE, env, k) ← matchWpOps? rhs | return
  if !opsE.cleanupAnnotations.isAppOfArity ``List.nil 1 then return
  let .lam _ _ body _ := k.cleanupAnnotations | return
  let body := body.cleanupAnnotations
  if !body.isAppOfArity ``ProofLib.V4.wpTerm 10 then return
  let bid := body.getArg! 4; let jump := body.getArg! 5
  let post := body.getArg! 6; let tailPost := body.getArg! 7
  let term := (body.getArg! 8).cleanupAnnotations
  let listValTy := mkApp (mkConst ``List [Level.zero]) valTy
  if term.isAppOfArity ``ProofLib.V4.Term.br 2 then
    let tgt := term.getArg! 0; let argVars := term.getArg! 1
    if let some vals := (← getNatList? argVars) >>= (·.mapM (getEnvElem? env)) then
      let valsE := mkValListExpr vals
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp2 (mkConst ``AtomSep.Entails) P (mkApp2 jump tgt valsE))
      let hVals := mkEqRefl listValTy valsE
      mvarId.assign (mkAppN (mkConst ``v5_wpOps_nil_br_vals)
        #[P_prog, ext, cfg, onExit, ab, bid, tgt, argVars, env, valsE, jump, post, tailPost, P,
          hVals, nextMVar])
      setGoals [nextMVar.mvarId!]
      return
  if term.isAppOfArity ``ProofLib.V4.Term.ret 1 then
    let retVars := term.getArg! 0
    if let some vals := (← getNatList? retVars) >>= (·.mapM (getEnvElem? env)) then
      let valsE := mkValListExpr vals
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp2 (mkConst ``AtomSep.Entails) P (mkApp post valsE))
      let hVals := mkEqRefl listValTy valsE
      mvarId.assign (mkAppN (mkConst ``v5_wpOps_nil_ret_vals)
        #[P_prog, ext, cfg, onExit, ab, bid, retVars, env, valsE, jump, post, tailPost, P,
          hVals, nextMVar])
      setGoals [nextMVar.mvarId!]
      return
  if term.isAppOfArity ``ProofLib.V4.Term.condBr 5 then
    let condVar := term.getArg! 0
    let tId := term.getArg! 1; let tArgs := term.getArg! 2
    let fId := term.getArg! 3; let fArgs := term.getArg! 4
    let condE ← extractEnvVal env condVar ``ProofLib.V4.Val.asBool
    if let (some tVals, some fVals) :=
        ((← getNatList? tArgs) >>= (·.mapM (getEnvElem? env)),
         (← getNatList? fArgs) >>= (·.mapM (getEnvElem? env))) then
      let tValsE := mkValListExpr tVals; let fValsE := mkValListExpr fVals
      let boolTy := mkConst ``Bool
      let hCond := mkEqRefl boolTy condE
      let hT := mkEqRefl listValTy tValsE; let hF := mkEqRefl listValTy fValsE
      let mT ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (← mkEq condE (mkConst ``Bool.true))
        (mkApp2 (mkConst ``AtomSep.Entails) P (mkApp2 jump tId tValsE)))
      let mF ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (← mkEq condE (mkConst ``Bool.false))
        (mkApp2 (mkConst ``AtomSep.Entails) P (mkApp2 jump fId fValsE)))
      mvarId.assign (mkAppN (mkConst ``v5_wpOps_nil_condBr_vals)
        #[P_prog, ext, cfg, onExit, ab, bid, tId, fId, condVar, tArgs, fArgs, env, condE,
          tValsE, fValsE, jump, post, tailPost, P, hCond, hT, hF, mT, mF])
      setGoals [mT.mvarId!, mF.mvarId!]
      return

private meta def dropPuresTac : TacticM Unit := withMainContext do
  repeat do
    let mvarId ← getMainGoal
    let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    if !tgt.isAppOfArity ``AtomSep.Entails 2 then break
    let P := tgt.getArg! 0; let G := tgt.getArg! 1
    let some a := (collectSepAtoms P).find? (fun e => e.cleanupAnnotations.isAppOfArity ``AtomSep.pure 1)
      | break
    let φ := a.cleanupAnnotations.getArg! 0
    let (R, hent) ← pullAtomFront P a
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) R G)
    mvarId.assign (mkAppN (mkConst ``v5_drop_pure) #[φ, P, R, G, hent, nextMVar])
    setGoals [nextMVar.mvarId!]

private meta def haveElimBupdTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let some (_, rhs) := matchEntails? (← instantiateMVars (← mvarId.getType))
    | throwError "v5_have_elim_bupd: expected `P ⊢ G`"
  let hElim ← synthesizeElimBupd rhs
  let instTy ← mkAppM ``AtomSep.IPM.ElimBupd #[rhs]
  let (_, mvarId') ← (← mvarId.assert `_elimBupd instTy hElim).intro1P
  setGoals [mvarId']

end V5Stepper

local elab "v5_w64_step" : tactic => Lean.Elab.Tactic.withMainContext stepW64Core
local elab "v5_carve_uninit" r:term:max o:term:max l:term:max : tactic => carveUninitTac r o l
local elab "v5_drop_pures" : tactic => dropPuresTac
local elab "v5_step_nil_term" : tactic => stepNilTerm
local elab "v5_have_elim_bupd" : tactic => haveElimBupdTac
local elab "v5_fast_perm" : tactic => fastSepPermTac

local macro "v5_enter" : tactic =>
  `(tactic| (prog_enter; repeat prog_pure; v5_step_nil_term))

local macro "v5_w64_ops" : tactic =>
  `(tactic| (
    try dsimp only [List.reverse, List.reverseAux, List.append]
    repeat (first | prog_pure | v5_w64_step)))

local macro "v5_w64_steps" : tactic =>
  `(tactic| (
    v5_w64_ops
    v5_step_nil_term))

/-! ## 3. V5 `MidProg`, External Callee Environment, Linking, & Call Combinators -/

private abbrev statesIntoPbMcs
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat) : Nat :=
  max 16 (max (max encStackNeed decStackNeed)
    (max allocStackNeed deallocStackNeed))

private def statesIntoPbSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr statesIntoPbJtAtom.id
  | 1 => pl.symAddr extMemcpySym
  | 2 => pl.atomAddr polyDecoderIntoPbAtom.id
  | 3 => pl.symAddr rustNoAllocShimSym
  | 4 => pl.symAddr rustAllocSym
  | 5 => pl.atomAddr polyEncoderIntoPbAtom.id
  | 6 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 7 => pl.symAddr rustDeallocSym
  | 8 => pl.atomAddr statesIntoPbAtom.id
  | _ => 0#64

private def statesIntoPbStackOf
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat) :
    ProofLib.V4.SymId → Nat
  | 1 => 0
  | 2 => decStackNeed
  | 3 => 0
  | 4 => allocStackNeed
  | 5 => encStackNeed
  | 6 => 0
  | 7 => deallocStackNeed
  | 8 => 0x5f0 + statesIntoPbMcs encStackNeed decStackNeed allocStackNeed deallocStackNeed
  | _ => 0

private def memcpyV5Pre (bs : List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, len] => (memcpyUninitSpec .full bs).pre { x0 := dst, x1 := src, x2 := len }
  | _ => ⌜False⌝

private def memcpyV5Post (bs : List (BitVec 8)) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [dst, src, len], [r0] =>
    (memcpyUninitSpec .full bs).post { x0 := dst, x1 := src, x2 := len } { x0 := r0 }
  | _, _ => ⌜False⌝

private def allocV5Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocStackNeed : Nat) (p : Nat × Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [sz, al] => (rdlAllocSpec m.Heap m.Block p.1 p.2 allocStackNeed).pre { x0 := sz, x1 := al }
  | _ => ⌜False⌝

private def allocV5Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocStackNeed : Nat) (p : Nat × Nat)
    (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [sz, al], [r0] =>
    (rdlAllocSpec m.Heap m.Block p.1 p.2 allocStackNeed).post { x0 := sz, x1 := al } { x0 := r0 }
  | _, _ => ⌜False⌝

private def deallocV5Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (p : BitVec 64 × Nat × Nat × Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [ptr, sz, al] =>
    (freeBlockBudgetSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 deallocStackNeed).pre
      { x0 := ptr, x1 := sz, x2 := al }
  | _ => ⌜False⌝

private def deallocV5Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (p : BitVec 64 × Nat × Nat × Nat) (xs : List (BitVec 64)) (_rs : List (BitVec 64)) : SepProp :=
  match xs with
  | [ptr, sz, al] =>
    (freeBlockBudgetSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 deallocStackNeed).post
      { x0 := ptr, x1 := sz, x2 := al } {}
  | _ => ⌜False⌝

private structure EncCallParam where
  outPtr : BitVec 64
  srcPtr : BitVec 64
  enc : PolyEncoder
  pa : Nat
  sa : Nat
  ho : outPtr.toNat + 0x38 ≤ 2 ^ 64
  hoa : outPtr.toNat % 8 = 0
  hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64
  hsa : srcPtr.toNat % 8 = 0

private def encV5Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m) (p : EncCallParam)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    (polyEncoderIntoPbCallSpec m.Heap m.Block p.outPtr p.srcPtr p.enc
      p.pa p.sa (deps.encPhys p.enc) (deps.encSlots p.enc) deps.encStackNeed).pre { x0 := x0, x1 := x1 }
  | _ => ⌜False⌝

private def encV5Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m) (p : EncCallParam)
    (xs _rs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    (polyEncoderIntoPbCallSpec m.Heap m.Block p.outPtr p.srcPtr p.enc
      p.pa p.sa (deps.encPhys p.enc) (deps.encSlots p.enc) deps.encStackNeed).post
      { x0 := x0, x1 := x1 } {}
  | _ => ⌜False⌝

private structure DecCallParam where
  outPtr : BitVec 64
  srcPtr : BitVec 64
  dec : PolyDecoder
  pa : Nat
  sa : Nat
  ho : outPtr.toNat + 0x28 ≤ 2 ^ 64
  hoa : outPtr.toNat % 8 = 0
  hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64
  hsa : srcPtr.toNat % 8 = 0

private def decV5Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m) (p : DecCallParam)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    (polyDecoderIntoPbCallSpec m.Heap m.Block p.outPtr p.srcPtr p.dec
      p.pa p.sa (deps.decPhys p.dec) (deps.decSlots p.dec) deps.decStackNeed).pre { x0 := x0, x1 := x1 }
  | _ => ⌜False⌝

private def decV5Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m) (p : DecCallParam)
    (xs _rs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    (polyDecoderIntoPbCallSpec m.Heap m.Block p.outPtr p.srcPtr p.dec
      p.pa p.sa (deps.decPhys p.dec) (deps.decSlots p.dec) deps.decStackNeed).post
      { x0 := x0, x1 := x1 } {}
  | _ => ⌜False⌝

private def statesIntoPbExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m) : Arm64EnvCtx :=
  (((((Arm64EnvCtx.empty (statesIntoPbSymAddr pl) spqrStatesIntoPb_ccTable
    |>.withCallFam 1 1 fun bs => mkV4GprSpec 1 3 1 (memcpyV5Pre bs) (memcpyV5Post bs))
    |>.withCallFam 2 2 fun p => mkV4GprSpec 2 2 0 (decV5Pre deps p) (decV5Post deps p))
    |>.withCall 3 3 (mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp)))
    |>.withCallFam 4 4 fun p => mkV4GprSpec 4 2 1 (allocV5Pre m deps.allocStackNeed p) (allocV5Post m deps.allocStackNeed p))
    |>.withCallFam 5 2 fun p => mkV4GprSpec 2 2 0 (encV5Pre deps p) (encV5Post deps p))
    |>.withCallFam 7 6 fun p => mkV4GprSpec 6 3 0 (deallocV5Pre m deps.deallocStackNeed p) (deallocV5Post m deps.deallocStackNeed p)

private def statesIntoPbProg : MidProg :=
  MidProg.add MidProg.empty 8
    { fn := spqrStatesIntoPb_l2, cc := 0,
      abPred := FrameChunksAbLayout 1520 spqrStatesIntoPb_hints.chunks }

private theorem states_into_pb_veneers {pl : LinkPlacement}
    (hpl : SpqrStatesIntoPbPlacement pl) :
    emp ⊢ AtomVeneersLoaded statesIntoPbAtom pl := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hoffs : ∀ r' ∈ statesIntoPbAtom.relocs,
      (r'.kind = .call26 ∨ r'.kind = .jump26) →
      r'.offset ∈ [0x09c, 0x0f8, 0x174, 0x1ac, 0x1bc, 0x1d0, 0x1f0, 0x24c, 0x258, 0x328,
        0x37c, 0x3e4, 0x464, 0x494, 0x4e8, 0x53c, 0x5c4, 0x6ac, 0x6b4, 0x6c4, 0x6d8,
        0x6e4, 0x6f4, 0x708, 0x758, 0x76c, 0x830, 0x840, 0x84c, 0x910, 0x920] := by
    decide +kernel
  have ho := hoffs r hr hkind
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  all_goals simp only [hpl.ven_09c, hpl.ven_0f8, hpl.ven_174, hpl.ven_1ac, hpl.ven_1bc, hpl.ven_1d0,
    hpl.ven_1f0, hpl.ven_24c, hpl.ven_258, hpl.ven_328, hpl.ven_37c, hpl.ven_3e4, hpl.ven_464,
    hpl.ven_494, hpl.ven_4e8, hpl.ven_53c, hpl.ven_5c4, hpl.ven_6ac, hpl.ven_6b4, hpl.ven_6c4,
    hpl.ven_6d8, hpl.ven_6e4, hpl.ven_6f4, hpl.ven_708, hpl.ven_758, hpl.ven_76c, hpl.ven_830,
    hpl.ven_840, hpl.ven_84c, hpl.ven_910, hpl.ven_920]

private theorem statesIntoPb_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m) :
    Arm64ExtSound onExit ctx (statesIntoPbExt deps)
      (statesIntoPbStackOf deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)
      .sysv := by
  unfold statesIntoPbExt
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (arm64ExtSound_withCall_abiCallOk_gpr
          (arm64ExtSound_withCallFam_abiCallOk_gpr
            (arm64ExtSound_withCallFam_abiCallOk_gpr
              (arm64ExtSound_empty (statesIntoPbSymAddr pl) spqrStatesIntoPb_ccTable _)
              (by change spqrStatesIntoPb_ccTable.lookup 1 = _; decide) (fun _ => Nat.le_refl _)
              (fun _ rb => by dsimp only [memcpyV5Pre, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
              (fun _ rb rb' => by dsimp only [memcpyV5Post, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
              (fun bs => deps.memcpy_ok bs))
            (by change spqrStatesIntoPb_ccTable.lookup 2 = _; decide) (fun _ => Nat.le_refl _)
            (fun _ rb => by dsimp only [decV5Pre, aapcs64GprVals, polyDecoderIntoPbCallSpec]; exact Entails.rfl)
            (fun _ rb rb' => by dsimp only [decV5Post, aapcs64GprVals, polyDecoderIntoPbCallSpec]; exact Entails.rfl)
            (fun p => deps.dec_into_pb_ok p.outPtr p.srcPtr p.dec p.pa p.sa p.ho p.hoa p.hs p.hsa))
          (by change spqrStatesIntoPb_ccTable.lookup 3 = _; decide) (Nat.le_refl _)
          (fun _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
          (fun _ _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
          deps.shim_ok)
        (by change spqrStatesIntoPb_ccTable.lookup 4 = _; decide) (fun _ => Nat.le_refl _)
        (fun _ rb => by dsimp only [allocV5Pre, aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
        (fun _ rb rb' => by dsimp only [allocV5Post, aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
        (fun p => deps.alloc_ok p.1 p.2))
      (by change spqrStatesIntoPb_ccTable.lookup 2 = _; decide) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [encV5Pre, aapcs64GprVals, polyEncoderIntoPbCallSpec]; exact Entails.rfl)
      (fun _ rb rb' => by dsimp only [encV5Post, aapcs64GprVals, polyEncoderIntoPbCallSpec]; exact Entails.rfl)
      (fun p => deps.enc_into_pb_ok p.outPtr p.srcPtr p.enc p.pa p.sa p.ho p.hoa p.hs p.hsa))
    (by change spqrStatesIntoPb_ccTable.lookup 6 = _; decide) (fun _ => Nat.le_refl _)
    (fun _ rb => by dsimp only [deallocV5Pre, aapcs64GprVals, freeBlockBudgetSpec]; exact Entails.rfl)
    (fun _ rb rb' => by dsimp only [deallocV5Post, aapcs64GprVals, freeBlockBudgetSpec]; exact Entails.rfl)
    (fun p => deps.dealloc_ok p.1 p.2.1 p.2.2.1 p.2.2.2)

private theorem statesIntoPb_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m) (hpl : SpqrStatesIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesIntoPbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl) :
    Arm64ProgLinked onExit ctx statesIntoPbProg (statesIntoPbExt deps)
      (statesIntoPbStackOf deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)
      .sysv where
  extSound s cId c sig sp _ hCall hLk hSig :=
    statesIntoPb_extSound deps s cId c sig sp hCall hLk hSig
  fnLower s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hs : s = 8
    · subst hs
      unfold statesIntoPbProg at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      change spqrStatesIntoPb_ccTable.lookup 0 = some c at hC
      have hcEq : c = spqrStatesIntoPb_cc := by
        have h0 : spqrStatesIntoPb_ccTable.lookup 0 = some spqrStatesIntoPb_cc := by decide
        rw [h0] at hC; exact (Option.some.inj hC).symm
      subst hcEq
      have hSymEq : envCtx.symAddr = statesIntoPbSymAddr pl := hSym
      have hVen : ctx ⊢ AtomVeneersLoaded statesIntoPbAtom pl :=
        Entails.trans (Entails.of_eq (emp_sepConj ctx).symm)
          (Entails.trans (AtomSep.IPM.IpmLogic.sepConj_elim_left emp ctx) (states_into_pb_veneers hpl))
      let mcs := statesIntoPbMcs deps.encStackNeed deps.decStackNeed
        deps.allocStackNeed deps.deallocStackNeed
      let stkOf := statesIntoPbStackOf deps.encStackNeed deps.decStackNeed
        deps.allocStackNeed deps.deallocStackNeed
      have hLower := spqrStatesIntoPb_lowerSoundWith onExit pl ctx envCtx mcs
        (fun d => stkOf d.sym) hcode hVen
        (by
          intro d hd
          have hsyms : ∀ d' ∈ spqrStatesIntoPb_hints.callees,
              d'.sym ∈ [1, 2, 3, 4, 5, 6, 7] := by decide
          have hm := hsyms d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h | h <;> rw [h]
          all_goals simp only [stkOf, statesIntoPbStackOf, mcs, statesIntoPbMcs]; omega)
        (by
          refine Arm64ExtCallee.lowerCallsBridge (symAddr := statesIntoPbSymAddr pl)
            (stackOf := stkOf) (ccTable := spqrStatesIntoPb_ccTable) (flavor := .sysv)
            (fun s' cId' c' sig' sp' hLk' hSig' hCall' => by
              have := hEnv s' cId' c' sig' sp' hLk' hSig' hCall'
              exact this) ?_
          intro desc hMem
          have hcases : ∀ d ∈ spqrStatesIntoPb_hints.callees,
              d.flavor = .sysv ∧
              ((d.sym = 1 ∧ d.target = .sym extMemcpySym false ∧ d.addend = 0) ∨
               (d.sym = 2 ∧ d.target = .atom polyDecoderIntoPbAtom.id 0 ∧ d.addend = 0) ∨
               (d.sym = 3 ∧ d.target = .sym rustNoAllocShimSym false ∧ d.addend = 0) ∨
               (d.sym = 4 ∧ d.target = .sym rustAllocSym false ∧ d.addend = 0) ∨
               (d.sym = 5 ∧ d.target = .atom polyEncoderIntoPbAtom.id 0 ∧ d.addend = 0) ∨
               (d.sym = 6 ∧ d.target = .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false ∧ d.addend = 0) ∨
               (d.sym = 7 ∧ d.target = .sym rustDeallocSym false ∧ d.addend = 0)) := by
            decide
          obtain ⟨hFl, hOr⟩ := hcases desc hMem
          refine ⟨hFl, ?_, ?_⟩
          · rcases hOr with ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ <;>
              simp [ht, LinkPlacement.isUndefWeakTarget]
          · rcases hOr with ⟨hsym, ht, ha⟩ | ⟨hsym, ht, ha⟩ | ⟨hsym, ht, ha⟩ | ⟨hsym, ht, ha⟩ | ⟨hsym, ht, ha⟩ | ⟨hsym, ht, ha⟩ | ⟨hsym, ht, ha⟩ <;>
              simp [hsym, ht, ha, statesIntoPbSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero])
        (by
          intro desc hMem
          have h0 : ∀ d ∈ spqrStatesIntoPb_hints.dataRefs,
              d.sym = 0 ∧ d.target = .atom statesIntoPbJtAtom.id 0 ∧ d.addend = 0 ∧ d.symAddend = 0 := by decide
          obtain ⟨hsym, ht, ha, hsa⟩ := h0 desc hMem
          rw [hSymEq, hsym, ht, ha, hsa]
          simp [statesIntoPbSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero])
        (by
          intro d hd
          have hjt_pts : ctx ⊢ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes := by
            refine Entails.trans hjt ?_
            unfold RODataAtomLoaded
            refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
            rw [AtomSep.ObjLink.dataAtomRealizesSlice_noRelocs_eq hreal rfl (by decide)]
            exact Entails.rfl
          have hd_eq : ∀ d' ∈ spqrStatesIntoPb_hints.jumpTablesExt,
              d'.tblSym = 0 ∧ d'.tblAddend = 0 ∧
              0 + (d'.entries.flatMap AsmCore.leBytes16).length ≤ statesIntoPbJtAtom.bytes.length ∧
              (statesIntoPbJtAtom.bytes.drop 0).take (d'.entries.flatMap AsmCore.leBytes16).length =
                d'.entries.flatMap AsmCore.leBytes16 := by
            decide +kernel
          obtain ⟨hsym, hadd, hsub, hbytes⟩ := hd_eq d hd
          rw [hSymEq, hsym, hadd]
          simp only [statesIntoPbSymAddr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          have hslice := ptsTo_discarded_subslice (pl.atomAddr statesIntoPbJtAtom.id)
            statesIntoPbJtAtom.bytes 0 (d.entries.flatMap AsmCore.leBytes16).length hsub
          rw [hbytes, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hslice
          exact Entails.trans hjt_pts hslice)
      simpa [statesIntoPbExt, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
        Arm64EnvCtx.empty, statesIntoPbSymAddr, statesIntoPbStackOf,
        spqrStatesIntoPb_hints, mcs] using hLower
    · unfold statesIntoPbProg at hLookup
      rw [MidProg.lookup_add_ne _ _ hs, MidProg.lookup_empty] at hLookup; cases hLookup

private def statesIntoPbPost {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp :=
  fun rets =>
    matchGprList 0 rets fun _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        V1StatePBOwn block sretPtr .full st.into_pb ∗
        ptsToUninit selfPtr 0x3a0 ∗
        heap physAfter slotsAfter

private abbrev statesIntoPbRetPost {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes [{ size := 1424, align := 16 }] ab ∗
      statesIntoPbPost heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed rets)

local instance instElimBupdStatesIntoPbRetPost {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64) (rets : List Val) :
    AtomSep.IPM.ElimBupd
      (statesIntoPbRetPost heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed ab rets) :=
  ⟨AtomSep.IPM.IpmLogic.bupd_idemp _⟩

section CallCombs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  (deps : StatesIntoPbDeps onExit pl ctx m)
  {ab : AllocaId → BitVec 64} {argVars : List Nat} {rest : List Op}
  {env : List Val} {k : List Val → SepProp} {P R : SepProp}

private abbrev SArch :=
  progArch arm64V4Arch .erased statesIntoPbProg (statesIntoPbExt deps) { tlsBase := 0#64 } (fun o _ => onExit o)

private theorem v5_call_shim
    (hnext : P ⊢ wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 3 3 [] :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (nArgs := 0) (xs := []) (F := P)
    (hNone := rfl)
    (hExt := Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))))
    (hArgs := rfl) (hLen := rfl)
    (hPre := by rw [emp_sepConj]; exact Entails.rfl)
    (hCont := by rw [emp_sepConj]; exact hnext)

private theorem v5_call_alloc {req pa sa : Nat}
    (hargs : envGetList env argVars = [.int .w64 (BitVec.ofNat 64 req), .int .w64 1#64])
    (h1 : 1 ≤ req) (hmax : req ≤ MAX_MALLOC_REQ)
    (hpa : mallocPhysCost req ≤ pa) (hsa : mallocSlotsCost req ≤ sa)
    (hperm : P ⊢ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ ptr : BitVec 64,
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      (ptsToUninit ptr req ∗ m.Block ptr req ∗
       m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req) ∗ R) ⊢
      wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 ptr :: env) k) :
    P ⊢ wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 4 4 argVars :: rest) env k := by
  have hreq64 : req < 2 ^ 64 := by unfold MAX_MALLOC_REQ at hmax; omega
  have hreq_bv : (BitVec.ofNat 64 req).toNat = req := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq64]
  refine wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [BitVec.ofNat 64 req, 1#64]) (F := R)
    (hNone := rfl)
    (hExt := Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa))))
    (hArgs := hargs) (hLen := rfl) ?_ ?_
  · dsimp only [allocV5Pre, rdlAllocSpec]
    rw [hreq_bv, show (1#64).toNat = 1 from rfl]
    exact Entails.trans hperm
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨h1, hmax, by omega, by omega, hpa, hsa⟩ Entails.rfl))
  · intro ptr
    dsimp only [allocV5Post, rdlAllocSpec]
    rw [hreq_bv, sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨hnn, hal, hva, hbnd⟩ =>
      Entails.trans (by sep_perm) (hnext ptr hnn hal hva hbnd)

private theorem v5_call_dealloc {ptr capWord : BitVec 64} {req pa sa : Nat}
    (hargs : envGetList env argVars = [.int .w64 ptr, .int .w64 capWord, .int .w64 1#64])
    (hnn : ptr ≠ 0#64)
    (hperm : P ⊢ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (m.Heap (pa + freePhysRefund req) sa ∗ R) ⊢
      wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 7 6 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (nArgs := 3) (xs := [ptr, capWord, 1#64]) (F := R)
    (hNone := rfl)
    (hExt := Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, req, pa, sa))
    (hArgs := hargs) (hLen := rfl) ?_ ?_
  · dsimp only [deallocV5Pre, freeBlockBudgetSpec]
    exact Entails.trans hperm (Entails.trans (by sep_perm)
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hnn⟩ Entails.rfl)))
  · dsimp only [deallocV5Post, freeBlockBudgetSpec]
    exact hnext

private theorem v5_call_memcpy {dstPtr srcPtr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hargs : envGetList env argVars = [.int .w64 dstPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 len)])
    (hlen : bs.length = len) (hlen64 : len < 2 ^ 64 := by omega)
    (hdst : dstPtr.toNat + len ≤ 2 ^ 64) (hsrc : srcPtr.toNat + len ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit dstPtr len ∗ ptsTo srcPtr .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R) ⊢
      wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 dstPtr :: env) k) :
    P ⊢ wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 1 1 argVars :: rest) env k := by
  have hlen_bv : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  refine wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [dstPtr, srcPtr, BitVec.ofNat 64 len]) (F := R)
    (hNone := rfl)
    (hExt := Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev
        (Arm64EnvCtx.withCallFam_self _ _ _ _ bs))))))
    (hArgs := hargs) (hLen := rfl) ?_ ?_
  · dsimp only [memcpyV5Pre, memcpyUninitSpec]
    rw [hlen_bv]
    exact Entails.trans hperm (Entails.trans (by sep_perm)
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl)))
  · intro rv
    dsimp only [memcpyV5Post, memcpyUninitSpec]
    refine Entails.trans (by sep_perm :
        (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ ⌜rv = dstPtr⌝) ∗ R ⊢
        ⌜rv = dstPtr⌝ ∗ (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R))
      (pure_sepConj_elim_left fun hrv => by subst hrv; exact hnext)

private theorem v5_call_enc_into_pb {outPtr srcPtr : BitVec 64} {enc : PolyEncoder} {pa sa : Nat}
    (hargs : envGetList env argVars = [.int .w64 outPtr, .int .w64 srcPtr])
    (ho : outPtr.toNat + 0x38 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : deps.encPhys enc ≤ pa) (hsa' : deps.encSlots enc ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn m.Block srcPtr .full enc ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (pa' sa' : Nat),
      pa - deps.encPhys enc ≤ pa' → sa - deps.encSlots enc ≤ sa' →
      (ProtoPolyEncoderOwn m.Block outPtr .full enc.intoPb ∗
       ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) ⊢
      wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 5 2 argVars :: rest) env k := by
  let p : EncCallParam := { outPtr, srcPtr, enc, pa, sa, ho, hoa, hs, hsa }
  refine wpProgOps_call_ext_gpr0 (nArgs := 2) (xs := [outPtr, srcPtr]) (F := R)
    (hNone := rfl)
    (hExt := Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p))
    (hArgs := hargs) (hLen := rfl) ?_ ?_
  · dsimp only [encV5Pre, polyEncoderIntoPbCallSpec, p]
    exact Entails.trans hperm (Entails.trans (by sep_perm)
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, rfl, ho, hs, hpa, hsa'⟩ Entails.rfl)))
  · dsimp only [encV5Post, polyEncoderIntoPbCallSpec, p]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hp', hs'⟩
    exact Entails.trans (by sep_perm) (hnext pa' sa' hp' hs')

private theorem v5_call_dec_into_pb {outPtr srcPtr : BitVec 64} {dec : PolyDecoder} {pa sa : Nat}
    (hargs : envGetList env argVars = [.int .w64 outPtr, .int .w64 srcPtr])
    (ho : outPtr.toNat + 0x28 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : deps.decPhys dec ≤ pa) (hsa' : deps.decSlots dec ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn m.Block srcPtr .full dec ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (pa' sa' : Nat),
      pa - deps.decPhys dec ≤ pa' → sa - deps.decSlots dec ≤ sa' →
      (ProtoPolyDecoderOwn m.Block outPtr .full dec.intoPb ∗
       ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) ⊢
      wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 2 2 argVars :: rest) env k := by
  let p : DecCallParam := { outPtr, srcPtr, dec, pa, sa, ho, hoa, hs, hsa }
  refine wpProgOps_call_ext_gpr0 (nArgs := 2) (xs := [outPtr, srcPtr]) (F := R)
    (hNone := rfl)
    (hExt := Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p)))))
    (hArgs := hargs) (hLen := rfl) ?_ ?_
  · dsimp only [decV5Pre, polyDecoderIntoPbCallSpec, p]
    exact Entails.trans hperm (Entails.trans (by sep_perm)
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, rfl, ho, hs, hpa, hsa'⟩ Entails.rfl)))
  · dsimp only [decV5Post, polyDecoderIntoPbCallSpec, p]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hp', hs'⟩
    exact Entails.trans (by sep_perm) (hnext pa' sa' hp' hs')

end CallCombs

private theorem bv64_msb_and_zero_of_lt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (n &&& 9223372036854775808) = 0
  have hdiv : n / 9223372036854775808 = 0 := Nat.div_eq_of_lt (by omega)
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i = 63
  · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  · have : (9223372036854775808 : Nat).testBit i = false := by
      rw [show (9223372036854775808 : Nat) = 2 ^ 63 from by decide, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm hi)
    simp [this]

private theorem bv64_eq_zero_iff_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp [BitVec.toNat_eq]; omega

private abbrev Ct1Rec (block : BitVec 64 → Nat → SepProp) (ct1 : List (BitVec 8))
    (newPtr : BitVec 64) (Hnew : SepProp) : Prop :=
  ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
    (ptsTo dst .full
      (leBytes64List [BitVec.ofNat 64 ct1.length, newPtr, BitVec.ofNat 64 ct1.length]) ∗ Hnew) ⊢
    SpqrByteVecOwn block dst .full ct1

private theorem spqrByteVecOwn_of_cloned {block : BitVec 64 → Nat → SepProp}
    {ct1 : List (BitVec 8)} {newPtr : BitVec 64} {Hnew : SepProp}
    (hlen63 : ct1.length < 2 ^ 63) (hptr_ne : newPtr ≠ 0#64)
    (hptr_bnd : newPtr.toNat + ct1.length ≤ 2 ^ 64)
    (hbuf : Hnew ⊢ (if ct1.length = 0 then emp
      else ptsTo newPtr .full ct1 ∗ ptsToUninit (newPtr + BitVec.ofNat 64 ct1.length) 0 ∗
        block newPtr ct1.length)) :
    Ct1Rec block ct1 newPtr Hnew := by
  intro dst hdst
  rw [ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  refine sepEx ct1.length (sepEx newPtr ?_)
  refine pure_sepConj_intro_left ⟨hdst, Nat.le_refl _, hlen63, hptr_ne, hptr_bnd⟩ ?_
  rw [Nat.sub_self]; simp only [↓reduceIte]
  exact Entails.trans (sepConj_mono_right _ hbuf) (by sep_perm)

private theorem ab_align8_of_layout {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout 1520 spqrStatesIntoPb_hints.chunks ab) :
    (ab 0).toNat % 8 = 0 := by
  obtain ⟨sp0, hsp16, rfl⟩ := hAb
  have h16 : (frameChunksAb sp0 1520 spqrStatesIntoPb_hints.chunks 0).toNat % 16 = 0 := by
    have hEq : frameChunksAb sp0 1520 spqrStatesIntoPb_hints.chunks 0 = sp0 + BitVec.ofInt 64 (-1520) := rfl
    rw [hEq, BitVec.toNat_add, BitVec.toNat_ofInt]
    have : ((-1520 : Int) % (2 ^ 64 : Int)).toNat % 16 = 0 := by decide
    omega
  omega

/-! ## 4. Shared Epilogue `B18`, `B17`, `B13`, and Variant Arms -/

section IrProofs

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp}
  {m : MallocngIface onExit pl}
  {deps : StatesIntoPbDeps onExit pl ctx m}
  {ab : AllocaId → BitVec 64}

local macro "IrOk" selfPtr:term:max sretPtr:term:max pa:term:max sa:term:max
    st:term:max bid:term:max args:term:max P:term:max : term =>
  `($P ⊢ ProofLib.V4.wpBlockTerm (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 }
    spqrStatesIntoPb_l2 ab
    (statesIntoPbRetPost m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys $st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots $st) ab)
    (statesIntoPbRetPost m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys $st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots $st) ab)
    (fun o _ => onExit o) $bid $args)

private abbrev ArmPre (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (physAvail slotsAvail : Nat) (u : Init19) (body : SepProp) : SepProp :=
  ptsToUninit sretPtr 0xe0 ∗ body ∗
  ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
  ptsToUninit (ab 0 + 0xa0#64) 1264 ∗ m.Heap physAvail slotsAvail

local macro "v5_go" e:term : tactic =>
  `(tactic| refine v5_conseq (by simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero]; v5_fast_perm) ($e))

private theorem epilogue_b18_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAfter)
    (hsa : slotsAvail - statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full (leBytes64List
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27]) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IrOk selfPtr sretPtr physAvail slotsAvail st 18
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1424#64), .int .w64 w7, .int .w64 w0]
      (ptsToUninit sretPtr 0xe0 ∗
       u64sOff (ab 0) 0 [w24, w25, w26, w27, w8, w9, w10, w11, w12, w13, w14, w15,
         w16, w17, w18, w19, w20, w21, w22, w23] ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       u64sOff (ab 0) 0x4c0 [w1, w2, w3, w4, w5, w6] ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) := by
  simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero]
  v5_enter
  v5_w64_ops
  v5_carve_uninit (ab 0) 0 1424
  apply v5_wpOps_nil_ret
  dsimp only [statesIntoPbRetPost, statesIntoPbPost, allocaRes_singleton]
  have hmerge := ptsTo_merge_u64_28 sretPtr
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27
  let tailF := Hfields ∗ ptsToUninit (ab 0) 1424 ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (Q := u64sOff sretPtr 0
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27] ∗ tailF)
    (by simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero, tailF]; v5_fast_perm) ?_
  refine Entails.trans (sepConj_mono_left tailF (Entails.of_eq hmerge)) ?_
  dsimp only [tailF]
  rw [← sepConj_assoc (ptsTo sretPtr _ _)]
  refine Entails.trans (sepConj_mono_left _ hpb) ?_
  refine Entails.trans (Q := (ptsToUninit (ab 0) 1424 ∗ emp) ∗
      (V1StatePBOwn m.Block sretPtr .full st.into_pb ∗
       ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter))
    (by rw [sepConj_emp]; sep_perm) ?_
  exact sepConj_mono (pure_intro_left hab_bnd)
    (sepEx physAfter (sepEx slotsAfter (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl)))

private theorem join_b17_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 u8 u9 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAfter)
    (hsa : slotsAvail - statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full (leBytes64List
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
       w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27]) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IrOk selfPtr sretPtr physAvail slotsAvail st 17
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1424#64), .int .w64 w7, .int .w64 w0, .v128 (w9 ++ w8)]
      (ptsToUninit sretPtr 0xe0 ∗
       u64sOff (ab 0) 0 [w24, w25, w26, w27, u8, u9, w10, w11, w12, w13, w14, w15,
         w16, w17, w18, w19, w20, w21, w22, w23] ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       u64sOff (ab 0) 0x4c0 [w1, w2, w3, w4, w5, w6] ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) := by
  simp only [u64sOff, Nat.reduceAdd, BitVec.add_zero]
  v5_enter; v5_w64_steps
  v5_go epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physAfter slotsAfter hab_bnd
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 Hfields hpa hsa hpb

private theorem join_b13_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64)
    (w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
     e0 e1 e2 e3 e4 e5 e6 u0 : BitVec 64) (u : Init19)
    (Hfields : SepProp)
    (hpa : physAvail - statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAfter)
    (hsa : slotsAvail - statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full (leBytes64List
      [w0, v0, v1, v2, v3, v4, v5, a0, a1, a2, a3, a4, a5, ep,
       e0, e1, e2, e3, e4, e5, e6, u 16, u 17, u 18, u0, u 0, u 1, u 2]) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    IrOk selfPtr sretPtr physAvail slotsAvail st 13
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64),
       .int .w64 ep, .int .w64 w0, .v128 (v5 ++ v4), .v128 (a1 ++ a0)]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full u0 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x68 ∗
       u64sOff (ab 0) 0x108 [e0, e1, e2, e3, e4, e5, e6] ∗
       ptsToUninit (ab 0 + 0x140#64) 0x2d0 ∗
       u64sOff (ab 0) 0x410 [v0, v1, v2, v3] ∗
       ptsToUninit (ab 0 + 0x430#64) 0x20 ∗
       u64sOff (ab 0) 0x450 [a2, a3, a4, a5] ∗
       ptsToUninit (ab 0 + 0x470#64) 0x120 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) := by
  simp only [init152, u64sOff, Nat.reduceAdd]
  v5_enter; v5_w64_steps
  v5_carve_uninit (ab 0) 0xa0 0x420; v5_carve_uninit (ab 0) 0x4f0 0xa0
  v5_go epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physAfter slotsAfter hab_bnd
    w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
    e0 e1 e2 e3 e4 e5 e6 (u 16) (u 17) (u 18) u0 (u 0) (u 1) (u 2) Hfields hpa hsa hpb

set_option hygiene false in
local macro "focus_u64_auth" bnd:term "," k:term "," auth:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    a0:ident "," a1:ident "," a2:ident "," a3:ident "," a4:ident "," a5:ident : tactic =>
  `(tactic| (
    refine v5_reloc_focus (relocatable_authenticatorOwn m.Block $auth)
      (add_bound_le $bnd (k := $k) (m := 48)) (by v5_fast_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words6 $hlen with ⟨$a0, $a1, $a2, $a3, $a4, $a5, $heq⟩))

set_option hygiene false in
local macro "focus_u64_vec" bnd:term "," k:term "," vec:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    w0:ident "," w1:ident "," w2:ident : tactic =>
  `(tactic| (
    refine v5_reloc_focus (relocatable_spqrByteVecOwn m.Block $vec)
      (add_bound_le $bnd (k := $k) (m := 24)) (by v5_fast_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words3 $hlen with ⟨$w0, $w1, $w2, $heq⟩))

set_option hygiene false in
local macro "focus_u64_encPb" bnd:term "," k:term "," encPb:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    e0:ident "," e1:ident "," e2:ident "," e3:ident "," e4:ident "," e5:ident "," e6:ident : tactic =>
  `(tactic| (
    refine v5_reloc_focus (relocatable_protoPolyEncoderOwn m.Block $encPb)
      (add_bound_le $bnd (k := $k) (m := 0x38)) (by v5_fast_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words7 $hlen with ⟨$e0, $e1, $e2, $e3, $e4, $e5, $e6, $heq⟩
    rw [$heq:term, ptsTo_split_u64_7]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "focus_u64_decPb" bnd:term "," k:term "," decPb:term ","
    bs:ident "," H:ident "," hlen:ident "," hrec:ident "," heq:ident ","
    d0:ident "," d1:ident "," d2:ident "," d3:ident "," d4:ident : tactic =>
  `(tactic| (
    refine v5_reloc_focus (relocatable_protoPolyDecoderOwn m.Block $decPb)
      (add_bound_le $bnd (k := $k) (m := 0x28)) (by v5_fast_perm) fun $bs $H $hlen $hrec => ?_
    rcases bs_words5 $hlen with ⟨$d0, $d1, $d2, $d3, $d4, $heq⟩
    rw [$heq:term, ptsTo_split_u64_5]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_rec_at" heq:term "," hbnd:term "," hrec:term : tactic =>
  `(tactic| (
    refine pack_rec $heq $hrec (by v5_fast_perm) (by simp) (by simp) $hbnd ?_
    try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_ct1_at" ct1:term "," newPtr:term "," hbnd:term "," hrec:term : tactic =>
  `(tactic| (
    refine pack_rec (xs := [BitVec.ofNat 64 ($ct1).length, $newPtr, BitVec.ofNat 64 ($ct1).length])
      rfl $hrec (by v5_fast_perm) (by simp) (by simp) $hbnd ?_
    try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_u64_step" : tactic =>
  `(tactic| (
    refine pack_u64 (by v5_fast_perm) (by simp) ?_
    try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]))

set_option hygiene false in
local macro "pack_pb_unfold" d1:ident "," d2:ident "," d3:ident "," d4:ident "," d5:ident : tactic =>
  `(tactic| (
    dsimp only [States.into_pb, V1StatePBOwn]
    unfold $d1 $d2 $d3 $d4 $d5
    dsimp only
    erw [optProtoAuthenticatorOwn_some_intoPb (F := F)]
    try erw [optPolyEncoderPBOwn_some_intoPb]
    try erw [optPolyDecoderPBOwn_some_intoPb]))

set_option hygiene false in
local macro "pack_pb_close_tagged_l" hbnd:term : tactic =>
  `(tactic| (
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    exact pack_pb_tagged_l (by sep_cancel) ⟨$hbnd, by simp [leBytes64List_length]⟩
      (add_bound_le $hbnd) (add_bound_le $hbnd)))

set_option hygiene false in
local macro "pack_pb_close_tagged_r" hbnd:term : tactic =>
  `(tactic| (
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    exact pack_pb_tagged_r (by sep_cancel) ⟨$hbnd, by simp [leBytes64List_length]⟩
      (add_bound_le $hbnd) (add_bound_le $hbnd)))

set_option hygiene false in
local macro "v5_ptsTo_uninit_tail" : tactic =>
  `(tactic| (
    v5_have_elim_bupd
    have := _elimBupd
    refine v5_bupd_ptsTo_uninit htail (by v5_fast_perm) ?_))

set_option hygiene false in
local macro "carve_epilogue_std" : tactic =>
  `(tactic| (
    v5_carve_uninit selfPtr 0 0x3a0
    v5_carve_uninit (ab 0) 0xa0 0x420
    v5_carve_uninit (ab 0) 0x4f0 0xa0))

set_option hygiene false in
local macro "carve_tail_epilogue" : tactic =>
  `(tactic| (
    v5_ptsTo_uninit_tail
    carve_epilogue_std))

set_option hygiene false in
local macro "step_memcpy_move_dec" preBs:term "," preLen:term "," totalLen:term ","
    epDstOff:term "," decSrcOff:term "," decDstOff:term ","
    hmerge:ident "," hlenTac:tacticSeq : tactic =>
  `(tactic| (
    v5_enter
    v5_carve_uninit (ab 0) 160 $totalLen
    refine v5_call_memcpy deps (bs := $preBs ++ leBytes64 s.uc.epoch ++ decBs) (len := $totalLen)
      (by rfl) (by $hlenTac) (by omega)
      (add_bound_le hab_bnd (k := 160) (m := $totalLen))
      (add_bound_le hself_bnd (k := 8) (m := $totalLen))
      (by rw [← $hmerge:term]; v5_fast_perm) ?_
    have hsplit_dst :
        ptsTo (ab 0 + 160#64) .full ($preBs ++ leBytes64 s.uc.epoch ++ decBs) =
        (ptsTo (ab 0 + 160#64) .full $preBs ∗
         ptsToU64 (ab 0 + $epDstOff) .full s.uc.epoch ∗ ptsTo (ab 0 + $decDstOff) .full decBs) := by
      rw [List.append_assoc ($preBs),
          ptsTo_append (bs1 := $preBs) (by $hlenTac),
          ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
      simp only [List.length_append, AtomSep.Pure.leBytes64_length,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      try simp only [hauth_len]
      try simp only [hhdr_len]
      try simp only [hdk_len]
      try simp only [hct1_len]
      try simp only [henc_len]
      rfl
    rw [hsplit_dst, ← $hmerge:term]
    v5_have_elim_bupd
    have := _elimBupd
    refine v5_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := $preBs) (n := $preLen)
      (by $hlenTac) (by v5_fast_perm) ?_
    refine v5_bupd_ptsTo_uninit (a := selfPtr + $decSrcOff) hdec_len
      (by v5_fast_perm) ?_
    refine v5_reloc_reconstruct
      (hdec_rec (ab 0 + $decDstOff) (add_bound_le hab_bnd (k := $decDstOff) (m := 0x190)))
      (by v5_fast_perm) ?_))

set_option hygiene false in
local macro "call_enc_pb" outOff:term "," encExpr:term "," paIn:term "," saIn:term ","
    srcBndTac:tacticSeq "," srcAlTac:tacticSeq "," hpaTac:tacticSeq "," hsaTac:tacticSeq ","
    paOut:ident "," saOut:ident "," hpaOut:ident "," hsaOut:ident : tactic =>
  `(tactic| (
    v5_carve_uninit (ab 0) $outOff 0x38
    refine v5_call_enc_into_pb deps (enc := $encExpr) (pa := $paIn) (sa := $saIn) (by rfl)
      (add_bound_le hab_bnd (k := $outOff) (m := 0x38)) (add_align8_le hab_al hab_bnd (k := $outOff))
      (by $srcBndTac) (by $srcAlTac) (by $hpaTac) (by $hsaTac) (by v5_fast_perm)
      fun $paOut $saOut $hpaOut $hsaOut => ?_))

set_option hygiene false in
local macro "call_dec_pb" outOff:term "," decExpr:term "," paIn:term "," saIn:term ","
    srcBndTac:tacticSeq "," srcAlTac:tacticSeq "," hpaTac:tacticSeq "," hsaTac:tacticSeq ","
    paOut:ident "," saOut:ident "," hpaOut:ident "," hsaOut:ident : tactic =>
  `(tactic| (
    v5_carve_uninit (ab 0) $outOff 0x28
    refine v5_call_dec_into_pb deps (dec := $decExpr) (pa := $paIn) (sa := $saIn) (by rfl)
      (add_bound_le hab_bnd (k := $outOff) (m := 0x28)) (add_align8_le hab_al hab_bnd (k := $outOff))
      (by $srcBndTac) (by $srcAlTac) (by $hpaTac) (by $hsaTac) (by v5_fast_perm)
      fun $paOut $saOut $hpaOut $hsaOut => ?_))

set_option hygiene false in
local macro "open_ct1_vec" off:term "," ct1:term : tactic =>
  `(tactic| (
    unfold SpqrByteVecOwn
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
      sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    refine v5_conseq (P' := ⌜(selfPtr + $off).toNat + 24 ≤ 2 ^ 64 ∧
        ($ct1).length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
      (by v5_fast_perm) (pure_sepConj_elim_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)))

private theorem arm_keysUnsampled_ok
    (selfPtr sretPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64)
    (u : Init19)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (tail : List (BitVec 8)) (htail : tail.length = 864) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysUnsampled s) 1
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64), .int .w64 (ab 0 + 1424#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 2#64 ∗ UnchunkedKeysUnsampledOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         ptsTo (selfPtr + 0x40#64) .full tail)) := by
  dsimp only [ArmPre]; unfold UnchunkedKeysUnsampledOwn
  v5_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, init152, u64sOff]
  v5_enter; v5_w64_steps; carve_tail_epilogue
  v5_go epilogue_b18_ok selfPtr sretPtr (.keysUnsampled s) physAvail slotsAvail physAvail slotsAvail hab_bnd
    0x8000000000000000#64 a0 a1 a2 a3 a4 a5 s.uc.epoch
    (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14)
    (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
    Hauth (by simp [statesIntoPbPhysNeed]) (by simp [statesIntoPbSlotsNeed]) ?_
  pack_u64_step
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
    ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  exact pack_pb_tagged_1 (by sep_cancel) ⟨hsret_bnd, by simp [leBytes64List_length]⟩
    (add_bound_le hsret_bnd)

set_option hygiene false in
local macro "step_enc_2vec_join13" stVal:term "," encExpr:term "," v1Expr:term "," v2Expr:term ","
    outTag:term "," vInto:ident "," ucInto:ident "," chPb:ident "," optPb:ident "," ucPb:ident : tactic =>
  `(tactic| (
    focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
    focus_u64_vec hself_bnd, 0x1c8, $v1Expr, v1Bs, Hv1, hv1_len, hv1_rec, hv1_eq, v0, v1, v2
    focus_u64_vec hself_bnd, 0x1e0, $v2Expr, v2Bs, Hv2, hv2_len, hv2_rec, hv2_eq, w0, w1, w2
    rw [hauth_eq, ptsTo_split_u64_6, hv1_eq, ptsTo_split_u64_3, hv2_eq, ptsTo_split_u64_3]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v5_enter; v5_w64_steps
    call_enc_pb 264, $encExpr, physAvail, slotsAvail,
      (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
      (exact add_align8_le hself_al hself_bnd (k := 8)),
      (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
      pa', sa', hpa', hsa'
    focus_u64_encPb hab_bnd, 264, ($encExpr).intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
      e0, e1, e2, e3, e4, e5, e6
    v5_w64_steps
    v5_ptsTo_uninit_tail
    v5_carve_uninit selfPtr 0 0x3a0; v5_carve_uninit (ab 0) 0xa0 0x68
    v5_carve_uninit (ab 0) 0x140 0x2d0; v5_carve_uninit (ab 0) 0x430 0x20
    v5_carve_uninit (ab 0) 0x470 0x120
    v5_go join_b13_ok selfPtr sretPtr $stVal physAvail slotsAvail pa' sa' hab_bnd
      $outTag v0 v1 v2 w0 w1 w2 a0 a1 a2 a3 a4 a5 s.uc.epoch
      e0 e1 e2 e3 e4 e5 e6 0#64 u (Hv1 ∗ Hv2 ∗ Hauth ∗ HencPb) hpa' hsa' ?_
    pack_u64_step
    pack_rec_at hv1_eq, (add_bound_le hsret_bnd), hv1_rec
    pack_rec_at hv2_eq, (add_bound_le hsret_bnd), hv2_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
    pack_pb_unfold $vInto, $ucInto, $chPb, $optPb, $ucPb
    pack_pb_close_tagged_l hsret_bnd))

section AllocArms

variable (selfPtr sretPtr : BitVec 64) (physAvail slotsAvail : Nat)
  (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
  (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
  (hab_al : (ab 0).toNat % 8 = 0)
  (hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64)
  (u : Init19)

include hself_bnd hsret_bnd hab_al hab_bnd

private theorem arm_keysSampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.keysSampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.keysSampled s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysSampled s) 12
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 3#64 ∗ PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (selfPtr + 0x198#64) .full s.uc ∗
         ptsTo (selfPtr + 0x200#64) .full tail)) := by
  dsimp only [ArmPre]; unfold UnchunkedHeaderSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  step_enc_2vec_join13 (.keysSampled s), s.sending_hdr, s.uc.ek, s.uc.dk, 0x8000000000000001#64,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.into_pb,
    ChunkedKeysSampledPBOwn, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn

private theorem arm_ct1Received_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Received s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Received s) 8
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64), .int .w64 (ab 0 + 1264#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 5#64 ∗ ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x200#64) .full tail)) := by
  dsimp only [ArmPre]; unfold ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  step_enc_2vec_join13 (.ct1Received s), s.sending_ek, s.uc.dk, s.uc.ct1, 0x8000000000000003#64,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    ChunkedCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn

private theorem arm_ct2Sampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct2Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct2Sampled s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct2Sampled s) 16
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 12#64 ∗ ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x1d0#64) .full tail)) := by
  dsimp only [ArmPre]; unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, init152, u64sOff]
  v5_enter; v5_w64_steps
  call_enc_pb 160, s.sending_ct2, physAvail, slotsAvail,
    (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
    (exact add_align8_le hself_al hself_bnd (k := 8)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_encPb hab_bnd, 160, s.sending_ct2.intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
    e0, e1, e2, e3, e4, e5, e6
  v5_w64_steps; carve_tail_epilogue
  v5_go join_b17_ok selfPtr sretPtr (.ct2Sampled s) physAvail slotsAvail pa' sa' hab_bnd
    0x800000000000000a#64 e0 e1 e2 e3 e4 e5 e6 a0 a1 a2 a3 a4 a5 s.uc.epoch
    (u 10) (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2) (u 3) (u 4)
    (HencPb ∗ Hauth) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.into_pb,
    ChunkedCt2SampledPBOwn, OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn
  pack_pb_close_tagged_r hsret_bnd

private theorem arm_noHeaderReceived_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.noHeaderReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.noHeaderReceived s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.noHeaderReceived s) 14
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 1264#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 7#64 ∗ UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr ∗
         ptsTo (selfPtr + 0x1d0#64) .full tail)) := by
  dsimp only [ArmPre]; unfold UnchunkedNoHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  refine v5_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_hdr)
    (add_bound_le hself_bnd (k := 0x40) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsToU64 (selfPtr + 0x38#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x40#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, ptsTo_append (by simp [hauth_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec authBs, 48, 0x1c8, 0xd0#64, 0x40#64, 216, hmerge_src, (simp [hauth_len, hdec_len])
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v5_w64_steps
  call_dec_pb 1040, s.receiving_hdr, physAvail, slotsAvail,
    (exact add_bound_le hab_bnd (k := 216) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 216)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_decPb hab_bnd, 1040, s.receiving_hdr.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v5_w64_steps; carve_tail_epilogue
  v5_go join_b17_ok selfPtr sretPtr (.noHeaderReceived s) physAvail slotsAvail pa' sa' hab_bnd
    0x8000000000000005#64 d0 d1 d2 d3 d4 a0 a1 a2 a3 a4 a5 s.uc.epoch
    (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2) (u 3) (u 4)
    (HdecPb ∗ Hauth) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
    ChunkedNoHeaderReceivedPBOwn, OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn
  pack_pb_close_tagged_r hsret_bnd

private theorem arm_headerReceived_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.headerReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.headerReceived s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 440) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerReceived s) 15
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 1264#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 8#64 ∗ UnchunkedHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗
         ptsTo (selfPtr + 0x1e8#64) .full tail)) := by
  dsimp only [ArmPre]; unfold UnchunkedHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x38, s.uc.hdr, hdrBs, Hhdr, hhdr_len, hhdr_rec, hhdr_eq, h0, h1, h2
  refine v5_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x58) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full hdrBs ∗
       ptsToU64 (selfPtr + 0x50#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x58#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hhdr_len, hdec_len]),
        ptsTo_append (by simp [hhdr_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hhdr_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec (authBs ++ hdrBs), 72, 0x1e0, 0xe8#64, 0x58#64, 240, hmerge_src,
    (simp [hauth_len, hhdr_len, hdec_len])
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v5_w64_steps
  call_dec_pb 1120, s.receiving_ek, physAvail, slotsAvail,
    (exact add_bound_le hab_bnd (k := 240) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 240)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_decPb hab_bnd, 1120, s.receiving_ek.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v5_w64_steps; carve_tail_epilogue
  v5_go epilogue_b18_ok selfPtr sretPtr (.headerReceived s) physAvail slotsAvail pa' sa' hab_bnd
    0x8000000000000006#64 h0 h1 h2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
    (Hhdr ∗ Hauth ∗ HdecPb) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at hhdr_eq, (add_bound_le hsret_bnd), hhdr_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.into_pb,
    ChunkedHeaderReceivedPBOwn, OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn
  pack_pb_close_tagged_l hsret_bnd

private theorem arm_ekSentCt1Received_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ekSentCt1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ekSentCt1Received s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekSentCt1Received s) 2
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 1264#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 6#64 ∗ ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x200#64) .full tail)) := by
  dsimp only [ArmPre]; unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x38, s.uc.dk, dkBs, Hdk, hdk_len, hdk_rec, hdk_eq, dk0, dk1, dk2
  focus_u64_vec hself_bnd, 0x50, s.uc.ct1, ct1Bs, Hct1, hct1_len, hct1_rec, hct1_eq, c0, c1, c2
  refine v5_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct2)
    (add_bound_le hself_bnd (k := 0x70) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full dkBs ∗
       ptsTo (selfPtr + 0x50#64) .full ct1Bs ∗ ptsToU64 (selfPtr + 0x68#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x70#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hct1_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hdk_len, hct1_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec (authBs ++ dkBs ++ ct1Bs), 96, 0x1f8, 0x100#64, 0x70#64, 264, hmerge_src,
    (simp [hauth_len, hdk_len, hct1_len, hdec_len])
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3, hct1_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v5_w64_steps
  call_dec_pb 1144, s.receiving_ct2, physAvail, slotsAvail,
    (exact add_bound_le hab_bnd (k := 264) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 264)),
    (simpa [statesIntoPbPhysNeed] using hpa), (simpa [statesIntoPbSlotsNeed] using hsa),
    pa', sa', hpa', hsa'
  focus_u64_decPb hab_bnd, 1144, s.receiving_ct2.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v5_w64_steps; carve_tail_epilogue
  v5_go epilogue_b18_ok selfPtr sretPtr (.ekSentCt1Received s) physAvail slotsAvail pa' sa' hab_bnd
    0x8000000000000004#64 dk0 dk1 dk2 c0 c1 c2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 (u 14) (u 15) (u 16) (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
    (Hdk ∗ Hct1 ∗ Hauth ∗ HdecPb) hpa' hsa' ?_
  pack_u64_step
  pack_rec_at hdk_eq, (add_bound_le hsret_bnd), hdk_rec
  pack_rec_at hct1_eq, (add_bound_le hsret_bnd), hct1_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    ChunkedEkSentCt1ReceivedPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn
  pack_pb_close_tagged_l hsret_bnd

private theorem arm_headerSent_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.headerSent s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.headerSent s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 40) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerSent s) 7
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 1264#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 4#64 ∗ ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x378#64) .full tail)) := by
  dsimp only [ArmPre]; unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  refine v5_reloc_focus (relocatable_polyEncoderOwn m.Block s.sending_ek)
    (add_bound_le hself_bnd (k := 8) (m := 0x190)) (by sep_perm) fun encBs Henc henc_len henc_rec => ?_
  focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x1c8, s.uc.dk, dkBs, Hdk, hdk_len, hdk_rec, hdk_eq, dk0, dk1, dk2
  refine v5_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct1)
    (add_bound_le hself_bnd (k := 0x1e8) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full encBs ∗ ptsTo (selfPtr + 0x198#64) .full authBs ∗
       ptsTo (selfPtr + 0x1c8#64) .full dkBs ∗ ptsToU64 (selfPtr + 0x1e0#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x1e8#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [henc_len, hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hdec_len]), ptsTo_append (by simp [hdec_len])]
    simp only [henc_len, hauth_len, hdk_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  simp only [init152, u64sOff, Nat.reduceAdd]
  step_memcpy_move_dec (encBs ++ authBs ++ dkBs), 472, 0x370, 0x278#64, 0x1e8#64, 640, hmerge_src,
    (simp [henc_len, hauth_len, hdk_len, hdec_len])
  refine v5_reloc_reconstruct (henc_rec (selfPtr + 8#64) (add_bound_le hself_bnd (k := 8) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v5_w64_steps
  call_enc_pb 1120, s.sending_ek, physAvail, slotsAvail,
    (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
    (exact add_align8_le hself_al hself_bnd (k := 8)),
    (simp only [statesIntoPbPhysNeed] at hpa; omega),
    (simp only [statesIntoPbSlotsNeed] at hsa; omega),
    pa1, sa1, hpa1, hsa1
  v5_w64_steps
  call_dec_pb 1176, s.receiving_ct1, pa1, sa1,
    (exact add_bound_le hab_bnd (k := 640) (m := 0x190)),
    (exact add_align8_le hab_al hab_bnd (k := 640)),
    (simp only [statesIntoPbPhysNeed] at hpa; omega),
    (simp only [statesIntoPbSlotsNeed] at hsa; omega),
    pa2, sa2, hpa2, hsa2
  focus_u64_encPb hab_bnd, 1120, s.sending_ek.intoPb, encPbBs, HencPb, hencPb_len, hencPb_rec, hencPb_eq,
    e0, e1, e2, e3, e4, e5, e6
  focus_u64_decPb hab_bnd, 1176, s.receiving_ct1.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
    d0, d1, d2, d3, d4
  v5_w64_steps; carve_tail_epilogue
  v5_go epilogue_b18_ok selfPtr sretPtr (.headerSent s) physAvail slotsAvail pa2 sa2 hab_bnd
    0x8000000000000002#64 dk0 dk1 dk2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4 (u 18) 0#64 (u 0) (u 1) (u 2)
    (Hdk ∗ Hauth ∗ HencPb ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
  pack_u64_step
  pack_rec_at hdk_eq, (add_bound_le hsret_bnd), hdk_rec
  pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
  pack_u64_step
  pack_rec_at hencPb_eq, (add_bound_le hsret_bnd), hencPb_rec
  pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
  pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.into_pb,
    ChunkedHeaderSentPBOwn, OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn
  pack_pb_close_tagged_l hsret_bnd

/-! ### `ct1`-Cloning Arms (`ct1Sampled`, `ekReceivedCt1Sampled`, `ct1Acknowledged`) -/

private def Ct1BufBody (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (ct1 : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo bufPtr .full ct1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
    block bufPtr cap

private abbrev Ct1Cont (selfPtr sretPtr : BitVec 64) (physAvail slotsAvail remPhys remSlots : Nat)
    (st : States spqrPolyApi (spqrAuthApi F)) (ct1 : List (BitVec 8))
    (bid : BlockId) (mkArgs : BitVec 64 → List Val) (mkPre : Nat → Nat → SepProp → SepProp) : Prop :=
  ∀ (newPtr : BitVec 64) (pa sa : Nat),
    remPhys ≤ pa → remSlots ≤ sa →
    physAvail - optAllocPhysCost ct1.length ≤ pa →
    slotsAvail - optAllocSlotsCost ct1.length ≤ sa →
    ∀ (Hct1New : SepProp), Ct1Rec m.Block ct1 newPtr Hct1New →
      IrOk selfPtr sretPtr physAvail slotsAvail st bid (mkArgs newPtr) (mkPre pa sa Hct1New)

set_option hygiene false in
local macro "step_ct1_dealloc_join" ct1:term "," htailFn:ident "," carveTac:tactic : tactic =>
  `(tactic| (
    simp only [Ct1BufBody, u64sOff, Nat.reduceAdd, BitVec.add_zero]
    v5_enter; v5_w64_steps
    · intro hcz
      have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
      refine v5_conseq Entails.rfl ?_
      (simp only [hcap0, ↓reduceIte, emp_sepConj])
      $carveTac
      v5_go $htailFn newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    · intro hcnz
      have hcap0 : cap ≠ 0 := fun h => by
        rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz
        exact absurd hcnz (by decide)
      simp only [hcap0, ↓reduceIte]
      v5_enter
      v5_have_elim_bupd
      have := _elimBupd
      refine v5_bupd_ptsTo_uninit (a := bufPtr) (bs := $ct1) (n := ($ct1).length) rfl
        (by sep_frame; exact Entails.rfl) ?_
      have hbuf_merge :
          (ptsToUninit bufPtr ($ct1).length ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 ($ct1).length) (cap - ($ct1).length)) =
          ptsToUninit bufPtr cap := by
        rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
      refine v5_call_dealloc deps (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
        (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
      v5_w64_steps
      $carveTac
      v5_go $htailFn newPtr (pa1 + freePhysRefund cap) sa1
        (by omega) hsa1 (by omega) hsa1_lb Hct1New hct1_rec))

set_option hygiene false in
local macro "step_ct1_clone_branches" ct1:term "," hjoinFn:ident "," postCarve:tactic : tactic =>
  `(tactic| (
    v5_enter
    · intro hlz
      have hlen0 : ($ct1).length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
      v5_enter
      $postCarve
      have hct1_rec : Ct1Rec m.Block ($ct1) 1#64 emp :=
        spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
          (by simp [hlen0]; exact Entails.rfl)
      exact v5_conseq (by simp only [Ct1BufBody, u64sOff, Nat.reduceAdd, BitVec.add_zero, emp_sepConj]; sep_perm)
        ($hjoinFn 1#64 physAvail slotsAvail
          (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
          (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
          (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
          (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
          emp hct1_rec)
    · intro hlnz
      have hlen0 : ($ct1).length ≠ 0 := fun h => by
        rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz
        exact absurd hlnz (by decide)
      have hcap_ne : cap ≠ 0 := by omega
      simp only [hcap_ne, ↓reduceIte]
      v5_enter
      try (refine v5_wpOps_undef fun _ _ => ?_)
      refine v5_call_shim deps ?_
      v5_w64_ops
      refine v5_call_alloc deps (req := ($ct1).length) (pa := physAvail) (sa := slotsAvail)
        (by rfl) (by omega) hct1
        (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
        (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
        (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
      v5_w64_steps
      · intro h; simp [beq_iff_eq, hnew_ne] at h
      · intro _
        v5_enter
        refine v5_call_memcpy deps (bs := $ct1) (len := ($ct1).length) (by rfl) rfl (by omega)
          hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
        v5_w64_steps
        $postCarve
        have hct1_rec : Ct1Rec m.Block ($ct1) newPtr (ptsTo newPtr .full $ct1 ∗ m.Block newPtr ($ct1).length) :=
          spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
            (by simp [hlen0, ptsToUninit_zero]; sep_perm)
        exact v5_conseq (by simp only [Ct1BufBody, u64sOff, Nat.reduceAdd, BitVec.add_zero]; simp [hcap_ne]; sep_perm)
          ($hjoinFn newPtr (physAvail - mallocPhysCost ($ct1).length)
            (slotsAvail - mallocSlotsCost ($ct1).length)
            (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
            (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
            (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
            (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
            (ptsTo newPtr .full $ct1 ∗ m.Block newPtr ($ct1).length) hct1_rec)))

private theorem arm_ct1Sampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Sampled s) ≤ slotsAvail) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 9
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
         UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek)) := by
  dsimp only [ArmPre]; unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  focus_u64_auth hself_bnd, 0x190, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x1c0, s.uc.hdr, hdrBs, Hhdr, hhdr_len, hhdr_rec, hhdr_eq, h0, h1, h2
  focus_u64_vec hself_bnd, 0x1d8, s.uc.es, esBs, Hes, hes_len, hes_rec, hes_eq, es0, es1, es2
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  open_ct1_vec 0x1f0#64, s.uc.ct1
  have htail_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1 + deps.decPhys s.receiving_ek)
      (deps.encSlots s.sending_ct1 + deps.decSlots s.receiving_ek)
      (.ct1Sampled s) s.uc.ct1 35
      (fun newPtr => [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1424#64),
        .int .w64 (ab 0 + 160#64), .int .w64 s.uc.epoch, .int .w64 newPtr,
        .int .w64 (BitVec.ofNat 64 s.uc.ct1.length)])
      (fun pa2 sa2 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
        ptsToUninit (selfPtr + 0x190#64) 0x80 ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
        u64sOff (ab 0) 0x410 [h0, h1, h2, es0, es1, es2] ∗ ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
        u64sOff (ab 0) 0x4f0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
    intro newPtr pa2 sa2 hpa2 hsa2 hpa2_lb hsa2_lb Hct1New hct1_rec
    simp only [init152, u64sOff, Nat.reduceAdd]
    v5_enter
    call_enc_pb 288, s.sending_ct1, pa2, sa2, (omega), (exact hself_al), (omega), (omega),
      pa3, sa3, hpa3, hsa3
    v5_w64_steps
    call_dec_pb 344, s.receiving_ek, pa3, sa3,
      (exact add_bound_le hself_bnd (k := 0x210) (m := 0x190)),
      (exact add_align8_le hself_al hself_bnd (k := 0x210)), (omega), (omega),
      pa4, sa4, hpa4, hsa4
    focus_u64_encPb hab_bnd, 288, s.sending_ct1.intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
      e0, e1, e2, e3, e4, e5, e6
    focus_u64_decPb hab_bnd, 344, s.receiving_ek.intoPb, decPbBs, HdecPb, hdec_len, hdec_rec, hdec_eq,
      d0, d1, d2, d3, d4
    v5_w64_steps; carve_epilogue_std
    v5_go epilogue_b18_ok selfPtr sretPtr (.ct1Sampled s) physAvail slotsAvail pa4 sa4 hab_bnd
      h0 h1 h2 es0 es1 es2 (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
      a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4
      (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HencPb ∗ HdecPb)
      (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
    pack_rec_at hhdr_eq, (by omega), hhdr_rec
    pack_rec_at hes_eq, (add_bound_le hsret_bnd), hes_rec
    pack_ct1_at s.uc.ct1, newPtr, (add_bound_le hsret_bnd), hct1_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
    refine pack_rec_last hdec_eq hdec_rec (by sep_frame; exact Entails.rfl) (add_bound_le hsret_bnd) ?_
    pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
      ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn
    refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ (pure_intro_left (by omega))) (pure_intro_left hsret_bnd))
    sep_cancel
  have hjoin_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1 + deps.decPhys s.receiving_ek)
      (deps.encSlots s.sending_ct1 + deps.decSlots s.receiving_ek)
      (.ct1Sampled s) s.uc.ct1 33
      (fun newPtr => [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
        .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64), .int .w64 s.uc.epoch,
        .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 s.uc.ct1.length),
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr])
      (fun pa1 sa1 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
        ptsToUninit (selfPtr + 0x190#64) 0x30 ∗ u64sOff selfPtr 0x1c0 [h0, h1, h2, es0, es1, es2] ∗
        ptsToUninit (selfPtr + 0x1f0#64) 0x20 ∗ PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
        u64sOff (ab 0) 0xa0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
        Ct1BufBody m.Block bufPtr cap s.uc.ct1 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
    intro newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    step_ct1_dealloc_join s.uc.ct1, htail_ok,
      (v5_carve_uninit selfPtr 0x190 0x80; v5_carve_uninit (ab 0) 0xa0 0x370;
       v5_carve_uninit (ab 0) 0x440 0xb0; v5_carve_uninit (ab 0) 0x520 0x70)
  v5_enter; v5_w64_steps
  · intro _
    step_ct1_clone_branches s.uc.ct1, hjoin_ok,
      (v5_carve_uninit selfPtr 0x190 0x30; v5_carve_uninit selfPtr 0x1f0 0x20;
       v5_carve_uninit (ab 0) 0xd0 0x4c0)
  · intro h
    rw [bv64_msb_and_zero_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)] at h
    exact absurd h (by decide)

private theorem arm_ekReceivedCt1Sampled_ok
    (hself_al : selfPtr.toNat % 8 = 0)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ekReceivedCt1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ekReceivedCt1Sampled s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 19
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 10#64 ∗ ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
         ptsTo (selfPtr + 0x218#64) .full tail)) := by
  dsimp only [ArmPre]; unfold ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  focus_u64_auth hself_bnd, 0x198, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x1c8, s.uc.es, esBs, Hes, hes_len, hes_rec, hes_eq, es0, es1, es2
  focus_u64_vec hself_bnd, 0x1e0, s.uc.ek, ekBs, Hek, hek_len, hek_rec, hek_eq, ek0, ek1, ek2
  rw [hauth_eq, ptsTo_split_u64_6, hes_eq, ptsTo_split_u64_3, hek_eq, ptsTo_split_u64_3]
  open_ct1_vec 0x1f8#64, s.uc.ct1
  have htail_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1) (deps.encSlots s.sending_ct1)
      (.ekReceivedCt1Sampled s) s.uc.ct1 39
      (fun newPtr => [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1424#64),
        .int .w64 (ab 0 + 160#64), .int .w64 s.uc.epoch,
        .int .w64 (BitVec.ofNat 64 s.uc.ct1.length), .int .w64 newPtr])
      (fun pa2 sa2 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 8 ∗
        PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗ ptsToUninit (selfPtr + 0x198#64) 0x208 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
        u64sOff (ab 0) 0x410 [es0, es1, es2, ek0, ek1, ek2] ∗ ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
        u64sOff (ab 0) 0x4f0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
        Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
    intro newPtr pa2 sa2 hpa2 hsa2 hpa2_lb hsa2_lb Hct1New hct1_rec
    simp only [init152, u64sOff, Nat.reduceAdd]
    v5_enter
    call_enc_pb 288, s.sending_ct1, pa2, sa2,
      (exact add_bound_le hself_bnd (k := 8) (m := 0x190)),
      (exact add_align8_le hself_al hself_bnd (k := 8)), (exact hpa2), (exact hsa2),
      pa3, sa3, hpa3, hsa3
    focus_u64_encPb hab_bnd, 288, s.sending_ct1.intoPb, encPbBs, HencPb, henc_len, henc_rec, henc_eq,
      e0, e1, e2, e3, e4, e5, e6
    v5_w64_steps; carve_epilogue_std
    v5_go epilogue_b18_ok selfPtr sretPtr (.ekReceivedCt1Sampled s) physAvail slotsAvail pa3 sa3 hab_bnd
      0x8000000000000008#64 es0 es1 es2 ek0 ek1 ek2
      (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
      a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 0#64 (u 0) (u 1) (u 2)
      (Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ HencPb)
      (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
    pack_u64_step
    pack_rec_at hes_eq, (add_bound_le hsret_bnd), hes_rec
    pack_rec_at hek_eq, (add_bound_le hsret_bnd), hek_rec
    pack_ct1_at s.uc.ct1, newPtr, (add_bound_le hsret_bnd), hct1_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at henc_eq, (add_bound_le hsret_bnd), henc_rec
    pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.into_pb,
      ChunkedEkReceivedCt1SampledPBOwn, OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn
    pack_pb_close_tagged_l hsret_bnd
  have hjoin_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.encPhys s.sending_ct1) (deps.encSlots s.sending_ct1)
      (.ekReceivedCt1Sampled s) s.uc.ct1 37
      (fun newPtr => [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
        .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 160#64), .int .w64 s.uc.epoch,
        .int .w64 (BitVec.ofNat 64 s.uc.ct1.length), .int .w64 newPtr,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr])
      (fun pa1 sa1 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 8 ∗
        PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗ ptsToUninit (selfPtr + 0x198#64) 0x30 ∗
        u64sOff selfPtr 0x1c8 [es0, es1, es2, ek0, ek1, ek2] ∗ ptsToUninit (selfPtr + 0x1f8#64) 0x1a8 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
        u64sOff (ab 0) 0xa0 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
        Ct1BufBody m.Block bufPtr cap s.uc.ct1 ∗
        Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
    intro newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    step_ct1_dealloc_join s.uc.ct1, htail_ok,
      (v5_carve_uninit selfPtr 0x198 0x208; v5_carve_uninit (ab 0) 0xa0 0x370;
       v5_carve_uninit (ab 0) 0x440 0xb0; v5_carve_uninit (ab 0) 0x520 0x70)
  v5_enter; v5_w64_steps
  · intro _
    step_ct1_clone_branches s.uc.ct1, hjoin_ok,
      (v5_ptsTo_uninit_tail;
       v5_carve_uninit selfPtr 0 8; v5_carve_uninit selfPtr 0x198 0x30;
       v5_carve_uninit selfPtr 0x1f8 0x1a8; v5_carve_uninit (ab 0) 0xd0 0x4c0)
  · intro h
    rw [bv64_msb_and_zero_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)] at h
    exact absurd h (by decide)

private theorem arm_ct1Acknowledged_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Acknowledged s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Acknowledged s) ≤ slotsAvail)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 3
      [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
       .int .w64 (ab 0 + 1424#64), .int .w64 (ab 0 + 1264#64)]
      (ArmPre m ab sretPtr physAvail slotsAvail u
        (ptsToU64 selfPtr .full 11#64 ∗ UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek ∗
         ptsTo (selfPtr + 0x218#64) .full tail)) := by
  dsimp only [ArmPre]; unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v5_drop_pures
  focus_u64_auth hself_bnd, 8, s.uc.auth, authBs, Hauth, hauth_len, hauth_rec, hauth_eq, a0, a1, a2, a3, a4, a5
  focus_u64_vec hself_bnd, 0x38, s.uc.hdr, hdrBs, Hhdr, hhdr_len, hhdr_rec, hhdr_eq, h0, h1, h2
  focus_u64_vec hself_bnd, 0x50, s.uc.es, esBs, Hes, hes_len, hes_rec, hes_eq, es0, es1, es2
  refine v5_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x88) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  open_ct1_vec 0x68#64, s.uc.ct1
  have htail_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.decPhys s.receiving_ek) (deps.decSlots s.receiving_ek)
      (.ct1Acknowledged s) s.uc.ct1 31
      (fun newPtr => [.int .w64 sretPtr, .int .w64 (ab 0 + 1040#64), .int .w64 (ab 0 + 1424#64),
        .int .w64 s.uc.epoch, .int .w64 (BitVec.ofNat 64 s.uc.ct1.length), .int .w64 newPtr])
      (fun pa2 sa2 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 0x3a0 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
        PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗ ptsToUninit (ab 0 + 688#64) 0x240 ∗
        u64sOff (ab 0) 0x4f0 [h0, h1, h2, es0, es1, es2] ∗ ptsToUninit (ab 0 + 0x520#64) 0x30 ∗
        u64sOff (ab 0) 0x550 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x580#64) 0x10 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
    intro newPtr pa2 sa2 hpa2 hsa2 hpa2_lb hsa2_lb Hct1New hct1_rec
    simp only [init152, u64sOff, Nat.reduceAdd]
    v5_enter
    call_dec_pb 1168, s.receiving_ek, pa2, sa2,
      (exact add_bound_le hab_bnd (k := 288) (m := 0x190)),
      (exact add_align8_le hab_al hab_bnd (k := 288)), (exact hpa2), (exact hsa2),
      pa3, sa3, hpa3, hsa3
    focus_u64_decPb hab_bnd, 1168, s.receiving_ek.intoPb, decPbBs, HdecPb, hdecPb_len, hdecPb_rec, hdecPb_eq,
      d0, d1, d2, d3, d4
    v5_w64_steps
    v5_carve_uninit (ab 0) 0xa0 0x420; v5_carve_uninit (ab 0) 0x4f0 0xa0
    v5_go epilogue_b18_ok selfPtr sretPtr (.ct1Acknowledged s) physAvail slotsAvail pa3 sa3 hab_bnd
      0x8000000000000009#64 h0 h1 h2 es0 es1 es2
      (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
      a0 a1 a2 a3 a4 a5 s.uc.epoch d0 d1 d2 d3 d4 (u 17) (u 18) 0#64 (u 0) (u 1) (u 2)
      (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HdecPb)
      (by simp only [statesIntoPbPhysNeed]; omega) (by simp only [statesIntoPbSlotsNeed]; omega) ?_
    pack_u64_step
    pack_rec_at hhdr_eq, (add_bound_le hsret_bnd), hhdr_rec
    pack_rec_at hes_eq, (add_bound_le hsret_bnd), hes_rec
    pack_ct1_at s.uc.ct1, newPtr, (add_bound_le hsret_bnd), hct1_rec
    pack_rec_at hauth_eq, (add_bound_le hsret_bnd), hauth_rec
    pack_u64_step
    pack_rec_at hdecPb_eq, (add_bound_le hsret_bnd), hdecPb_rec
    pack_pb_unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
      ChunkedCt1AcknowledgedPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn
    pack_pb_close_tagged_l hsret_bnd
  have hjoin_ok : Ct1Cont (deps := deps) (ab := ab) selfPtr sretPtr physAvail slotsAvail
      (deps.decPhys s.receiving_ek) (deps.decSlots s.receiving_ek)
      (.ct1Acknowledged s) s.uc.ct1 29
      (fun newPtr => [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 1040#64),
        .int .w64 (ab 0 + 1424#64), .int .w64 s.uc.epoch, .int .w64 (ab 0 + 1264#64),
        .int .w64 (BitVec.ofNat 64 s.uc.ct1.length), .int .w64 newPtr,
        .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr])
      (fun pa1 sa1 Hct1New =>
        ptsToUninit sretPtr 0xe0 ∗ ptsToUninit selfPtr 0x38 ∗
        u64sOff selfPtr 0x38 [h0, h1, h2, es0, es1, es2] ∗ ptsToUninit (selfPtr + 0x68#64) 0x338 ∗
        ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
        PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗ ptsToUninit (ab 0 + 688#64) 0x160 ∗
        u64sOff (ab 0) 0x410 [a0, a1, a2, a3, a4, a5] ∗ ptsToUninit (ab 0 + 0x440#64) 0x150 ∗
        Ct1BufBody m.Block bufPtr cap s.uc.ct1 ∗
        Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
    intro newPtr pa1 sa1 hpa1 hsa1 hpa1_lb hsa1_lb Hct1New hct1_rec
    step_ct1_dealloc_join s.uc.ct1, htail_ok,
      (v5_carve_uninit selfPtr 0 0x3a0; v5_carve_uninit (ab 0) 688 0x240;
       v5_carve_uninit (ab 0) 0x520 0x30; v5_carve_uninit (ab 0) 0x580 0x10)
  let ct1HdrBs := leBytes64List [BitVec.ofNat 64 cap, bufPtr, BitVec.ofNat 64 s.uc.ct1.length]
  have hct1Hdr_len : ct1HdrBs.length = 24 := by simp [ct1HdrBs, leBytes64List_length]
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full hdrBs ∗
       ptsTo (selfPtr + 0x50#64) .full esBs ∗
       ptsToU64 (selfPtr + 0x68#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (selfPtr + 0x70#64) .full bufPtr ∗
       ptsToU64 (selfPtr + 0x78#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
       ptsToU64 (selfPtr + 0x80#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x88#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (bs1 := authBs) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := hdrBs) (by simp [hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := esBs) (by simp [hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := ct1HdrBs) (by simp [hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len]),
        ptsTo_split_u64_3]
    simp only [hauth_len, hhdr_len, hes_len, hct1Hdr_len, AtomSep.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  v5_enter
  v5_carve_uninit (ab 0) 160 0x210
  refine v5_call_memcpy deps (bs := authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs)
    (len := 0x210) (by rfl) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x210)) (add_bound_le hself_bnd (k := 8) (m := 0x210))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ esBs) ∗
       ptsToU64 (ab 0 + 0x100#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 0x108#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 0x110#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
       ptsToU64 (ab 0 + 0x118#64) .full s.uc.epoch ∗
       ptsTo (ab 0 + 288#64) .full decBs) := by
    rw [List.append_assoc (authBs ++ hdrBs ++ esBs), List.append_assoc (authBs ++ hdrBs ++ esBs),
        List.append_assoc ct1HdrBs,
        ptsTo_append (bs1 := authBs ++ hdrBs ++ esBs) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := ct1HdrBs) (by simp [hct1Hdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len]),
        ptsTo_split_u64_3]
    simp only [List.length_append, hauth_len, hhdr_len, hes_len, hct1Hdr_len,
      AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  rw [hsplit_dst, ← hmerge_src]
  v5_have_elim_bupd
  have := _elimBupd
  refine v5_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ hdrBs ++ esBs) (n := 96)
    (by simp [hauth_len, hhdr_len, hes_len]) (by sep_frame; exact Entails.rfl) ?_
  refine v5_bupd_ptsTo_uninit (a := selfPtr + 0x88#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine v5_reloc_reconstruct (hdec_rec (ab 0 + 288#64) (add_bound_le hab_bnd (k := 288) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v5_w64_steps
  · intro h
    rw [bv64_msb_and_zero_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)] at h
    exact absurd h (by decide)
  · intro _
    step_ct1_clone_branches s.uc.ct1, hjoin_ok,
      (v5_ptsTo_uninit_tail;
       v5_carve_uninit selfPtr 0 0x38; v5_carve_uninit selfPtr 0x68 0x338;
       v5_carve_uninit (ab 0) 0xa0 0x80; v5_carve_uninit (ab 0) 688 0x160;
       v5_carve_uninit (ab 0) 0x440 0x150)

end AllocArms

/-! ## 5. Main `B0` Switch, Native `ElimUninit` Entry, & Top-Level `AbiCallOk` Contracts -/

private theorem b0_dispatch_from_entry
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (tagWord : BitVec 64) (idx : Nat)
    (targetBid : BlockId) (targetArgVars : List Nat) (targetArgs : List Val)
    {P Rest : SepProp}
    (hidx64 : idx < 2 ^ 64 := by omega)
    (hidx_val : (if (1#64).ult tagWord = true then tagWord - 2#64 else 7#64) = BitVec.ofNat 64 idx)
    (hsw : ([(1, [13, 6, 9, 17]),
             (12, [13, 6, 9, 17, 8]),
             (7, [13, 6, 9, 17, 11]),
             (8, [13, 6, 9, 17, 8, 11]),
             (2, [13, 6, 9, 17, 11]),
             (14, [13, 6, 9, 17, 11]),
             (15, [13, 6, 9, 17, 11]),
             (9, [13, 6, 9, 17, 8]),
             (19, [13, 6, 9, 17, 8]),
             (3, [13, 6, 9, 17, 11]),
             (16, [13, 6, 9, 17, 8])][idx]? <|> none) = some (targetBid, targetArgVars))
    (hperm : P ⊢ ptsToU64 selfPtr .full tagWord ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 152 ∗ Rest)
    (hargs : targetArgVars.map (fun
      | 13 => .int .w64 sretPtr
      | 6 => .int .w64 selfPtr
      | 9 => .int .w64 (ab 0 + 1040#64)
      | 17 => .int .w64 (ab 0 + 1424#64)
      | 8 => .int .w64 (ab 0 + 160#64)
      | 11 => .int .w64 (ab 0 + 1264#64)
      | _ => .int .w64 0#64) = targetArgs)
    (hk : ∀ u : Init19,
      IrOk selfPtr sretPtr physAvail slotsAvail st targetBid targetArgs
        (ptsToU64 selfPtr .full tagWord ∗ ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗ Rest)) :
    IrOk selfPtr sretPtr physAvail slotsAvail st 0 [.int .w64 sretPtr, .int .w64 selfPtr] P := by
  refine v5_conseq hperm ?_
  v5_enter
  v5_w64_step
  repeat prog_pure
  refine v5_wpOps_load_materialize (addr := ab 0 + 8#64) (len := 152) (by sep_perm) fun initBs hinitBs => ?_
  refine v5_conseq (sepConj_mono_left _ (ptsTo_split_init152 (ab 0) hinitBs)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro u
  v5_w64_step
  repeat prog_pure
  refine v5_wpOps_nil_switch (idx := idx) (vals := targetArgs) ?_ hsw ?_
    (v5_conseq (by sep_perm) (hk u))
  · simp only [envGet, Val.asNat, List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [hidx_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64]
  · have hvars : targetArgVars ∈ [[13, 6, 9, 17], [13, 6, 9, 17, 8],
        [13, 6, 9, 17, 11], [13, 6, 9, 17, 8, 11]] := by
      have hidx_lt : idx < 11 := by
        by_contra hge
        have hnone : ([(1, [13, 6, 9, 17]),
            (12, [13, 6, 9, 17, 8]), (7, [13, 6, 9, 17, 11]),
            (8, [13, 6, 9, 17, 8, 11]), (2, [13, 6, 9, 17, 11]),
            (14, [13, 6, 9, 17, 11]), (15, [13, 6, 9, 17, 11]),
            (9, [13, 6, 9, 17, 8]), (19, [13, 6, 9, 17, 8]),
            (3, [13, 6, 9, 17, 11]), (16, [13, 6, 9, 17, 8])][idx]? : Option _) = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        simp [hnone] at hsw
      match idx, hidx_lt, hsw with
      | 0, _, h => cases h; simp
      | 1, _, h => cases h; simp
      | 2, _, h => cases h; simp
      | 3, _, h => cases h; simp
      | 4, _, h => cases h; simp
      | 5, _, h => cases h; simp
      | 6, _, h => cases h; simp
      | 7, _, h => cases h; simp
      | 8, _, h => cases h; simp
      | 9, _, h => cases h; simp
      | 10, _, h => cases h; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvars
    rcases hvars with rfl | rfl | rfl | rfl <;>
      simpa [envGetList, envGet] using hargs

end IrProofs

set_option hygiene false in
local macro "dispatch_std_arm" tlen:term "," tag:term "," idx:term ","
    bid:term "," argVars:term "," armCall:term : tactic =>
  `(tactic| (
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro tail
    refine v5_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = $tlen⌝ ∗ _)
      (by sep_perm) (pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch_from_entry selfArg sretArg _ physAvail slotsAvail
      $tag $idx $bid $argVars _
      (by omega) (by decide) (by decide)
      (by sep_frame; exact Entails.rfl) rfl fun u => ?_
    exact v5_conseq (by dsimp only [ArmPre]; sep_perm) $armCall))

private theorem states_into_pb_v5_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (sretArg selfArg : BitVec 64) :
    (ctx ∗
      (⌜selfArg = selfPtr ∧ sretArg = sretPtr ∧
        selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAvail ∧
        statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAvail⌝ ∗
       ptsToUninit sretPtr 0xe0 ∗ StatesOwn m.Block selfPtr .full st ∗ m.Heap physAvail slotsAvail)) ⊢
    wpProgCall arm64V4Arch .erased statesIntoPbProg (statesIntoPbExt deps) { tlsBase := 0#64 }
      (fun o _ => onExit o) 8 0 [.int .w64 sretArg, .int .w64 selfArg]
      (statesIntoPbPost m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st)) := by
  refine wpProgCall_enter (A := arm64V4Arch) (lm := .erased)
    (P := statesIntoPbProg) (ext := statesIntoPbExt deps) (cfg := { tlsBase := 0#64 })
    (onExit := fun o _ => onExit o) (sym := 8) (cc := 0)
    (mf := { fn := spqrStatesIntoPb_l2, cc := 0,
             abPred := FrameChunksAbLayout 1520 spqrStatesIntoPb_hints.chunks })
    rfl rfl fun ab hAb => ?_
  have hab_al : (ab 0).toNat % 8 = 0 := ab_align8_of_layout hAb
  have hAlloc : ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrStatesIntoPb_l2.allocas ab =
      (⌜(ab 0).toNat + 1424 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1424 ∗ emp) := by
    change allocaRes [{ size := 1424, align := 16 }] ab = _
    exact allocaRes_singleton _ _
  change ((ctx ∗ _) ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrStatesIntoPb_l2.allocas ab) ⊢ _
  rw [hAlloc]
  refine v5_conseq (P' :=
      ⌜selfArg = selfPtr ∧ sretArg = sretPtr ∧
        selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAvail ∧
        statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAvail⌝ ∗
      ⌜(ab 0).toNat + 1424 ≤ 2 ^ 64⌝ ∗
      ctx ∗ ptsToUninit sretPtr 0xe0 ∗ StatesOwn m.Block selfPtr .full st ∗
      m.Heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 1424)
    (by rw [sepConj_emp]; sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hselfEq, hsretEq, hself_bnd, hself_al, hsret_bnd, _, hpa, hsa⟩ =>
    pure_sepConj_elim_left fun hab_bnd => ?_
  subst hselfEq hsretEq
  have hsplit1424 : ptsToUninit (ab 0) 1424 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 152 ∗ ptsToUninit (ab 0 + 160#64) 1264) := by
    rw [show (1424 : Nat) = 8 + (152 + 1264) from rfl,
        ptsToUninit_add (by decide : 8 + (152 + 1264) ≤ 2 ^ 64),
        ptsToUninit_add (by decide : 152 + 1264 ≤ 2 ^ 64),
        BitVec.add_assoc, ← BitVec.ofNat_add]
  refine v5_conseq (Entails.trans (by rw [hsplit1424]; sep_perm : _ ⊢ ctx ∗
      (ptsToUninit sretArg 0xe0 ∗ StatesOwn m.Block selfArg .full st ∗ m.Heap physAvail slotsAvail ∗
       ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 152 ∗ ptsToUninit (ab 0 + 160#64) 1264))
      (sepConj_elim_right _ _)) ?_
  change _ ⊢ ProofLib.V4.wpBlockTerm (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 }
    spqrStatesIntoPb_l2 ab
    (statesIntoPbRetPost m.Heap m.Block selfArg sretArg st physAvail slotsAvail
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) ab)
    (statesIntoPbRetPost m.Heap m.Block selfArg sretArg st physAvail slotsAvail
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) ab)
    (fun o _ => onExit o) 0 [.int .w64 sretArg, .int .w64 selfArg]
  cases st with
  | keysUnsampled s =>
    dispatch_std_arm 864, 2#64, 0, 1, [13, 6, 9, 17],
      (arm_keysUnsampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_bnd u s tail htail)
  | keysSampled s =>
    dispatch_std_arm 416, 3#64, 1, 12, [13, 6, 9, 17, 8],
      (arm_keysSampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u hself_al s hpa hsa tail htail)
  | headerSent s =>
    dispatch_std_arm 40, 4#64, 2, 7, [13, 6, 9, 17, 11],
      (arm_headerSent_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u hself_al s hpa hsa tail htail)
  | ct1Received s =>
    dispatch_std_arm 416, 5#64, 3, 8, [13, 6, 9, 17, 8, 11],
      (arm_ct1Received_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u hself_al s hpa hsa tail htail)
  | ekSentCt1Received s =>
    dispatch_std_arm 416, 6#64, 4, 2, [13, 6, 9, 17, 11],
      (arm_ekSentCt1Received_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u s hpa hsa tail htail)
  | noHeaderReceived s =>
    dispatch_std_arm 464, 7#64, 5, 14, [13, 6, 9, 17, 11],
      (arm_noHeaderReceived_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u s hpa hsa tail htail)
  | headerReceived s =>
    dispatch_std_arm 440, 8#64, 6, 15, [13, 6, 9, 17, 11],
      (arm_headerReceived_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u s hpa hsa tail htail)
  | ct1Sampled s =>
    dsimp only [StatesOwn]; v5_drop_pures
    unfold PolyEncoderTag64Own
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro pad1
    refine v5_conseq (P' := ⌜selfArg.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗ _)
      (by sep_perm) (pure_sepConj_elim_left fun ⟨henc_bnd, hpad1⟩ => ?_)
    have hct1_arm : ∀ (tag : BitVec 64) (sliceOwn : SepProp),
        ((ptsToU64 selfArg .full tag ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
          ptsTo (selfArg + 0x18c#64) .full pad1 ∗ sliceOwn) ⊢
          PolyEncoderTag64Own m.Block selfArg .full s.sending_ct1) →
        (tag = 0#64 ∨ tag = 1#64) →
        (ptsToU64 selfArg .full tag ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
         ptsTo (selfArg + 0x18c#64) .full pad1 ∗ sliceOwn ∗
         ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 152 ∗ ptsToUninit (ab 0 + 160#64) 1264 ∗
         ptsToUninit sretArg 0xe0 ∗ UnchunkedCt1SentOwn m.Block (selfArg + 0x190#64) .full s.uc ∗
         PolyDecoderOwn m.Block (selfArg + 0x210#64) .full s.receiving_ek ∗
         m.Heap physAvail slotsAvail) ⊢
        ProofLib.V4.wpBlockTerm (SArch deps) .erased (statesIntoPbExt deps) { tlsBase := 0#64 }
          spqrStatesIntoPb_l2 ab
          (statesIntoPbRetPost m.Heap m.Block selfArg sretArg (.ct1Sampled s) physAvail slotsAvail
            (statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Sampled s))
            (statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Sampled s)) ab)
          (statesIntoPbRetPost m.Heap m.Block selfArg sretArg (.ct1Sampled s) physAvail slotsAvail
            (statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Sampled s))
            (statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Sampled s)) ab)
          (fun o _ => onExit o) 0 [.int .w64 sretArg, .int .w64 selfArg] := by
      intro tag sliceOwn htag64 htag
      refine b0_dispatch_from_entry selfArg sretArg (.ct1Sampled s) physAvail slotsAvail
        tag 7 9 [13, 6, 9, 17, 8] _
        (by omega) (by rcases htag with rfl | rfl <;> decide) (by decide)
        (by sep_frame; exact Entails.rfl) rfl fun u => ?_
      have henc := Entails.trans htag64 (polyEncoderTag64Own_entails_polyEncoderOwn m.Block selfArg .full s.sending_ct1)
      refine v5_conseq (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ henc)) ?_
      exact v5_conseq (by dsimp only [ArmPre]; sep_perm)
        (arm_ct1Sampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u hself_al s hct1 hpa hsa)
    cases hs : s.sending_ct1.s with
    | points pts =>
      dsimp only
      refine v5_conseq (P' := ⌜pts.length = 16⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hlen => ?_)
      v5_drop_pures
      exact v5_conseq (by sep_perm) (hct1_arm 0#64
        (LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn m.Block (selfArg + 8#64) .full pts)
        (by unfold PolyEncoderTag64Own; rw [hs]
            exact sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ (Entails.trans (by sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))))))
        (Or.inl rfl))
    | polys polys =>
      dsimp only
      refine v5_conseq (P' := ⌜polys.length = 16⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hlen => ?_)
      v5_drop_pures
      exact v5_conseq (by sep_perm) (hct1_arm 1#64
        (LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn m.Block (selfArg + 8#64) .full polys)
        (by unfold PolyEncoderTag64Own; rw [hs]
            exact sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ (Entails.trans (by sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))))))
        (Or.inr rfl))
  | ekReceivedCt1Sampled s =>
    dispatch_std_arm 392, 10#64, 8, 19, [13, 6, 9, 17, 8],
      (arm_ekReceivedCt1Sampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u hself_al s hct1 hpa hsa tail htail)
  | ct1Acknowledged s =>
    dispatch_std_arm 392, 11#64, 9, 3, [13, 6, 9, 17, 11],
      (arm_ct1Acknowledged_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u s hct1 hpa hsa tail htail)
  | ct2Sampled s =>
    dispatch_std_arm 464, 12#64, 10, 16, [13, 6, 9, 17, 8],
      (arm_ct2Sampled_ok selfArg sretArg physAvail slotsAvail hself_bnd hsret_bnd hab_al hab_bnd u hself_al s hpa hsa tail htail)

public section

/-- Exact-budget `AbiCallOk` contract for `statesIntoPbAtom` given `StatesIntoPbDeps`. -/
theorem states_into_pb_atom_ok_exact_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hstk : statesIntoPbStackNeed deps.encStackNeed deps.decStackNeed
      deps.allocStackNeed deps.deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesIntoPbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st)
        stackNeed) := by
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sretArg xs =>
    match xs with
    | [selfArg] =>
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) stackNeed).pre
        { x8 := sretArg, x0 := selfArg }
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAfter ∧
       slotsAvail - statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAfter⌝ ∗
      V1StatePBOwn m.Block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗
      m.Heap physAfter slotsAfter
  have hMain := abiCallOk_of_wpProgCall_sret_first
    (tp := 0#64) (sym := 8) (ccId := 0) (cc := spqrStatesIntoPb_cc) (nArgs := 1)
    (abiSpec := statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) stackNeed)
    (statesIntoPb_progLinked deps hpl hcode hjt)
    (by change spqrStatesIntoPb_ccTable.lookup 0 = some spqrStatesIntoPb_cc; decide)
    (by
      dsimp only [statesIntoPbStackOf, statesIntoPbSpec, statesIntoPbMcs]
      dsimp only [statesIntoPbStackNeed] at hstk
      omega)
    preFn postFn
    (fun rb => by dsimp only [preFn, aapcs64GprVals, statesIntoPbSpec]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [postFn, statesIntoPbSpec]; exact Entails.rfl)
    (fun sretArg xs hLen => by
      rcases xs with _ | ⟨selfArg, _ | _⟩
      · simp at hLen
      · dsimp only [preFn, postFn, statesIntoPbSpec, List.map]
        exact states_into_pb_v5_ok m deps selfPtr sretPtr st physAvail slotsAvail hct1 sretArg selfArg
      · simp at hLen)
    (hSig := rfl)
  exact hMain

/-- Monotone-budget `AbiCallOk` contract for `statesIntoPbAtom` given `StatesIntoPbDeps`. -/
theorem states_into_pb_atom_ok_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (hpl : SpqrStatesIntoPbPlacement pl)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hphys_le : statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physNeed)
    (hslots_le : statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsNeed)
    (hstk_le : statesIntoPbStackNeed deps.encStackNeed deps.decStackNeed
      deps.allocStackNeed deps.deallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesIntoPbAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq (Nat.le_refl stackNeed) ?_ ?_
    (states_into_pb_atom_ok_exact_of_deps m deps hpl selfPtr sretPtr st
      physAvail slotsAvail stackNeed hct1 hstk_le hcode hjt)
  · intro rb
    dsimp only [statesIntoPbSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h8, hsb, hsa, hrb, hra, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0, h8, hsb, hsa, hrb, hra, le_trans hphys_le hp, le_trans hslots_le hs⟩
      Entails.rfl
  · intro _ _
    dsimp only [statesIntoPbSpec]
    refine sepExists_elim fun pa => sepExists_elim fun sa =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ =>
        sepEx pa (sepEx sa (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))

section TopPublicApi

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (hpl : SpqrStatesIntoPbPlacement pl)
  (encPhys : PolyEncoder → Nat) (encSlots : PolyEncoder → Nat)
  (decPhys : PolyDecoder → Nat) (decSlots : PolyDecoder → Nat)
  (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat)
  (selfPtr sretPtr : BitVec 64)
  (st : States spqrPolyApi (spqrAuthApi F))
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hct1 : statesIntoPbCt1Bounded st)
  (hphys_le : statesIntoPbPhysNeed encPhys decPhys st ≤ physNeed)
  (hslots_le : statesIntoPbSlotsNeed encSlots decSlots st ≤ slotsNeed)
  (hstk_le : statesIntoPbStackNeed encStackNeed decStackNeed
    allocStackNeed deallocStackNeed ≤ stackNeed)
  (hcode : ctx ⊢ CodeAtomLoaded
    rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
  (hjt : ctx ⊢ RODataAtomLoaded
    spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom pl)
  (hmemcpy : ∀ bs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
  (hshim :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
  (halloc : ∀ pa sa : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
  (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocStackNeed))
  (henc : ∀ (outPtr srcPtr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat),
    outPtr.toNat + 0x38 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
    AbiCallOk onExit
      (pl.atomAddr rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom.id)
      ctx
      (polyEncoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr enc
        pa sa (encPhys enc) (encSlots enc) encStackNeed))
  (hdec : ∀ (outPtr srcPtr : BitVec 64) (dec : PolyDecoder) (pa sa : Nat),
    outPtr.toNat + 0x28 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    srcPtr.toNat + 0x190 ≤ 2 ^ 64 → srcPtr.toNat % 8 = 0 →
    AbiCallOk onExit
      (pl.atomAddr rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom.id)
      ctx
      (polyDecoderIntoPbCallSpec m.Heap m.Block outPtr srcPtr dec
        pa sa (decPhys dec) (decSlots dec) decStackNeed))

include hpl encPhys encSlots decPhys decSlots encStackNeed decStackNeed allocStackNeed deallocStackNeed
  hct1 hphys_le hslots_le hstk_le hcode hjt hmemcpy hshim halloc hdealloc henc hdec

/-- Atom-level `AbiCallOk` contract for `States::into_pb`
(`rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom`). -/
theorem states_into_pb_atom_ok :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom.id)
      ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_into_pb_atom_ok_of_deps m
    { encPhys, encSlots, decPhys, decSlots,
      encStackNeed, decStackNeed, allocStackNeed, deallocStackNeed,
      memcpy_ok := hmemcpy, shim_ok := hshim, alloc_ok := halloc, dealloc_ok := hdealloc,
      enc_into_pb_ok := henc, dec_into_pb_ok := hdec }
    hpl selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed
    hct1 hphys_le hslots_le hstk_le hcode hjt

/-- Symbol-level `AbiCallOk` contract for EXPORT `spqrStatesIntoPbSym`
(`_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb`). -/
@[fn_spec "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb"]
theorem states_into_pb_sym_ok :
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_states_into_pb]
  exact states_into_pb_atom_ok m hpl
    encPhys encSlots decPhys decSlots
    encStackNeed decStackNeed allocStackNeed deallocStackNeed
    selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed
    hct1 hphys_le hslots_le hstk_le
    hcode hjt hmemcpy hshim halloc hdealloc henc hdec

end TopPublicApi

end

end LibsignalBinary.Proofs.Spqr.StatesIntoPb
