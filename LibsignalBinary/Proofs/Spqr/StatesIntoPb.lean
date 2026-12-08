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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.V2
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.High.Fuse
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesIntoPbWordsBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import GeneratedLean.VDec.SpqrStatesIntoPbDecomp
meta import Lean
meta import ProofLib.Sep.Tactics

/-!
# SPQR `States::into_pb` ProofLib V2 Verification & Top-Level `AbiCallOk` Contracts (`StatesIntoPb`)

Verifies `spqr::v1::chunked::states::serialize::States::into_pb` (`615` ARM64 instructions,
acyclic `sret` `x8`/`x0`) via ProofLib V2 (`VDec.V2.wpBlock`, `FnSpecAt`, `CallSpec`, and native
`iMaterialize` on `ptsToUninit (ab 0) 160` for Rust enum uninit stack padding) over
`GeneratedLean.VDec.SpqrStatesIntoPbDecomp.spqrStatesIntoPbIR`, lifted to `AtomSep.AbiCallOk`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.StatesIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs Reaches emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepConj_assoc sepConj_comm sepConj_left_comm sepConj_emp emp_sepConj
  sepConj_elim_left sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepImp_intro sepImp_mp
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left affine_elim
  pers_eq_self pers_dup_box
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open AtomSep.Pure (
  leBytes128_append word64OfBytesLE_leBytes128_lo word64OfBytesLE_leBytes128_hi
  word128OfBytesLE_leBytes128 leBytes64_word64OfBytesLE
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (
  AbiVal RegLoc CallSig CallSpec FnSpecAt
  fnSpecAt_of_abiCallOk abiCallOk_of_fnSpecAt atomVeneersLoaded_of_relocs
  readGpr8
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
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
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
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
  Relocatable add_ofNat_bound relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU32
  relocatable_vecHdr24 relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (
  statesIntoPbAtom statesIntoPbJtAtom polyEncoderIntoPbAtom polyDecoderIntoPbAtom
  SpqrStatesIntoPbPlacement optAllocPhysCost optAllocSlotsCost
  statesIntoPbPhysNeed statesIntoPbSlotsNeed statesIntoPbStackNeed
  statesIntoPbCt1Bounded StatesIntoPbDeps
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  liftFn_abiCallOk_liveVen_align8
  memcpyUninitV2Spec rdlAllocV2Spec freeBlockBudgetV2Spec rustNoAllocShimV2Spec
  pure_intro_left add_bound_le ptsTo_append_u64 word128OfBytesLE_append_leBytes64
  v2_wpOps_elim_bupd v2_wpOps_bupd_conseq v2_wpBlock_bupd_conseq
  v2_wpBlock_enter v2_wpOps_pure_eq
  v2_wpOps_load64_u64 v2_wpOps_loadPair64_u64 v2_wpOps_loadQ_u64 v2_wpOps_loadPairQ_u64
  v2_wpOps_load16_u32_slice
  v2_wpOps_store64_bupd v2_wpOps_storePair64_bupd v2_wpOps_storeQ_bupd v2_wpOps_storePairQ_bupd
  v2_wpOps_nil_jump v2_wpOps_nil_condBr v2_wpOps_nil_ret v2_wpOps_nil_switch
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbWordsBase (
  pack_pb_keysUnsampled pack_pb_keysSampled pack_pb_headerSent pack_pb_ct1Received
  pack_pb_ekSentCt1Received pack_pb_noHeaderReceived pack_pb_headerReceived
  pack_pb_ct1Sampled pack_pb_ekReceivedCt1Sampled pack_pb_ct1Acknowledged pack_pb_ct2Sampled
)
open LibsignalBinary.Generated.Spqr (
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
)
open GeneratedLean.VDec.SpqrStatesIntoPbDecomp (
  spqrStatesIntoPbMachCFG spqrStatesIntoPbHints spqrStatesIntoPbIR
  spqrStatesIntoPb_decompiled spqrStatesIntoPb_all64
)
open VDec.IR (
  Ty Op Val BlockId IRFn IRCallSpec AllocaId AllocaBaseOk allocasUninit envGet envGetList
)
open VDec.Lift (
  FnMachCFG FnHints FnBlockInHint FrameLayout FnAbiBridgeSp
  checkFnDecompiled checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
  allocaBaseOf allocaBaseOf_nonNull_and_align8
  valsMatchEntryLocs valsMatchRetLocs isStandardRetLocs
  liftFnAtom_sound_tail_gotAt_sp_on
)
open VDec.V2 (
  CallCfg wpOps wpTerm wpBlock wpSwitch wpBlock_step wpBlock_closed
  wpOps_nil wpOps_pure wpOps_load wpOps_loadPair64 wpOps_loadQ wpOps_loadPairQ
  wpOps_store_uninit wpOps_storePair64_uninit wpOps_storeQ_uninit wpOps_storePairQ_uninit
  wpOps_call_0 wpOps_call_1
  wpTerm_jump wpTerm_condBr wpTerm_ret wpTerm_switch wpSwitch_cons
  abiValOfVal abiValsOfVals regLocToEntryLoc ArgsMatchSig
  checkFnDecompiledGotAt_of_checkFnDecompiled allSigsStrong allSigsStrong_ok
  v2CalleeEnv v2CalleeEnv_calleeAbiEnvTailSpOn v2CalleeEnv_calleeAddrOk
)

/-! ## 1. Arithmetic, Proto `Relocatable`, & Word Split/Merge Helpers -/

private theorem sepEx {α : Type*} {P : SepProp} {Φ : α → SepProp} (a : α) (h : P ⊢ Φ a) :
    P ⊢ ∃ₛ x, Φ x :=
  Entails.trans h (sepExists_intro Φ a)

private theorem pers_dup_self (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ ctx ∗ ctx := by
  have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
  exact Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _))
    (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))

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
  have hbody : ∀ pad : List (BitVec 8), pad.length = 4 →
      Relocatable 0x38 (fun p =>
        SpqrNestedByteVecOwn block p .full pb.pts ∗
        SpqrNestedByteVecOwn block (p + 0x18#64) .full pb.polys ∗
        ptsToU32 (p + 0x30#64) .full pb.idx ∗
        ptsTo (p + 0x34#64) .full pad) := by
    intro pad hpad
    have h56 := Relocatable.seq
      (Relocatable.seq
        (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
          (relocatable_spqrNestedByteVecOwn block pb.polys))
        (relocatable_ptsToU32 pb.idx))
      (relocatable_ptsTo pad hpad)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h56
    · change (((SpqrNestedByteVecOwn block p .full pb.pts ∗
        SpqrNestedByteVecOwn block (p + 0x18#64) .full pb.polys) ∗
        ptsToU32 (p + 0x30#64) .full pb.idx) ∗ ptsTo (p + 0x34#64) .full pad) ⊢ _
      sep_perm
    · change _ ⊢ (((SpqrNestedByteVecOwn block p .full pb.pts ∗
        SpqrNestedByteVecOwn block (p + 0x18#64) .full pb.polys) ∗
        ptsToU32 (p + 0x30#64) .full pb.idx) ∗ ptsTo (p + 0x34#64) .full pad)
      sep_perm
  unfold ProtoPolyEncoderOwn
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.sepExists fun pad =>
      Relocatable.bound_left (Relocatable.pure_left (pad.length = 4) fun hp => hbody pad hp))
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; intro hpad
    apply Entails.trans _ (sepExists_intro _ pad)
    exact pure_intro_left ⟨hbnd, hpad⟩
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad⟩
    apply Entails.trans _ (sepExists_intro _ pad)
    exact Entails.trans (pure_intro_left hpad) (pure_intro_left hbnd)

private theorem relocatable_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialDecoder) :
    Relocatable 0x28 (fun p => ProtoPolyDecoderOwn block p .full pb) := by
  have hbody : ∀ pad : List (BitVec 8), pad.length = 7 →
      Relocatable 0x28 (fun p =>
        SpqrNestedByteVecOwn block p .full pb.pts ∗
        ptsToU32 (p + 0x18#64) .full pb.ptsNeeded ∗
        ptsToU32 (p + 0x1c#64) .full pb.polys ∗
        ptsToU8 (p + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
        ptsTo (p + 0x21#64) .full pad) := by
    intro pad hpad
    have h40 := Relocatable.seq
      (Relocatable.seq
        (Relocatable.seq
          (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
            (relocatable_ptsToU32 pb.ptsNeeded))
          (relocatable_ptsToU32 pb.polys))
        (relocatable_ptsToU8 (if pb.isComplete then 1#8 else 0#8)))
      (relocatable_ptsTo pad hpad)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h40
    · change ((((SpqrNestedByteVecOwn block p .full pb.pts ∗
        ptsToU32 (p + 0x18#64) .full pb.ptsNeeded) ∗
        ptsToU32 (p + 0x1c#64) .full pb.polys) ∗
        ptsToU8 (p + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x21#64) .full pad) ⊢ _
      sep_perm
    · change _ ⊢ ((((SpqrNestedByteVecOwn block p .full pb.pts ∗
        ptsToU32 (p + 0x18#64) .full pb.ptsNeeded) ∗
        ptsToU32 (p + 0x1c#64) .full pb.polys) ∗
        ptsToU8 (p + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x21#64) .full pad)
      sep_perm
  unfold ProtoPolyDecoderOwn
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.sepExists fun pad =>
      Relocatable.bound_left (Relocatable.pure_left (pad.length = 7) fun hp => hbody pad hp))
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; intro hpad
    apply Entails.trans _ (sepExists_intro _ pad)
    exact pure_intro_left ⟨hbnd, hpad⟩
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad⟩
    apply Entails.trans _ (sepExists_intro _ pad)
    exact Entails.trans (pure_intro_left hpad) (pure_intro_left hbnd)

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

private theorem words64_split_8 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 + n) :
    ∃ (w : BitVec 64) (rest : List (BitVec 8)),
      rest.length = n ∧ bs = leBytes64 w ++ rest := by
  refine ⟨word64OfBytesLE (bs.take 8) 0, bs.drop 8, by simp; omega, ?_⟩
  have htake : (bs.take 8).length = 8 := by simp; omega
  have hw : leBytes64 (word64OfBytesLE (bs.take 8) 0) = bs.take 8 := by
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [hw, List.take_append_drop]

private theorem bs_words2 {bs : List (BitVec 8)} (h : bs.length = 16) :
    ∃ w0 w1 : BitVec 64, bs = leBytes64 w0 ++ leBytes64 w1 := by
  rcases words64_split_8 (n := 8) h with ⟨w0, r1, hr1, rfl⟩
  refine ⟨w0, word64OfBytesLE r1 0, ?_⟩
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem bs_words3 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64, bs = leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) := by
  rcases words64_split_8 (n := 16) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words2 hr1 with ⟨w1, w2, rfl⟩; exact ⟨w0, w1, w2, rfl⟩

private theorem bs_words4 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) := by
  rcases words64_split_8 (n := 24) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words3 hr1 with ⟨w1, w2, w3, rfl⟩; exact ⟨w0, w1, w2, w3, rfl⟩

private theorem bs_words5 {bs : List (BitVec 8)} (h : bs.length = 40) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ leBytes64 w4))) := by
  rcases words64_split_8 (n := 32) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words4 hr1 with ⟨w1, w2, w3, w4, rfl⟩; exact ⟨w0, w1, w2, w3, w4, rfl⟩

private theorem bs_words6 {bs : List (BitVec 8)} (h : bs.length = 48) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ leBytes64 w5)))) := by
  rcases words64_split_8 (n := 40) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words5 hr1 with ⟨w1, w2, w3, w4, w5, rfl⟩; exact ⟨w0, w1, w2, w3, w4, w5, rfl⟩

private theorem bs_words7 {bs : List (BitVec 8)} (h : bs.length = 56) :
    ∃ w0 w1 w2 w3 w4 w5 w6 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6))))) := by
  rcases words64_split_8 (n := 48) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words6 hr1 with ⟨w1, w2, w3, w4, w5, w6, rfl⟩; exact ⟨w0, w1, w2, w3, w4, w5, w6, rfl⟩

private theorem ptsTo_split_u64_3 (a : BitVec 64) (w0 w1 w2 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp),
      ptsTo_append_u64, BitVec.add_assoc]; rfl

private theorem ptsTo_split_u64_4 (a : BitVec 64) (w0 w1 w2 w3 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem ptsTo_split_u64_5 (a : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ leBytes64 w4)))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_4]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem ptsTo_split_u64_6 (a : BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ leBytes64 w5))))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem ptsTo_split_u64_7 (a : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5 ∗
       ptsToU64 (a + 48#64) .full w6) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private structure Init19 where
  u1 : BitVec 64
  u2 : BitVec 64
  u3 : BitVec 64
  u4 : BitVec 64
  u5 : BitVec 64
  u6 : BitVec 64
  u7 : BitVec 64
  u8 : BitVec 64
  u9 : BitVec 64
  u10 : BitVec 64
  u11 : BitVec 64
  u12 : BitVec 64
  u13 : BitVec 64
  u14 : BitVec 64
  u15 : BitVec 64
  u16 : BitVec 64
  u17 : BitVec 64
  u18 : BitVec 64
  u19 : BitVec 64

private def init152 (a : BitVec 64) (u : Init19) : SepProp :=
  ptsToU64 (a + 0x08#64) .full u.u1 ∗ ptsToU64 (a + 0x10#64) .full u.u2 ∗
  ptsToU64 (a + 0x18#64) .full u.u3 ∗ ptsToU64 (a + 0x20#64) .full u.u4 ∗
  ptsToU64 (a + 0x28#64) .full u.u5 ∗ ptsToU64 (a + 0x30#64) .full u.u6 ∗
  ptsToU64 (a + 0x38#64) .full u.u7 ∗ ptsToU64 (a + 0x40#64) .full u.u8 ∗
  ptsToU64 (a + 0x48#64) .full u.u9 ∗ ptsToU64 (a + 0x50#64) .full u.u10 ∗
  ptsToU64 (a + 0x58#64) .full u.u11 ∗ ptsToU64 (a + 0x60#64) .full u.u12 ∗
  ptsToU64 (a + 0x68#64) .full u.u13 ∗ ptsToU64 (a + 0x70#64) .full u.u14 ∗
  ptsToU64 (a + 0x78#64) .full u.u15 ∗ ptsToU64 (a + 0x80#64) .full u.u16 ∗
  ptsToU64 (a + 0x88#64) .full u.u17 ∗ ptsToU64 (a + 0x90#64) .full u.u18 ∗
  ptsToU64 (a + 0x98#64) .full u.u19

private theorem init152_eq (a : BitVec 64) (u : Init19) :
    init152 a u =
      (ptsToU64 (a + 0x08#64) .full u.u1 ∗ ptsToU64 (a + 0x10#64) .full u.u2 ∗
       ptsToU64 (a + 0x18#64) .full u.u3 ∗ ptsToU64 (a + 0x20#64) .full u.u4 ∗
       ptsToU64 (a + 0x28#64) .full u.u5 ∗ ptsToU64 (a + 0x30#64) .full u.u6 ∗
       ptsToU64 (a + 0x38#64) .full u.u7 ∗ ptsToU64 (a + 0x40#64) .full u.u8 ∗
       ptsToU64 (a + 0x48#64) .full u.u9 ∗ ptsToU64 (a + 0x50#64) .full u.u10 ∗
       ptsToU64 (a + 0x58#64) .full u.u11 ∗ ptsToU64 (a + 0x60#64) .full u.u12 ∗
       ptsToU64 (a + 0x68#64) .full u.u13 ∗ ptsToU64 (a + 0x70#64) .full u.u14 ∗
       ptsToU64 (a + 0x78#64) .full u.u15 ∗ ptsToU64 (a + 0x80#64) .full u.u16 ∗
       ptsToU64 (a + 0x88#64) .full u.u17 ∗ ptsToU64 (a + 0x90#64) .full u.u18 ∗
       ptsToU64 (a + 0x98#64) .full u.u19) := rfl

private theorem ptsTo_split_init160 (a : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 160) :
    ptsTo a .full bs ⊢ ∃ₛ u0 : BitVec 64, ∃ₛ u : Init19, ptsToU64 a .full u0 ∗ init152 a u := by
  have h1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
  rcases bs_words4 (bs := bs.take 32) (by simp; omega) with ⟨u0, u1, u2, u3, hu0⟩
  have h2 : bs.drop 32 = (bs.drop 32).take 32 ++ (bs.drop 32).drop 32 :=
    (List.take_append_drop 32 _).symm
  rcases bs_words4 (bs := (bs.drop 32).take 32) (by simp; omega) with ⟨u4, u5, u6, u7, hu4⟩
  have h3 : (bs.drop 32).drop 32 =
      ((bs.drop 32).drop 32).take 32 ++ ((bs.drop 32).drop 32).drop 32 :=
    (List.take_append_drop 32 _).symm
  rcases bs_words4 (bs := ((bs.drop 32).drop 32).take 32) (by simp; omega) with ⟨u8, u9, u10, u11, hu8⟩
  have h4 : ((bs.drop 32).drop 32).drop 32 =
      (((bs.drop 32).drop 32).drop 32).take 32 ++ (((bs.drop 32).drop 32).drop 32).drop 32 :=
    (List.take_append_drop 32 _).symm
  rcases bs_words4 (bs := (((bs.drop 32).drop 32).drop 32).take 32) (by simp; omega)
    with ⟨u12, u13, u14, u15, hu12⟩
  rcases bs_words4 (bs := (((bs.drop 32).drop 32).drop 32).drop 32) (by simp; omega)
    with ⟨u16, u17, u18, u19, hu16⟩
  let u : Init19 := ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19⟩
  have hsplit : ptsTo a .full bs = (ptsToU64 a .full u0 ∗ init152 a u) := by
    rw [init152_eq, h1, ptsTo_append (by simp; omega), hu0, ptsTo_split_u64_4,
        h2, ptsTo_append (by simp; omega), hu4, ptsTo_split_u64_4,
        h3, ptsTo_append (by simp; omega), hu8, ptsTo_split_u64_4,
        h4, ptsTo_append (by simp; omega), hu12, ptsTo_split_u64_4,
        hu16, ptsTo_split_u64_4]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    sep_perm
  rw [hsplit]
  exact sepEx u0 (sepEx u Entails.rfl)

private theorem ptsTo_merge_u64_28 (a : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64) :
    (ptsToU64 a .full w0 ∗ ptsToU64 (a + 0x08#64) .full w1 ∗
     ptsToU64 (a + 0x10#64) .full w2 ∗ ptsToU64 (a + 0x18#64) .full w3 ∗
     ptsToU64 (a + 0x20#64) .full w4 ∗ ptsToU64 (a + 0x28#64) .full w5 ∗
     ptsToU64 (a + 0x30#64) .full w6 ∗ ptsToU64 (a + 0x38#64) .full w7 ∗
     ptsToU64 (a + 0x40#64) .full w8 ∗ ptsToU64 (a + 0x48#64) .full w9 ∗
     ptsToU64 (a + 0x50#64) .full w10 ∗ ptsToU64 (a + 0x58#64) .full w11 ∗
     ptsToU64 (a + 0x60#64) .full w12 ∗ ptsToU64 (a + 0x68#64) .full w13 ∗
     ptsToU64 (a + 0x70#64) .full w14 ∗ ptsToU64 (a + 0x78#64) .full w15 ∗
     ptsToU64 (a + 0x80#64) .full w16 ∗ ptsToU64 (a + 0x88#64) .full w17 ∗
     ptsToU64 (a + 0x90#64) .full w18 ∗ ptsToU64 (a + 0x98#64) .full w19 ∗
     ptsToU64 (a + 0xa0#64) .full w20 ∗ ptsToU64 (a + 0xa8#64) .full w21 ∗
     ptsToU64 (a + 0xb0#64) .full w22 ∗ ptsToU64 (a + 0xb8#64) .full w23 ∗
     ptsToU64 (a + 0xc0#64) .full w24 ∗ ptsToU64 (a + 0xc8#64) .full w25 ∗
     ptsToU64 (a + 0xd0#64) .full w26 ∗ ptsToU64 (a + 0xd8#64) .full w27) =
    ptsTo a .full
      ((leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
        (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) ++
       ((leBytes64 w7 ++ (leBytes64 w8 ++ (leBytes64 w9 ++ (leBytes64 w10 ++
         (leBytes64 w11 ++ (leBytes64 w12 ++ leBytes64 w13)))))) ++
        ((leBytes64 w14 ++ (leBytes64 w15 ++ (leBytes64 w16 ++ (leBytes64 w17 ++
          (leBytes64 w18 ++ (leBytes64 w19 ++ leBytes64 w20)))))) ++
         (leBytes64 w21 ++ (leBytes64 w22 ++ (leBytes64 w23 ++ (leBytes64 w24 ++
          (leBytes64 w25 ++ (leBytes64 w26 ++ leBytes64 w27))))))))) := by
  rw [ptsTo_append (by simp), ptsTo_split_u64_7,
      ptsTo_append (by simp), ptsTo_split_u64_7,
      ptsTo_append (by simp), ptsTo_split_u64_7,
      ptsTo_split_u64_7]
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm


/-! ## 2. ProofLib V2 Word-Cell `wpOps` Rules, Uninit Carving, & Mixed-Width Stepper -/

private theorem v2_conseq {P P' G : SepProp} (h : P ⊢ P') (hnext : P' ⊢ G) : P ⊢ G :=
  Entails.trans h hnext

private theorem v2_exists_left {α : Type*} {P : α → SepProp} {G : SepProp}
    (h : ∀ x, P x ⊢ G) : (∃ₛ x, P x) ⊢ G :=
  sepExists_elim h

private theorem v2_pure_left {φ : Prop} {P G : SepProp}
    (h : φ → P ⊢ G) : (⌜φ⌝ ∗ P) ⊢ G :=
  pure_sepConj_elim_left h

private theorem bupd_carve_u64 {P R : SepProp} {a target v : BitVec 64}
    (ha : a = target) (hent : P ⊢ ptsToU64 a .full v ∗ R) :
    P ⊢ |==> (ptsToUninit target 8 ∗ R) := by
  subst ha
  exact Entails.trans hent (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full a (leBytes64 v)))
    (bupd_frame_r _ R))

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

private theorem v2_bupd_ptsTo_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {ctx P R : SepProp}
    {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo a .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsToUninit a n ∗ R) ⊢ ctx -∗ wpBlock onExit cfg fn ab post bid args tailPost) :
    P ⊢ ctx -∗ wpBlock onExit cfg fn ab post bid args tailPost :=
  v2_wpBlock_bupd_conseq
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_to_uninit_of_len hlen))
      (bupd_frame_r _ R)))
    hnext

private theorem v2_wpOps_bupd_ptsTo_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {K : List Val → SepProp}
    {ctx P R : SepProp} {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (hperm : P ⊢ ptsTo a .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsToUninit a n ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab ops env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab ops env K :=
  v2_wpOps_bupd_conseq
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_to_uninit_of_len hlen))
      (bupd_frame_r _ R)))
    hnext

private theorem v2_reloc_focus {G : SepProp}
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

private theorem v2_wpOps_reloc_focus {G : SepProp}
    {sz : Nat} {Q : BitVec 64 → SepProp} {ptr : BitVec 64} {P R : SepProp}
    (hrel : Relocatable sz Q)
    (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hperm : P ⊢ Q ptr ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst) →
      (ptsTo ptr .full bs ∗ H ∗ R) ⊢ G) :
    P ⊢ G :=
  v2_reloc_focus hrel hbnd hperm hk

private theorem v2_wpOps_reloc_reconstruct {G : SepProp} {Q : SepProp} {a : BitVec 64}
    {bs : List (BitVec 8)} {H P R : SepProp}
    (hrec : (ptsTo a .full bs ∗ H) ⊢ Q)
    (hperm : P ⊢ ptsTo a .full bs ∗ H ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (Q ∗ R) ⊢ G) :
    P ⊢ G :=
  Entails.trans (Entails.trans hperm (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (sepConj_mono_left R hrec))) hnext

/-! ### Compact V2 Mixed-Width (`ptsToU64` + `ptsToUninit` + Q/Pair) Stepper -/

section V2Stepper
open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def valTy : Expr := mkConst ``VDec.IR.Val
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp

private meta def mkBv64OfNat (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)

private meta def mkSepConj (a b : Expr) : Expr :=
  mkApp2 (mkConst ``AtomSep.sepConj) a b

private meta def mkEqRefl (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ty e

private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else none

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 || e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else
    acc.push e

private meta partial def getEnvElem? (env : Expr) (idx : Nat) : Option Expr :=
  let env := env.cleanupAnnotations
  if env.isAppOfArity ``List.cons 3 then
    if idx == 0 then some (env.getArg! 1) else getEnvElem? (env.getArg! 2) (idx - 1)
  else none

private meta partial def getNatList? (e : Expr) : Option (List Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match getNatLit? (e.getArg! 1), getNatList? (e.getArg! 2) with
    | some n, some rest => some (n :: rest)
    | _, _ => none
  else none

private meta def mkValListExpr (vals : List Expr) : Expr :=
  vals.foldr (fun v acc => mkApp3 (mkConst ``List.cons [Level.zero]) valTy v acc)
    (mkApp (mkConst ``List.nil [Level.zero]) valTy)

private meta def mkBv64Canon (root : Expr) (off : Nat) : MetaM Expr :=
  if off == 0 then pure root
  else mkAppM ``HAdd.hAdd #[root, mkBv64OfNat off]

private meta def getBv64Lit? (e : Expr) : Option UInt64 :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``OfNat.ofNat 3 then (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then (getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then (getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else none
  else none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) : MetaM (Expr × UInt64 × Bool × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kSum := k0 + k
      let hsum := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kSum.toNat)
      return (root, kSum, isC, mkApp7 (mkConst ``AtomSep.bv64_canon_add) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kSum.toNat) h1 hsum)
    else return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HSub.hSub 6 then
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kDiff := k0 - k
      let hdiff := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kDiff.toNat)
      return (root, kDiff, isC, mkApp7 (mkConst ``AtomSep.bv64_canon_sub) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kDiff.toNat) h1 hdiff)
    else return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    let lctx ← getLCtx
    if let some decl := lctx.find? fid then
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
  throwError "v2_w64: cannot prove `{lhs} = {rhs}`"

private meta def mkPureSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.evalPureOp, ``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags] do
    thms ← thms.addDeclToUnfold decl
  for lem in #[``VDec.V2.bv_ofInt_zero, ``BitVec.add_zero, ``BitVec.sub_zero,
      ``BitVec.zero_or, ``BitVec.or_zero] do
    thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private meta def extractEnvVal (env valIdxExpr : Expr) (projName : Name) : MetaM Expr := do
  let raw := match getNatLit? valIdxExpr with
    | some idx => (getEnvElem? env idx).getD (mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr)
    | none => mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr
  let (e', _) ← Meta.dsimp (mkApp (mkConst projName) raw) (← mkPureSimpCtx)
  return e'

private meta def canonizeAddrExpr (e : Expr) : MetaM (Expr × Nat × Expr × Expr) := do
  let (root, off, _, _) ← canonBv64 e
  let offNat := off.toNat
  let canonE ← mkBv64Canon root offNat
  let heq ← proveBv64Eq e canonE
  return (root, offNat, canonE, heq)

private meta def matchEntailsWand? (tgt : Expr) : Option (Expr × Expr × Expr) :=
  let tgt := tgt.cleanupAnnotations
  if tgt.isAppOfArity ``AtomSep.Entails 2 || tgt.isAppOfArity ``AtomSep.Entails 2 then
    let P := tgt.getArg! 0
    let rhs := (tgt.getArg! 1).cleanupAnnotations
    if rhs.isAppOfArity ``AtomSep.sepImp 2 || rhs.isAppOfArity ``AtomSep.sepImp 2 then
      some (P, rhs.getArg! 0, rhs.getArg! 1)
    else none
  else none

private meta def matchWpOps? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``VDec.V2.wpOps 6 then
    some (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``VDec.V2.wpOpsG 8 then
    some (e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5, e.getArg! 6, e.getArg! 7)
  else none

private meta def matchWpBlock? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``VDec.V2.wpBlock 8 then
    some (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5, e.getArg! 6, e.getArg! 7)
  else if e.isAppOfArity ``VDec.V2.wpBlockG 10 then
    some (e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5, e.getArg! 6, e.getArg! 7, e.getArg! 8, e.getArg! 9)
  else none

private meta def mkWpOpsGoal (P ctx onExit cfg ab ops env K : Expr) : Expr :=
  mkApp2 (mkConst ``AtomSep.Entails) P
    (mkApp2 (mkConst ``AtomSep.sepImp) ctx
      (mkApp6 (mkConst ``VDec.V2.wpOps) onExit cfg ab ops env K))

private meta def mkWpBlockGoal (P ctx onExit cfg fn ab post bid args tailPost : Expr) : Expr :=
  mkApp2 (mkConst ``AtomSep.Entails) P
    (mkApp2 (mkConst ``AtomSep.sepImp) ctx
      (mkApp8 (mkConst ``VDec.V2.wpBlock) onExit cfg fn ab post bid args tailPost))

private meta def stepPureOps : TacticM Bool := do
  let mut stepped := false
  let simpCtx ← mkPureSimpCtx
  repeat do
    let mvarId ← getMainGoal
    let tgt ← instantiateMVars (← mvarId.getType)
    let some (P, ctx, rhs) := matchEntailsWand? tgt | break
    let some (onExit, cfg, ab, opsE, env, K) := matchWpOps? rhs | break
    let opsRaw := opsE.cleanupAnnotations
    let (mvarId, ops) ←
      if opsRaw.isAppOfArity ``List.cons 3 || opsRaw.isAppOfArity ``List.nil 1 then
        pure (mvarId, opsRaw)
      else
        let w := (← whnf opsRaw).cleanupAnnotations
        let mvarId' ← mvarId.replaceTargetDefEq (mkWpOpsGoal P ctx onExit cfg ab w env K)
        setGoals [mvarId']
        pure (mvarId', w)
    if !ops.isAppOfArity ``List.cons 3 then break
    let op := (ops.getArg! 1).cleanupAnnotations
    let rest := ops.getArg! 2
    if !op.isAppOfArity ``VDec.IR.Op.pure 2 then break
    let pureOp := op.getArg! 0
    let args := op.getArg! 1
    let symAddr := mkApp (mkConst ``VDec.V2.CallCfg.symAddr) cfg
    let rawArgList := match getNatList? args with
      | some idxs =>
        match idxs.mapM (getEnvElem? env) with
        | some vals => mkValListExpr vals
        | none => mkApp2 (mkConst ``VDec.IR.envGetList) env args
      | none => mkApp2 (mkConst ``VDec.IR.envGetList) env args
    let rawVal := mkApp4 (mkConst ``VDec.IR.evalPureOp) symAddr ab pureOp rawArgList
    let (res, _) ← Meta.simp rawVal simpCtx #[]
    let mut newVal := res.expr
    let mut hv := res.proof?.getD (mkEqRefl valTy newVal)
    if newVal.isAppOfArity ``VDec.IR.Val.i64 1 then
      let inner := newVal.appArg!
      if inner.isAppOfArity ``HAdd.hAdd 6 then
        let (root, off, _, _) ← canonBv64 inner
        let canonInner ← mkBv64Canon root off.toNat
        if canonInner != inner then
          if let some heq ← (try some <$> proveBv64Eq inner canonInner catch _ => pure none) then
            let newVal' := mkApp (mkConst ``VDec.IR.Val.i64) canonInner
            let hv2 ← mkCongrArg (mkConst ``VDec.IR.Val.i64) heq
            hv := mkEqTrans valTy rawVal newVal newVal' hv hv2
            newVal := newVal'
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy newVal env
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal P ctx onExit cfg ab rest newEnv K)
    mvarId.assign (mkAppN (mkConst ``v2_wpOps_pure_eq)
      #[onExit, cfg, ab, pureOp, args, rest, env, K, ctx, P, newVal, hv, nextMVar])
    setGoals [nextMVar.mvarId!]
    stepped := true
  return stepped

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
    if a.isAppOfArity ``AtomSep.ptsToU64 3 || a.isAppOfArity ``AtomSep.ptsToU64 3 then
      let cAddr := a.getArg! 0; let dq := a.getArg! 1; let v := a.getArg! 2
      let (cRoot, cOff, _, _) ← canonBv64 cAddr
      if cOff.toNat == off then
        if ← withReducible (isDefEq cRoot root) then
          return some (a, cAddr, dq, v)
  return none

private meta partial def carveUninitCore (P root : Expr) (off w : Nat) : MetaM (Expr × Expr) := do
  let targetAddr ← mkBv64Canon root off
  let atoms := collectSepAtoms P
  for a in atoms do
    let a := a.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToUninit 2 || a.isAppOfArity ``AtomSep.ptsToUninit 2 then
      let slabAddr := a.getArg! 0
      let some slabLen := getNatLit? (a.getArg! 1) | continue
      let (sRoot, sOffBv, _, _) ← canonBv64 slabAddr
      let sOff := sOffBv.toNat
      if sOff ≤ off && off + w ≤ sOff + slabLen then
        if ← withReducible (isDefEq sRoot root) then
          let pullRes ← AtomSep.pullAtomsToFront P a (dupPersistent := false)
          let R0 := pullRes.frameExpr
          let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a R0) pullRes.eqProof
          let nLo := off - sOff
          let nHi := (sOff + slabLen) - (off + w)
          if nLo == 0 && nHi == 0 then
            let ha ← proveBv64Eq slabAddr targetAddr
            return (R0, mkAppN (mkConst ``bupd_carve_uninit_exact) #[P, R0, slabAddr, targetAddr, mkNatLit w, ha, hent])
          else if nLo == 0 then
            let aHi ← mkBv64Canon root (off + w)
            let ha ← proveBv64Eq slabAddr targetAddr
            let hHi ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[targetAddr, mkBv64OfNat w]) aHi
            let hn ← mkDecideProof (← mkEq (mkNatLit (w + nHi)) (mkNatLit slabLen))
            let h64 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (w + nHi), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let Rnew := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) aHi (mkNatLit nHi)) R0
            return (Rnew, mkAppN (mkConst ``bupd_carve_uninit_left)
              #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit w, mkNatLit nHi, ha, hn, h64, hHi, hent])
          else if nHi == 0 then
            let hMid ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[slabAddr, mkBv64OfNat nLo]) targetAddr
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + w)) (mkNatLit slabLen))
            let h64 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (nLo + w), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let Rnew := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) slabAddr (mkNatLit nLo)) R0
            return (Rnew, mkAppN (mkConst ``bupd_carve_uninit_right)
              #[P, R0, slabAddr, targetAddr, mkNatLit slabLen, mkNatLit nLo, mkNatLit w, hn, h64, hMid, hent])
          else
            let aHi ← mkBv64Canon root (off + w)
            let hMid ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[slabAddr, mkBv64OfNat nLo]) targetAddr
            let hHi ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[targetAddr, mkBv64OfNat w]) aHi
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + (w + nHi))) (mkNatLit slabLen))
            let h64a ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (nLo + (w + nHi)), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let h64b ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (w + nHi), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let Rnew := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) slabAddr (mkNatLit nLo))
              (mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) aHi (mkNatLit nHi)) R0)
            return (Rnew, mkAppN (mkConst ``bupd_carve_uninit_mid)
              #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit nLo, mkNatLit w, mkNatLit nHi,
                hn, h64a, h64b, hMid, hHi, hent])
  if w == 8 then
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``AtomSep.ptsToU64 3 || a.isAppOfArity ``AtomSep.ptsToU64 3 then
        let cAddr := a.getArg! 0; let dq := a.getArg! 1; let v := a.getArg! 2
        if ← withReducible (isDefEq dq (mkConst ``AtomSep.Dfrac.full)) then
          let (cRoot, cOffBv, _, _) ← canonBv64 cAddr
          if cOffBv.toNat == off then
            if ← withReducible (isDefEq cRoot root) then
              let pullRes ← AtomSep.pullAtomsToFront P a (dupPersistent := false)
              let R0 := pullRes.frameExpr
              let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a R0) pullRes.eqProof
              let ha ← proveBv64Eq cAddr targetAddr
              return (R0, mkAppN (mkConst ``bupd_carve_u64) #[P, R0, cAddr, targetAddr, v, ha, hent])
  if w > 8 then
    let mut stepW := 8
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``AtomSep.ptsToUninit 2 || a.isAppOfArity ``AtomSep.ptsToUninit 2 then
        let slabAddr := a.getArg! 0
        let some slabLen := getNatLit? (a.getArg! 1) | continue
        let (sRoot, sOffBv, _, _) ← canonBv64 slabAddr
        let sOff := sOffBv.toNat
        if sOff ≤ off && off < sOff + slabLen then
          if ← withReducible (isDefEq sRoot root) then
            let avail := (sOff + slabLen) - off
            if avail < w && avail > stepW then stepW := avail
    let (R1, h1) ← carveUninitCore P root off stepW
    let (R2, h2) ← carveUninitCore R1 root (off + stepW) (w - stepW)
    let a2 ← mkBv64Canon root (off + stepW)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[targetAddr, mkBv64OfNat stepW]) a2
    let hn ← mkDecideProof (← mkEq (mkNatLit (stepW + (w - stepW))) (mkNatLit w))
    let h64 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (stepW + (w - stepW)), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
    return (R2, mkAppN (mkConst ``bupd_carve_join)
      #[P, R1, R2, targetAddr, a2, mkNatLit stepW, mkNatLit (w - stepW), mkNatLit w, hn, h64, ha2, h1, h2])
  throwError "v2_w64: cannot carve `ptsToUninit ({root} + {off}) {w}` from `{P}`"

private meta def stepW64Core : TacticM Unit := do
  if ← stepPureOps then return
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some (P, ctx, rhs) := matchEntailsWand? tgt | throwError "v2_w64_step: goal is not `P ⊢ ctx -∗ wpOps ...`"
  let some (onExit, cfg, ab, opsE, env, K) := matchWpOps? rhs | throwError "v2_w64_step: goal is not `wpOps`"
  let ops := opsE.cleanupAnnotations
  if !ops.isAppOfArity ``List.cons 3 then throwError "v2_w64_step: empty ops"
  let op := (ops.getArg! 1).cleanupAnnotations
  let rest := ops.getArg! 2
  let atoms := collectSepAtoms P
  let fullC := mkConst ``AtomSep.Dfrac.full
  let commit (newEnv newP : Expr) (mkPrf : Expr → Expr) : TacticM Unit := do
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal newP ctx onExit cfg ab rest newEnv K)
    mvarId.assign (mkPrf nextMVar)
    setGoals [nextMVar.mvarId!]
    let _ ← stepPureOps
  if op.isAppOfArity ``VDec.IR.Op.load 4 then
    let w := (op.getArg! 0).cleanupAnnotations
    let s := (op.getArg! 1).cleanupAnnotations
    let o64 := (op.getArg! 2).cleanupAnnotations
    if w.isConstOf ``Arm64.MemWidth.X64 && s.isConstOf ``Bool.false && o64.isConstOf ``Bool.true then
      let addrIdx := op.getArg! 3
      let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
      let (root, off, _, _) ← canonizeAddrExpr targetAddr
      let some (atom, cAddr, dq, v) ← findU64Cell atoms root off
        | throwError "v2_w64_step: no `ptsToU64` at `{targetAddr}`"
      let haddr ← proveBv64Eq targetAddr cAddr
      let pullRes ← AtomSep.pullAtomsToFront P atom (dupPersistent := false)
      let frameR := pullRes.frameExpr
      let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj atom frameR) pullRes.eqProof
      let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.i64) v) env
      commit newEnv (mkSepConj atom frameR) fun nextMVar =>
        mkAppN (mkConst ``v2_wpOps_load64_u64)
          #[onExit, cfg, ab, addrIdx, rest, env, K, ctx, P, frameR, cAddr, dq, v, haddr, hent, nextMVar]
      return
    throwError "v2_w64_step: unsupported load `{op}`"
  if op.isAppOfArity ``VDec.IR.Op.loadPair64 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off | throwError "v2_w64_step: no u64 (1/2) at `{targetAddr}`"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8) | throwError "v2_w64_step: no u64 (2/2) at `{root}+{off+8}`"
    let h1 ← proveBv64Eq targetAddr c1
    let h2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let pair := mkSepConj a1 a2
    let pullRes ← AtomSep.pullAtomsToFront P pair (dupPersistent := false)
    let frameR := pullRes.frameExpr
    let assoc := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 a2 frameR
    let eqFull := mkEqTrans sepPropTy P (mkSepConj pair frameR) (mkSepConj a1 (mkSepConj a2 frameR)) pullRes.eqProof assoc
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a1 (mkSepConj a2 frameR)) eqFull
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.i64) v2)
      (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.i64) v1) env)
    commit newEnv (mkSepConj a1 (mkSepConj a2 frameR)) fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_loadPair64_u64)
        #[onExit, cfg, ab, addrIdx, rest, env, K, ctx, P, frameR, c1, c2, dq1, v1, v2, h1, h2, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off | throwError "v2_w64_step: no u64 (1/2) loadQ at `{targetAddr}`"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8) | throwError "v2_w64_step: no u64 (2/2) loadQ at `{root}+{off+8}`"
    let h1 ← proveBv64Eq targetAddr c1
    let h2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let pair := mkSepConj a1 a2
    let pullRes ← AtomSep.pullAtomsToFront P pair (dupPersistent := false)
    let frameR := pullRes.frameExpr
    let assoc := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 a2 frameR
    let eqFull := mkEqTrans sepPropTy P (mkSepConj pair frameR) (mkSepConj a1 (mkSepConj a2 frameR)) pullRes.eqProof assoc
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj a1 (mkSepConj a2 frameR)) eqFull
    let v128 ← mkAppM ``HAppend.hAppend #[v2, v1]
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.v128) v128) env
    commit newEnv (mkSepConj a1 (mkSepConj a2 frameR)) fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_loadQ_u64)
        #[onExit, cfg, ab, addrIdx, rest, env, K, ctx, P, frameR, c1, c2, dq1, v1, v2, h1, h2, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off | throwError "v2_w64_step: no u64 (1/4) loadPairQ at `{targetAddr}`"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8) | throwError "v2_w64_step: no u64 (2/4) loadPairQ"
    let some (a3, c3, _, v3) ← findU64Cell atoms root (off + 16) | throwError "v2_w64_step: no u64 (3/4) loadPairQ"
    let some (a4, c4, _, v4) ← findU64Cell atoms root (off + 24) | throwError "v2_w64_step: no u64 (4/4) loadPairQ"
    let h1 ← proveBv64Eq targetAddr c1
    let h2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let h3 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 16]) c3
    let h4 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 24]) c4
    let quad := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 a4))
    let pullRes ← AtomSep.pullAtomsToFront P quad (dupPersistent := false)
    let frameR := pullRes.frameExpr
    let rhsP := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 (mkSepConj a4 frameR)))
    let assoc1 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 (mkSepConj a2 (mkSepConj a3 a4)) frameR
    let assoc2 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a2 (mkSepConj a3 a4) frameR
    let assoc3 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a3 a4 frameR
    let eq23 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) a2) assoc3
    let eq2 ← Lean.Meta.mkEqTrans assoc2 eq23
    let eq12 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) a1) eq2
    let eqAssoc ← Lean.Meta.mkEqTrans assoc1 eq12
    let eqFull ← Lean.Meta.mkEqTrans pullRes.eqProof eqAssoc
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhsP eqFull
    let q1 ← mkAppM ``HAppend.hAppend #[v2, v1]
    let q2 ← mkAppM ``HAppend.hAppend #[v4, v3]
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.v128) q2)
      (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.v128) q1) env)
    commit newEnv rhsP fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_loadPairQ_u64)
        #[onExit, cfg, ab, addrIdx, rest, env, K, ctx, P, frameR, c1, c2, c3, c4, dq1, v1, v2, v3, v4,
          h1, h2, h3, h4, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.store 3 then
    if (op.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.MemWidth.X64 then
      let addrIdx := op.getArg! 1; let valIdx := op.getArg! 2
      let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
      let newV ← extractEnvVal env valIdx ``VDec.IR.Val.as64
      let (root, off, canonAddr, haddr) ← canonizeAddrExpr targetAddr
      let (frameR, hcarve) ← carveUninitCore P root off 8
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) canonAddr fullC newV) frameR
      commit env newP fun nextMVar =>
        mkAppN (mkConst ``v2_wpOps_store64_bupd)
          #[onExit, cfg, ab, addrIdx, valIdx, rest, env, K, ctx, P, frameR, canonAddr, newV,
            haddr, mkEqRefl bv64Ty newV, hcarve, nextMVar]
      return
    throwError "v2_w64_step: unsupported store `{op}`"
  if op.isAppOfArity ``VDec.IR.Op.storePair64 3 then
    let addrIdx := op.getArg! 0; let v1Idx := op.getArg! 1; let v2Idx := op.getArg! 2
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let new1 ← extractEnvVal env v1Idx ``VDec.IR.Val.as64
    let new2 ← extractEnvVal env v2Idx ``VDec.IR.Val.as64
    let (root, off, c1, haddr) ← canonizeAddrExpr targetAddr
    let c2 ← mkBv64Canon root (off + 8)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let (frameR, hcarve) ← carveUninitCore P root off 16
    let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c1 fullC new1)
      (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c2 fullC new2) frameR)
    commit env newP fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_storePair64_bupd)
        #[onExit, cfg, ab, addrIdx, v1Idx, v2Idx, rest, env, K, ctx, P, frameR, c1, c2, new1, new2,
          haddr, ha2, mkEqRefl bv64Ty new1, mkEqRefl bv64Ty new2, hcarve, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.storeQ 2 then
    let addrIdx := op.getArg! 0; let valIdx := op.getArg! 1
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let val128 ← extractEnvVal env valIdx ``VDec.IR.Val.as128
    let (lo, hi, hv) ← splitV128 val128
    let (root, off, c1, haddr) ← canonizeAddrExpr targetAddr
    let c2 ← mkBv64Canon root (off + 8)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let (frameR, hcarve) ← carveUninitCore P root off 16
    let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c1 fullC lo)
      (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c2 fullC hi) frameR)
    commit env newP fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_storeQ_bupd)
        #[onExit, cfg, ab, addrIdx, valIdx, rest, env, K, ctx, P, frameR, c1, c2, lo, hi,
          haddr, ha2, hv, hcarve, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.storePairQ 3 then
    let addrIdx := op.getArg! 0; let v1Idx := op.getArg! 1; let v2Idx := op.getArg! 2
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let val1 ← extractEnvVal env v1Idx ``VDec.IR.Val.as128
    let val2 ← extractEnvVal env v2Idx ``VDec.IR.Val.as128
    let (lo1, hi1, hv1) ← splitV128 val1
    let (lo2, hi2, hv2) ← splitV128 val2
    let (root, off, c1, haddr) ← canonizeAddrExpr targetAddr
    let c2 ← mkBv64Canon root (off + 8)
    let c3 ← mkBv64Canon root (off + 16)
    let c4 ← mkBv64Canon root (off + 24)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let ha3 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 16]) c3
    let ha4 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 24]) c4
    let (frameR, hcarve) ← carveUninitCore P root off 32
    let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c1 fullC lo1)
      (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c2 fullC hi1)
        (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c3 fullC lo2)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) c4 fullC hi2) frameR)))
    commit env newP fun nextMVar =>
      mkAppN (mkConst ``v2_wpOps_storePairQ_bupd)
        #[onExit, cfg, ab, addrIdx, v1Idx, v2Idx, rest, env, K, ctx, P, frameR,
          c1, c2, c3, c4, lo1, hi1, lo2, hi2, haddr, ha2, ha3, ha4, hv1, hv2, hcarve, nextMVar]
    return
  throwError "v2_w64_step: stopping at `{op}`"

end V2Stepper

local elab "v2_w64_step" : tactic => Lean.Elab.Tactic.withMainContext stepW64Core

local elab "v2_carve_uninit" r:term:max o:term:max l:term:max : tactic => Lean.Elab.Tactic.withMainContext do
  let rootE ← Lean.Elab.Tactic.elabTerm r (some bv64Ty)
  let offE ← Lean.Elab.Tactic.elabTerm o (some (Lean.mkConst ``Nat))
  let lenE ← Lean.Elab.Tactic.elabTerm l (some (Lean.mkConst ``Nat))
  let some off := getNatLit? (← Lean.Meta.whnf offE) | throwError "v2_carve_uninit: offset must be Nat literal"
  let some len := getNatLit? (← Lean.Meta.whnf lenE) | throwError "v2_carve_uninit: length must be Nat literal"
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.instantiateMVars (← mvarId.getType)
  let some (P, ctx, rhs) := matchEntailsWand? tgt | throwError "v2_carve_uninit: expected `P ⊢ ctx -∗ wp*`"
  let (R, hcarve) ← carveUninitCore P rootE off len
  let targetAddr ← mkBv64Canon rootE off
  let newP := mkSepConj (Lean.mkApp2 (Lean.mkConst ``AtomSep.ptsToUninit) targetAddr (Lean.mkNatLit len)) R
  if let some (onExit, cfg, ab, ops, env, K) := matchWpOps? rhs then
    let nextMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal newP ctx onExit cfg ab ops env K)
    mvarId.assign (Lean.mkAppN (Lean.mkConst ``v2_wpOps_bupd_conseq)
      #[onExit, cfg, ab, ops, env, K, ctx, P, newP, hcarve, nextMVar])
    Lean.Elab.Tactic.setGoals [nextMVar.mvarId!]
  else if let some (onExit, cfg, fn, ab, post, bid, args, tailPost) := matchWpBlock? rhs then
    let nextMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkWpBlockGoal newP ctx onExit cfg fn ab post bid args tailPost)
    mvarId.assign (Lean.mkAppN (Lean.mkConst ``v2_wpBlock_bupd_conseq)
      #[onExit, cfg, fn, ab, post, tailPost, bid, args, ctx, P, newP, hcarve, nextMVar])
    Lean.Elab.Tactic.setGoals [nextMVar.mvarId!]
  else
    throwError "v2_carve_uninit: goal RHS must be `wpOps` or `wpBlock`"

private meta partial def reverseExprList? (e : Lean.Expr) (acc : List Lean.Expr := []) : Option (List Lean.Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.cons 3 then reverseExprList? (e.getArg! 2) (e.getArg! 1 :: acc)
  else none

local elab "v2_enter" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← Lean.instantiateMVars (← mvarId.getType)
  let some (P, ctx, rhs) := matchEntailsWand? tgt | throwError "v2_enter: expected `P ⊢ ctx -∗ wpBlock ...`"
  let some (onExit, cfg, fn, ab, post, bid, args, tailPost) := matchWpBlock? rhs
    | throwError "v2_enter: expected `wpBlock`"
  let fnVal ← Lean.Meta.whnf fn
  let allocasE := fnVal.getArg! 4
  let blocksE := fnVal.getArg! 5
  let lookupE ← Lean.Meta.mkAppM ``GetElem?.getElem? #[blocksE, bid]
  let reduced ← Lean.Meta.whnf lookupE
  let blkRaw :=
    if reduced.isAppOfArity ``Option.some 2 then reduced.getArg! 1
    else panic! "v2_enter: block not found"
  let blk ← Lean.Meta.whnf blkRaw
  let opsE := blk.getArg! 1
  let termE := blk.getArg! 2
  let revArgs := match reverseExprList? args with
    | some xs => mkValListExpr xs
    | none => Lean.mkApp2 (Lean.mkConst ``List.reverse [Lean.Level.zero]) valTy args
  let kBody ← Lean.Meta.withLocalDeclD `env' (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) valTy) fun env' => do
    let onJump ← Lean.Meta.withLocalDeclD `nb (Lean.mkConst ``Nat) fun nb =>
      Lean.Meta.withLocalDeclD `na (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) valTy) fun na =>
        Lean.Meta.mkLambdaFVars #[nb, na]
          (Lean.mkApp8 (Lean.mkConst ``VDec.V2.wpBlock) onExit cfg fn ab post nb na tailPost)
    Lean.Meta.mkLambdaFVars #[env']
      (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpTerm) #[onExit, cfg, onJump, post, termE, env', allocasE, ab, tailPost])
  let hb ← Lean.Meta.mkEqRefl (← Lean.Meta.mkAppM ``Option.some #[blk])
  let nextMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkWpOpsGoal P ctx onExit cfg ab opsE revArgs kBody)
  mvarId.assign (Lean.mkAppN (Lean.mkConst ``v2_wpBlock_enter)
    #[onExit, cfg, fn, ab, post, tailPost, bid, args, blk, ctx, P, hb, nextMVar])
  Lean.Elab.Tactic.setGoals [nextMVar.mvarId!]
  let _ ← stepPureOps
  let g ← Lean.Elab.Tactic.getMainGoal
  let t2 ← Lean.instantiateMVars (← g.getType)
  if let some (_, _, r2) := matchEntailsWand? t2 then
    if let some (_, _, _, ops2, _, _) := matchWpOps? r2 then
      if ops2.cleanupAnnotations.isAppOfArity ``List.nil 1 then
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          try (
            (first | apply v2_wpOps_nil_jump | apply v2_wpOps_nil_condBr | apply v2_wpOps_nil_ret)
            try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
              VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
              List.reverse, List.reverseAux, List.append]))))

local macro "v2_w64_ops" : tactic =>
  `(tactic| (
    try dsimp only [List.reverse, List.reverseAux, List.append]
    repeat v2_w64_step))

local macro "v2_w64_steps" : tactic =>
  `(tactic| (
    v2_w64_ops
    try (
      (first
        | apply v2_wpOps_nil_jump
        | apply v2_wpOps_nil_condBr
        | apply v2_wpOps_nil_ret)
      try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
        VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
        List.reverse, List.reverseAux, List.append])))

/-! ## 3. V2 Call Configuration, Callee `CallSpec`s, & `FnSpecAt` Call Combinators -/

private abbrev statesIntoPbMcs
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat) : Nat :=
  Nat.max 16 (Nat.max (Nat.max encStackNeed decStackNeed)
    (Nat.max allocStackNeed deallocStackNeed))

private abbrev statesIntoPbCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrStatesIntoPbMachCFG spqrStatesIntoPbHints mcs

private def statesIntoPbV2TailPost {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp :=
  fun _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      V1StatePBOwn block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗
      heap physAfter slotsAfter

private abbrev statesIntoPbV2Post {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rv =>
    statesIntoPbV2TailPost heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed rv ∗
    allocasUninit ab [1424] 0

private theorem envGetList_length (env : List Val) : ∀ is, (envGetList env is).length = is.length
  | [] => rfl
  | _ :: t => congrArg (· + 1) (envGetList_length env t)

private def polyEncoderIntoPbV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr srcPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn2_void (stackNeed := stackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = srcPtr ∧ outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ srcPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn block srcPtr .full enc ∗ heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        ProtoPolyEncoderOwn block outPtr .full enc.intoPb ∗
        ptsToUninit srcPtr 0x190 ∗ heap physAfter slotsAfter)

private def polyDecoderIntoPbV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr srcPtr : BitVec 64) (dec : PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn2_void (stackNeed := stackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = srcPtr ∧ outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ srcPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn block srcPtr .full dec ∗ heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        ProtoPolyDecoderOwn block outPtr .full dec.intoPb ∗
        ptsToUninit srcPtr 0x190 ∗ heap physAfter slotsAfter)

private theorem v2_call_0_core {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ctx : SepProp} [SepPersistent ctx]
    {ab : AllocaId → BitVec 64} {sym : VDec.IR.SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {P R : SepProp} (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 0 = true)
    (hfn : ctx ⊢ FnSpecAt onExit (cfg.symAddr sym) spec)
    (hpre : P ⊢ spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R)
    (hnext : (spec.post (abiValsOfVals (envGetList env argIdxs)) [] ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.call sym argIdxs 0 0 :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono hpre (pers_dup_self ctx)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx hfn)) ?_
  refine Entails.trans (by sep_perm :
      (spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R) ∗
        (FnSpecAt onExit (cfg.symAddr sym) spec ∗ ctx) ⊢
      FnSpecAt onExit (cfg.symAddr sym) spec ∗
        spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ (R ∗ ctx)) ?_
  refine Entails.trans ?_ (wpOps_call_0 spec hchk)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ spec.post (abiValsOfVals (envGetList env argIdxs)) [] ⊢
      (spec.post (abiValsOfVals (envGetList env argIdxs)) [] ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

private theorem v2_call_1_core {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ctx : SepProp} [SepPersistent ctx]
    {ab : AllocaId → BitVec 64} {sym : VDec.IR.SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {P R : SepProp} (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 1 spec.sig false (cfg.symSimdSig sym).1 0 = true)
    (hfn : ctx ⊢ FnSpecAt onExit (cfg.symAddr sym) spec)
    (hpre : P ⊢ spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R)
    (hnext : ∀ r0 : BitVec 64,
      (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest (.i64 r0 :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.call sym argIdxs 1 0 :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono hpre (pers_dup_self ctx)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx hfn)) ?_
  refine Entails.trans (by sep_perm :
      (spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R) ∗
        (FnSpecAt onExit (cfg.symAddr sym) spec ∗ ctx) ⊢
      FnSpecAt onExit (cfg.symAddr sym) spec ∗
        spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ (R ∗ ctx)) ?_
  refine Entails.trans ?_ (wpOps_call_1 spec hchk)
  refine sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepForall_intro fun r0 => sepImp_intro ?_))
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] ⊢
      (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx (hnext r0)) (sepImp_mp _ _))

private def dummyStatesCfg : CallCfg where
  symAddr := fun _ => 0#64
  symSig? := VDec.V2.symSigOfSigs spqrStatesIntoPbMachCFG.symSigs
  maxCalleeStack := 0
  maxTailStack := 1520
  sretSyms := spqrStatesIntoPbMachCFG.sretSyms
  flavor := .sysv
  retCount := 0
  symSimdSig := VDec.Lift.symSimdSigOf spqrStatesIntoPbMachCFG.symSimdSigs
  vretCount := 0

private theorem statesIntoPb_checkCall {pl : LinkPlacement} {mcs sym nArgs retCount stackNeed : Nat}
    (h : stackNeed ≤ mcs)
    (h0 : dummyStatesCfg.checkCall (some sym) nArgs retCount (.c nArgs retCount 0) false 0 0 = true := by decide) :
    (statesIntoPbCfg pl mcs).checkCall (some sym) nArgs retCount (.c nArgs retCount stackNeed) false
      ((statesIntoPbCfg pl mcs).symSimdSig sym).1 0 = true := by
  have hsimd : ((statesIntoPbCfg pl mcs).symSimdSig sym).1 = 0 := by
    simp [statesIntoPbCfg, CallCfg.ofFn, spqrStatesIntoPbMachCFG, VDec.Lift.symSimdSigOf]
  rw [hsimd]
  dsimp only [dummyStatesCfg, statesIntoPbCfg, CallCfg.ofFn, CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨h0.2.1.1, h⟩, h0.2.2⟩

private theorem v2_call_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {P : SepProp}
    (hnext : P ⊢ ctx -∗ wpOps onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      ab (.call 2 [] 0 0 :: rest) env K := by
  refine v2_call_0_core rustNoAllocShimV2Spec (R := P)
    (statesIntoPb_checkCall (Nat.zero_le _)) ?_ ?_ ?_
  · change ctx ⊢ FnSpecAt onExit (pl.symAddr rustNoAllocShimSym) rustNoAllocShimV2Spec
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) deps.shim_ok)
  · simp [rustNoAllocShimV2Spec, CallSpec.fn0_void, emp_sepConj]; exact Entails.rfl
  · simp [rustNoAllocShimV2Spec, CallSpec.fn0_void, emp_sepConj]; exact hnext

private theorem v2_call_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List Op}
    {env : List Val} {K : List Val → SepProp} {P R : SepProp} {req pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 (BitVec.ofNat 64 req), .i64 1#64])
    (h1 : 1 ≤ req) (hmax : req ≤ MAX_MALLOC_REQ)
    (hpa : mallocPhysCost req ≤ pa) (hsa : mallocSlotsCost req ≤ sa)
    (hperm : P ⊢ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ ptr : BitVec 64,
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      (ptsToUninit ptr req ∗ m.Block ptr req ∗
       m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req) ∗ R) ⊢
      ctx -∗ wpOps onExit
        (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
        ab rest (.i64 ptr :: env) K) :
    P ⊢ ctx -∗ wpOps onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      ab (.call 0 argIdxs 1 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 2 := by
    rw [← envGetList_length env argIdxs, hargs]; rfl
  have hreq64 : req < 2 ^ 64 := by unfold MAX_MALLOC_REQ at hmax; omega
  have hreq_bv : (BitVec.ofNat 64 req).toNat = req := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq64]
  refine v2_call_1_core (rdlAllocV2Spec m.Heap m.Block pa sa deps.allocStackNeed) (R := R) ?_ ?_ ?_ ?_
  · rw [hlen_args]
    exact statesIntoPb_checkCall (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  · change ctx ⊢ FnSpecAt onExit (pl.symAddr rustAllocSym) (rdlAllocV2Spec m.Heap m.Block pa sa deps.allocStackNeed)
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.alloc_ok pa sa))
  · rw [hargs]
    simp only [rdlAllocV2Spec, CallSpec.fn2, abiValsOfVals, abiValOfVal, CallSpec.a64,
      CallSpec.listGetD, List.map, hreq_bv, show (1#64).toNat = 1 from rfl]
    exact Entails.trans hperm
      (sepConj_mono_left R (pure_sepConj_intro_left ⟨h1, hmax, by omega, by omega, hpa, hsa⟩ Entails.rfl))
  · intro ptr
    rw [hargs]
    simp only [rdlAllocV2Spec, CallSpec.fn2, abiValsOfVals, abiValOfVal, CallSpec.a64,
      CallSpec.listGetD, List.map, hreq_bv]
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨hnn, hal, hva, hbnd⟩ =>
      Entails.trans (by sep_perm) (hnext ptr hnn hal hva hbnd)

private theorem v2_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List Op}
    {env : List Val} {K : List Val → SepProp} {P R : SepProp}
    {ptr capWord : BitVec 64} {req pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 ptr, .i64 capWord, .i64 1#64])
    (hnn : ptr ≠ 0#64)
    (hperm : P ⊢ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (m.Heap (pa + freePhysRefund req) sa ∗ R) ⊢
      ctx -∗ wpOps onExit
        (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
        ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      ab (.call 1 argIdxs 0 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 3 := by
    rw [← envGetList_length env argIdxs, hargs]; rfl
  refine v2_call_0_core (freeBlockBudgetV2Spec m.Heap m.Block ptr req pa sa deps.deallocStackNeed) (R := R) ?_ ?_ ?_ ?_
  · rw [hlen_args]
    exact statesIntoPb_checkCall (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  · change ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (freeBlockBudgetV2Spec m.Heap m.Block ptr req pa sa deps.deallocStackNeed)
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.dealloc_ok ptr req pa sa))
  · rw [hargs]
    simp only [freeBlockBudgetV2Spec, CallSpec.fn3_void, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨trivial, hnn⟩ Entails.rfl)
  · exact hnext

private theorem bv64_msb_false_of_lt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_eq_decide_div_mod_eq]; omega

private theorem bv64_eq_zero_iff_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp [BitVec.toNat_eq]; omega

private theorem spqrByteVecOwn_of_cloned {block : BitVec 64 → Nat → SepProp}
    {ct1 : List (BitVec 8)} {newPtr : BitVec 64} {Hnew : SepProp}
    (hlen63 : ct1.length < 2 ^ 63) (hptr_ne : newPtr ≠ 0#64)
    (hptr_bnd : newPtr.toNat + ct1.length ≤ 2 ^ 64)
    (hbuf : Hnew ⊢ (if ct1.length = 0 then emp
      else ptsTo newPtr .full ct1 ∗ ptsToUninit (newPtr + BitVec.ofNat 64 ct1.length) 0 ∗
        block newPtr ct1.length)) :
    ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full
        (leBytes64 (BitVec.ofNat 64 ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 ct1.length))) ∗ Hnew) ⊢
      SpqrByteVecOwn block dst .full ct1 := by
  intro dst hdst
  rw [ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  refine sepEx ct1.length (sepEx newPtr ?_)
  refine pure_sepConj_intro_left ⟨hdst, Nat.le_refl _, hlen63, hptr_ne, hptr_bnd⟩ ?_
  rw [Nat.sub_self]; simp only [↓reduceIte]
  exact Entails.trans (sepConj_mono_right _ hbuf) (by sep_perm)


private theorem v2_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List Op}
    {env : List Val} {K : List Val → SepProp} {P R : SepProp}
    {dstPtr srcPtr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hargs : envGetList env argIdxs = [.i64 dstPtr, .i64 srcPtr, .i64 (BitVec.ofNat 64 len)])
    (hlen : bs.length = len) (hlen64 : len < 2 ^ 64 := by omega)
    (hdst : dstPtr.toNat + len ≤ 2 ^ 64) (hsrc : srcPtr.toNat + len ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit dstPtr len ∗ ptsTo srcPtr .full bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R) ⊢
      ctx -∗ wpOps onExit
        (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
        ab rest (.i64 dstPtr :: env) K) :
    P ⊢ ctx -∗ wpOps onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      ab (.call 3 argIdxs 1 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 3 := by
    rw [← envGetList_length env argIdxs, hargs]; rfl
  have hlen_bv : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  refine v2_call_1_core (memcpyUninitV2Spec .full bs) (R := R) ?_ ?_ ?_ ?_
  · rw [hlen_args]
    exact statesIntoPb_checkCall (Nat.zero_le _)
  · change ctx ⊢ FnSpecAt onExit (pl.symAddr extMemcpySym) (memcpyUninitV2Spec .full bs)
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.memcpy_ok bs))
  · rw [hargs]
    simp only [memcpyUninitV2Spec, CallSpec.fn3, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map, hlen_bv]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dstPtr len ∗ ptsTo srcPtr .full bs) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl)
  · intro rv
    rw [hargs]
    simp only [memcpyUninitV2Spec, CallSpec.fn3, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map]
    refine Entails.trans (by sep_perm :
        (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ ⌜rv = dstPtr⌝) ∗ R ⊢
        ⌜rv = dstPtr⌝ ∗ (ptsTo dstPtr .full bs ∗ ptsTo srcPtr .full bs ∗ R))
      (pure_sepConj_elim_left fun hrv => by subst hrv; exact hnext)

private theorem v2_call_enc_into_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List Op}
    {env : List Val} {K : List Val → SepProp} {P R : SepProp}
    {outPtr srcPtr : BitVec 64} {enc : PolyEncoder} {pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 outPtr, .i64 srcPtr])
    (ho : outPtr.toNat + 0x38 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : deps.encPhys enc ≤ pa) (hsa' : deps.encSlots enc ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn m.Block srcPtr .full enc ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (_ : Unit) (pa' sa' : Nat),
      pa - deps.encPhys enc ≤ pa' → sa - deps.encSlots enc ≤ sa' →
      (ProtoPolyEncoderOwn m.Block outPtr .full enc.intoPb ∗
       ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) ⊢
      ctx -∗ wpOps onExit
        (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
        ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      ab (.call 4 argIdxs 0 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 2 := by
    rw [← envGetList_length env argIdxs, hargs]; rfl
  refine v2_call_0_core (polyEncoderIntoPbV2Spec m.Heap m.Block outPtr srcPtr enc pa sa
      (deps.encPhys enc) (deps.encSlots enc) deps.encStackNeed) (R := R) ?_ ?_ ?_ ?_
  · rw [hlen_args]
    exact statesIntoPb_checkCall (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  · change ctx ⊢ FnSpecAt onExit (pl.atomAddr polyEncoderIntoPbAtom.id + 0#64) _
    rw [BitVec.add_zero]
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.enc_into_pb_ok outPtr srcPtr enc pa sa ho hoa hs hsa))
  · rw [hargs]
    simp only [polyEncoderIntoPbV2Spec, CallSpec.fn2_void, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn m.Block srcPtr .full enc ∗ m.Heap pa sa) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨trivial, trivial, ho, hs, hpa, hsa'⟩ Entails.rfl)
  · simp only [polyEncoderIntoPbV2Spec, CallSpec.fn2_void]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hp', hs'⟩
    exact Entails.trans (by sep_perm) (hnext () pa' sa' hp' hs')

private theorem v2_call_dec_into_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : StatesIntoPbDeps onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {argIdxs : List Nat} {rest : List Op}
    {env : List Val} {K : List Val → SepProp} {P R : SepProp}
    {outPtr srcPtr : BitVec 64} {dec : PolyDecoder} {pa sa : Nat}
    (hargs : envGetList env argIdxs = [.i64 outPtr, .i64 srcPtr])
    (ho : outPtr.toNat + 0x28 ≤ 2 ^ 64) (hoa : outPtr.toNat % 8 = 0)
    (hs : srcPtr.toNat + 0x190 ≤ 2 ^ 64) (hsa : srcPtr.toNat % 8 = 0)
    (hpa : deps.decPhys dec ≤ pa) (hsa' : deps.decSlots dec ≤ sa)
    (hperm : P ⊢ ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn m.Block srcPtr .full dec ∗
      m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ (_ : Unit) (pa' sa' : Nat),
      pa - deps.decPhys dec ≤ pa' → sa - deps.decSlots dec ≤ sa' →
      (ProtoPolyDecoderOwn m.Block outPtr .full dec.intoPb ∗
       ptsToUninit srcPtr 0x190 ∗ m.Heap pa' sa' ∗ R) ⊢
      ctx -∗ wpOps onExit
        (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
        ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      ab (.call 5 argIdxs 0 0 :: rest) env K := by
  have hlen_args : argIdxs.length = 2 := by
    rw [← envGetList_length env argIdxs, hargs]; rfl
  refine v2_call_0_core (polyDecoderIntoPbV2Spec m.Heap m.Block outPtr srcPtr dec pa sa
      (deps.decPhys dec) (deps.decSlots dec) deps.decStackNeed) (R := R) ?_ ?_ ?_ ?_
  · rw [hlen_args]
    exact statesIntoPb_checkCall (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  · change ctx ⊢ FnSpecAt onExit (pl.atomAddr polyDecoderIntoPbAtom.id + 0#64) _
    rw [BitVec.add_zero]
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.dec_into_pb_ok outPtr srcPtr dec pa sa ho hoa hs hsa))
  · rw [hargs]
    simp only [polyDecoderIntoPbV2Spec, CallSpec.fn2_void, abiValsOfVals, abiValOfVal,
      CallSpec.a64, CallSpec.listGetD, List.map]
    refine Entails.trans hperm ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn m.Block srcPtr .full dec ∗ m.Heap pa sa) ∗ R) ?_
    exact sepConj_mono_left R (pure_sepConj_intro_left ⟨trivial, trivial, ho, hs, hpa, hsa'⟩ Entails.rfl)
  · simp only [polyDecoderIntoPbV2Spec, CallSpec.fn2_void]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hp', hs'⟩
    exact Entails.trans (by sep_perm) (hnext () pa' sa' hp' hs')

/-! ## 4. Shared Epilogue `B18`, `B17`, `B13`, and 11 Variant Arms -/

section IrProofs

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {deps : StatesIntoPbDeps onExit pl ctx m}
  {ab : AllocaId → BitVec 64}

local macro "IrOk" selfPtr:term:max sretPtr:term:max pa:term:max sa:term:max
    st:term:max bid:term:max args:term:max P:term:max : term =>
  `($P ⊢ ctx -∗ VDec.V2.wpBlock onExit
    (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
    spqrStatesIntoPbIR ab
    (statesIntoPbV2Post m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys $st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots $st) ab)
    $bid $args
    (statesIntoPbV2TailPost m.Heap m.Block $selfPtr $sretPtr $st $pa $sa
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys $st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots $st)))

omit [SepPersistent ctx] in
private theorem epilogue_b18_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full
      ((leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
        (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) ++
       ((leBytes64 w7 ++ (leBytes64 w8 ++ (leBytes64 w9 ++ (leBytes64 w10 ++
         (leBytes64 w11 ++ (leBytes64 w12 ++ leBytes64 w13)))))) ++
        ((leBytes64 w14 ++ (leBytes64 w15 ++ (leBytes64 w16 ++ (leBytes64 w17 ++
          (leBytes64 w18 ++ (leBytes64 w19 ++ leBytes64 w20)))))) ++
         (leBytes64 w21 ++ (leBytes64 w22 ++ (leBytes64 w23 ++ (leBytes64 w24 ++
          (leBytes64 w25 ++ (leBytes64 w26 ++ leBytes64 w27))))))))) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full w24 ∗ ptsToU64 (ab 0 + 0x08#64) .full w25 ∗
       ptsToU64 (ab 0 + 0x10#64) .full w26 ∗ ptsToU64 (ab 0 + 0x18#64) .full w27 ∗
       ptsToU64 (ab 0 + 0x20#64) .full w8 ∗ ptsToU64 (ab 0 + 0x28#64) .full w9 ∗
       ptsToU64 (ab 0 + 0x30#64) .full w10 ∗ ptsToU64 (ab 0 + 0x38#64) .full w11 ∗
       ptsToU64 (ab 0 + 0x40#64) .full w12 ∗ ptsToU64 (ab 0 + 0x48#64) .full w13 ∗
       ptsToU64 (ab 0 + 0x50#64) .full w14 ∗ ptsToU64 (ab 0 + 0x58#64) .full w15 ∗
       ptsToU64 (ab 0 + 0x60#64) .full w16 ∗ ptsToU64 (ab 0 + 0x68#64) .full w17 ∗
       ptsToU64 (ab 0 + 0x70#64) .full w18 ∗ ptsToU64 (ab 0 + 0x78#64) .full w19 ∗
       ptsToU64 (ab 0 + 0x80#64) .full w20 ∗ ptsToU64 (ab 0 + 0x88#64) .full w21 ∗
       ptsToU64 (ab 0 + 0x90#64) .full w22 ∗ ptsToU64 (ab 0 + 0x98#64) .full w23 ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       ptsToU64 (ab 0 + 0x4c0#64) .full w1 ∗ ptsToU64 (ab 0 + 0x4c8#64) .full w2 ∗
       ptsToU64 (ab 0 + 0x4d0#64) .full w3 ∗ ptsToU64 (ab 0 + 0x4d8#64) .full w4 ∗
       ptsToU64 (ab 0 + 0x4e0#64) .full w5 ∗ ptsToU64 (ab 0 + 0x4e8#64) .full w6 ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) ⊢ ctx -∗ VDec.V2.wpBlock onExit (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)) spqrStatesIntoPbIR ab (statesIntoPbV2Post m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed ab) 18 [.i64 sretPtr, .i64 w0, .i64 w7] (statesIntoPbV2TailPost m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed) := by
  v2_enter
  v2_w64_ops
  v2_carve_uninit (ab 0) 0 1424
  apply v2_wpOps_nil_ret
  dsimp only [VDec.IR.envGetList, VDec.IR.envGet, statesIntoPbV2Post, statesIntoPbV2TailPost, VDec.IR.allocasUninit]
  have hmerge := ptsTo_merge_u64_28 sretPtr
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27
  let tailF := Hfields ∗ ptsToUninit (ab 0) 1424 ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter
  refine Entails.trans (Q := (ptsToU64 sretPtr .full w0 ∗ ptsToU64 (sretPtr + 0x08#64) .full w1 ∗
     ptsToU64 (sretPtr + 0x10#64) .full w2 ∗ ptsToU64 (sretPtr + 0x18#64) .full w3 ∗
     ptsToU64 (sretPtr + 0x20#64) .full w4 ∗ ptsToU64 (sretPtr + 0x28#64) .full w5 ∗
     ptsToU64 (sretPtr + 0x30#64) .full w6 ∗ ptsToU64 (sretPtr + 0x38#64) .full w7 ∗
     ptsToU64 (sretPtr + 0x40#64) .full w8 ∗ ptsToU64 (sretPtr + 0x48#64) .full w9 ∗
     ptsToU64 (sretPtr + 0x50#64) .full w10 ∗ ptsToU64 (sretPtr + 0x58#64) .full w11 ∗
     ptsToU64 (sretPtr + 0x60#64) .full w12 ∗ ptsToU64 (sretPtr + 0x68#64) .full w13 ∗
     ptsToU64 (sretPtr + 0x70#64) .full w14 ∗ ptsToU64 (sretPtr + 0x78#64) .full w15 ∗
     ptsToU64 (sretPtr + 0x80#64) .full w16 ∗ ptsToU64 (sretPtr + 0x88#64) .full w17 ∗
     ptsToU64 (sretPtr + 0x90#64) .full w18 ∗ ptsToU64 (sretPtr + 0x98#64) .full w19 ∗
     ptsToU64 (sretPtr + 0xa0#64) .full w20 ∗ ptsToU64 (sretPtr + 0xa8#64) .full w21 ∗
     ptsToU64 (sretPtr + 0xb0#64) .full w22 ∗ ptsToU64 (sretPtr + 0xb8#64) .full w23 ∗
     ptsToU64 (sretPtr + 0xc0#64) .full w24 ∗ ptsToU64 (sretPtr + 0xc8#64) .full w25 ∗
     ptsToU64 (sretPtr + 0xd0#64) .full w26 ∗ ptsToU64 (sretPtr + 0xd8#64) .full w27) ∗ tailF)
    (by dsimp only [tailF]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left tailF (Entails.of_eq hmerge)) ?_
  dsimp only [tailF]
  rw [← sepConj_assoc (ptsTo sretPtr _ _)]
  refine Entails.trans (sepConj_mono_left _ hpb) ?_
  refine Entails.trans (Q := (V1StatePBOwn m.Block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗ m.Heap physAfter slotsAfter) ∗ (ptsToUninit (ab 0) 1424 ∗ emp))
    (by rw [sepConj_emp]; sep_perm) ?_
  exact sepConj_mono_left _
    (sepEx physAfter (sepEx slotsAfter (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl)))

omit [SepPersistent ctx] in
private theorem join_b17_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
     w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 u8 u9 : BitVec 64)
    (Hfields : SepProp)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full
      ((leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
        (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) ++
       ((leBytes64 w7 ++ (leBytes64 w8 ++ (leBytes64 w9 ++ (leBytes64 w10 ++
         (leBytes64 w11 ++ (leBytes64 w12 ++ leBytes64 w13)))))) ++
        ((leBytes64 w14 ++ (leBytes64 w15 ++ (leBytes64 w16 ++ (leBytes64 w17 ++
          (leBytes64 w18 ++ (leBytes64 w19 ++ leBytes64 w20)))))) ++
         (leBytes64 w21 ++ (leBytes64 w22 ++ (leBytes64 w23 ++ (leBytes64 w24 ++
          (leBytes64 w25 ++ (leBytes64 w26 ++ leBytes64 w27))))))))) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full w24 ∗ ptsToU64 (ab 0 + 0x08#64) .full w25 ∗
       ptsToU64 (ab 0 + 0x10#64) .full w26 ∗ ptsToU64 (ab 0 + 0x18#64) .full w27 ∗
       ptsToU64 (ab 0 + 0x20#64) .full u8 ∗ ptsToU64 (ab 0 + 0x28#64) .full u9 ∗
       ptsToU64 (ab 0 + 0x30#64) .full w10 ∗ ptsToU64 (ab 0 + 0x38#64) .full w11 ∗
       ptsToU64 (ab 0 + 0x40#64) .full w12 ∗ ptsToU64 (ab 0 + 0x48#64) .full w13 ∗
       ptsToU64 (ab 0 + 0x50#64) .full w14 ∗ ptsToU64 (ab 0 + 0x58#64) .full w15 ∗
       ptsToU64 (ab 0 + 0x60#64) .full w16 ∗ ptsToU64 (ab 0 + 0x68#64) .full w17 ∗
       ptsToU64 (ab 0 + 0x70#64) .full w18 ∗ ptsToU64 (ab 0 + 0x78#64) .full w19 ∗
       ptsToU64 (ab 0 + 0x80#64) .full w20 ∗ ptsToU64 (ab 0 + 0x88#64) .full w21 ∗
       ptsToU64 (ab 0 + 0x90#64) .full w22 ∗ ptsToU64 (ab 0 + 0x98#64) .full w23 ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x420 ∗
       ptsToU64 (ab 0 + 0x4c0#64) .full w1 ∗ ptsToU64 (ab 0 + 0x4c8#64) .full w2 ∗
       ptsToU64 (ab 0 + 0x4d0#64) .full w3 ∗ ptsToU64 (ab 0 + 0x4d8#64) .full w4 ∗
       ptsToU64 (ab 0 + 0x4e0#64) .full w5 ∗ ptsToU64 (ab 0 + 0x4e8#64) .full w6 ∗
       ptsToUninit (ab 0 + 0x4f0#64) 0xa0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) ⊢ ctx -∗ VDec.V2.wpBlock onExit (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)) spqrStatesIntoPbIR ab (statesIntoPbV2Post m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed ab) 17 [.v128 (w9 ++ w8), .i64 sretPtr, .i64 w0, .i64 w7] (statesIntoPbV2TailPost m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed) := by
  v2_enter
  v2_w64_steps
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed
    physAfter slotsAfter w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 Hfields hpa hsa hpb)

omit [SepPersistent ctx] in
private theorem join_b13_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
     e0 e1 e2 e3 e4 e5 e6 u0 : BitVec 64) (u : Init19)
    (Hfields : SepProp)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpb : (ptsTo sretPtr .full
      ((leBytes64 w0 ++ (leBytes64 v0 ++ (leBytes64 v1 ++ (leBytes64 v2 ++
        (leBytes64 v3 ++ (leBytes64 v4 ++ leBytes64 v5)))))) ++
       ((leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++ (leBytes64 a3 ++
         (leBytes64 a4 ++ (leBytes64 a5 ++ leBytes64 ep)))))) ++
        ((leBytes64 e0 ++ (leBytes64 e1 ++ (leBytes64 e2 ++ (leBytes64 e3 ++
          (leBytes64 e4 ++ (leBytes64 e5 ++ leBytes64 e6)))))) ++
         (leBytes64 u.u17 ++ (leBytes64 u.u18 ++ (leBytes64 u.u19 ++ (leBytes64 u0 ++
          (leBytes64 u.u1 ++ (leBytes64 u.u2 ++ leBytes64 u.u3))))))))) ∗ Hfields) ⊢
      V1StatePBOwn m.Block sretPtr .full st.into_pb) :
    (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 (ab 0) .full u0 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x68 ∗
       ptsToU64 (ab 0 + 0x108#64) .full e0 ∗ ptsToU64 (ab 0 + 0x110#64) .full e1 ∗
       ptsToU64 (ab 0 + 0x118#64) .full e2 ∗ ptsToU64 (ab 0 + 0x120#64) .full e3 ∗
       ptsToU64 (ab 0 + 0x128#64) .full e4 ∗ ptsToU64 (ab 0 + 0x130#64) .full e5 ∗
       ptsToU64 (ab 0 + 0x138#64) .full e6 ∗
       ptsToUninit (ab 0 + 0x140#64) 0x2d0 ∗
       ptsToU64 (ab 0 + 0x410#64) .full v0 ∗ ptsToU64 (ab 0 + 0x418#64) .full v1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full v2 ∗ ptsToU64 (ab 0 + 0x428#64) .full v3 ∗
       ptsToUninit (ab 0 + 0x430#64) 0x20 ∗
       ptsToU64 (ab 0 + 0x450#64) .full a2 ∗ ptsToU64 (ab 0 + 0x458#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x460#64) .full a4 ∗ ptsToU64 (ab 0 + 0x468#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x470#64) 0x120 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       Hfields ∗ m.Heap physAfter slotsAfter) ⊢ ctx -∗ VDec.V2.wpBlock onExit (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed)) spqrStatesIntoPbIR ab (statesIntoPbV2Post m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed ab) 13 [.v128 (v5 ++ v4), .v128 (a1 ++ a0), .i64 ep, .i64 sretPtr, .i64 w0] (statesIntoPbV2TailPost m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed) := by
  rw [init152_eq]
  v2_enter
  v2_w64_steps
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed
    physAfter slotsAfter w0 v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 ep
    e0 e1 e2 e3 e4 e5 e6 u.u17 u.u18 u.u19 u0 u.u1 u.u2 u.u3 Hfields hpa hsa hpb)

/-! ## 3. Simple Arms (`keysUnsampled`, `keysSampled`, `ct1Received`, `ct2Sampled`) -/

omit [SepPersistent ctx] in
private theorem arm_keysUnsampled_ok
    (selfPtr sretPtr : BitVec 64) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 864) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysUnsampled s) 1 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 2#64 ∗
       UnchunkedKeysUnsampledOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       ptsTo (selfPtr + 0x40#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  unfold UnchunkedKeysUnsampledOwn
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [init152_eq]
  v2_enter
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.keysUnsampled s)
    physAvail slotsAvail _ _ physAvail slotsAvail
    0x8000000000000000#64 a0 a1 a2 a3 a4 a5 s.uc.epoch
    u.u4 u.u5 u.u6 u.u7 u.u8 u.u9 u.u10 u.u11 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    Hauth (by simp [statesIntoPbPhysNeed]) (by simp [statesIntoPbSlotsNeed])
    (pack_pb_keysUnsampled m.Block sretPtr s _ authBs
      (leBytes64 u.u4 ++ leBytes64 u.u5 ++ leBytes64 u.u6 ++ leBytes64 u.u7 ++
       leBytes64 u.u8 ++ leBytes64 u.u9 ++ leBytes64 u.u10 ++ leBytes64 u.u11 ++
       leBytes64 u.u12 ++ leBytes64 u.u13 ++ leBytes64 u.u14 ++ leBytes64 u.u15 ++
       leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hauth hsret_bnd hauth_len (by simp) hauth_rec
      (by rw [hauth_eq]; simp only [List.append_assoc])))

private theorem arm_keysSampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.keysSampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.keysSampled s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.keysSampled s) 12 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 3#64 ∗
       PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_hdr ∗
       UnchunkedHeaderSentOwn m.Block (selfPtr + 0x198#64) .full s.uc ∗
       ptsTo (selfPtr + 0x200#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedHeaderSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _))))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ek)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun ekBs Hek hek_len hek_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x1e0) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hek_len with ⟨ek0, ek1, ek2, hek_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hek_eq, ptsTo_split_u64_3, hdk_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_enter
  v2_w64_steps
  v2_carve_uninit (ab 0) 264 0x38
  refine v2_call_enc_into_pb deps (enc := s.sending_hdr) (by rfl)
    (add_bound_le hab_bnd (k := 264) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 264))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_hdr.intoPb)
    (add_bound_le hab_bnd (k := 264) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x68
  v2_carve_uninit (ab 0) 0x140 0x2d0
  v2_carve_uninit (ab 0) 0x430 0x20
  v2_carve_uninit (ab 0) 0x470 0x120
  exact v2_conseq (by sep_perm) (join_b13_ok selfPtr sretPtr (.keysSampled s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000001#64 ek0 ek1 ek2 dk0 dk1 dk2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6
    0#64 u
    (Hek ∗ Hdk ∗ Hauth ∗ HencPb) hpa' hsa'
    (pack_pb_keysSampled m.Block sretPtr s _ ekBs dkBs authBs encPbBs
      (leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hek Hdk Hauth HencPb hsret_bnd hek_len hdk_len hauth_len henc_len (by simp)
      hek_rec hdk_rec hauth_rec henc_rec
      (by rw [hek_eq, hdk_eq, hauth_eq, henc_eq]; simp only [List.append_assoc])))

private theorem arm_ct1Received_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Received s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Received s) 8 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 5#64 ∗
       ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x200#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_elim_right _ _)))))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ct1)
    (add_bound_le hself_bnd (k := 0x1e0) (m := 24)) (by sep_perm) fun ct1Bs Hct1 hct1_len hct1_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  rcases bs_words3 hct1_len with ⟨c0, c1, c2, hct1_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3, hct1_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_enter
  v2_w64_steps
  v2_carve_uninit (ab 0) 264 0x38
  refine v2_call_enc_into_pb deps (enc := s.sending_ek) (by rfl)
    (add_bound_le hab_bnd (k := 264) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 264))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ek.intoPb)
    (add_bound_le hab_bnd (k := 264) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x68
  v2_carve_uninit (ab 0) 0x140 0x2d0
  v2_carve_uninit (ab 0) 0x430 0x20
  v2_carve_uninit (ab 0) 0x470 0x120
  exact v2_conseq (by sep_perm) (join_b13_ok selfPtr sretPtr (.ct1Received s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000003#64 dk0 dk1 dk2 c0 c1 c2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6
    0#64 u
    (Hdk ∗ Hct1 ∗ Hauth ∗ HencPb) hpa' hsa'
    (pack_pb_ct1Received m.Block sretPtr s _ dkBs ct1Bs authBs encPbBs
      (leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hdk Hct1 Hauth HencPb hsret_bnd hdk_len hct1_len hauth_len henc_len (by simp)
      hdk_rec hct1_rec hauth_rec henc_rec
      (by rw [hdk_eq, hct1_eq, hauth_eq, henc_eq]; simp only [List.append_assoc])))

private theorem arm_ct2Sampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct2Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct2Sampled s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct2Sampled s) 16 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 12#64 ∗
       ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_elim_right _ _)))))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [init152_eq]
  v2_enter
  v2_w64_steps
  v2_carve_uninit (ab 0) 160 0x38
  refine v2_call_enc_into_pb deps (enc := s.sending_ct2) (by rfl)
    (add_bound_le hab_bnd (k := 160) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 160))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ct2.intoPb)
    (add_bound_le hab_bnd (k := 160) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (join_b17_ok selfPtr sretPtr (.ct2Sampled s)
    physAvail slotsAvail _ _ pa' sa'
    0x800000000000000a#64 e0 e1 e2 e3 e4 e5 e6 a0 a1 a2 a3 a4 a5 s.uc.epoch
    u.u11 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3 u.u4 u.u5
    (HencPb ∗ Hauth) hpa' hsa'
    (pack_pb_ct2Sampled m.Block sretPtr s _ encPbBs authBs
      (leBytes64 u.u11 ++ leBytes64 u.u12 ++ leBytes64 u.u13 ++ leBytes64 u.u14 ++
       leBytes64 u.u15 ++ leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++
       leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      HencPb Hauth hsret_bnd henc_len hauth_len (by simp)
      henc_rec hauth_rec
      (by rw [henc_eq, hauth_eq]; simp only [List.append_assoc])))

private theorem arm_noHeaderReceived_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.noHeaderReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.noHeaderReceived s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 464) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.noHeaderReceived s) 14 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 7#64 ∗
       UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedNoHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_hdr)
    (add_bound_le hself_bnd (k := 0x40) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsToU64 (selfPtr + 0x38#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x40#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, ptsTo_append (by simp [hauth_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.reduceAdd]; rfl
  rw [init152_eq]
  v2_enter
  v2_carve_uninit (ab 0) 160 0x1c8
  refine v2_call_memcpy deps (bs := authBs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x1c8) (by rfl)
    (by simp [hauth_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x1c8))
    (add_bound_le hself_bnd (k := 8) (m := 0x1c8))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full authBs ∗ ptsToU64 (ab 0 + 0xd0#64) .full s.uc.epoch ∗
       ptsTo (ab 0 + 216#64) .full decBs) := by
    rw [List.append_assoc, ptsTo_append (by simp [hauth_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  refine v2_wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) hauth_len (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x40#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_reloc_reconstruct (hdec_rec (ab 0 + 216#64) (add_bound_le hab_bnd (k := 216) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  v2_carve_uninit (ab 0) 1040 0x28
  refine v2_call_dec_into_pb deps (dec := s.receiving_hdr) (by rfl)
    (add_bound_le hab_bnd (k := 1040) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1040))
    (add_bound_le hab_bnd (k := 216) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 216))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_hdr.intoPb)
    (add_bound_le hab_bnd (k := 1040) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (join_b17_ok selfPtr sretPtr (.noHeaderReceived s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000005#64 d0 d1 d2 d3 d4 a0 a1 a2 a3 a4 a5 s.uc.epoch
    u.u9 u.u10 u.u11 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3 u.u4 u.u5
    (HdecPb ∗ Hauth) hpa' hsa'
    (pack_pb_noHeaderReceived m.Block sretPtr s _ decPbBs authBs
      (leBytes64 u.u9 ++ leBytes64 u.u10 ++ leBytes64 u.u11 ++ leBytes64 u.u12 ++
       leBytes64 u.u13 ++ leBytes64 u.u14 ++ leBytes64 u.u15 ++ leBytes64 u.u16 ++
       leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      HdecPb Hauth hsret_bnd hdecPb_len hauth_len (by simp)
      hdecPb_rec hauth_rec
      (by rw [hdecPb_eq, hauth_eq]; simp only [List.append_assoc])))

private theorem arm_headerReceived_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.headerReceived s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.headerReceived s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 440) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerReceived s) 15 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 8#64 ∗
       UnchunkedHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗
       ptsTo (selfPtr + 0x1e8#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedHeaderReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.hdr)
    (add_bound_le hself_bnd (k := 0x38) (m := 24)) (by sep_perm) fun hdrBs Hhdr hhdr_len hhdr_rec => ?_
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x58) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full hdrBs ∗
       ptsToU64 (selfPtr + 0x50#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x58#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hhdr_len, hdec_len]),
        ptsTo_append (by simp [hhdr_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hhdr_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [init152_eq]
  v2_enter
  v2_carve_uninit (ab 0) 160 0x1e0
  refine v2_call_memcpy deps (bs := authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x1e0)
    (by rfl) (by simp [hauth_len, hhdr_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x1e0))
    (add_bound_le hself_bnd (k := 8) (m := 0x1e0))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (authBs ++ hdrBs) ∗
       ptsToU64 (ab 0 + 0xe8#64) .full s.uc.epoch ∗ ptsTo (ab 0 + 240#64) .full decBs) := by
    rw [List.append_assoc (authBs ++ hdrBs),
        ptsTo_append (bs1 := authBs ++ hdrBs) (by simp [hauth_len, hhdr_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
    simp only [List.length_append, hauth_len, hhdr_len, AtomSep.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hhdr_len with ⟨h0, h1, h2, hhdr_eq⟩
  refine v2_wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ hdrBs) (n := 72)
    (by simp [hauth_len, hhdr_len]) (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x58#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_reloc_reconstruct (hdec_rec (ab 0 + 240#64) (add_bound_le hab_bnd (k := 240) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  v2_carve_uninit (ab 0) 1120 0x28
  refine v2_call_dec_into_pb deps (dec := s.receiving_ek) (by rfl)
    (add_bound_le hab_bnd (k := 1120) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1120))
    (add_bound_le hab_bnd (k := 240) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 240))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ek.intoPb)
    (add_bound_le hab_bnd (k := 1120) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.headerReceived s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000006#64 h0 h1 h2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 u.u12 u.u13 u.u14 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    (Hhdr ∗ Hauth ∗ HdecPb) hpa' hsa'
    (pack_pb_headerReceived m.Block sretPtr s _ hdrBs authBs decPbBs
      (leBytes64 u.u12 ++ leBytes64 u.u13 ++ leBytes64 u.u14 ++ leBytes64 u.u15 ++
       leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++ leBytes64 u.u19 ++
       leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hhdr Hauth HdecPb hsret_bnd hhdr_len hauth_len hdecPb_len (by simp)
      hhdr_rec hauth_rec hdecPb_rec
      (by rw [hhdr_eq, hauth_eq, hdecPb_eq]; simp only [List.append_assoc])))

private theorem arm_ekSentCt1Received_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ekSentCt1Received s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ekSentCt1Received s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 416) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekSentCt1Received s) 2 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 6#64 ∗
       ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x200#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_left _ (sepConj_elim_right _ _)))))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x38) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ct1)
    (add_bound_le hself_bnd (k := 0x50) (m := 24)) (by sep_perm) fun ct1Bs Hct1 hct1_len hct1_rec => ?_
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct2)
    (add_bound_le hself_bnd (k := 0x70) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full authBs ∗ ptsTo (selfPtr + 0x38#64) .full dkBs ∗
       ptsTo (selfPtr + 0x50#64) .full ct1Bs ∗ ptsToU64 (selfPtr + 0x68#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x70#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hauth_len, hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hct1_len, hdec_len]),
        ptsTo_append (by simp [hct1_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [hauth_len, hdk_len, hct1_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [init152_eq]
  v2_enter
  v2_carve_uninit (ab 0) 160 0x1f8
  refine v2_call_memcpy deps (bs := authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x1f8)
    (by rfl) (by simp [hauth_len, hdk_len, hct1_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x1f8))
    (add_bound_le hself_bnd (k := 8) (m := 0x1f8))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (authBs ++ dkBs ++ ct1Bs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (authBs ++ dkBs ++ ct1Bs) ∗
       ptsToU64 (ab 0 + 0x100#64) .full s.uc.epoch ∗ ptsTo (ab 0 + 264#64) .full decBs) := by
    rw [List.append_assoc (authBs ++ dkBs ++ ct1Bs),
        ptsTo_append (bs1 := authBs ++ dkBs ++ ct1Bs) (by simp [hauth_len, hdk_len, hct1_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
    simp only [List.length_append, hauth_len, hdk_len, hct1_len, AtomSep.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  rcases bs_words3 hct1_len with ⟨c0, c1, c2, hct1_eq⟩
  refine v2_wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ dkBs ++ ct1Bs) (n := 96)
    (by simp [hauth_len, hdk_len, hct1_len]) (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x70#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_reloc_reconstruct (hdec_rec (ab 0 + 264#64) (add_bound_le hab_bnd (k := 264) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3, hct1_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  v2_carve_uninit (ab 0) 1144 0x28
  refine v2_call_dec_into_pb deps (dec := s.receiving_ct2) (by rfl)
    (add_bound_le hab_bnd (k := 1144) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1144))
    (add_bound_le hab_bnd (k := 264) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 264))
    (by simpa [statesIntoPbPhysNeed] using hpa)
    (by simpa [statesIntoPbSlotsNeed] using hsa)
    (by sep_perm) fun _ pa' sa' hpa' hsa' => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ct2.intoPb)
    (add_bound_le hab_bnd (k := 1144) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ekSentCt1Received s)
    physAvail slotsAvail _ _ pa' sa'
    0x8000000000000004#64 dk0 dk1 dk2 c0 c1 c2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    d0 d1 d2 d3 d4 u.u15 u.u16 u.u17 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    (Hdk ∗ Hct1 ∗ Hauth ∗ HdecPb) hpa' hsa'
    (pack_pb_ekSentCt1Received m.Block sretPtr s _ dkBs ct1Bs authBs decPbBs
      (leBytes64 u.u15 ++ leBytes64 u.u16 ++ leBytes64 u.u17 ++ leBytes64 u.u18 ++
       leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hdk Hct1 Hauth HdecPb hsret_bnd hdk_len hct1_len hauth_len hdecPb_len (by simp)
      hdk_rec hct1_rec hauth_rec hdecPb_rec
      (by rw [hdk_eq, hct1_eq, hauth_eq, hdecPb_eq]; simp only [List.append_assoc])))

private theorem arm_headerSent_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.headerSent s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.headerSent s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 40) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.headerSent s) 7 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 4#64 ∗
       ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x378#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_elim_right _ _))))))) ?_
  refine v2_reloc_focus (relocatable_polyEncoderOwn m.Block s.sending_ek)
    (add_bound_le hself_bnd (k := 8) (m := 0x190)) (by sep_perm) fun encBs Henc henc_len henc_rec => ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.dk)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun dkBs Hdk hdk_len hdk_rec => ?_
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ct1)
    (add_bound_le hself_bnd (k := 0x1e8) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  have hmerge_src :
      (ptsTo (selfPtr + 8#64) .full encBs ∗ ptsTo (selfPtr + 0x198#64) .full authBs ∗
       ptsTo (selfPtr + 0x1c8#64) .full dkBs ∗ ptsToU64 (selfPtr + 0x1e0#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 0x1e8#64) .full decBs) =
      ptsTo (selfPtr + 8#64) .full (encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [henc_len, hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hauth_len, hdk_len, hdec_len]),
        ptsTo_append (by simp [hdk_len, hdec_len]),
        ptsTo_append (by simp [hdec_len])]
    simp only [henc_len, hauth_len, hdk_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [init152_eq]
  v2_enter
  v2_carve_uninit (ab 0) 160 0x370
  refine v2_call_memcpy deps (bs := encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) (len := 0x370)
    (by rfl) (by simp [henc_len, hauth_len, hdk_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x370))
    (add_bound_le hself_bnd (k := 8) (m := 0x370))
    (by rw [← hmerge_src]; sep_frame; exact Entails.rfl) ?_
  have hsplit_dst :
      ptsTo (ab 0 + 160#64) .full (encBs ++ authBs ++ dkBs ++ leBytes64 s.uc.epoch ++ decBs) =
      (ptsTo (ab 0 + 160#64) .full (encBs ++ authBs ++ dkBs) ∗
       ptsToU64 (ab 0 + 0x278#64) .full s.uc.epoch ∗ ptsTo (ab 0 + 640#64) .full decBs) := by
    rw [List.append_assoc (encBs ++ authBs ++ dkBs),
        ptsTo_append (bs1 := encBs ++ authBs ++ dkBs) (by simp [henc_len, hauth_len, hdk_len, hdec_len]),
        ptsTo_append (bs1 := leBytes64 s.uc.epoch) (by simp [hdec_len])]
    simp only [List.length_append, henc_len, hauth_len, hdk_len, AtomSep.Pure.leBytes64_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  rw [hsplit_dst, ← hmerge_src]
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hdk_len with ⟨dk0, dk1, dk2, hdk_eq⟩
  refine v2_wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := encBs ++ authBs ++ dkBs) (n := 472)
    (by simp [henc_len, hauth_len, hdk_len]) (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x1e8#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_reloc_reconstruct (henc_rec (selfPtr + 8#64) (add_bound_le hself_bnd (k := 8) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_reloc_reconstruct (hdec_rec (ab 0 + 640#64) (add_bound_le hab_bnd (k := 640) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hdk_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  v2_carve_uninit (ab 0) 1120 0x38
  have hpa_enc : deps.encPhys s.sending_ek ≤ physAvail := by
    simp only [statesIntoPbPhysNeed] at hpa; omega
  have hsa_enc : deps.encSlots s.sending_ek ≤ slotsAvail := by
    simp only [statesIntoPbSlotsNeed] at hsa; omega
  refine v2_call_enc_into_pb deps (enc := s.sending_ek) (by rfl)
    (add_bound_le hab_bnd (k := 1120) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 1120))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    hpa_enc hsa_enc (by sep_perm) fun _ pa1 sa1 hpa1 hsa1 => ?_
  v2_w64_steps
  v2_carve_uninit (ab 0) 1176 0x28
  have hpa_dec : deps.decPhys s.receiving_ct1 ≤ pa1 := by
    simp only [statesIntoPbPhysNeed] at hpa; omega
  have hsa_dec : deps.decSlots s.receiving_ct1 ≤ sa1 := by
    simp only [statesIntoPbSlotsNeed] at hsa; omega
  refine v2_call_dec_into_pb deps (dec := s.receiving_ct1) (by rfl)
    (add_bound_le hab_bnd (k := 1176) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1176))
    (add_bound_le hab_bnd (k := 640) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 640))
    hpa_dec hsa_dec (by sep_perm) fun _ pa2 sa2 hpa2 hsa2 => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ek.intoPb)
    (add_bound_le hab_bnd (k := 1120) (m := 0x38)) (by sep_perm) fun encPbBs HencPb hencPb_len hencPb_rec => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ct1.intoPb)
    (add_bound_le hab_bnd (k := 1176) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdecPb_len hdecPb_rec => ?_
  rcases bs_words7 hencPb_len with ⟨e0, e1, e2, e3, e4, e5, e6, hencPb_eq⟩
  rcases bs_words5 hdecPb_len with ⟨d0, d1, d2, d3, d4, hdecPb_eq⟩
  rw [hencPb_eq, ptsTo_split_u64_7, hdecPb_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.headerSent s)
    physAvail slotsAvail _ _ pa2 sa2
    0x8000000000000002#64 dk0 dk1 dk2 a0 a1 a2 a3 a4 a5 s.uc.epoch
    e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4 u.u19 0#64 u.u1 u.u2 u.u3
    (Hdk ∗ Hauth ∗ HencPb ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_headerSent m.Block sretPtr s _ dkBs authBs encPbBs decPbBs
      (leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hdk Hauth HencPb HdecPb hsret_bnd hdk_len hauth_len hencPb_len hdecPb_len (by simp)
      hdk_rec hauth_rec hencPb_rec hdecPb_rec
      (by rw [hdk_eq, hauth_eq, hencPb_eq, hdecPb_eq]; simp only [List.append_assoc])))

/-! ## 4. `ct1`-Cloning Arms (`ct1Sampled`, `ekReceivedCt1Sampled`, `ct1Acknowledged`) -/

private theorem tail_b35_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa2 : deps.encPhys s.sending_ct1 + deps.decPhys s.receiving_ek ≤ pa2)
    (hsa2 : deps.encSlots s.sending_ct1 + deps.decSlots s.receiving_ek ≤ sa2)
    (hpa2_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa2)
    (hsa2_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa2)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 35 [.i64 selfPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr, .i64 newPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x80 ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
       ptsToU64 (ab 0 + 0x410#64) .full h0 ∗ ptsToU64 (ab 0 + 0x418#64) .full h1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full h2 ∗ ptsToU64 (ab 0 + 0x428#64) .full es0 ∗
       ptsToU64 (ab 0 + 0x430#64) .full es1 ∗ ptsToU64 (ab 0 + 0x438#64) .full es2 ∗
       ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
       ptsToU64 (ab 0 + 0x4f0#64) .full a0 ∗ ptsToU64 (ab 0 + 0x4f8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x500#64) .full a2 ∗ ptsToU64 (ab 0 + 0x508#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x510#64) .full a4 ∗ ptsToU64 (ab 0 + 0x518#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  rw [init152_eq]
  v2_enter
  v2_carve_uninit (ab 0) 288 0x38
  refine v2_call_enc_into_pb deps (enc := s.sending_ct1) (pa := pa2) (sa := sa2) (by rfl)
    (add_bound_le hab_bnd (k := 288) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 288))
    (by omega) hself_al (by omega) (by omega) (by sep_perm) fun _ pa3 sa3 hpa3 hsa3 => ?_
  v2_w64_steps
  v2_carve_uninit (ab 0) 344 0x28
  refine v2_call_dec_into_pb deps (dec := s.receiving_ek) (pa := pa3) (sa := sa3) (by rfl)
    (add_bound_le hab_bnd (k := 344) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 344))
    (add_bound_le hself_bnd (k := 0x210) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 0x210))
    (by omega) (by omega) (by sep_perm) fun _ pa4 sa4 hpa4 hsa4 => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ct1.intoPb)
    (add_bound_le hab_bnd (k := 288) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ek.intoPb)
    (add_bound_le hab_bnd (k := 344) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdec_len hdec_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rcases bs_words5 hdec_len with ⟨d0, d1, d2, d3, d4, hdec_eq⟩
  rw [henc_eq, ptsTo_split_u64_7, hdec_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ct1Sampled s)
    physAvail slotsAvail _ _ pa4 sa4
    h0 h1 h2 es0 es1 es2 (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
    a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 d0 d1 d2 d3 d4
    (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HencPb ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_ct1Sampled m.Block sretPtr s _ hdrBs esBs
      (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length)))
      authBs encPbBs decPbBs Hhdr Hes Hct1New Hauth HencPb HdecPb
      hsret_bnd hhdr_len hes_len (by simp) hauth_len henc_len hdec_len
      hhdr_rec hes_rec hct1_rec hauth_rec henc_rec hdec_rec
      (by rw [hhdr_eq, hes_eq, hauth_eq, henc_eq, hdec_eq]; simp only [List.append_assoc])))

private theorem join_b33_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr bufPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (cap physAvail slotsAvail pa1 sa1 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hcap_le : s.uc.ct1.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa1 : deps.encPhys s.sending_ct1 + deps.decPhys s.receiving_ek ≤ pa1)
    (hsa1 : deps.encSlots s.sending_ct1 + deps.decSlots s.receiving_ek ≤ sa1)
    (hpa1_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa1)
    (hsa1_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa1)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 33 [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 s.uc.ct1.length),
          .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr, .i64 newPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x30 ∗
       ptsToU64 (selfPtr + 0x1c0#64) .full h0 ∗ ptsToU64 (selfPtr + 0x1c8#64) .full h1 ∗
       ptsToU64 (selfPtr + 0x1d0#64) .full h2 ∗
       ptsToU64 (selfPtr + 0x1d8#64) .full es0 ∗ ptsToU64 (selfPtr + 0x1e0#64) .full es1 ∗
       ptsToU64 (selfPtr + 0x1e8#64) .full es2 ∗
       ptsToUninit (selfPtr + 0x1f0#64) 0x20 ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToU64 (ab 0 + 0xa0#64) .full a0 ∗ ptsToU64 (ab 0 + 0xa8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0xb0#64) .full a2 ∗ ptsToU64 (ab 0 + 0xb8#64) .full a3 ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a4 ∗ ptsToU64 (ab 0 + 0xc8#64) .full a5 ∗
       ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
       (if cap = 0 then emp else
         ptsTo bufPtr .full s.uc.ct1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length) ∗
         m.Block bufPtr cap) ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
  v2_enter
  v2_w64_steps
  constructor
  · intro hcz
    have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
    refine v2_conseq Entails.rfl ?_
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    v2_carve_uninit selfPtr 0x190 0x80
    v2_carve_uninit (ab 0) 0xa0 0x370
    v2_carve_uninit (ab 0) 0x440 0xb0
    v2_carve_uninit (ab 0) 0x520 0x70
    exact v2_conseq (by sep_perm) (tail_b35_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail pa1 sa1
      hself_bnd hself_al hsret_bnd hpa1 hsa1 hpa1_lb hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hcnz
    have hcap0 : cap ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz; exact absurd hcnz (by decide)
    simp only [hcap0, ↓reduceIte]
    v2_enter
    refine v2_wpOps_bupd_ptsTo_uninit (a := bufPtr) (bs := s.uc.ct1) (n := s.uc.ct1.length) rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hbuf_merge :
        (ptsToUninit bufPtr s.uc.ct1.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length)) =
        ptsToUninit bufPtr cap := by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
    refine v2_call_dealloc deps (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
      (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
    v2_w64_steps
    v2_carve_uninit selfPtr 0x190 0x80
    v2_carve_uninit (ab 0) 0xa0 0x370
    v2_carve_uninit (ab 0) 0x440 0xb0
    v2_carve_uninit (ab 0) 0x520 0x70
    exact v2_conseq (by sep_perm) (tail_b35_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail
      (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa1
      hself_bnd hself_al hsret_bnd (by omega) hsa1 (by omega) hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

private theorem arm_ct1Sampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Sampled s) ≤ slotsAvail)
    (u : Init19) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Sampled s) 9 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       PolyEncoderOwn m.Block selfPtr .full s.sending_ct1 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x190) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.hdr)
    (add_bound_le hself_bnd (k := 0x1c0) (m := 24)) (by sep_perm) fun hdrBs Hhdr hhdr_len hhdr_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.es)
    (add_bound_le hself_bnd (k := 0x1d8) (m := 24)) (by sep_perm) fun esBs Hes hes_len hes_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hhdr_len with ⟨h0, h1, h2, hhdr_eq⟩
  rcases bs_words3 hes_len with ⟨es0, es1, es2, hes_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
  apply v2_exists_left; intro cap
  apply v2_exists_left; intro bufPtr
  refine v2_conseq (P' := ⌜(selfPtr + 0x1f0#64).toNat + 24 ≤ 2 ^ 64 ∧
      s.uc.ct1.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (v2_pure_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)
  v2_enter
  v2_w64_steps
  have hmsb : (BitVec.ofNat 64 s.uc.ct1.length).getLsbD 63 = false :=
    bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun _ => ?_, fun h => by rw [hmsb] at h; exact absurd h (by decide)⟩
  v2_enter
  constructor
  · intro hlz
    have hlen0 : s.uc.ct1.length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
    v2_enter
    v2_carve_uninit selfPtr 0x190 0x30
    v2_carve_uninit selfPtr 0x1f0 0x20
    v2_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ emp) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
        (by simp [hlen0]; exact Entails.rfl)
    exact v2_conseq (by simp only [emp_sepConj]; sep_perm) (join_b33_ok hab selfPtr sretPtr bufPtr 1#64 s cap physAvail slotsAvail
      physAvail slotsAvail hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes emp Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hlnz
    have hlen0 : s.uc.ct1.length ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz; exact absurd hlnz (by decide)
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    v2_enter
    refine v2_call_shim deps ?_
    v2_w64_steps
    refine v2_call_alloc deps (req := s.uc.ct1.length) (pa := physAvail) (sa := slotsAvail)
      (by rfl) (by omega) hct1
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
    v2_w64_steps
    refine ⟨fun h => by simp [beq_iff_eq, hnew_ne] at h, fun _ => ?_⟩
    v2_enter
    refine v2_call_memcpy deps (bs := s.uc.ct1) (len := s.uc.ct1.length) (by rfl) rfl (by omega)
      hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
    v2_w64_steps
    v2_carve_uninit selfPtr 0x190 0x30
    v2_carve_uninit selfPtr 0x1f0 0x20
    v2_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗
          (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length)) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
        (by simp [hlen0, ptsToUninit_zero]; sep_perm)
    exact v2_conseq (by simp [hcap_ne]; sep_perm) (join_b33_ok hab selfPtr sretPtr bufPtr newPtr s cap physAvail slotsAvail
      (physAvail - mallocPhysCost s.uc.ct1.length) (slotsAvail - mallocSlotsCost s.uc.ct1.length)
      hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length) Hauth
      hhdr_len hes_len hauth_len hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

private theorem tail_b39_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa2 : deps.encPhys s.sending_ct1 ≤ pa2) (hsa2 : deps.encSlots s.sending_ct1 ≤ sa2)
    (hpa2_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa2)
    (hsa2_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa2)
    (es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (esBs ekBs authBs : List (BitVec 8)) (Hes Hek Hct1New Hauth : SepProp)
    (hes_len : esBs.length = 24) (hek_len : ekBs.length = 24) (hauth_len : authBs.length = 48)
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hek_eq : ekBs = leBytes64 ek0 ++ (leBytes64 ek1 ++ leBytes64 ek2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hek_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ekBs ∗ Hek) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.ek)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 39 [.i64 selfPtr, .i64 newPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 8 ∗
       PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x198#64) 0x208 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x370 ∗
       ptsToU64 (ab 0 + 0x410#64) .full es0 ∗ ptsToU64 (ab 0 + 0x418#64) .full es1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full es2 ∗ ptsToU64 (ab 0 + 0x428#64) .full ek0 ∗
       ptsToU64 (ab 0 + 0x430#64) .full ek1 ∗ ptsToU64 (ab 0 + 0x438#64) .full ek2 ∗
       ptsToUninit (ab 0 + 0x440#64) 0xb0 ∗
       ptsToU64 (ab 0 + 0x4f0#64) .full a0 ∗ ptsToU64 (ab 0 + 0x4f8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x500#64) .full a2 ∗ ptsToU64 (ab 0 + 0x508#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x510#64) .full a4 ∗ ptsToU64 (ab 0 + 0x518#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x520#64) 0x70 ∗
       Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  rw [init152_eq]
  v2_enter
  v2_carve_uninit (ab 0) 288 0x38
  refine v2_call_enc_into_pb deps (enc := s.sending_ct1) (by rfl)
    (add_bound_le hab_bnd (k := 288) (m := 0x38))
    (add_align8_le hab_al hab_bnd (k := 288))
    (add_bound_le hself_bnd (k := 8) (m := 0x190))
    (add_align8_le hself_al hself_bnd (k := 8))
    hpa2 hsa2 (by sep_perm) fun _ pa3 sa3 hpa3 hsa3 => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyEncoderOwn m.Block s.sending_ct1.intoPb)
    (add_bound_le hab_bnd (k := 288) (m := 0x38)) (by sep_perm) fun encPbBs HencPb henc_len henc_rec => ?_
  rcases bs_words7 henc_len with ⟨e0, e1, e2, e3, e4, e5, e6, henc_eq⟩
  rw [henc_eq, ptsTo_split_u64_7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  v2_carve_uninit selfPtr 0 0x3a0
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ekReceivedCt1Sampled s)
    physAvail slotsAvail _ _ pa3 sa3
    0x8000000000000008#64 es0 es1 es2 ek0 ek1 ek2
    (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
    a0 a1 a2 a3 a4 a5 s.uc.epoch e0 e1 e2 e3 e4 e5 e6 0#64 u.u1 u.u2 u.u3
    (Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ HencPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_ekReceivedCt1Sampled m.Block sretPtr s _ esBs ekBs
      (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length)))
      authBs encPbBs (leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hes Hek Hct1New Hauth HencPb
      hsret_bnd hes_len hek_len (by simp) hauth_len henc_len (by simp)
      hes_rec hek_rec hct1_rec hauth_rec henc_rec
      (by rw [hes_eq, hek_eq, hauth_eq, henc_eq]; simp only [List.append_assoc])))

private theorem join_b37_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr bufPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (cap physAvail slotsAvail pa1 sa1 : Nat)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hcap_le : s.uc.ct1.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa1 : deps.encPhys s.sending_ct1 ≤ pa1) (hsa1 : deps.encSlots s.sending_ct1 ≤ sa1)
    (hpa1_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa1)
    (hsa1_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa1)
    (es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (esBs ekBs authBs : List (BitVec 8)) (Hes Hek Hct1New Hauth : SepProp)
    (hes_len : esBs.length = 24) (hek_len : ekBs.length = 24) (hauth_len : authBs.length = 48)
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hek_eq : ekBs = leBytes64 ek0 ++ (leBytes64 ek1 ++ leBytes64 ek2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hek_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full ekBs ∗ Hek) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.ek)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 37 [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 newPtr,
          .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 8 ∗
       PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x198#64) 0x30 ∗
       ptsToU64 (selfPtr + 0x1c8#64) .full es0 ∗ ptsToU64 (selfPtr + 0x1d0#64) .full es1 ∗
       ptsToU64 (selfPtr + 0x1d8#64) .full es2 ∗
       ptsToU64 (selfPtr + 0x1e0#64) .full ek0 ∗ ptsToU64 (selfPtr + 0x1e8#64) .full ek1 ∗
       ptsToU64 (selfPtr + 0x1f0#64) .full ek2 ∗
       ptsToUninit (selfPtr + 0x1f8#64) 0x1a8 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToU64 (ab 0 + 0xa0#64) .full a0 ∗ ptsToU64 (ab 0 + 0xa8#64) .full a1 ∗
       ptsToU64 (ab 0 + 0xb0#64) .full a2 ∗ ptsToU64 (ab 0 + 0xb8#64) .full a3 ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a4 ∗ ptsToU64 (ab 0 + 0xc8#64) .full a5 ∗
       ptsToUninit (ab 0 + 0xd0#64) 0x4c0 ∗
       (if cap = 0 then emp else
         ptsTo bufPtr .full s.uc.ct1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length) ∗
         m.Block bufPtr cap) ∗
       Hes ∗ Hek ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
  v2_enter
  v2_w64_steps
  constructor
  · intro hcz
    have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
    refine v2_conseq Entails.rfl ?_
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    v2_carve_uninit selfPtr 0x198 0x208
    v2_carve_uninit (ab 0) 0xa0 0x370
    v2_carve_uninit (ab 0) 0x440 0xb0
    v2_carve_uninit (ab 0) 0x520 0x70
    exact v2_conseq (by sep_perm) (tail_b39_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail pa1 sa1
      hself_bnd hself_al hsret_bnd hpa1 hsa1 hpa1_lb hsa1_lb
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek Hct1New Hauth hes_len hek_len hauth_len
      hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)
  · intro hcnz
    have hcap0 : cap ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz; exact absurd hcnz (by decide)
    simp only [hcap0, ↓reduceIte]
    v2_enter
    refine v2_wpOps_bupd_ptsTo_uninit (a := bufPtr) (bs := s.uc.ct1) (n := s.uc.ct1.length) rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hbuf_merge :
        (ptsToUninit bufPtr s.uc.ct1.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length)) =
        ptsToUninit bufPtr cap := by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
    refine v2_call_dealloc deps (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
      (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
    v2_w64_steps
    v2_carve_uninit selfPtr 0x198 0x208
    v2_carve_uninit (ab 0) 0xa0 0x370
    v2_carve_uninit (ab 0) 0x440 0xb0
    v2_carve_uninit (ab 0) 0x520 0x70
    exact v2_conseq (by sep_perm) (tail_b39_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail
      (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa1
      hself_bnd hself_al hsret_bnd (by omega) hsa1 (by omega) hsa1_lb
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek Hct1New Hauth hes_len hek_len hauth_len
      hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)

private theorem arm_ekReceivedCt1Sampled_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ekReceivedCt1Sampled s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ekReceivedCt1Sampled s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ekReceivedCt1Sampled s) 19 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 10#64 ∗
       ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 0x218#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  unfold ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (Entails.trans (sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_elim_right _ _)))))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 0x198) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.es)
    (add_bound_le hself_bnd (k := 0x1c8) (m := 24)) (by sep_perm) fun esBs Hes hes_len hes_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.ek)
    (add_bound_le hself_bnd (k := 0x1e0) (m := 24)) (by sep_perm) fun ekBs Hek hek_len hek_rec => ?_
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hes_len with ⟨es0, es1, es2, hes_eq⟩
  rcases bs_words3 hek_len with ⟨ek0, ek1, ek2, hek_eq⟩
  rw [hauth_eq, ptsTo_split_u64_6, hes_eq, ptsTo_split_u64_3, hek_eq, ptsTo_split_u64_3]
  unfold SpqrByteVecOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
  apply v2_exists_left; intro cap
  apply v2_exists_left; intro bufPtr
  refine v2_conseq (P' := ⌜(selfPtr + 0x1f8#64).toNat + 24 ≤ 2 ^ 64 ∧
      s.uc.ct1.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (v2_pure_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)
  v2_enter
  v2_w64_steps
  have hmsb : (BitVec.ofNat 64 s.uc.ct1.length).getLsbD 63 = false :=
    bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun _ => ?_, fun h => by rw [hmsb] at h; exact absurd h (by decide)⟩
  v2_enter
  constructor
  · intro hlz
    have hlen0 : s.uc.ct1.length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
    v2_enter
    refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    v2_carve_uninit selfPtr 0 8
    v2_carve_uninit selfPtr 0x198 0x30
    v2_carve_uninit selfPtr 0x1f8 0x1a8
    v2_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ emp) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
        (by simp [hlen0]; exact Entails.rfl)
    exact v2_conseq (by simp only [emp_sepConj]; sep_perm) (join_b37_ok hab selfPtr sretPtr bufPtr 1#64 s cap physAvail slotsAvail
      physAvail slotsAvail hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek emp Hauth hes_len hek_len hauth_len
      hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)
  · intro hlnz
    have hlen0 : s.uc.ct1.length ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz; exact absurd hlnz (by decide)
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    v2_enter
    refine v2_call_shim deps ?_
    v2_w64_steps
    refine v2_call_alloc deps (req := s.uc.ct1.length) (pa := physAvail) (sa := slotsAvail)
      (by rfl) (by omega) hct1
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
    v2_w64_steps
    refine ⟨fun h => by simp [beq_iff_eq, hnew_ne] at h, fun _ => ?_⟩
    v2_enter
    refine v2_call_memcpy deps (bs := s.uc.ct1) (len := s.uc.ct1.length) (by rfl) rfl (by omega)
      hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
    v2_w64_steps
    refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    v2_carve_uninit selfPtr 0 8
    v2_carve_uninit selfPtr 0x198 0x30
    v2_carve_uninit selfPtr 0x1f8 0x1a8
    v2_carve_uninit (ab 0) 0xd0 0x4c0
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗
          (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length)) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
        (by simp [hlen0, ptsToUninit_zero]; sep_perm)
    exact v2_conseq (by simp [hcap_ne]; sep_perm) (join_b37_ok hab selfPtr sretPtr bufPtr newPtr s cap physAvail slotsAvail
      (physAvail - mallocPhysCost s.uc.ct1.length) (slotsAvail - mallocSlotsCost s.uc.ct1.length)
      hself_bnd hself_al hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      es0 es1 es2 ek0 ek1 ek2 a0 a1 a2 a3 a4 a5
      u
      esBs ekBs authBs Hes Hek (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length) Hauth
      hes_len hek_len hauth_len hes_eq hek_eq hauth_eq hes_rec hek_rec hct1_rec hauth_rec)

private theorem tail_b31_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa2 : deps.decPhys s.receiving_ek ≤ pa2) (hsa2 : deps.decSlots s.receiving_ek ≤ sa2)
    (hpa2_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa2)
    (hsa2_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa2)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 31 [.i64 newPtr, .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 0x3a0 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
       PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗
       ptsToUninit (ab 0 + 688#64) 0x240 ∗
       ptsToU64 (ab 0 + 0x4f0#64) .full h0 ∗ ptsToU64 (ab 0 + 0x4f8#64) .full h1 ∗
       ptsToU64 (ab 0 + 0x500#64) .full h2 ∗ ptsToU64 (ab 0 + 0x508#64) .full es0 ∗
       ptsToU64 (ab 0 + 0x510#64) .full es1 ∗ ptsToU64 (ab 0 + 0x518#64) .full es2 ∗
       ptsToUninit (ab 0 + 0x520#64) 0x30 ∗
       ptsToU64 (ab 0 + 0x550#64) .full a0 ∗ ptsToU64 (ab 0 + 0x558#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x560#64) .full a2 ∗ ptsToU64 (ab 0 + 0x568#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x570#64) .full a4 ∗ ptsToU64 (ab 0 + 0x578#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x580#64) 0x10 ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa2 sa2) := by
  have ⟨_, hab_al, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  rw [init152_eq]
  v2_enter
  v2_carve_uninit (ab 0) 1168 0x28
  refine v2_call_dec_into_pb deps (dec := s.receiving_ek) (by rfl)
    (add_bound_le hab_bnd (k := 1168) (m := 0x28))
    (add_align8_le hab_al hab_bnd (k := 1168))
    (add_bound_le hab_bnd (k := 288) (m := 0x190))
    (add_align8_le hab_al hab_bnd (k := 288))
    hpa2 hsa2 (by sep_perm) fun _ pa3 sa3 hpa3 hsa3 => ?_
  refine v2_wpOps_reloc_focus (relocatable_protoPolyDecoderOwn m.Block s.receiving_ek.intoPb)
    (add_bound_le hab_bnd (k := 1168) (m := 0x28)) (by sep_perm) fun decPbBs HdecPb hdec_len hdec_rec => ?_
  rcases bs_words5 hdec_len with ⟨d0, d1, d2, d3, d4, hdec_eq⟩
  rw [hdec_eq, ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  v2_carve_uninit (ab 0) 0xa0 0x420
  v2_carve_uninit (ab 0) 0x4f0 0xa0
  exact v2_conseq (by sep_perm) (epilogue_b18_ok selfPtr sretPtr (.ct1Acknowledged s)
    physAvail slotsAvail _ _ pa3 sa3
    0x8000000000000009#64 h0 h1 h2 es0 es1 es2
    (BitVec.ofNat 64 s.uc.ct1.length) newPtr (BitVec.ofNat 64 s.uc.ct1.length)
    a0 a1 a2 a3 a4 a5 s.uc.epoch d0 d1 d2 d3 d4 u.u18 u.u19 0#64 u.u1 u.u2 u.u3
    (Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ HdecPb)
    (by simp only [statesIntoPbPhysNeed]; omega)
    (by simp only [statesIntoPbSlotsNeed]; omega)
    (pack_pb_ct1Acknowledged m.Block sretPtr s _ hdrBs esBs
      (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length)))
      authBs decPbBs
      (leBytes64 u.u18 ++ leBytes64 u.u19 ++ leBytes64 0#64 ++ leBytes64 u.u1 ++ leBytes64 u.u2 ++ leBytes64 u.u3)
      Hhdr Hes Hct1New Hauth HdecPb
      hsret_bnd hhdr_len hes_len (by simp) hauth_len hdec_len (by simp)
      hhdr_rec hes_rec hct1_rec hauth_rec hdec_rec
      (by rw [hhdr_eq, hes_eq, hauth_eq, hdec_eq]; simp only [List.append_assoc])))

private theorem join_b29_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr bufPtr newPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (cap physAvail slotsAvail pa1 sa1 : Nat)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hcap_le : s.uc.ct1.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa1 : deps.decPhys s.receiving_ek ≤ pa1) (hsa1 : deps.decSlots s.receiving_ek ≤ sa1)
    (hpa1_lb : physAvail - optAllocPhysCost s.uc.ct1.length ≤ pa1)
    (hsa1_lb : slotsAvail - optAllocSlotsCost s.uc.ct1.length ≤ sa1)
    (h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5 : BitVec 64) (u : Init19)
    (hdrBs esBs authBs : List (BitVec 8)) (Hhdr Hes Hct1New Hauth : SepProp)
    (hhdr_len : hdrBs.length = 24) (hes_len : esBs.length = 24) (hauth_len : authBs.length = 48)
    (hhdr_eq : hdrBs = leBytes64 h0 ++ (leBytes64 h1 ++ leBytes64 h2))
    (hes_eq : esBs = leBytes64 es0 ++ (leBytes64 es1 ++ leBytes64 es2))
    (hauth_eq : authBs = leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
      (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5)))))
    (hhdr_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdrBs ∗ Hhdr) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.hdr)
    (hes_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full esBs ∗ Hes) ⊢ SpqrByteVecOwn m.Block dst .full s.uc.es)
    (hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
        (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ Hct1New) ⊢
        SpqrByteVecOwn m.Block dst .full s.uc.ct1)
    (hauth_rec : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full authBs ∗ Hauth) ⊢ AuthenticatorOwn m.Block dst .full s.uc.auth) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 29 [.i64 selfPtr, .i64 (BitVec.ofNat 64 cap), .i64 newPtr,
          .i64 (BitVec.ofNat 64 s.uc.ct1.length), .i64 s.uc.epoch, .i64 bufPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToUninit selfPtr 0x38 ∗
       ptsToU64 (selfPtr + 0x38#64) .full h0 ∗ ptsToU64 (selfPtr + 0x40#64) .full h1 ∗
       ptsToU64 (selfPtr + 0x48#64) .full h2 ∗
       ptsToU64 (selfPtr + 0x50#64) .full es0 ∗ ptsToU64 (selfPtr + 0x58#64) .full es1 ∗
       ptsToU64 (selfPtr + 0x60#64) .full es2 ∗
       ptsToUninit (selfPtr + 0x68#64) 0x338 ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 0x80 ∗
       PolyDecoderOwn m.Block (ab 0 + 288#64) .full s.receiving_ek ∗
       ptsToUninit (ab 0 + 688#64) 0x160 ∗
       ptsToU64 (ab 0 + 0x410#64) .full a0 ∗ ptsToU64 (ab 0 + 0x418#64) .full a1 ∗
       ptsToU64 (ab 0 + 0x420#64) .full a2 ∗ ptsToU64 (ab 0 + 0x428#64) .full a3 ∗
       ptsToU64 (ab 0 + 0x430#64) .full a4 ∗ ptsToU64 (ab 0 + 0x438#64) .full a5 ∗
       ptsToUninit (ab 0 + 0x440#64) 0x150 ∗
       (if cap = 0 then emp else
         ptsTo bufPtr .full s.uc.ct1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length) ∗
         m.Block bufPtr cap) ∗
       Hhdr ∗ Hes ∗ Hct1New ∗ Hauth ∗ m.Heap pa1 sa1) := by
  v2_enter
  v2_w64_steps
  constructor
  · intro hcz
    have hcap0 : cap = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hcz
    refine v2_conseq Entails.rfl ?_
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    v2_carve_uninit selfPtr 0 0x3a0
    v2_carve_uninit (ab 0) 688 0x240
    v2_carve_uninit (ab 0) 0x520 0x30
    v2_carve_uninit (ab 0) 0x580 0x10
    exact v2_conseq (by sep_perm) (tail_b31_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail pa1 sa1
      hsret_bnd hpa1 hsa1 hpa1_lb hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hcnz
    have hcap0 : cap ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hcnz; exact absurd hcnz (by decide)
    simp only [hcap0, ↓reduceIte]
    v2_enter
    refine v2_wpOps_bupd_ptsTo_uninit (a := bufPtr) (bs := s.uc.ct1) (n := s.uc.ct1.length) rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hbuf_merge :
        (ptsToUninit bufPtr s.uc.ct1.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 s.uc.ct1.length) (cap - s.uc.ct1.length)) =
        ptsToUninit bufPtr cap := by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hcap_le]
    refine v2_call_dealloc deps (ptr := bufPtr) (req := cap) (by rfl) hbuf_ne
      (by rw [← hbuf_merge]; sep_frame; exact Entails.rfl) ?_
    v2_w64_steps
    v2_carve_uninit selfPtr 0 0x3a0
    v2_carve_uninit (ab 0) 688 0x240
    v2_carve_uninit (ab 0) 0x520 0x30
    v2_carve_uninit (ab 0) 0x580 0x10
    exact v2_conseq (by sep_perm) (tail_b31_ok hab selfPtr sretPtr newPtr s physAvail slotsAvail
      (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa1
      hsret_bnd (by omega) hsa1 (by omega) hsa1_lb
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes Hct1New Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

private theorem arm_ct1Acknowledged_ok (hab : AllocaBaseOk [1424] ab)
    (selfPtr sretPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : s.uc.ct1.length ≤ MAX_MALLOC_REQ)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa : statesIntoPbPhysNeed deps.encPhys deps.decPhys (.ct1Acknowledged s) ≤ physAvail)
    (hsa : statesIntoPbSlotsNeed deps.encSlots deps.decSlots (.ct1Acknowledged s) ≤ slotsAvail)
    (u : Init19)
    (tail : List (BitVec 8)) (htail : tail.length = 392) :
    IrOk selfPtr sretPtr physAvail slotsAvail (.ct1Acknowledged s) 3 [.i64 selfPtr, .i64 sretPtr]
      (ptsToUninit sretPtr 0xe0 ∗
       ptsToU64 selfPtr .full 11#64 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek ∗
       ptsTo (selfPtr + 0x218#64) .full tail ∗
       ptsToU64 (ab 0) .full 0#64 ∗ init152 (ab 0) u ∗
       ptsToUninit (ab 0 + 0xa0#64) 1264 ∗
       m.Heap physAvail slotsAvail) := by
  have ⟨_, _, hab_va⟩ := hab 0 1424 rfl
  have hab_bnd : (ab 0).toNat + 1424 ≤ 2 ^ 64 := le_trans hab_va (by decide)
  unfold UnchunkedCt1SentOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine v2_conseq (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (sepConj_elim_right _ _)))) ?_
  refine v2_reloc_focus (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_bound_le hself_bnd (k := 8) (m := 48)) (by sep_perm) fun authBs Hauth hauth_len hauth_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.hdr)
    (add_bound_le hself_bnd (k := 0x38) (m := 24)) (by sep_perm) fun hdrBs Hhdr hhdr_len hhdr_rec => ?_
  refine v2_reloc_focus (relocatable_spqrByteVecOwn m.Block s.uc.es)
    (add_bound_le hself_bnd (k := 0x50) (m := 24)) (by sep_perm) fun esBs Hes hes_len hes_rec => ?_
  refine v2_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_bound_le hself_bnd (k := 0x88) (m := 0x190)) (by sep_perm) fun decBs Hdec hdec_len hdec_rec => ?_
  unfold SpqrByteVecOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    sepExists_sepConj_left, sepExists_sepConj_right, ↓reduceIte]
  apply v2_exists_left; intro cap
  apply v2_exists_left; intro bufPtr
  refine v2_conseq (P' := ⌜(selfPtr + 0x68#64).toNat + 24 ≤ 2 ^ 64 ∧
      s.uc.ct1.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (v2_pure_left fun ⟨_, hcap_le, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_)
  let ct1HdrBs := leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))
  have hct1Hdr_len : ct1HdrBs.length = 24 := by simp [ct1HdrBs]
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
  v2_enter
  v2_carve_uninit (ab 0) 160 0x210
  refine v2_call_memcpy deps (bs := authBs ++ hdrBs ++ esBs ++ ct1HdrBs ++ leBytes64 s.uc.epoch ++ decBs)
    (len := 0x210) (by rfl) (by simp [hauth_len, hhdr_len, hes_len, hct1Hdr_len, hdec_len]) (by omega)
    (add_bound_le hab_bnd (k := 160) (m := 0x210))
    (add_bound_le hself_bnd (k := 8) (m := 0x210))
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
  rcases bs_words6 hauth_len with ⟨a0, a1, a2, a3, a4, a5, hauth_eq⟩
  rcases bs_words3 hhdr_len with ⟨h0, h1, h2, hhdr_eq⟩
  rcases bs_words3 hes_len with ⟨es0, es1, es2, hes_eq⟩
  refine v2_wpOps_bupd_ptsTo_uninit (a := ab 0 + 160#64) (bs := authBs ++ hdrBs ++ esBs) (n := 96)
    (by simp [hauth_len, hhdr_len, hes_len]) (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_bupd_ptsTo_uninit (a := selfPtr + 0x88#64) hdec_len (by sep_frame; exact Entails.rfl) ?_
  refine v2_wpOps_reloc_reconstruct (hdec_rec (ab 0 + 288#64) (add_bound_le hab_bnd (k := 288) (m := 0x190)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hauth_eq, ptsTo_split_u64_6, hhdr_eq, ptsTo_split_u64_3, hes_eq, ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  v2_w64_steps
  have hmsb : (BitVec.ofNat 64 s.uc.ct1.length).getLsbD 63 = false :=
    bv64_msb_false_of_lt (Nat.lt_of_le_of_lt hcap_le hcap63)
  refine ⟨fun h => by rw [hmsb] at h; exact absurd h (by decide), fun _ => ?_⟩
  v2_enter
  constructor
  · intro hlz
    have hlen0 : s.uc.ct1.length = 0 := (bv64_eq_zero_iff_of_lt (by omega)).mp hlz
    v2_enter
    refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    v2_carve_uninit selfPtr 0 0x38
    v2_carve_uninit selfPtr 0x68 0x338
    v2_carve_uninit (ab 0) 0xa0 0x80
    v2_carve_uninit (ab 0) 688 0x160
    v2_carve_uninit (ab 0) 0x440 0x150
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗ emp) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) (by decide) (by rw [hlen0]; decide)
        (by simp [hlen0]; exact Entails.rfl)
    exact v2_conseq (by simp only [emp_sepConj]; sep_perm) (join_b29_ok hab selfPtr sretPtr bufPtr 1#64 s cap physAvail slotsAvail
      physAvail slotsAvail hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes emp Hauth hhdr_len hes_len hauth_len
      hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)
  · intro hlnz
    have hlen0 : s.uc.ct1.length ≠ 0 := fun h => by
      rw [(bv64_eq_zero_iff_of_lt (by omega)).mpr h] at hlnz; exact absurd hlnz (by decide)
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    v2_enter
    refine v2_call_shim deps ?_
    v2_w64_steps
    refine v2_call_alloc deps (req := s.uc.ct1.length) (pa := physAvail) (sa := slotsAvail)
      (by rfl) (by omega) hct1
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by sep_frame; exact Entails.rfl) fun newPtr hnew_ne _ _ hnew_bnd => ?_
    v2_w64_steps
    refine ⟨fun h => by simp [beq_iff_eq, hnew_ne] at h, fun _ => ?_⟩
    v2_enter
    refine v2_call_memcpy deps (bs := s.uc.ct1) (len := s.uc.ct1.length) (by rfl) rfl (by omega)
      hnew_bnd (by omega) (by sep_frame; exact Entails.rfl) ?_
    v2_w64_steps
    refine v2_bupd_ptsTo_uninit htail (by sep_frame; exact Entails.rfl) ?_
    v2_carve_uninit selfPtr 0 0x38
    v2_carve_uninit selfPtr 0x68 0x338
    v2_carve_uninit (ab 0) 0xa0 0x80
    v2_carve_uninit (ab 0) 688 0x160
    v2_carve_uninit (ab 0) 0x440 0x150
    have hct1_rec : ∀ dst, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 s.uc.ct1.length) ++
          (leBytes64 newPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.ct1.length))) ∗
          (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length)) ⊢
          SpqrByteVecOwn m.Block dst .full s.uc.ct1 :=
      spqrByteVecOwn_of_cloned (by omega) hnew_ne hnew_bnd
        (by simp [hlen0, ptsToUninit_zero]; sep_perm)
    exact v2_conseq (by simp [hcap_ne]; sep_perm) (join_b29_ok hab selfPtr sretPtr bufPtr newPtr s cap physAvail slotsAvail
      (physAvail - mallocPhysCost s.uc.ct1.length) (slotsAvail - mallocSlotsCost s.uc.ct1.length)
      hsret_bnd hcap_le hcap63 hbuf_ne
      (by simp only [statesIntoPbPhysNeed, optAllocPhysCost, hlen0, ↓reduceIte] at hpa; omega)
      (by simp only [statesIntoPbSlotsNeed, optAllocSlotsCost, hlen0, ↓reduceIte] at hsa; omega)
      (by simp only [optAllocPhysCost, hlen0, ↓reduceIte]; omega)
      (by simp only [optAllocSlotsCost, hlen0, ↓reduceIte]; omega)
      h0 h1 h2 es0 es1 es2 a0 a1 a2 a3 a4 a5
      u
      hdrBs esBs authBs Hhdr Hes (ptsTo newPtr .full s.uc.ct1 ∗ m.Block newPtr s.uc.ct1.length) Hauth
      hhdr_len hes_len hauth_len hhdr_eq hes_eq hauth_eq hhdr_rec hes_rec hct1_rec hauth_rec)

/-! ## 5. Main `B0` Switch & Top-Level `AbiCallOk` Contracts -/


/-! ## 5. Main `B0` Switch, Native `iMaterialize` Entry, & Top-Level `AbiCallOk` Contracts -/

private theorem statesIntoPbCfg_symAddr6 {pl : LinkPlacement} {mcs : Nat} :
    (statesIntoPbCfg pl mcs).symAddr 6 = pl.atomAddr statesIntoPbJtAtom.id := by
  change pl.atomAddr statesIntoPbJtAtom.id + 0#64 = _
  exact BitVec.add_zero _

private theorem wpSwitch_hit {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {ctx P : SepProp}
    {cases : List (BitVec 64 × BlockId × List Nat)}
    {tgt : BlockId} {argIdxs : List Nat}
    (hmem : cases.find? (fun c => v == c.1) = some (v, tgt, argIdxs))
    (h : P ⊢ ctx -∗ onJump tgt (envGetList env argIdxs)) :
    P ⊢ ctx -∗ wpSwitch onJump env v cases := by
  apply sepImp_intro
  have h' : (P ∗ ctx) ⊢ onJump tgt (envGetList env argIdxs) :=
    Entails.trans (sepConj_mono_left ctx h) (sepImp_mp _ _)
  induction cases with
  | nil => simp at hmem
  | cons c rest ih =>
    rcases c with ⟨k, t, a⟩
    by_cases hvk : v = k
    · subst hvk
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl⟩
      exact wpSwitch_cons (fun _ => h') (fun hne => absurd rfl hne)
    · have hbeq : (v == k) = false := beq_false_of_ne hvk
      simp only [List.find?_cons, hbeq] at hmem
      exact wpSwitch_cons (fun heq => absurd heq hvk) (fun _ => ih hmem)

omit [SepPersistent ctx] in
private theorem b0_dispatch (post tailPost : List Val → SepProp)
    (sretArg selfArg tagWord u0 : BitVec 64) (idx : Nat) (jtVal : BitVec 16)
    (targetBid : BlockId) (targetArgIdxs : List Nat) (targetArgs : List Val)
    {P Rest : SepProp}
    (hidx_bnd : 2 * idx + 2 ≤ statesIntoPbJtAtom.bytes.length)
    (hjt_eq : word16OfBytesLE statesIntoPbJtAtom.bytes (2 * idx) = jtVal)
    (hidx_addr :
      (pl.atomAddr statesIntoPbJtAtom.id +
        ((if ConditionHolds .HI (AtomSep.subPState tagWord 1#64)
          then tagWord - 2#64 else 7#64) <<< (1 % 64))) =
      pl.atomAddr statesIntoPbJtAtom.id + BitVec.ofNat 64 (2 * idx))
    (hperm : P ⊢ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
      ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full u0 ∗ Rest)
    (hsw : [(0x0000#64, 1, [13, 16]), (0x00c7#64, 12, [13, 16]),
         (0x005d#64, 7, [13, 16]), (0x0098#64, 8, [13, 16]),
         (0x000a#64, 2, [13, 16]), (0x00fc#64, 14, [13, 16]),
         (0x011d#64, 15, [13, 16]), (0x00b6#64, 9, [13, 16]),
         (0x0182#64, 19, [13, 16]), (0x0041#64, 3, [13, 16]),
         (0x014d#64, 16, [13, 16])].find?
        (fun c => BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal) == c.1) =
      some (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal), targetBid, targetArgIdxs))
    (hargs : envGetList
        [Val.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 jtVal)),
         Val.i32 (BitVec.zeroExtend 32 jtVal),
         Val.i64 (pl.atomAddr statesIntoPbJtAtom.id +
           ((if ConditionHolds .HI (AtomSep.subPState tagWord 1#64)
             then tagWord - 2#64 else 7#64) <<< (1 % 64))),
         Val.i64 ((if ConditionHolds .HI (AtomSep.subPState tagWord 1#64)
           then tagWord - 2#64 else 7#64) <<< (1 % 64)),
         Val.i64 (pl.atomAddr statesIntoPbJtAtom.id),
         Val.i64 (if ConditionHolds .HI (AtomSep.subPState tagWord 1#64)
           then tagWord - 2#64 else 7#64),
         Val.i64 7#64, Val.i32 7#32, Val.flags (AtomSep.subPState tagWord 1#64),
         Val.i64 (tagWord - 1#64), Val.i64 1#64, Val.i64 (tagWord - 2#64), Val.i64 2#64,
         Val.i64 selfArg, Val.i64 0#64, Val.i64 tagWord, Val.i64 sretArg, Val.i64 0#64,
         Val.i64 0#64, Val.i64 (ab 0), Val.i64 selfArg, Val.i64 sretArg]
        targetArgIdxs = targetArgs)
    (hk : (ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full 0#64 ∗ Rest) ⊢
      ctx -∗ wpBlock onExit
        (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
        spqrStatesIntoPbIR ab post targetBid targetArgs tailPost) :
    P ⊢ ctx -∗ wpBlock onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      spqrStatesIntoPbIR ab post 0 [.i64 sretArg, .i64 selfArg] tailPost := by
  refine v2_conseq hperm ?_
  v2_enter
  v2_w64_ops
  refine v2_wpOps_load16_u32_slice (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes idx
    (by sep_perm) ?_ hidx_bnd ?_
  · dsimp only [envGet, Val.as64]
    rw [statesIntoPbCfg_symAddr6]
    exact hidx_addr
  · refine v2_conseq (Entails.trans (by sep_perm : _ ⊢
        ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
        (ptsToU64 selfArg .full tagWord ∗ ptsToU64 (ab 0) .full 0#64 ∗ Rest))
      (sepConj_elim_right _ _)) ?_
    v2_w64_ops
    apply v2_wpOps_nil_switch
    dsimp only [envGet, Val.as64]
    rw [statesIntoPbCfg_symAddr6, hjt_eq]
    refine wpSwitch_hit hsw ?_
    have h7 : BitVec.zeroExtend 64 7#32 = 7#64 := rfl
    rw [h7, hargs]
    exact hk

end IrProofs

private theorem states_into_pb_no_veneers {pl : LinkPlacement}
    (hpl : SpqrStatesIntoPbPlacement pl) :
    ∀ r ∈ statesIntoPbAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt statesIntoPbAtom.id r.offset = none := by
  have hoffs : ∀ r ∈ statesIntoPbAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ [0x09c, 0x0f8, 0x174, 0x1ac, 0x1bc, 0x1d0, 0x1f0, 0x24c, 0x258, 0x328,
        0x37c, 0x3e4, 0x464, 0x494, 0x4e8, 0x53c, 0x5c4, 0x6ac, 0x6b4, 0x6c4, 0x6d8,
        0x6e4, 0x6f4, 0x708, 0x758, 0x76c, 0x830, 0x840, 0x84c, 0x910, 0x920] := by
    decide
  intro r hr hk
  have ho := hoffs r hr hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_09c
  · exact hpl.ven_0f8
  · exact hpl.ven_174
  · exact hpl.ven_1ac
  · exact hpl.ven_1bc
  · exact hpl.ven_1d0
  · exact hpl.ven_1f0
  · exact hpl.ven_24c
  · exact hpl.ven_258
  · exact hpl.ven_328
  · exact hpl.ven_37c
  · exact hpl.ven_3e4
  · exact hpl.ven_464
  · exact hpl.ven_494
  · exact hpl.ven_4e8
  · exact hpl.ven_53c
  · exact hpl.ven_5c4
  · exact hpl.ven_6ac
  · exact hpl.ven_6b4
  · exact hpl.ven_6c4
  · exact hpl.ven_6d8
  · exact hpl.ven_6e4
  · exact hpl.ven_6f4
  · exact hpl.ven_708
  · exact hpl.ven_758
  · exact hpl.ven_76c
  · exact hpl.ven_830
  · exact hpl.ven_840
  · exact hpl.ven_84c
  · exact hpl.ven_910
  · exact hpl.ven_920

private theorem states_into_pb_v2_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : StatesIntoPbDeps onExit pl ctx m)
    (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (hct1 : statesIntoPbCt1Bounded st)
    (hjt : ctx ⊢ RODataAtomLoaded statesIntoPbJtAtom pl)
    (ab : AllocaId → BitVec 64) (sretArg selfArg : BitVec 64)
    (hab : AllocaBaseOk [1424] ab) :
    (ctx ∗
      (⌜selfArg = selfPtr ∧ sretArg = sretPtr ∧
        selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        statesIntoPbPhysNeed deps.encPhys deps.decPhys st ≤ physAvail ∧
        statesIntoPbSlotsNeed deps.encSlots deps.decSlots st ≤ slotsAvail⌝ ∗
       ptsToUninit sretPtr 0xe0 ∗ StatesOwn m.Block selfPtr .full st ∗ m.Heap physAvail slotsAvail) ∗
      allocasUninit ab [1424] 0) ⊢
    wpBlock onExit
      (statesIntoPbCfg pl (statesIntoPbMcs deps.encStackNeed deps.decStackNeed deps.allocStackNeed deps.deallocStackNeed))
      spqrStatesIntoPbIR ab
      (statesIntoPbV2Post m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) ab)
      spqrStatesIntoPbIR.entry [.i64 sretArg, .i64 selfArg]
      (statesIntoPbV2TailPost m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st)) := by
  have hjt_pts : ctx ⊢ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes := by
    refine Entails.trans hjt ?_
    unfold RODataAtomLoaded
    refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
    rw [AtomSep.ObjLink.dataAtomRealizesSlice_noRelocs_eq hreal rfl (by decide)]
    exact Entails.rfl
  have hsplit1424 : allocasUninit ab [1424] 0 =
      (ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) (1424 - 160)) := by
    dsimp only [allocasUninit]
    rw [sepConj_emp, ← ptsToUninit_add (by decide : 160 + (1424 - 160) ≤ 2 ^ 64)]
  rw [hsplit1424]
  iStart as [#hctx [[%hpre [hsret [hstates hheap]]] [hmat hrest_alloca]]]
  rcases hpre with ⟨rfl, rfl, hself_bnd, hself_al, hsret_bnd, hsret_al, hpa, hsa⟩
  iMaterialize hmat as ⟨%init160, %hinit160, hinit⟩
  iStop
  rw [pers_eq_self ctx]
  have hctx_jt : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes :=
    Entails.trans (pers_dup_self ctx) (sepConj_mono_right ctx hjt_pts)
  refine Entails.trans (sepConj_mono_left _ hctx_jt) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0) .full init160 ∗
        (ptsToUninit sretArg 0xe0 ∗ StatesOwn m.Block selfArg .full st ∗
         m.Heap physAvail slotsAvail ∗
         ptsTo (pl.atomAddr statesIntoPbJtAtom.id) .discarded statesIntoPbJtAtom.bytes ∗
         ptsToUninit (ab 0 + 160#64) (1424 - 160))) ∗ ctx) ?_
  refine Entails.trans (sepConj_mono_left ctx ?_) (sepImp_mp _ _)
  dsimp only [spqrStatesIntoPbIR]
  refine v2_conseq (sepConj_mono_left _ (ptsTo_split_init160 (ab 0) hinit160)) ?_
  rw [sepExists_sepConj_left]; apply v2_exists_left; intro u0
  rw [sepExists_sepConj_left]; apply v2_exists_left; intro u
  cases st with
  | keysUnsampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 864⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 2#64 u0 0 0x0000#16
      1 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_keysUnsampled_ok selfArg sretArg s physAvail slotsAvail hself_bnd hsret_bnd
      u tail htail)
  | keysSampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 3#64 u0 1 0x00c7#16
      12 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_keysSampled_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | headerSent s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 4#64 u0 2 0x005d#16
      7 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_headerSent_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | ct1Received s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 5#64 u0 3 0x0098#16
      8 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_ct1Received_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | ekSentCt1Received s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 6#64 u0 4 0x000a#16
      2 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_ekSentCt1Received_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | noHeaderReceived s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 7#64 u0 5 0x00fc#16
      14 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_noHeaderReceived_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | headerReceived s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 440⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 8#64 u0 6 0x011d#16
      15 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_headerReceived_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | ct1Sampled s =>
    dsimp only [StatesOwn]
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun _ => ?_)
    unfold PolyEncoderTag64Own
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro pad1
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨henc_bnd, hpad1⟩ => ?_)
    cases hs : s.sending_ct1.s with
    | points pts =>
      dsimp only
      refine v2_conseq (P' := ⌜pts.length = 16⌝ ∗ _) (by sep_perm)
        (v2_pure_left fun hpts => ?_)
      refine b0_dispatch _ _ sretArg selfArg 0#64 u0 7 0x00b6#16
        9 [13, 16] [.i64 selfArg, .i64 sretArg]
        (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
      have htag64 : ∀ R,
          (ptsToU64 selfArg .full 0#64 ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn m.Block (selfArg + 8#64) .full pts ∗ R) ⊢
          (PolyEncoderOwn m.Block selfArg .full s.sending_ct1 ∗ R) := by
        intro R
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfArg .full 0#64 ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn m.Block (selfArg + 8#64) .full pts) ∗ R)
          (sepConj_mono_left R ?_)
        refine Entails.trans ?_ (polyEncoderTag64Own_entails_polyEncoderOwn m.Block selfArg .full s.sending_ct1)
        unfold PolyEncoderTag64Own; rw [hs]
        refine sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ ?_)
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpts Entails.rfl)))
        sep_perm
      refine v2_conseq (Entails.trans (by sep_frame; exact Entails.rfl) (htag64 _)) ?_
      exact v2_conseq (by sep_perm) (arm_ct1Sampled_ok hab selfArg sretArg s physAvail slotsAvail hct1
        hself_bnd hself_al hsret_bnd hpa hsa
        u)
    | polys polys =>
      dsimp only
      refine v2_conseq (P' := ⌜polys.length = 16⌝ ∗ _) (by sep_perm)
        (v2_pure_left fun hpolys => ?_)
      refine b0_dispatch _ _ sretArg selfArg 1#64 u0 7 0x00b6#16
        9 [13, 16] [.i64 selfArg, .i64 sretArg]
        (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
      have htag64 : ∀ R,
          (ptsToU64 selfArg .full 1#64 ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn m.Block (selfArg + 8#64) .full polys ∗ R) ⊢
          (PolyEncoderOwn m.Block selfArg .full s.sending_ct1 ∗ R) := by
        intro R
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfArg .full 1#64 ∗ AtomSep.ptsToU32 (selfArg + 0x188#64) .full s.sending_ct1.idx ∗
           ptsTo (selfArg + 0x18c#64) .full pad1 ∗
           LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn m.Block (selfArg + 8#64) .full polys) ∗ R)
          (sepConj_mono_left R ?_)
        refine Entails.trans ?_ (polyEncoderTag64Own_entails_polyEncoderOwn m.Block selfArg .full s.sending_ct1)
        unfold PolyEncoderTag64Own; rw [hs]
        refine sepEx pad1 (pure_sepConj_intro_left ⟨henc_bnd, hpad1⟩ ?_)
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpolys Entails.rfl)))
        sep_perm
      refine v2_conseq (Entails.trans (by sep_frame; exact Entails.rfl) (htag64 _)) ?_
      exact v2_conseq (by sep_perm) (arm_ct1Sampled_ok hab selfArg sretArg s physAvail slotsAvail hct1
        hself_bnd hself_al hsret_bnd hpa hsa
        u)
  | ekReceivedCt1Sampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 10#64 u0 8 0x0182#16
      19 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_ekReceivedCt1Sampled_ok hab selfArg sretArg s physAvail slotsAvail hct1
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)
  | ct1Acknowledged s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 11#64 u0 9 0x0041#16
      3 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_ct1Acknowledged_ok hab selfArg sretArg s physAvail slotsAvail hct1
      hself_bnd hsret_bnd hpa hsa
      u tail htail)
  | ct2Sampled s =>
    dsimp only [StatesOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply v2_exists_left; intro tail
    refine v2_conseq (P' := ⌜selfArg.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 464⌝ ∗ _)
      (by sep_perm) (v2_pure_left fun ⟨_, htail⟩ => ?_)
    refine b0_dispatch _ _ sretArg selfArg 12#64 u0 10 0x014d#16
      16 [13, 16] [.i64 selfArg, .i64 sretArg]
      (by decide) (by decide) (by rfl) (by sep_frame; exact Entails.rfl) (by decide) rfl ?_
    exact v2_conseq (by sep_perm) (arm_ct2Sampled_ok hab selfArg sretArg s physAvail slotsAvail
      hself_bnd hself_al hsret_bnd hpa hsa
      u tail htail)


private def statesIntoPbV2Spec {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.sret1 (stackNeed := stackNeed)
    (pre := fun x8 x0 =>
      (statesIntoPbSpec heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed).pre
        { x8 := x8, x0 := x0 })
    (post := fun x8 x0 =>
      (statesIntoPbSpec heap block selfPtr sretPtr st physAvail slotsAvail physNeed slotsNeed stackNeed).post
        { x8 := x8, x0 := x0 } {})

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
  let mcs := statesIntoPbMcs deps.encStackNeed deps.decStackNeed
    deps.allocStackNeed deps.deallocStackNeed
  have hven : ∀ off ∈ spqrStatesIntoPbMachCFG.liveCallOffsets,
      pl.veneerAt statesIntoPbAtom.id off = none := fun off hoff => by
    have hmem : off ∈ statesIntoPbAtom.relocs.map (·.offset) := by revert off hoff; decide
    rcases List.mem_map.mp hmem with ⟨r, hr, rfl⟩
    have hcall : r.kind = .call26 ∨ r.kind = .jump26 := by
      have hlive : r.offset ∈ spqrStatesIntoPbMachCFG.liveCallOffsets := hoff
      revert r hr hlive; decide +kernel
    exact states_into_pb_no_veneers hpl r hr hcall
  let v2Spec := statesIntoPbV2Spec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
    (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
    (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) (1520 + mcs)
  have hnonnull : ({ spqrStatesIntoPbHints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true := by
    simp only [spqrStatesIntoPbHints, FrameLayout.allAllocasNonNull, Bool.or_eq_true, decide_eq_true_eq]
    have h16 : 16 ≤ mcs := Nat.le_max_left _ _
    exact Or.inl (by omega)
  have hbase : AbiCallOk onExit (pl.atomAddr statesIntoPbAtom.id) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
        (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
        (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) (1520 + mcs)) := by
    refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (liftFn_abiCallOk_liveVen_align8 statesIntoPbAtom spqrStatesIntoPbMachCFG
        spqrStatesIntoPbHints spqrStatesIntoPbIR v2Spec mcs hcode hven
        spqrStatesIntoPb_decompiled (halign := by decide) hnonnull ?_
        (hstack := rfl)
        (hchkShape := by dsimp only [v2Spec, statesIntoPbV2Spec, CallSpec.sret1, CallSig.sret]; decide))
    intro ab args hab hm
    dsimp only [v2Spec, statesIntoPbV2Spec, CallSpec.sret1, CallSig.sret] at hm ⊢
    rw [show AtomSep.ABI.V2.RegLoc.gprs 1 = [.x 0] from rfl] at hm
    obtain ⟨sretArg, selfArg, rfl⟩ : ∃ sretArg selfArg, args = [.i64 sretArg, .i64 selfArg] := by
      rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · exact False.elim hm
      · exact False.elim hm.2
      · rcases v0 with _ | sretArg | _ | _ <;> try exact False.elim hm.1
        rcases v1 with _ | selfArg | _ | _ <;> try exact False.elim hm.2.1
        exact ⟨sretArg, selfArg, rfl⟩
      · exact False.elim hm.2.2
    have hwp := states_into_pb_v2_ok m deps selfPtr sretPtr st physAvail slotsAvail hct1 hjt ab sretArg selfArg hab
    exact hwp
  refine AbiCallOk.conseq
    (spec := statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st physAvail slotsAvail
      (statesIntoPbPhysNeed deps.encPhys deps.decPhys st)
      (statesIntoPbSlotsNeed deps.encSlots deps.decSlots st) (1520 + mcs))
    ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hbase
  dsimp only [statesIntoPbSpec, mcs, statesIntoPbMcs]
  simpa [statesIntoPbStackNeed] using hstk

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

/-- Atom-level `AbiCallOk` contract for `States::into_pb`
(`rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom`). -/
theorem states_into_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : SpqrStatesIntoPbPlacement pl)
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
          pa sa (decPhys dec) (decSlots dec) decStackNeed)) :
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
theorem states_into_pb_sym_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : SpqrStatesIntoPbPlacement pl)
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
          pa sa (decPhys dec) (decSlots dec) decStackNeed)) :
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

end

end LibsignalBinary.Proofs.Spqr.StatesIntoPb
