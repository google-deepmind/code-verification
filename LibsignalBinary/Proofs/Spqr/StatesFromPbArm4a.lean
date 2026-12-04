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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import VerifiedLibraries.RustStd

/-!
# SPQR v1.6.0 `States::from_pb` Arm 4 Helpers (`StatesFromPbArm4a`)

Sub-atom slices (`0x08c8..0x0964`, `0x0968..0x0a9c`), pure byte/word lemmas, `UcParts`,
`UnchunkedEkSentCt1ReceivedPBOwn` relocation, and nested-`Vec` error-drop helpers for Arm 4
(`ekSentCt1Received`) of `States::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left sepConj_mono
  sepConj_mono_left sepConj_mono_right bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  ptsTo_append ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error V1State States PolynomialDecoder
  CIPHERTEXT2_SIZE AUTHENTICATOR_MACSIZE pbToProtoPolyDecoder spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok forget_vec_hdr24 ofNat64_ne_nicheMinus1 ofNat64_eq_iff_of_lt
  add_ofNat_bound leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (jump_join cbz_zero_of_lt cbz_ne_zero
  cmn_minus1_beq_iff pure_sepConj_eq_exists reaches_bupd_in reaches_rw_in open_dropVecSlot_in
  open_byteVec_in open_optProtoAuth_none_in open_protoAuth_in forget_u64 reclaim_ite_buf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt flatMap_leBytes32_len
  statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (CsStatesFrame StatesCalleeSavedSlots
  StatesPostGoal SpqrErrWitness csStatesFrame_step csStatesFrame_after_call
  spqrErrWitness_stateDecode mul24_shift_eq byteVecSlice_cons_to_dropSlot)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append x28_bytes7_eq)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (materialize_bytes_in materialize_u64_in exec_err_20bc)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Reloc-Free Sub-Atom Slices (`0x08c8..0x0964`, `0x0968..0x0a9c`) -/

@[expose] def arm4PrepDecWords : List (BitVec 32) :=
  [0xf943bbe9#32, 0xf943bffa#32, 0xf943c3f6#32, 0xf943c7f8#32, 0xb100053f#32, 0x54004000#32, 0xf943cbe8#32,
   0xf943d3e1#32, 0xb100077f#32, 0xf943d7e0#32, 0xf943dfea#32, 0xf943e3eb#32, 0x54008880#32, 0xf9005be8#32,
   0xf943cfe8#32, 0xfd43ebe0#32, 0xf901cbfb#32, 0x911c43fb#32, 0x911dc3f7#32, 0xf90027e8#32, 0xf943dbe8#32,
   0x395f3ff5#32, 0xf9004fe0#32, 0x911dc3e0#32, 0xa90823ea#32, 0x395f23e8#32, 0xf90073e1#32, 0x910e43e1#32,
   0xa9052fe8#32, 0xf85f83a8#32, 0xf9007ff6#32, 0x784bd376#32, 0xf901d3f4#32, 0xb84b9374#32, 0xf90037e9#32,
   0xf901cfe8#32, 0x3d800fe0#32, 0xfd01d7e8#32, 0xf901dbf9#32]

@[expose] def arm4PrepDecAtom : CodeAtom :=
  { id := { unit := "_spqr_arm4PrepDec", idx := 0 }, align := 4,
    bytes := arm4PrepDecWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
theorem codeAtomLoaded_arm4PrepDec {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm4PrepDecAtom (shiftStatesAt pl 0x8c8#64) :=
  statesCodeAtomLoaded_subslice (off := 0x8c8) (nw := 39) (by omega) rfl rfl
    (flatMap_leBytes32_len arm4PrepDecWords) (by decide) (by omega) (by decide)

@[expose] def arm4OkWords : List (BitVec 32) :=
  [0xf943bbe8#32, 0xb100051f#32, 0x5400b480#32, 0x911dc3ea#32, 0x3cc81360#32, 0x9100e2e9#32, 0x3ccf8141#32,
   0x3cce8142#32, 0x3ccc8143#32, 0x3d80dbe0#32, 0x3dc03520#32, 0x910d83f7#32, 0xad1907e2#32, 0x3ccd8141#32,
   0x2a1542cb#32, 0xf8469369#32, 0x3cca8142#32, 0xaa1803fe#32, 0xad1807e3#32, 0x3ccb8141#32, 0xaa0b829c#32,
   0xf901c3e9#32, 0xf943d3e9#32, 0x528000d4#32, 0xad1707e2#32, 0x3cc98141#32, 0x910943f9#32, 0x3cc88143#32,
   0xf800f2e9#32, 0x395e43e9#32, 0x3cc78144#32, 0x3cc38142#32, 0xf943c7e4#32, 0xad1607e3#32, 0x3cc48141#32,
   0x3cc68143#32, 0xb900bfe9#32, 0xf94453e9#32, 0x395de3f5#32, 0xad1387e2#32, 0x3cc58141#32, 0xf943c3ea#32,
   0xad1513e3#32, 0x3dc00fe3#32, 0xf9444be5#32, 0xf9007be9#32, 0xf9445be9#32, 0xf9444feb#32, 0x4e181d03#32,
   0xf80272ea#32, 0xf94447ea#32, 0xf81f83a9#32, 0xf94463e9#32, 0xf9447be8#32, 0xf901abea#32, 0xf94457f8#32,
   0xf9445fea#32, 0xf90063e9#32, 0xaa1a03e9#32, 0xf94467fa#32, 0xf9446bf6#32, 0xf9446fe2#32, 0xf94473fb#32,
   0xf94477ee#32, 0xf9006fe8#32, 0xf9447ff1#32, 0xf9407fec#32, 0xf94073ed#32, 0xf9404fef#32, 0xf9405bf0#32,
   0xf94037f2#32, 0xf94027e7#32, 0x3d80a7e1#32, 0xa94807e0#32, 0x3d80d3e0#32, 0xa9450fe6#32, 0x1400070e#32]

@[expose] def arm4OkAtom : CodeAtom :=
  { id := { unit := "_spqr_arm4Ok", idx := 0 }, align := 4,
    bytes := arm4OkWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
theorem codeAtomLoaded_arm4Ok {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm4OkAtom (shiftStatesAt pl 0x968#64) :=
  statesCodeAtomLoaded_subslice (off := 0x968) (nw := 77) (by omega) rfl rfl
    (flatMap_leBytes32_len arm4OkWords) (by decide) (by omega) (by decide)

/-! ## 2. Pure Byte/BitVec Helpers, `UcParts`, & Relocation Combinators -/

theorem merge_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (_hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem bupd_seq {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : C ⊢ |==> D) :
    (A ∗ C) ⊢ |==> (B ∗ D) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

theorem bupd_join_zero (base : BitVec 64) {P Q : SepProp} (n1 n2 n : Nat)
    (hp : P ⊢ |==> ptsToUninit base n1) (hq : Q ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 n1) n2)
    (hn : n1 + n2 = n := by decide) (h64 : n ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit base n := by
  subst hn; exact Entails.trans (bupd_seq hp hq) (bupd_mono (Entails.of_eq (ptsToUninit_add h64).symm))

theorem mat_bytes_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (n : Nat) (hperm : P ⊢ ptsToUninit addr n ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  materialize_bytes_in (rest := ctx ∗ regsOwn rb ∗ R) addr n
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) (by sep_perm))
    fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs)

theorem mat_u64_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (hperm : P ⊢ ptsToUninit addr 8 ∗ R)
    (hk : ∀ w : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToU64 addr .full w ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  materialize_u64_in (rest := ctx ∗ regsOwn rb ∗ R) addr
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) (by sep_perm))
    fun w => Reaches.mono_pre (by sep_perm) (hk w)

theorem ws_overlap_8 (k : Nat) (p b w8 : List (BitVec 8))
    (hp : p.length = k + 1) (_hb : 7 ≤ b.length) (hw8 : w8.length = 8) :
    writeSlice p k (readSlice w8 0 1) ++ writeSlice b 0 (readSlice w8 1 7) =
      p.take k ++ w8 ++ b.drop 7 := by
  have hr1 : (readSlice w8 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice w8 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice p k (readSlice w8 0 1) = p.take k ++ readSlice w8 0 1 := by
    unfold writeSlice; rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b 0 (readSlice w8 1 7) = readSlice w8 1 7 ++ b.drop 7 := by
    unfold writeSlice; rw [List.take_zero, List.nil_append, Nat.zero_add, hr7]
  have hread : readSlice w8 0 1 ++ readSlice w8 1 7 = w8 := by
    rw [readSlice_adj_append w8 0 1 7 (by omega)]; unfold readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, ← List.append_assoc (p.take k ++ _), List.append_assoc (p.take k), hread]

theorem truncate8_word64_cons (b0 : BitVec 8) (pad7 : List (BitVec 8)) (hpad : pad7.length = 7) :
    (word64OfBytesLE (b0 :: pad7) 0).truncate 8 = b0 := by
  have hle : leBytes64 (word64OfBytesLE (b0 :: pad7) 0) = b0 :: pad7 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [hpad]), List.drop_zero,
      List.take_of_length_le (by simp [hpad])]
  have h0 : (leBytes64 (word64OfBytesLE (b0 :: pad7) 0))[0]? = some b0 := by rw [hle]; rfl
  have hex : (word64OfBytesLE (b0 :: pad7) 0).extractLsb' 0 8 = b0 :=
    Option.some.inj ((rfl : _ = some _).symm.trans h0)
  calc (word64OfBytesLE (b0 :: pad7) 0).truncate 8
    _ = (word64OfBytesLE (b0 :: pad7) 0).extractLsb' 0 8 := by ext i hi; simp
    _ = b0 := hex

theorem word64_readSlice_at (pre post : List (BitVec 8)) (w : BitVec 64) (off : Nat)
    (hpre : pre.length = off) :
    word64OfBytesLE (readSlice (pre ++ leBytes64 w ++ post) off 8) 0 = w := by
  subst hpre; unfold readSlice
  rw [List.append_assoc, List.drop_left, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 w

theorem ptsNeeded_beq_iff (w : BitVec 32) :
    (BitVec.zeroExtend 64 w == 0x50#64) = true ↔
      w.toNat = (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2 := by
  have hw64 : (BitVec.zeroExtend 64 w).toNat = w.toNat := by
    rw [BitVec.toNat_setWidth]; have := w.isLt; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h; have ht := congrArg BitVec.toNat (beq_iff_eq.mp h); rw [hw64] at ht; exact ht
  · intro h; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hw64]; exact h

theorem leBytes64_split_1_4_2_1 (w : BitVec 64) :
    leBytes64 w = [w.truncate 8] ++ (leBytes32 ((w >>> 8).truncate 32) ++
      (leBytes16 ((w >>> 40).truncate 16) ++ [((w >>> 56).truncate 8)])) := by
  simp only [leBytes64, leBytes32, leBytes16, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp [← Nat.add_assoc]; try omega)

theorem reassemble_1_4_2_1 (w : BitVec 64) :
    [(BitVec.zeroExtend 64 (w.truncate 8)).truncate 8] ++
      (leBytes64 (BitVec.zeroExtend 64 ((w >>> 8).truncate 32) |||
        ((BitVec.zeroExtend 64
          ((BitVec.zeroExtend 64 ((w >>> 40).truncate 16)).truncate 32 |||
            ((BitVec.zeroExtend 64 ((w >>> 56).truncate 8)).truncate 32 <<< 16))) <<< 32))).take 7 =
      leBytes64 w := by
  set x11 := BitVec.zeroExtend 64
    ((BitVec.zeroExtend 64 ((w >>> 40).truncate 16)).truncate 32 |||
      ((BitVec.zeroExtend 64 ((w >>> 56).truncate 8)).truncate 32 <<< 16))
  set x28 := BitVec.zeroExtend 64 ((w >>> 8).truncate 32) ||| (x11 <<< 32)
  rw [← x28_bytes7_eq x28]
  have h0 : (BitVec.zeroExtend 64 (w.truncate 8)).truncate 8 = w.truncate 8 := by ext i hi; simp
  have h1 : x28.truncate 32 = (w >>> 8).truncate 32 := by dsimp only [x28]; ext i hi; simp
  have hx28_hi : (x28 >>> 32).truncate 32 = x11.truncate 32 := by
    dsimp only [x28]; ext i hi; simp [show ¬(32 + i < 32) by omega]; omega
  have h2 : (x28 >>> 32).truncate 16 = (w >>> 40).truncate 16 := by
    have ht : (x28 >>> 32).truncate 16 = ((x28 >>> 32).truncate 32).truncate 16 := by ext i hi; simp
    rw [ht, hx28_hi]; dsimp only [x11]; ext i hi; simp
  have h3 : (x28 >>> 48).truncate 8 = (w >>> 56).truncate 8 := by
    have ht : (x28 >>> 48).truncate 8 = (((x28 >>> 32).truncate 32) >>> 16).truncate 8 := by
      ext i hi; simp [← Nat.add_assoc, show 16 + i < 32 by omega]
    rw [ht, hx28_hi]; dsimp only [x11]; ext i hi
    simp [show ¬(16 + i < 16) by omega, show 16 + i < 32 by omega]; omega
  rw [h0, h1, h2, h3, List.append_assoc, leBytes64_split_1_4_2_1 w]

theorem split_ptsToU64_1_4_2_1 (addr w : BitVec 64) :
    ptsToU64 addr .full w =
      (ptsToU8 addr .full (w.truncate 8) ∗
        ptsTo (addr + 1#64) .full (leBytes32 ((w >>> 8).truncate 32)) ∗
        ptsTo (addr + 5#64) .full (leBytes16 ((w >>> 40).truncate 16)) ∗
        ptsToU8 (addr + 7#64) .full ((w >>> 56).truncate 8)) := by
  unfold ptsToU64
  rw [leBytes64_split_1_4_2_1 w, ptsTo_append (by simp), show ([w.truncate 8]).length = 1 from rfl,
    ptsTo_append (by simp), show (leBytes32 ((w >>> 8).truncate 32)).length = 4 from rfl,
    ptsTo_append (by simp), show (leBytes16 ((w >>> 40).truncate 16)).length = 2 from rfl]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl

theorem merge_copy_rest88 (dst : BitVec 64) (r : List (BitVec 8)) (hr : r.length = 88) :
    (ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE (readSlice r 0 16) 0)) ∗
      ptsToU64 (dst + 0x20#64) .full (word64OfBytesLE (readSlice r 16 8) 0) ∗
      ptsTo (dst + 0x28#64) .full (leBytes128 (word128OfBytesLE (readSlice r 24 16) 0)) ∗
      ptsToU64 (dst + 0x38#64) .full (word64OfBytesLE (readSlice r 40 8) 0) ∗
      ptsTo (dst + 0x40#64) .full (leBytes128 (word128OfBytesLE (readSlice r 48 16) 0)) ∗
      ptsToU64 (dst + 0x50#64) .full (word64OfBytesLE (readSlice r 64 8) 0) ∗
      ptsTo (dst + 0x58#64) .full (leBytes128 (word128OfBytesLE (readSlice r 72 16) 0))) =
      ptsTo (dst + 0x10#64) .full r := by
  change (ptsTo (dst + 0x10#64) .full _ ∗ ptsTo (dst + 0x20#64) .full (leBytes64 _) ∗
    ptsTo (dst + 0x28#64) .full _ ∗ ptsTo (dst + 0x38#64) .full (leBytes64 _) ∗
    ptsTo (dst + 0x40#64) .full _ ∗ ptsTo (dst + 0x50#64) .full (leBytes64 _) ∗
    ptsTo (dst + 0x58#64) .full _) = _
  rw [leBytes128_word128_readSlice16 r 0 (by omega), leBytes64_word64_readSlice8 r 16 (by omega),
    leBytes128_word128_readSlice16 r 24 (by omega), leBytes64_word64_readSlice8 r 40 (by omega),
    leBytes128_word128_readSlice16 r 48 (by omega), leBytes64_word64_readSlice8 r 64 (by omega),
    leBytes128_word128_readSlice16 r 72 (by omega)]
  have m5 := merge_off (base := dst) (o1 := 0x50) (o2 := 0x58) (n1 := 8) (n2 := 16)
    (readSlice r 64 8) (readSlice r 72 16) (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [m5, readSlice_adj_append r 64 8 16 (by omega)]
  have m4 := merge_off (base := dst) (o1 := 0x40) (o2 := 0x50) (n1 := 16) (n2 := 24)
    (readSlice r 48 16) (readSlice r 64 24) (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [m4, readSlice_adj_append r 48 16 24 (by omega)]
  have m3 := merge_off (base := dst) (o1 := 0x38) (o2 := 0x40) (n1 := 8) (n2 := 40)
    (readSlice r 40 8) (readSlice r 48 40) (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [m3, readSlice_adj_append r 40 8 40 (by omega)]
  have m2 := merge_off (base := dst) (o1 := 0x28) (o2 := 0x38) (n1 := 16) (n2 := 48)
    (readSlice r 24 16) (readSlice r 40 48) (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [m2, readSlice_adj_append r 24 16 48 (by omega)]
  have m1 := merge_off (base := dst) (o1 := 0x20) (o2 := 0x28) (n1 := 8) (n2 := 64)
    (readSlice r 16 8) (readSlice r 24 64) (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [m1, readSlice_adj_append r 16 8 64 (by omega)]
  have m0 := merge_off (base := dst) (o1 := 0x10) (o2 := 0x20) (n1 := 16) (n2 := 72)
    (readSlice r 0 16) (readSlice r 16 72) (readSlice_length (by omega)) (readSlice_length (by omega))
  have h0 : readSlice r 0 16 ++ readSlice r 16 72 = r := by
    rw [readSlice_adj_append r 0 16 72 (by omega)]; unfold readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [m0, h0]

section Arm4Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

structure UcParts (m : MallocngIface onExit pl) (uc : EkSentCt1Received (spqrAuthApi F)) where
  capOrk  : Nat
  bufOrk  : BitVec 64
  capOmk  : Nat
  bufOmk  : BitVec 64
  capDk   : Nat
  bufDk   : BitVec 64
  capCt1  : Nat
  bufCt1  : BitVec 64
  ork_le  : uc.auth.rootKey.length ≤ capOrk
  ork63   : capOrk < 2 ^ 63
  ork_ne  : bufOrk ≠ 0#64
  ork_bnd : bufOrk.toNat + capOrk ≤ 2 ^ 64
  omk_le  : uc.auth.macKey.length ≤ capOmk
  omk63   : capOmk < 2 ^ 63
  omk_ne  : bufOmk ≠ 0#64
  omk_bnd : bufOmk.toNat + capOmk ≤ 2 ^ 64
  dk_le   : uc.dk.length ≤ capDk
  dk63    : capDk < 2 ^ 63
  dk_ne   : bufDk ≠ 0#64
  dk_bnd  : bufDk.toNat + capDk ≤ 2 ^ 64
  ct_le   : uc.ct1.length ≤ capCt1
  ct63    : capCt1 < 2 ^ 63
  ct_ne   : bufCt1 ≠ 0#64
  ct_bnd  : bufCt1.toNat + capCt1 ≤ 2 ^ 64

@[expose] def UcParts.liveHeaps {uc : EkSentCt1Received (spqrAuthApi F)} (up : UcParts m uc) : SepProp :=
  (if up.capOrk = 0 then emp else ptsTo up.bufOrk .full uc.auth.rootKey ∗
    ptsToUninit (up.bufOrk + BitVec.ofNat 64 uc.auth.rootKey.length) (up.capOrk - uc.auth.rootKey.length) ∗
    m.Block up.bufOrk up.capOrk) ∗
  (if up.capOmk = 0 then emp else ptsTo up.bufOmk .full uc.auth.macKey ∗
    ptsToUninit (up.bufOmk + BitVec.ofNat 64 uc.auth.macKey.length) (up.capOmk - uc.auth.macKey.length) ∗
    m.Block up.bufOmk up.capOmk) ∗
  (if up.capDk = 0 then emp else ptsTo up.bufDk .full uc.dk ∗
    ptsToUninit (up.bufDk + BitVec.ofNat 64 uc.dk.length) (up.capDk - uc.dk.length) ∗ m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsTo up.bufCt1 .full uc.ct1 ∗
    ptsToUninit (up.bufCt1 + BitVec.ofNat 64 uc.ct1.length) (up.capCt1 - uc.ct1.length) ∗ m.Block up.bufCt1 up.capCt1)

@[expose] def UcParts.dropHeaps {uc : EkSentCt1Received (spqrAuthApi F)} (up : UcParts m uc) : SepProp :=
  (if up.capOrk = 0 then emp else ptsToUninit up.bufOrk up.capOrk ∗ m.Block up.bufOrk up.capOrk) ∗
  (if up.capOmk = 0 then emp else ptsToUninit up.bufOmk up.capOmk ∗ m.Block up.bufOmk up.capOmk) ∗
  (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)

theorem UcParts.reclaimHeaps {uc : EkSentCt1Received (spqrAuthApi F)} (up : UcParts m uc) :
    up.liveHeaps ⊢ |==> up.dropHeaps := by
  have := up.ork63; have := up.omk63; have := up.dk63; have := up.ct63
  exact bupd_seq (reclaim_ite_buf m up.bufOrk uc.auth.rootKey up.capOrk up.ork_le (by omega))
    (bupd_seq (reclaim_ite_buf m up.bufOmk uc.auth.macKey up.capOmk up.omk_le (by omega))
      (bupd_seq (reclaim_ite_buf m up.bufDk uc.dk up.capDk up.dk_le (by omega))
        (reclaim_ite_buf m up.bufCt1 uc.ct1 up.capCt1 up.ct_le (by omega))))

omit [SepPersistent ctx] in
theorem open_reloc_ucPB_in {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (src : BitVec 64) (u : V1State.Unchunked.EkSentCt1Received)
    (hperm : P ⊢ UnchunkedEkSentCt1ReceivedPBOwn m.Block src .full u ∗ R)
    (hk : ∀ (capDk : Nat) (bufDk : BitVec 64) (rest88 : List (BitVec 8)) (H : SepProp),
      capDk < 2 ^ 63 → rest88.length = 88 →
      (∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
        (ptsToU64 dst .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 (dst + 8#64) .full bufDk ∗
          ptsTo (dst + 0x10#64) .full rest88 ∗ H) ⊢ UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ (ptsToU64 src .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (src + 8#64) .full bufDk ∗ ptsTo (src + 0x10#64) .full rest88 ∗ H) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold UnchunkedEkSentCt1ReceivedPBOwn
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun _ => ?_
  refine open_byteVec_in m src u.dk (by sep_frame; exact Entails.rfl) fun capDk bufDk _ hdk_le hdk63 hdk_ne hdk_bnd => ?_
  refine open_byteVec_in m (src + 0x18#64) u.ct1 (by sep_frame; exact Entails.rfl)
    fun capCt1 bufCt1 _ hct_le hct63 hct_ne hct_bnd => ?_
  cases hauth : u.auth with
  | none =>
    refine open_optProtoAuth_none_in m.Block (src + 0x30#64) (by sep_frame; exact Entails.rfl) fun tail40 _ htail40 => ?_
    set rest88 := leBytes64 (BitVec.ofNat 64 u.dk.length) ++ leBytes64 (BitVec.ofNat 64 capCt1) ++
      leBytes64 bufCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++ leBytes64 vecNoneNicheWord ++ tail40 ++ leBytes64 u.epoch
    have hr_pts : ∀ p : BitVec 64, ptsTo (p + 0x10#64) .full rest88 =
        (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.dk.length) ∗
          ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗ ptsToU64 ((p + 0x18#64) + 8#64) .full bufCt1 ∗
          ptsToU64 ((p + 0x18#64) + 16#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
          ptsToU64 (p + 0x30#64) .full vecNoneNicheWord ∗ ptsTo ((p + 0x30#64) + 8#64) .full tail40 ∗
          ptsToU64 (p + 0x60#64) .full u.epoch) := fun p => by
      dsimp only [rest88]; simp only [List.append_assoc]
      rw [ptsTo_append (by simp [htail40]), leBytes64_length, ptsTo_append (by simp [htail40]), leBytes64_length,
        ptsTo_append (by simp [htail40]), leBytes64_length, ptsTo_append (by simp [htail40]), leBytes64_length,
        ptsTo_append (by simp [htail40]), leBytes64_length, ptsTo_append (by simp [htail40]), htail40]
      simp only [BitVec.add_assoc]; rfl
    refine jump_join (hk capDk bufDk rest88
      ((if capDk = 0 then emp else ptsTo bufDk .full u.dk ∗
          ptsToUninit (bufDk + BitVec.ofNat 64 u.dk.length) (capDk - u.dk.length) ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsTo bufCt1 .full u.ct1 ∗
          ptsToUninit (bufCt1 + BitVec.ofNat 64 u.ct1.length) (capCt1 - u.ct1.length) ∗ m.Block bufCt1 capCt1))
      hdk63 (by simp [rest88, htail40]) fun dst hdst => ?_) (by rw [hr_pts src]; sep_perm)
    rw [hr_pts dst]; unfold UnchunkedEkSentCt1ReceivedPBOwn; simp only [hauth, OptProtoAuthenticatorOwn]
    refine pure_sepConj_intro_left hdst ?_
    sep_rw [pack_byteVec_hdr m dst u.dk capDk bufDk (by omega) hdk_le hdk63 hdk_ne hdk_bnd]
    sep_rw [pack_byteVec_hdr m (dst + 0x18#64) u.ct1 capCt1 bufCt1 (add_ofNat_bound hdst (by decide)) hct_le hct63 hct_ne hct_bnd]
    have hp_au : (ptsToU64 (dst + 0x30#64) .full vecNoneNicheWord ∗ ptsTo ((dst + 0x30#64) + 8#64) .full tail40) ⊢
        ∃ₛ t : List (BitVec 8), ⌜(dst + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧ t.length = 40⌝ ∗
          ptsToU64 (dst + 0x30#64) .full vecNoneNicheWord ∗ ptsTo ((dst + 0x30#64) + 8#64) .full t := by
      refine Entails.trans ?_ (sepExists_intro _ tail40)
      exact pure_sepConj_intro_left ⟨add_ofNat_bound hdst (by decide), htail40⟩ Entails.rfl
    sep_rw [hp_au]; sep_perm
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine open_protoAuth_in m.Block (src + 0x30#64) a (by sep_frame; exact Entails.rfl) fun _ => ?_
    refine open_byteVec_in m (src + 0x30#64) a.rootKey (by sep_frame; exact Entails.rfl)
      fun capRk bufRk _ hrk_le hrk63 hrk_ne hrk_bnd => ?_
    refine open_byteVec_in m ((src + 0x30#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
      fun capMk bufMk _ hmk_le hmk63 hmk_ne hmk_bnd => ?_
    set rest88 := leBytes64 (BitVec.ofNat 64 u.dk.length) ++ leBytes64 (BitVec.ofNat 64 capCt1) ++
      leBytes64 bufCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++
      leBytes64 (BitVec.ofNat 64 capRk) ++ leBytes64 bufRk ++ leBytes64 (BitVec.ofNat 64 a.rootKey.length) ++
      leBytes64 (BitVec.ofNat 64 capMk) ++ leBytes64 bufMk ++ leBytes64 (BitVec.ofNat 64 a.macKey.length) ++ leBytes64 u.epoch
    have hr_pts : ∀ p : BitVec 64, ptsTo (p + 0x10#64) .full rest88 =
        (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.dk.length) ∗
          ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗ ptsToU64 ((p + 0x18#64) + 8#64) .full bufCt1 ∗
          ptsToU64 ((p + 0x18#64) + 16#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
          ptsToU64 (p + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗ ptsToU64 ((p + 0x30#64) + 8#64) .full bufRk ∗
          ptsToU64 ((p + 0x30#64) + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 ((p + 0x30#64) + 24#64) .full (BitVec.ofNat 64 capMk) ∗
          ptsToU64 (((p + 0x30#64) + 24#64) + 8#64) .full bufMk ∗
          ptsToU64 (((p + 0x30#64) + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          ptsToU64 (p + 0x60#64) .full u.epoch) := fun p => by
      dsimp only [rest88]; simp only [List.append_assoc]
      iterate 10 rw [ptsTo_append (by simp), leBytes64_length]
      simp only [BitVec.add_assoc]; rfl
    refine jump_join (hk capDk bufDk rest88
      ((if capDk = 0 then emp else ptsTo bufDk .full u.dk ∗
          ptsToUninit (bufDk + BitVec.ofNat 64 u.dk.length) (capDk - u.dk.length) ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsTo bufCt1 .full u.ct1 ∗
          ptsToUninit (bufCt1 + BitVec.ofNat 64 u.ct1.length) (capCt1 - u.ct1.length) ∗ m.Block bufCt1 capCt1) ∗
        (if capRk = 0 then emp else ptsTo bufRk .full a.rootKey ∗
          ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block bufRk capRk) ∗
        (if capMk = 0 then emp else ptsTo bufMk .full a.macKey ∗
          ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block bufMk capMk))
      hdk63 (by simp [rest88]) fun dst hdst => ?_) (by rw [hr_pts src]; sep_perm)
    rw [hr_pts dst]; unfold UnchunkedEkSentCt1ReceivedPBOwn; simp only [hauth, OptProtoAuthenticatorOwn, Defs.ProtoAuthenticatorOwn]
    refine pure_sepConj_intro_left hdst ?_
    have hd48 : (dst + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hdst (by decide)
    sep_rw [pack_byteVec_hdr m dst u.dk capDk bufDk (by omega) hdk_le hdk63 hdk_ne hdk_bnd]
    sep_rw [pack_byteVec_hdr m (dst + 0x18#64) u.ct1 capCt1 bufCt1 (add_ofNat_bound hdst (by decide)) hct_le hct63 hct_ne hct_bnd]
    sep_rw [pack_byteVec_hdr m (dst + 0x30#64) a.rootKey capRk bufRk (by omega) hrk_le hrk63 hrk_ne hrk_bnd]
    sep_rw [pack_byteVec_hdr m ((dst + 0x30#64) + 24#64) a.macKey capMk bufMk (add_ofNat_bound hd48 (by decide)) hmk_le hmk63 hmk_ne hmk_bnd]
    refine Entails.trans (show _ ⊢ SpqrByteVecOwn m.Block dst .full u.dk ∗ SpqrByteVecOwn m.Block (dst + 0x18#64) .full u.ct1 ∗
      (SpqrByteVecOwn m.Block (dst + 0x30#64) .full a.rootKey ∗ SpqrByteVecOwn m.Block ((dst + 0x30#64) + 24#64) .full a.macKey) ∗
      ptsToU64 (dst + 0x60#64) .full u.epoch by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hd48 Entails.rfl)))

/-! ## 3. Error Exits & Nested-`Vec` Drop Paths (`0x10dc..0x1134`, `0x1a98`, `0x2048`) -/

theorem exec_err_1130 (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1130#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ SpqrErrWitness rb.x26 rb.x22 rb.x24 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  sym_steps to 0x20bc
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc]
  refine jump_join (exec_err_20bc m rb0 _ pbPtr sretPtr rb.x22 rb.x24 pb err physAvail slotsAvail
    physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa) (by sep_perm)
  exact csStatesFrame_step hcsF _

theorem exec_err_2048 (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2048#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1130
  refine jump_join (exec_err_1130 m rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail
    physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa) ?_
  · exact csStatesFrame_step hcsF _
  · sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [spqrErrWitness_stateDecode rb.x22 rb.x24]; sep_perm

theorem exec_drop_ct1_1a98 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufCt1 : BitVec 64) (capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN) (hct_ne : bufCt1 ≠ 0#64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx10 : rb.x10 = BitVec.ofNat 64 capCt1) (hx11 : rb.x11 = bufCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1a98#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hven := hpl.ven_states_from_pb 0x1aa4 (by decide)
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x10 := BitVec.ofNat 64 capCt1, x11 := bufCt1 } := by
    cases rb; subst hsp hx19 hx10 hx11; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1aa4; sym_call (dealloc_no_refund_ok deps bufCt1 capCt1 pa sa)
  have hcs_d := ‹CalleeSavedPreserved _ _›; sym_steps to 0x1130
  refine jump_join (exec_err_1130 m rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail
    physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa) ?_
  · exact csStatesFrame_step (csStatesFrame_after_call hcsF hcs_d) _
  · sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [spqrErrWitness_stateDecode rb.x22 rb.x24]; sep_perm

private theorem exec_drop_pts_body_1100 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hven : pl.veneerAt statesFromPbAtom.id 0x1110 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (_hcur_al : curPtr.toNat % 8 = 0) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx20 : rb.x20 = BitVec.ofNat 64 (v :: vs).length) (hx21 : rb.x21 = curPtr + 8#64)
    (h10f4 : ∀ rb1 : MachineRegs, CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = rb.x19 → rb1.x20 = BitVec.ofNat 64 (v :: vs).length → rb1.x21 = curPtr + 8#64 →
      rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x26 = rb.x26 → rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x10f4#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit curPtr 24 ∗
          SpqrByteVecSliceOwn m.Block (curPtr + 24#64) .full vs ∗ m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1100#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  refine reaches_bupd_in (byteVecSlice_cons_to_dropSlot m curPtr v vs) (by sep_frame; exact Entails.rfl) ?_
  refine open_dropVecSlot_in m curPtr (by sep_frame; exact Entails.rfl) fun ic ibuf ilen hcur24 hic63 hibuf_ne _ => ?_
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x20 := BitVec.ofNat 64 (v :: vs).length, x21 := curPtr + 8#64 } := by
    cases rb; subst hsp hx20 hx21; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1104; sym_branch hbr_ic
  · have hic0 := cbz_zero_of_lt hic63 hbr_ic; subst hic0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_vec_hdr24 curPtr 0#64 ibuf ilen hcur24) (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h10f4 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hic_ne := cbz_ne_zero hbr_ic; simp only [hic_ne, ↓reduceIte]; sym_steps to 0x1110
    sym_call (dealloc_no_refund_ok deps ibuf ic pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›; sym_steps to 0x10f4
    refine reaches_bupd_in (forget_vec_hdr24 curPtr (BitVec.ofNat 64 ic) ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h10f4 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_after_call hcsF hcs_d

private theorem exec_drop_pts_loop_1100 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hven : pl.veneerAt statesFromPbAtom.id 0x1110 = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (hcur_al : curPtr.toNat % 8 = 0) (hcur_bnd : curPtr.toNat + (v :: vs).length * 24 ≤ 2 ^ 64)
    (hlen24 : (v :: vs).length * 24 < 2 ^ 63) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx20 : rb.x20 = BitVec.ofNat 64 (v :: vs).length) (hx21 : rb.x21 = curPtr + 8#64)
    (hk : ∀ rbEnd : MachineRegs, CsStatesFrame rb0 rbEnd → rbEnd.sp = rb0.sp - 0x980#64 →
      rbEnd.x19 = rb.x19 → rbEnd.x22 = rb.x22 → rbEnd.x23 = rb.x23 → rbEnd.x24 = rb.x24 →
      rbEnd.x26 = rb.x26 → rbEnd.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1118#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr ((v :: vs).length * 24) ∗ m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1100#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  induction vs generalizing v curPtr rb R_loop with
  | nil =>
    refine exec_drop_pts_body_1100 deps rb0 subSN pa sa hcode hven hsp0_16 hsub v [] curPtr rb R_loop
      hcur_al hcsF hsp hx20 hx21 fun rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx26_1 hx27_1 => ?_
    have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x980#64, x20 := 1#64, x21 := curPtr + 8#64 } := by
      change rb1.x20 = 1#64 at hx20_1; cases rb1; subst hsp1 hx20_1 hx21_1; rfl
    conv in regsOwn _ => rw [hrb1]
    sym_steps to 0x10fc; sym_branch _hbr_eq
    dsimp only [SpqrByteVecSliceOwn]
    refine jump_join (hk _ ?_ rfl hx19_1 hx22_1 hx23_1 hx24_1 hx26_1 hx27_1)
      (by simp only [List.length_singleton, Nat.one_mul, emp_sepConj]; sep_perm)
    exact csStatesFrame_step hcs1 _
  | cons v2 vs2 ih =>
    have hlen_c : (v :: v2 :: vs2).length = (v2 :: vs2).length + 1 := rfl
    have hc2 : (v2 :: vs2).length = vs2.length + 1 := rfl
    refine exec_drop_pts_body_1100 deps rb0 subSN pa sa hcode hven hsp0_16 hsub v (v2 :: vs2) curPtr rb R_loop
      hcur_al hcsF hsp hx20 hx21 fun rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx26_1 hx27_1 => ?_
    have hrb1 : rb1 =
        { rb1 with sp := rb0.sp - 0x980#64, x20 := BitVec.ofNat 64 ((v2 :: vs2).length + 1), x21 := curPtr + 8#64 } := by
      cases rb1; rw [hlen_c] at hx20_1; subst hsp1 hx20_1 hx21_1; rfl
    conv in regsOwn _ => rw [hrb1]
    have hsub1 : BitVec.ofNat 64 ((v2 :: vs2).length + 1) - 1#64 = BitVec.ofNat 64 (v2 :: vs2).length := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
    sym_steps to 0x10fc; rw [hlen_c] at hlen24 hcur_bnd; sym_branch hbr_eq
    · exfalso; rw [hc2] at hlen24
      have := (ofNat64_eq_iff_of_lt (by omega) (by decide)).mp (beq_iff_eq.mp hbr_eq); omega
    · have hnext_al : (curPtr + 24#64).toNat % 8 = 0 := by
        rw [BitVec.toNat_add_of_lt (by rw [hc2] at hcur_bnd; change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change (curPtr.toNat + 24) % 8 = 0; omega
      have hnext_bnd : (curPtr + 24#64).toNat + (v2 :: vs2).length * 24 ≤ 2 ^ 64 := by
        rw [hc2] at hcur_bnd ⊢; rw [BitVec.toNat_add_of_lt (by change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change curPtr.toNat + 24 + (vs2.length + 1) * 24 ≤ 2 ^ 64; omega
      have hx21_next : curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 := by bv_omega
      refine jump_join (ih v2 (curPtr + 24#64) _ (ptsToUninit curPtr 24 ∗ R_loop) hnext_al hnext_bnd (by omega) ?_
        rfl hsub1 hx21_next fun rbEnd hcsE hspE hx19E hx22E hx23E hx24E hx26E hx27E => ?_) (by sep_perm)
      · exact csStatesFrame_step hcs1 _
      · have hm24 : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) ((v2 :: vs2).length * 24)) =
            ptsToUninit curPtr ((v :: v2 :: vs2).length * 24) := by
          rw [← ptsToUninit_add (by rw [hc2] at hlen24 ⊢; omega)]; congr 1; rw [hc2, hlen_c]; omega
        refine reaches_rw_in (Entails.of_eq hm24) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (hk rbEnd hcsE hspE (hx19E.trans hx19_1) (hx22E.trans hx22_1)
          (hx23E.trans hx23_1) (hx24E.trans hx24_1) (hx26E.trans hx26_1) (hx27E.trans hx27_1)) (by sep_perm)

theorem exec_drop_pts_10e8 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufPtr : BitVec 64)
    (cap : Nat) (vecs : List (List (BitVec 8))) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN) (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hle : vecs.length ≤ cap) (hcap24 : cap * 24 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0) (hbuf_bnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 vecs.length) (hx23 : rb.x23 = bufPtr) (hx27 : rb.x27 = BitVec.ofNat 64 cap)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x10e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ SpqrErrWitness rb.x26 rb.x22 rb.x24 err ∗
        (if cap = 0 then emp else SpqrByteVecSliceOwn m.Block bufPtr .full vecs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
          m.Block bufPtr (cap * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hven10 := hpl.ven_states_from_pb 0x1110 (by decide)
  have _hven2c := hpl.ven_states_from_pb 0x112c (by decide)
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  set F_err := ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
    ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
    SpqrErrWitness rb.x26 rb.x22 rb.x24 err ∗ ptsToUninit pbPtr 0xe0
  suffices h1118 : ∀ rbM : MachineRegs, CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x19 = sretPtr → rbM.x22 = rb.x22 → rbM.x23 = bufPtr → rbM.x24 = rb.x24 →
      rbM.x26 = rb.x26 → rbM.x27 = BitVec.ofNat 64 cap →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1118#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ m.Block bufPtr (cap * 24)) ∗ F_err ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) by
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 vecs.length,
          x23 := bufPtr, x27 := BitVec.ofNat 64 cap } := by
      cases rb; subst hsp hx19 hx20 hx23 hx27; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x10e8; sym_branch hbr_len
    · have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero (cbz_zero_of_lt (by omega) hbr_len)
      subst hvnil; simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
      by_cases hc0 : cap = 0
      · subst hc0; refine jump_join (h1118 _ ?_ rfl rfl rfl rfl rfl rfl rfl) (by simp only [↓reduceIte]; dsimp only [F_err]; sep_perm)
        exact csStatesFrame_step hcsF _
      · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, emp_sepConj]
        refine jump_join (h1118 _ ?_ rfl rfl rfl rfl rfl rfl rfl) (by simp only [hc0, ↓reduceIte]; dsimp only [F_err]; sep_perm)
        exact csStatesFrame_step hcsF _
    · have hv_ne := cbz_ne_zero hbr_len; have hc_ne : cap ≠ 0 := by omega
      cases vecs with
      | nil => exact absurd rfl hv_ne
      | cons v vs =>
        simp only [hc_ne, ↓reduceIte]; sym_steps to 0x1100
        refine jump_join (exec_drop_pts_loop_1100 deps rb0 subSN pa sa hcode hven10 hsp0 hsp980 hsub v vs bufPtr _
          (ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: vs).length * 24)) ((cap - (v :: vs).length) * 24) ∗
            m.Block bufPtr (cap * 24) ∗ F_err) hbuf_al (by omega) (by omega) ?_ rfl rfl rfl
          fun rbEnd hcsE hspE hx19E hx22E hx23E hx24E hx26E hx27E => ?_) (by dsimp only [F_err]; sep_perm)
        · exact csStatesFrame_step hcsF _
        · have hm_all : (ptsToUninit bufPtr ((v :: vs).length * 24) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: vs).length * 24)) ((cap - (v :: vs).length) * 24)) =
              ptsToUninit bufPtr (cap * 24) := by
            rw [← ptsToUninit_add (by omega)]; congr 1; have : (v :: vs).length ≤ cap := hle; omega
          refine reaches_rw_in (Entails.of_eq hm_all) (by sep_frame; exact Entails.rfl) ?_
          exact jump_join (h1118 rbEnd hcsE hspE hx19E hx22E hx23E hx24E hx26E hx27E)
            (by simp only [hc_ne, ↓reduceIte]; sep_perm)
  intro rbM hcsM hspM hx19M hx22M hx23M hx24M hx26M hx27M
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := rb.x22, x23 := bufPtr,
        x24 := rb.x24, x26 := rb.x26, x27 := BitVec.ofNat 64 cap } := by
    cases rbM; dsimp only at *; subst hspM hx19M hx22M hx23M hx24M hx26M hx27M; rfl
  conv in regsOwn _ => rw [hrbM]
  sym_steps to 0x1118; sym_branch hbr_cap
  · have hc0 := cbz_zero_of_lt (by omega) hbr_cap; subst hc0; simp only [↓reduceIte, emp_sepConj]; dsimp only [F_err]
    refine jump_join (exec_err_1130 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsM _
  · have hc_ne := cbz_ne_zero hbr_cap; simp only [hc_ne, ↓reduceIte]; sym_steps to 0x112c
    rw [mul24_shift_eq hcap24]; sym_call (dealloc_no_refund_ok deps bufPtr (cap * 24) pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›; dsimp only [F_err]
    refine jump_join (exec_err_1130 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_after_call hcsM hcs_d

@[expose] def OptDecState (m : MallocngIface onExit pl) (opt : Option PolynomialDecoder)
    (x27 w918 x20 wd8 x25 : BitVec 64) : SepProp :=
  match opt with
  | none => ⌜x27 = vecNoneNicheWord⌝
  | some d =>
    let dpb := pbToProtoPolyDecoder d
    ∃ₛ cap0 : Nat, ∃ₛ pad7 : List (BitVec 8),
      ⌜dpb.ptsNeeded.toNat = (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) / 2 ∧
        dpb.pts.length ≤ cap0 ∧ cap0 * 24 < 2 ^ 63 ∧ w918 ≠ 0#64 ∧ w918.toNat % 8 = 0 ∧
        w918.toNat + cap0 * 24 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧
        x27 = BitVec.ofNat 64 cap0 ∧ x20 = BitVec.ofNat 64 dpb.pts.length ∧
        leBytes64 wd8 = leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ∧
        leBytes64 x25 = [if dpb.isComplete then 1#8 else 0#8] ++ pad7⌝ ∗
      (if cap0 = 0 then emp
       else SpqrByteVecSliceOwn m.Block w918 .full dpb.pts ∗
         ptsToUninit (w918 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗
         m.Block w918 (cap0 * 24))

theorem exec_drop_optDec_10dc (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w918 : BitVec 64)
    (opt : Option PolynomialDecoder) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN) (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x10dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗ ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full w918 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ SpqrErrWitness rb.x26 rb.x22 rb.x24 err ∗
        OptDecState m opt rb.x27 w918 rb.x20 (rb.simd.v8.truncate 64) rb.x25 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  cases opt with
  | none =>
    dsimp only [OptDecState]
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun hx27 => ?_
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x27 := vecNoneNicheWord,
          x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
      cases rb; subst hsp hx19 hx27 hx29; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x10e4; sym_branch _hbr
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (exec_err_1130 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsF _
  | some d =>
    dsimp only [OptDecState]
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.exists_left fun _pad7 => ?_
    refine Reaches.exists_left fun ⟨_, hle0, hc0_24, hw_ne, hw_al, hw_bnd, _, hx27, hx20, _, _⟩ => ?_
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 (pbToProtoPolyDecoder d).pts.length,
          x27 := BitVec.ofNat 64 cap0, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
      cases rb; subst hsp hx19 hx20 hx27 hx29; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x10e4; sym_branch hbr
    · exfalso; exact ofNat64_ne_nicheMinus1 (by omega) ((cmn_minus1_beq_iff _).mp hbr)
    · refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
      refine jump_join (exec_drop_pts_10e8 deps rb0 _ pbPtr sretPtr w918 cap0 (pbToProtoPolyDecoder d).pts
        pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub herr
        hle0 hc0_24 hw_ne hw_al hw_bnd ?_ rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
      exact csStatesFrame_step hcsF _

end Arm4Helpers

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a
