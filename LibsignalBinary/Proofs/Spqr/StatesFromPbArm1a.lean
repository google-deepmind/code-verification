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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 1 Part A: Sub-Atoms, Pure Helpers, & Error Exits (`StatesFromPbArm1a`)

Proves reloc-free sub-atom slices, byte/bit reassembly lemmas, `OptPolyEncoderPBOwn` and
`OptProtoAuthenticatorOwn` relocation, and pre-auth error exits (`0x16bc`, `0x10b8`, `0x10b4`,
`0x0f30`, `0x0ef8`) for jump-table Arm `1` (`keysSampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder V1State
  States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoAuthenticatorOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  PolynomialEncoderPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok leBytes64_length ptsTo_leBytes64_pair add_ofNat_bound ofNat64_ne_nicheMinus1
  unpack_byteVec_front)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 forget_optNiche_none
  reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  spqrErrWitness_of_tag_stateDecode csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32
  ProtoPolyEncHeap unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8 readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds ClonedVecBuf
  materialize_u64_in exec_err_20bc)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt flatMap_leBytes32_len
  statesCodeAtomLoaded_subslice)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Reloc-Free Sub-Atom Slice (`0x0434..0x04f4`) -/

@[expose] def sub0434Words : List (BitVec 32) :=
  [0x3cc68380#32, 0x3cc78381#32, 0x3cc88382#32, 0x3cc18383#32, 0x3d817be0#32, 0x3cc98380#32, 0x3d817fe1#32,
   0x3cc08381#32, 0x3d8187e0#32, 0x3cc28380#32, 0x3d8163e1#32, 0x3cc48381#32, 0xf942c3f4#32, 0x3d8183e2#32,
   0x3cc38382#32, 0x3d816be0#32, 0x3cc58380#32, 0xb100069f#32, 0x3d816fe2#32, 0x3d8173e1#32, 0x3d8177e0#32,
   0x3d8167e3#32, 0x54005d80#32, 0xf942d7e8#32, 0xf942d3e9#32, 0xf942dbf9#32, 0xf942dffb#32, 0xf942e7f7#32,
   0xf942ebf8#32, 0xf125811f#32, 0xf942cff5#32, 0xf942c7f6#32, 0xf9006fe8#32, 0xf90077e9#32, 0xf9007ff4#32,
   0x540051c1#32, 0xf942cbe8#32, 0xf112011f#32, 0x54005161#32, 0xb100073f#32, 0x540052e0#32, 0xf942efe8#32,
   0xf942e3f4#32, 0xf90073f6#32, 0xf81f83a8#32, 0xf942f3e8#32, 0xf9003fe8#32, 0xb400e094#32]
@[expose] def sub0434Atom : CodeAtom :=
  { id := { unit := "_spqr_sub0434", idx := 0 }, align := 4,
    bytes := sub0434Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub0434 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub0434Atom (shiftStatesAt pl 0x434#64) :=
  statesCodeAtomLoaded_subslice (off := 0x434) (nw := 48) (by omega) rfl rfl
    (flatMap_leBytes32_len sub0434Words) (by decide) (by omega) (by decide)

/-! ## 2. Pure Byte/Bit Reassembly & Unpacked `OptPolyEncoderPBOwn` / `OptProtoAuthenticatorOwn` -/

theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem polyEncTag64_ne_two (enc : PolyEncoder) : (polyEncTag64 enc != 2#64) = true := by
  unfold polyEncTag64; cases enc.s <;> rfl

theorem polyEncTag64_trunc32 (enc : PolyEncoder) :
    (polyEncTag64 enc).truncate 32 = polyEncTag32 enc := by
  unfold polyEncTag64 polyEncTag32; cases enc.s <;> rfl

theorem ws_split_at7 (wA b7 wB : List (BitVec 8))
    (hwA : wA.length = 8) (hb7 : b7.length = 7) (hwB : wB.length = 8) :
    writeSlice wA 7 (readSlice wB 0 1) ++ writeSlice b7 0 (readSlice wB 1 7) = wA.take 7 ++ wB := by
  have hr1 : (readSlice wB 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice wB 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice wA 7 (readSlice wB 0 1) = wA.take 7 ++ readSlice wB 0 1 := by
    unfold writeSlice; rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice wB 1 7) = readSlice wB 1 7 := by
    unfold writeSlice; rw [List.take_zero, List.nil_append, Nat.zero_add, hr7,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hread : readSlice wB 0 1 ++ readSlice wB 1 7 = wB := by
    rw [readSlice_adj_append wB 0 1 7 (by omega)]
    unfold readSlice; rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, List.append_assoc, hread]

theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

theorem leBytes32_zext32_getD0 (b : BitVec 8) :
    (leBytes32 (b.zeroExtend 32)).getD 0 0#8 = b := by
  have htr : (b.zeroExtend 32).extractLsb' 0 8 = b := by
    ext i hi; have h32 : i < 32 := by omega
    simp [BitVec.zeroExtend, hi, h32]
  dsimp only [leBytes32, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, htr]

theorem bfi_zero_trunc8 (w : BitVec 64) :
    (0#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      (w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8).truncate 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, hi]

theorem bfi_lsr8_reassemble (w : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&&
        ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      ((w >>> 8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8) = w := by
  rw [show ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) =
        BitVec.zeroExtend 64 (BitVec.allOnes 8) by decide,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) =
        BitVec.zeroExtend 64 (BitVec.allOnes 56) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    simp [h8, h32]
  · have hsub56 : i - 8 < 56 := by omega
    have hsub64 : i - 8 < 64 := by omega
    have ladd : 8 + (i - 8) = i := by omega
    simp [h8, hsub56, hsub64, ladd]

theorem src48_slices_eq (src48 : List (BitVec 8)) (h : src48.length = 48) :
    [(readSlice src48 0 1).getD 0 0#8] ++ ((readSlice src48 1 16).take 15 ++ readSlice src48 16 8) ++
      readSlice src48 24 16 ++ readSlice src48 40 8 = src48 := by
  have ht15 : (readSlice src48 1 16).take 15 = readSlice src48 1 15 := by
    unfold readSlice; simp [List.take_take]
  rw [byte_getD_readSlice1 src48 0 (by omega), ht15,
    readSlice_adj_append src48 1 15 8 (by omega), readSlice_adj_append src48 0 1 23 (by omega),
    readSlice_adj_append src48 0 24 16 (by omega), readSlice_adj_append src48 0 40 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (wEnc0 : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜wEnc0 = vecNoneNicheWord⌝
  | some epb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ wEnc0 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)

theorem unpack_optPolyEncPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ wEnc0 : BitVec 64, ∃ₛ src48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗
        ptsToU64 ptr .full wEnc0 ∗ ptsTo (ptr + 8#64) .full src48 ∗ OptEncHeap block opt wEnc0 src48 := by
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn, OptEncHeap]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨hbnd, htail⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    have hp : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := Carbon.pure_intro rfl
    refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
    sep_rw [← Carbon.sepConj_emp (ptsTo (ptr + 8#64) .full tail)]
    sep_rw [hp]; sep_perm
  | some epb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, OptEncHeap]
    refine Entails.trans (unpack_protoPolyEncoderOwn block ptr (pbToProtoPolyEncoder epb)) ?_
    apply sepExists_elim; intro cap0; apply sepExists_elim; intro mid44; apply sepExists_elim; intro pad4
    apply pure_sepConj_elim_left; intro ⟨hbnd, hc0, hmid, hpad⟩
    have hm : ptsTo (ptr + 8#64) .full (mid44 ++ pad4) =
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) := by
      rw [ptsTo_append (by simp [hmid, hpad]), hmid,
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl]
    have htake : (mid44 ++ pad4).take 44 = mid44 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hmid.symm), List.take_of_length_le (Nat.le_of_eq hmid)]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
    refine Entails.trans ?_ (sepExists_intro _ (mid44 ++ pad4))
    rw [htake, hm]; refine pure_sepConj_intro_left ⟨hbnd, by simp [hmid, hpad]⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
      (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 mid44 by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap0)
    exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem repack_optPolyEnc_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (wEnc0 : BitVec 64) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) :
    (ptsToU64 dst .full wEnc0 ∗ ptsTo (dst + 8#64) .full src48 ∗
      OptEncHeap block (some epb) wEnc0 src48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]; conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hwEnc0⟩; subst hwEnc0
  have hsp : src48 = src48.take 44 ++ src48.drop 44 := (List.take_append_drop 44 src48).symm
  have ht44 : (src48.take 44).length = 44 := by simp [List.length_take, h48]
  have hd4 : (src48.drop 44).length = 4 := by simp [List.length_drop, h48]
  conv in ptsTo (dst + 8#64) .full src48 => rw [hsp]
  rw [ptsTo_append (by simp [ht44, hd4]), ht44,
    show (dst + 8#64) + BitVec.ofNat 64 44 = dst + 0x34#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
    ptsTo (dst + 8#64) .full (src48.take 44) ∗ ptsTo (dst + 0x34#64) .full (src48.drop 44) ∗
    ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44) by sep_perm) ?_
  exact repack_protoPolyEncoderOwn block dst (pbToProtoPolyEncoder epb) cap0
    (src48.take 44) (src48.drop 44) hdst hd4

/-! ## 3. Context Bundles, `OptAuthHeap`, & Pre-Auth Error Exits -/

structure VecProps (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop where
  hle  : bs.length ≤ cap
  hc63 : cap < 2 ^ 63
  hne  : ptr ≠ 0#64
  hbnd : ptr.toNat + cap ≤ 2 ^ 64

abbrev IteBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap

@[expose] def OptAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option ProtoAuthenticator)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some a =>
    ∃ₛ capRk : Nat, ∃ₛ capMk : Nat,
      ⌜VecProps w1 a.rootKey capRk ∧ VecProps w4 a.macKey capMk ∧
        w0 = BitVec.ofNat 64 capRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
        w3 = BitVec.ofNat 64 capMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗
      IteBuf m w1 a.rootKey capRk ∗ IteBuf m w4 a.macKey capMk

private theorem ptsTo_40_to_5u64 (ptr : BitVec 64) (bs : List (BitVec 8))
    (_hbnd : ptr.toNat + 40 ≤ 2 ^ 64) (hlen : bs.length = 40) :
    ptsTo ptr .full bs =
      (ptsToU64 ptr .full (word64OfBytesLE (readSlice bs 0 8) 0) ∗
        ptsToU64 (ptr + 8#64) .full (word64OfBytesLE (readSlice bs 8 8) 0) ∗
        ptsToU64 (ptr + 16#64) .full (word64OfBytesLE (readSlice bs 16 8) 0) ∗
        ptsToU64 (ptr + 24#64) .full (word64OfBytesLE (readSlice bs 24 8) 0) ∗
        ptsToU64 (ptr + 32#64) .full (word64OfBytesLE (readSlice bs 32 8) 0)) := by
  have hbs : bs = readSlice bs 0 8 ++ (readSlice bs 8 8 ++
      (readSlice bs 16 8 ++ (readSlice bs 24 8 ++ readSlice bs 32 8))) := by
    rw [readSlice_adj_append bs 24 8 8 (by omega), readSlice_adj_append bs 16 8 16 (by omega),
      readSlice_adj_append bs 8 8 24 (by omega), readSlice_adj_append bs 0 8 32 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hlen)]
  have hl0 : (readSlice bs 0 8).length = 8 := readSlice_length (by omega)
  have hl8 : (readSlice bs 8 8).length = 8 := readSlice_length (by omega)
  have hl16 : (readSlice bs 16 8).length = 8 := readSlice_length (by omega)
  have hl24 : (readSlice bs 24 8).length = 8 := readSlice_length (by omega)
  have hl32 : (readSlice bs 32 8).length = 8 := readSlice_length (by omega)
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [hl0, hl8, hl16, hl24, hl32]), hl0,
    ptsTo_append (by simp [hl8, hl16, hl24, hl32]), hl8,
    ptsTo_append (by simp [hl16, hl24, hl32]), hl16,
    ptsTo_append (by simp [hl24, hl32]), hl24]
  dsimp only [ptsToU64]
  rw [leBytes64_word64_readSlice8 bs 0 (by omega), leBytes64_word64_readSlice8 bs 8 (by omega),
    leBytes64_word64_readSlice8 bs 16 (by omega), leBytes64_word64_readSlice8 bs 24 (by omega),
    leBytes64_word64_readSlice8 bs 32 (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

theorem open_optProtoAuth_6u64_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {state rest : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ProtoAuthenticator)
    (hsplit : state ⊢ OptProtoAuthenticatorOwn m.Block ptr .full opt ∗ rest)
    (hk : ∀ w0 w1 w2 w3 w4 w5 : BitVec 64,
      Reaches onExit pc
        ((ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
          ptsToU64 (ptr + 16#64) .full w2 ∗ ptsToU64 (ptr + 24#64) .full w3 ∗
          ptsToU64 (ptr + 32#64) .full w4 ∗ ptsToU64 (ptr + 40#64) .full w5 ∗
          OptAuthHeap m opt w0 w1 w2 w3 w4 w5) ∗ rest) post) :
    Reaches onExit pc state post := by
  refine Reaches.mono_pre hsplit ?_
  rcases opt with _ | a
  · dsimp only [OptProtoAuthenticatorOwn, OptAuthHeap]
    simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun tail40 => Reaches.mono_pre
      (show _ ⊢ ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hbnd, h40⟩ => ?_)
    have hp8 : (ptr + 8#64).toNat + 40 ≤ 2 ^ 64 := add_ofNat_bound hbnd (by decide)
    rw [ptsTo_40_to_5u64 (ptr + 8#64) tail40 hp8 h40]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hpure : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := Carbon.pure_intro rfl
    refine Reaches.mono_pre ?_ (hk vecNoneNicheWord
      (word64OfBytesLE (readSlice tail40 0 8) 0)
      (word64OfBytesLE (readSlice tail40 8 8) 0)
      (word64OfBytesLE (readSlice tail40 16 8) 0)
      (word64OfBytesLE (readSlice tail40 24 8) 0)
      (word64OfBytesLE (readSlice tail40 32 8) 0))
    dsimp only [OptAuthHeap]
    sep_rw [← emp_sepConj (ptsToU64 ptr .full vecNoneNicheWord)]
    sep_rw [hpure]; sep_perm
  · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptAuthHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜ptr.toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine Reaches.mono_pre (show _ ⊢ Defs.SpqrByteVecOwn m.Block ptr .full a.rootKey ∗ _
        by sep_frame; exact Entails.rfl)
      (unpack_byteVec_front m ptr a.rootKey fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_)
    refine Reaches.mono_pre (show _ ⊢ Defs.SpqrByteVecOwn m.Block (ptr + 24#64) .full a.macKey ∗ _
        by sep_frame; exact Entails.rfl)
      (unpack_byteVec_front m (ptr + 24#64) a.macKey fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have vrk : VecProps ptrRk a.rootKey capRk := ⟨hrk_le, hcrk63, hprk_ne, hprk_bnd⟩
    have vmk : VecProps ptrMk a.macKey capMk := ⟨hmk_le, hcmk63, hpmk_ne, hpmk_bnd⟩
    have hpackH : (IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk) ⊢
        ∃ₛ crk : Nat, ∃ₛ cmk : Nat,
          ⌜VecProps ptrRk a.rootKey crk ∧ VecProps ptrMk a.macKey cmk ∧
            BitVec.ofNat 64 capRk = BitVec.ofNat 64 crk ∧
            BitVec.ofNat 64 a.rootKey.length = BitVec.ofNat 64 a.rootKey.length ∧
            BitVec.ofNat 64 capMk = BitVec.ofNat 64 cmk ∧
            BitVec.ofNat 64 a.macKey.length = BitVec.ofNat 64 a.macKey.length⌝ ∗
          IteBuf m ptrRk a.rootKey crk ∗ IteBuf m ptrMk a.macKey cmk := by
      refine Entails.trans ?_ (sepExists_intro _ capRk)
      refine Entails.trans ?_ (sepExists_intro _ capMk)
      exact pure_sepConj_intro_left ⟨vrk, vmk, rfl, rfl, rfl, rfl⟩ Entails.rfl
    refine Reaches.mono_pre ?_ (hk (BitVec.ofNat 64 capRk) ptrRk
      (BitVec.ofNat 64 a.rootKey.length) (BitVec.ofNat 64 capMk) ptrMk
      (BitVec.ofNat 64 a.macKey.length))
    dsimp only [OptAuthHeap]
    refine Entails.trans (show _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (ptr + 8#64) .full ptrRk ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (ptr + 32#64) .full ptrMk ∗
        ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 a.macKey.length)) ∗
      (IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk) ∗ rest by
      dsimp only [IteBuf]; sep_perm) ?_
    sep_rw [hpackH]; sep_perm

structure Arm1Env {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.KeysSampled)
    (pa0 sa0 : Nat) : Prop where
  hpl   : SpqrStatesFromPbPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl
  hb    : ArmEntryBounds deps rb0 pbPtr sretPtr pb pa0 sa0
  hpb   : pb.innerState = some (.keysSampled v)

structure Arm1AuthEnv {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.KeysSampled)
    (u : V1State.Unchunked.HeaderSent) (a : ProtoAuthenticator)
    (ptrEk ptrDk : BitVec 64) (capEk capDk : Nat) (src48 : List (BitVec 8))
    (pa0 sa0 : Nat) : Prop where
  env     : Arm1Env deps rb0 pbPtr sretPtr pb v pa0 sa0
  huc     : v.uc = some u
  hdk_len : u.dk.length = 2400
  hek_len : u.ek.length = 1152
  hauth   : u.auth = some a
  vek     : VecProps ptrEk u.ek capEk
  vdk     : VecProps ptrDk u.dk capDk
  hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ
  hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ
  h48     : src48.length = 48

abbrev Arm1Goal {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa0 sa0 : Nat) :=
  StatesPostGoal F m rb0 pbPtr sretPtr pb pa0 sa0
    (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)

/-- Shared error tail `0x16bc..0x16c0 -> 0x20bc` (`stp x22, x8, [x19, #0x10]; b 0x20bc`),
requiring only `rb.x26.truncate 8 = 0#8`. -/
theorem arm1_err_16bc {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.KeysSampled} {pa0 sa0 : Nat}
    (e : Arm1Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (htag : rb.x26.truncate 8 = 0#8) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x16bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  have hcode := e.hcode; have hsret := e.hb.hsret_bnd
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  sym_steps to 0x20bc
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc]
  have hwit := spqrErrWitness_of_tag_stateDecode rb.x26 rb.x22 rb.x8 htag
  exact jump_join
    (exec_err_20bc m rb0 _ pbPtr sretPtr rb.x22 rb.x8 pb .stateDecode pa0 sa0
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
      pa sa hcode e.hb.hsp0 e.hb.hsp980 hsret herr (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
    (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; sep_perm)

/-- Shared error exit `0x10b8..0x10d4 -> 0x16bc` (drops `v.sendingHdr` copy at `sp0 + 0x5e8` if `some`). -/
theorem arm1_err_10b8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.KeysSampled} {pa0 sa0 : Nat}
    (e : Arm1Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (wEnc0 : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (htag : rb.x26.truncate 8 = 0#8)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x10b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x5e8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
        ptsTo (sp0 + 0x5f0#64) .full src48 ∗ OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_bnd := e.hb.sp0_bound
  have h5e8_bnd : (sp0 + 0x5e8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  refine materialize_u64_in (sp0 + 0x918#64) (by sep_frame; exact Entails.rfl) fun w918 => ?_
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx29 ⊢; subst hsp hx19 hx29; rfl
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hsnd : v.sendingHdr with _ | epb
  · dsimp only [OptEncHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜wEnc0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw => ?_)
    subst hw; sym_steps to 0x16bc
    refine reaches_bupd_in
      (forget_optNiche_none (sp0 + 0x5e8#64) vecNoneNicheWord src48 0x38 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x5e8 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x620 0x2f0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_16bc e _ pa sa herr htag (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by sep_perm)
  · have hpack := repack_optPolyEnc_some m.Block (sp0 + 0x5e8#64) epb wEnc0 src48 h5e8_bnd h48
    dsimp only [OptEncHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.mono_pre
      (show _ ⊢ ⌜cap0 < 2 ^ 63 ∧ wEnc0 = BitVec.ofNat 64 cap0⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hc0, hw⟩ => ?_)
    subst hw
    have hsn : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have _hven := e.hpl.ven_states_from_pb 0x10cc (by decide)
    have hsp0_16 := e.hb.sp0_align16
    sym_steps to 0x10c0; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond)
    · have hpack0 : (ptsToU64 (sp0 + 0x5e8#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsTo (sp0 + 0x5f0#64) .full src48 ∗
          ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
          ProtoPolyEncoderOwn m.Block (sp0 + 0x5e8#64) .full (pbToProtoPolyEncoder epb) := by
        refine Entails.trans ?_ hpack; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_); dsimp only [OptEncHeap]
        refine Entails.trans ?_ (sepExists_intro _ cap0)
        exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl
      refine reaches_rw_in hpack0 (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x10cc
      sym_call (deps.drop_proto_poly_enc_ok ((rb0.sp - 0x980#64) + 0x5e8#64)
        (pbToProtoPolyEncoder epb) pa sa)
      have hcs_call := ‹CalleeSavedPreserved _ _›
      have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_call
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun paAfter => Reaches.mono_pre
        (show _ ⊢ ⌜pa ≤ paAfter⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun hpa_after => ?_)
      sym_steps to 0x16bc
      refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in sp0 0x5e8 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in sp0 0x620 0x2f0 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm1_err_16bc e _ paAfter sa herr
          (by dsimp only; exact htag)
          (csStatesFrame_step hcs1 _) rfl rfl (by omega) hsa)
        (by sep_perm)

/-- Error exit `0x10b4..0x10b8` (`bfi x26, x20, #8, #56` with `rb.x26 = 0#64`). -/
theorem arm1_err_10b4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.KeysSampled} {pa0 sa0 : Nat}
    (e : Arm1Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (wEnc0 : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hx26 : rb.x26 = 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x10b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x5e8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
        ptsTo (sp0 + 0x5f0#64) .full src48 ∗ OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  have hcode := e.hcode
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x26 := 0#64,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx26 hx29 ⊢; subst hsp hx19 hx26; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x10b8
  exact jump_join (arm1_err_10b8 e _ wEnc0 src48 pa sa herr h48
      (by
        dsimp only
        simp only [show (BitfieldOp.BFM == BitfieldOp.UBFM) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        exact bfi_zero_trunc8 _)
      (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
    (by sep_perm)

/-- Error drop `0x0f30..0x0f74 -> 0x10b4` (drops `u.ek` and `u.dk`, then `v.sendingHdr`). -/
theorem arm1_err_0f30 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.KeysSampled} {u : V1State.Unchunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm1Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (ptrEk ptrDk wEnc0 : BitVec 64) (capEk capDk : Nat) (src48 : List (BitVec 8)) (pa sa : Nat)
    (vek : VecProps ptrEk u.ek capEk) (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx9 : rb.x9 = ptrDk) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 capEk) (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hx22 : rb.x22 = ptrEk) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0f30#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe8 ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
        ptsToUninit (sp0 + 0xf0#64) 0x4f8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
        ptsTo (sp0 + 0x5f0#64) .full src48 ∗ OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ IteBuf m ptrEk u.ek capEk ∗
        IteBuf m ptrDk u.dk capDk ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x9 := ptrDk, x19 := sretPtr, x20 := BitVec.ofNat 64 capEk,
        x21 := BitVec.ofNat 64 capDk, x22 := ptrEk, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx9 hx19 hx20 hx21 hx22 hx29 ⊢
    rw [hsp, hx9, hx19, hx20, hx21, hx22, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  have hk_dk : ∀ (rb1 : MachineRegs), CsStatesFrame rb0 rb1 →
      rb1.sp = sp0 → rb1.x9 = ptrDk → rb1.x19 = sretPtr →
      rb1.x21 = BitVec.ofNat 64 capDk → rb1.x29 = sp0 + 0x920#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0f48#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit sp0 0xe8 ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
          ptsToUninit (sp0 + 0xf0#64) 0x4f8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
          ptsTo (sp0 + 0x5f0#64) .full src48 ∗ OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗
          ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 sp0 ∗
          (if capDk = 0 then emp else ptsTo ptrDk .full u.dk ∗
            ptsToUninit (ptrDk + BitVec.ofNat 64 u.dk.length) (capDk - u.dk.length) ∗
            m.Block ptrDk capDk) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
    intro rb1 hcs1 hsp1 hx9_1 hx19_1 hx21_1 hx29_1
    have hrb1 : rb1 =
        { rb1 with
          sp := sp0, x9 := ptrDk, x19 := sretPtr,
          x21 := BitVec.ofNat 64 capDk, x29 := sp0 + 0x920#64 } := by
      cases rb1; dsimp only [sp0] at hsp1 hx9_1 hx19_1 hx21_1 hx29_1 ⊢
      rw [hsp1, hx9_1, hx19_1, hx21_1, hx29_1]
    conv in regsOwn _ => rw [hrb1]
    refine reaches_bupd_in (forget_u64 (sp0 + 0xe8#64) ptrDk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xf0 0x4f8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [sp0] at *
    sym_steps to 0x0f50; sym_branch hcondD
    · simp only [cbz_zero_of_lt vdk.hc63 hcondD, ↓reduceIte, emp_sepConj]
      exact jump_join (arm1_err_10b4 e _ wEnc0 src48 pa sa herr h48 rfl
          (csStatesFrame_step hcs1 _) rfl rfl rfl hpa hsa) (by sep_perm)
    · have hcdk_ne : capDk ≠ 0 := cbz_ne_zero hcondD
      have _hpdk_ne := vdk.hne
      have _hvenD := e.hpl.ven_states_from_pb 0x0f6c (by decide)
      refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk vdk.hle (by have := vdk.hc63; omega))
        (by sep_frame; exact Entails.rfl) ?_
      simp only [hcdk_ne, ↓reduceIte]; sym_steps to 0x0f6c
      sym_call (dealloc_no_refund_ok deps ptrDk capDk pa sa)
      have hcs_callD := ‹CalleeSavedPreserved _ _›
      have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) hcs_callD
      sym_steps to 0x0f74
      sym_branch hcondM1
      exact jump_join (arm1_err_10b4 e _ wEnc0 src48 pa sa herr h48
          (by dsimp only; decide)
          (csStatesFrame_step hcs2 _) rfl rfl rfl hpa hsa) (by sep_perm)
  sym_steps to 0x0f30; sym_branch hcondE
  · simp only [cbz_zero_of_lt vek.hc63 hcondE, ↓reduceIte, emp_sepConj]
    exact jump_join (hk_dk _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl) (by sep_perm)
  · have hcek_ne : capEk ≠ 0 := cbz_ne_zero hcondE
    have _hpek_ne := vek.hne
    have _hvenE := e.hpl.ven_states_from_pb 0x0f40 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrEk u.ek capEk vek.hle (by have := vek.hc63; omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcek_ne, ↓reduceIte]; sym_steps to 0x0f40
    sym_call (dealloc_no_refund_ok deps ptrEk capEk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x0f48
    exact jump_join (hk_dk _ (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl) (by sep_perm)

/-- Error drop `0x0ef8..0x0f30` (drops `u.auth` if `some`, then chains into `arm1_err_0f30`). -/
theorem arm1_err_0ef8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.KeysSampled} {u : V1State.Unchunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm1Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (ptrEk ptrDk w0 w1 w2 w3 w4 w5 wEnc0 : BitVec 64)
    (capEk capDk : Nat) (src48 : List (BitVec 8)) (pa sa : Nat)
    (vek : VecProps ptrEk u.ek capEk) (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx9 : rb.x9 = ptrDk) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 capEk) (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hx22 : rb.x22 = ptrEk) (hx23 : rb.x23 = w3) (hx24 : rb.x24 = w4)
    (hx25 : rb.x25 = w0) (hx27 : rb.x27 = w1) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0ef8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe8 ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
        ptsToUninit (sp0 + 0xf0#64) 0x4f8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
        ptsTo (sp0 + 0x5f0#64) .full src48 ∗ OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ OptAuthHeap m u.auth w0 w1 w2 w3 w4 w5 ∗
        IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x9 := ptrDk, x19 := sretPtr, x20 := BitVec.ofNat 64 capEk,
        x21 := BitVec.ofNat 64 capDk, x22 := ptrEk, x23 := w3, x24 := w4,
        x25 := w0, x27 := w1, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx9 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hx29 ⊢
    rw [hsp, hx9, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hauth : u.auth with _ | a
  · dsimp only [OptAuthHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜w0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw0 => ?_)
    subst hw0; sym_steps to 0x0f30
    exact jump_join (arm1_err_0f30 e _ ptrEk ptrDk wEnc0 capEk capDk src48 pa sa vek vdk herr h48
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
  · dsimp only [OptAuthHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capRk => Reaches.exists_left fun capMk => Reaches.mono_pre
      (show _ ⊢ ⌜VecProps w1 a.rootKey capRk ∧ VecProps w4 a.macKey capMk ∧
          w0 = BitVec.ofNat 64 capRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
          w3 = BitVec.ofNat 64 capMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨vrk, vmk, hw0, _, hw3, _⟩ => ?_)
    subst hw0 hw3
    have hk_mk : ∀ (rb1 : MachineRegs), CsStatesFrame rb0 rb1 →
        rb1.sp = sp0 → rb1.x9 = ptrDk → rb1.x19 = sretPtr →
        rb1.x20 = BitVec.ofNat 64 capEk → rb1.x21 = BitVec.ofNat 64 capDk →
        rb1.x22 = ptrEk → rb1.x23 = BitVec.ofNat 64 capMk → rb1.x24 = w4 →
        rb1.x29 = sp0 + 0x920#64 →
        Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0f18#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
            ptsToUninit sp0 0xe8 ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
            ptsToUninit (sp0 + 0xf0#64) 0x4f8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
            ptsTo (sp0 + 0x5f0#64) .full src48 ∗ OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗
            ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
            StatesCalleeSavedSlots rb0 sp0 ∗ IteBuf m w4 a.macKey capMk ∗
            IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk ∗
            ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
          (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
      intro rb1 hcs1 hsp1 hx9_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx29_1
      dsimp only [IteBuf]
      have hrb1 : rb1 =
          { rb1 with
            sp := sp0, x9 := ptrDk, x19 := sretPtr,
            x20 := BitVec.ofNat 64 capEk, x21 := BitVec.ofNat 64 capDk, x22 := ptrEk,
            x23 := BitVec.ofNat 64 capMk, x24 := w4, x29 := sp0 + 0x920#64 } := by
        cases rb1
        dsimp only [sp0] at hsp1 hx9_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx29_1 ⊢
        rw [hsp1, hx9_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx29_1]
      conv in regsOwn _ => rw [hrb1]
      dsimp only [sp0] at *
      sym_steps to 0x0f18; sym_branch hcondM
      · simp only [cbz_zero_of_lt vmk.hc63 hcondM, ↓reduceIte, emp_sepConj]
        exact jump_join (arm1_err_0f30 e _ ptrEk ptrDk wEnc0 capEk capDk src48 pa sa vek vdk herr h48
            (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl hpa hsa)
          (by dsimp only [IteBuf]; sep_perm)
      · have hcmk_ne : capMk ≠ 0 := cbz_ne_zero hcondM
        have _hpmk_ne := vmk.hne
        have _hvenM := e.hpl.ven_states_from_pb 0x0f28 (by decide)
        refine reaches_bupd_in (reclaim_ite_buf m w4 a.macKey capMk vmk.hle (by have := vmk.hc63; omega))
          (by sep_frame; exact Entails.rfl) ?_
        simp only [hcmk_ne, ↓reduceIte]; sym_steps to 0x0f28
        sym_call (dealloc_no_refund_ok deps w4 capMk pa sa)
        have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
        sym_steps to 0x0f30
        exact jump_join (arm1_err_0f30 e _ ptrEk ptrDk wEnc0 capEk capDk src48 pa sa vek vdk herr h48
            (csStatesFrame_step hcs2 _) rfl rfl rfl rfl rfl rfl rfl hpa hsa)
          (by dsimp only [IteBuf]; sep_perm)
    dsimp only [IteBuf]
    sym_steps to 0x0efc; sym_branch hcondN
    · exfalso; exact ofNat64_ne_nicheMinus1 vrk.hc63 ((cmn_minus1_beq_iff _).mp hcondN)
    · sym_branch hcondR
      · simp only [cbz_zero_of_lt vrk.hc63 hcondR, ↓reduceIte, emp_sepConj]
        exact jump_join (hk_mk _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (by dsimp only [IteBuf]; sep_perm)
      · have hcrk_ne : capRk ≠ 0 := cbz_ne_zero hcondR
        have _hprk_ne := vrk.hne
        have _hvenR := e.hpl.ven_states_from_pb 0x0f10 (by decide)
        refine reaches_bupd_in (reclaim_ite_buf m w1 a.rootKey capRk vrk.hle (by have := vrk.hc63; omega))
          (by sep_frame; exact Entails.rfl) ?_
        simp only [hcrk_ne, ↓reduceIte]; sym_steps to 0x0f10
        sym_call (dealloc_no_refund_ok deps w1 capRk pa sa)
        have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
        sym_steps to 0x0f18
        exact jump_join (hk_mk _ (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (by dsimp only [IteBuf]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a
