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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 3 Sub-Atoms, Relocation, & Error Drops (`StatesFromPbArm3a`)

Provides reloc-free sub-atom slices, pointer-independent PB relocation helpers, and 1-call error
continuations (`0x1020`, `0x12e8`, `0x12f4`, `0x1308`, `0x1320`) for Arm `3` (`Ct1Received`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  ptsTo_append ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error ProtoAuthenticator PolynomialEncoder V1State States
  pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  ProtoAuthenticatorOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn PolynomialEncoderPBOwn
  OptPolyEncoderPBOwn UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok leBytes64_length ptsTo_leBytes64_pair add_ofNat_bound ofNat64_ne_nicheMinus1
  pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in open_byteVec_in open_optProtoAuth_none_in open_protoAuth_in
  forget_u64 forget_optNiche_none reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff
  jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_call spqrErrWitness_stateDecode pack_spqrErr_3u64 exec_err_286c)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt flatMap_leBytes32_len
  statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (ProtoPolyEncHeap unpack_protoPolyEncoderOwn
  repack_protoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds)

attribute [local simp]
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Reloc-Free Sub-Atom Slices (`0x0294..0x0338`, `0x033c..0x03d4`, `0x1330..0x1434`) -/

@[expose] def arm3_0294Words : List (BitVec 32) :=
  [0x3cc68380#32, 0x3cc78381#32, 0x3cc88382#32, 0x3cc18383#32, 0x3d817be0#32, 0x3cc98380#32, 0x3d817fe1#32,
   0x3cc08381#32, 0x3d8187e0#32, 0x3cc28380#32, 0x3d8163e1#32, 0x3cc48381#32, 0xf942c3e8#32, 0x3d8183e2#32,
   0x3cc38382#32, 0x3d816be0#32, 0x3cc58380#32, 0xb100051f#32, 0x3d816fe2#32, 0x3d8173e1#32, 0x3d8177e0#32,
   0x3d8167e3#32, 0x54006980#32, 0x3cc38380#32, 0x3cc48381#32, 0x911dc3e0#32, 0xf9403789#32, 0x3cc28382#32,
   0x910e43e1#32, 0xad1e07e0#32, 0x3cc58380#32, 0xf901fbe9#32, 0x395623e9#32, 0x3d80fbe0#32, 0x3cc11380#32,
   0xf901cbe8#32, 0xf9401388#32, 0x3d80efe2#32, 0x390e63e9#32, 0x3c8392e0#32, 0xf901d7e8#32]

@[expose] def arm3_0294Atom : CodeAtom :=
  { id := { unit := "_spqr_arm3_0294", idx := 0 }, align := 4,
    bytes := arm3_0294Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
theorem codeAtomLoaded_arm3_0294 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm3_0294Atom (shiftStatesAt pl 0x294#64) :=
  statesCodeAtomLoaded_subslice (off := 0x294) (nw := 41) (by omega) rfl rfl
    (flatMap_leBytes32_len arm3_0294Words) (by decide) (by omega) (by decide)

@[expose] def arm3_033cWords : List (BitVec 32) :=
  [0xf943bbf5#32, 0xf943bffb#32, 0xf943c3f8#32, 0xf943c7f4#32, 0xb10006bf#32, 0x54006680#32, 0xf942f7e8#32,
   0xf9007bfb#32, 0xf943cbe0#32, 0xf943d3fa#32, 0xf943d7f6#32, 0xf943dffb#32, 0xb100051f#32, 0xf943e3e9#32,
   0xf90077e9#32, 0x54007a80#32, 0xf9405389#32, 0x3dc02780#32, 0x910403e1#32, 0xf90083e8#32, 0x3957c3e8#32,
   0xf9009be9#32, 0xf943cfe9#32, 0x3d804be0#32, 0x3cc79380#32, 0xf90063e9#32, 0xf943dbe9#32, 0x390423e8#32,
   0xf9404788#32, 0xf943e7fc#32, 0xf90053e9#32, 0xf943ebe9#32, 0xf9006be0#32, 0x911dc3e0#32, 0xf9003fe9#32,
   0x91002be9#32, 0x3c8ff120#32, 0xf9008fe8#32]

@[expose] def arm3_033cAtom : CodeAtom :=
  { id := { unit := "_spqr_arm3_033c", idx := 0 }, align := 4,
    bytes := arm3_033cWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_arm3_033c {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm3_033cAtom (shiftStatesAt pl 0x33c#64) :=
  statesCodeAtomLoaded_subslice (off := 0x33c) (nw := 38) (by omega) rfl rfl
    (flatMap_leBytes32_len arm3_033cWords) (by decide) (by omega) (by decide)
@[expose] def arm3_1330Words : List (BitVec 32) :=
  [0x911c43ee#32, 0x3dc237e1#32, 0x3dc23be2#32, 0x3cce91c0#32, 0x395f3fe8#32, 0x784bd1c9#32, 0xad198be1#32,
   0x3dc22be1#32, 0x3dc233e2#32, 0x2a084128#32, 0x3d80dbe0#32, 0x3dc227e0#32, 0xf84d11ca#32, 0xb84b91c9#32,
   0x3dc21be4#32, 0xad1787e0#32, 0x3dc22fe0#32, 0x3dc213e1#32, 0xf901c3ea#32, 0xf94407ea#32, 0x3dc223e3#32,
   0xad188be0#32, 0x3dc217e2#32, 0xf943bff1#32, 0xf943f7eb#32, 0xf9006ffc#32, 0xaa08813c#32, 0xaa1103e9#32,
   0xad150be1#32, 0x3dc21fe1#32, 0xf9447be8#32, 0xf800f2ea#32, 0x395fe3ea#32, 0x3dc20fe0#32, 0x3dc207e2#32,
   0xad1607e4#32, 0x3dc20be1#32, 0x3d80bbe3#32, 0xf943c3ec#32, 0xf943c7fe#32, 0xf943cbf0#32, 0xf943cfe7#32,
   0xf943d3ed#32, 0xf943d7ef#32, 0xf943dbe1#32, 0xf943dfe0#32, 0xf943e3e3#32, 0x395f23e6#32, 0xf943fbe4#32,
   0xf80272eb#32, 0xaa1503eb#32, 0x3dc1f7e3#32, 0x395f83f5#32, 0xb900bfea#32, 0xf9447fe5#32, 0xf901abe8#32,
   0xf94077ee#32, 0xf9406bea#32, 0xf9403ff1#32, 0xf94053e2#32, 0x3d809fe2#32, 0xad1403e1#32, 0xf81f83b4#32,
   0x528000b4#32, 0x140004a8#32]

@[expose] def arm3_1330Atom : CodeAtom :=
  { id := { unit := "_spqr_arm3_1330", idx := 0 }, align := 4,
    bytes := arm3_1330Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
theorem codeAtomLoaded_arm3_1330 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm3_1330Atom (shiftStatesAt pl 0x1330#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1330) (nw := 65) (by omega) rfl rfl
    (flatMap_leBytes32_len arm3_1330Words) (by decide) (by omega) (by decide)

/-! ## 2. Pure Slice, Framing, & Pointer-Independent Relocation Combinators -/

theorem dropGlue_post_weaken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sz pa sa : Nat) :
    (∃ₛ physAfter : Nat, ⌜pa ≤ physAfter⌝ ∗ ptsToUninit ptr sz ∗ m.Heap physAfter sa) ⊢
      ptsToUninit ptr sz ∗ m.Heap pa sa := by
  apply sepExists_elim; intro paDr; apply pure_sepConj_elim_left; intro hle
  exact sepConj_mono_right _ (m.Heap_mono hle (Nat.le_refl _))

theorem open_call2_post_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P Q R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (pLo sLo : Nat)
    (hperm : P ⊢
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜pLo ≤ physAfter ∧ sLo ≤ slotsAfter⌝ ∗ Q ∗ m.Heap physAfter slotsAfter) ∗ R)
    (hk : ∀ pa1 sa1 : Nat, pLo ≤ pa1 → sLo ≤ sa1 →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ (Q ∗ m.Heap pa1 sa1) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 =>
    Reaches.exists_left fun ⟨hpa1, hsa1⟩ => hk pa1 sa1 hpa1 hsa1

theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hk : ∀ rbCur : MachineRegs, rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

theorem intro_stateDecode_cur {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ (SpqrErrWitness 0#64 rb.x24 rb.x20 .stateDecode ∗ P)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  reaches_rw_in (spqrErrWitness_stateDecode rb.x24 rb.x20)
    (by rw [← emp_sepConj P]; sep_frame) hk

theorem bupd_seq {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : C ⊢ |==> D) :
    (A ∗ C) ⊢ |==> (B ∗ D) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem ws_split_at7 (p8 b7 w8 : List (BitVec 8))
    (hp8 : p8.length = 8) (hb7 : b7.length = 7) (hw8 : w8.length = 8) :
    writeSlice p8 7 (readSlice w8 0 1) ++ writeSlice b7 0 (readSlice w8 1 7) =
      p8.take 7 ++ w8 := by
  have hr1 : (readSlice w8 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice w8 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice p8 7 (readSlice w8 0 1) = p8.take 7 ++ readSlice w8 0 1 := by
    unfold writeSlice; rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice w8 1 7) = readSlice w8 1 7 := by
    unfold writeSlice
    rw [List.take_zero, List.nil_append, Nat.zero_add, hr7, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hread : readSlice w8 0 1 ++ readSlice w8 1 7 = w8 := by
    rw [readSlice_adj_append w8 0 1 7 (by omega)]; unfold readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, List.append_assoc, hread]

theorem slice_take15 (bs : List (BitVec 8)) (off : Nat) (h : off + 15 ≤ bs.length) :
    (readSlice bs off 8).take 7 ++ readSlice bs (off + 7) 8 = readSlice bs off 15 := by
  have ht : (readSlice bs off 8).take 7 = readSlice bs off 7 := by unfold readSlice; simp [List.take_take]
  rw [ht, readSlice_adj_append bs off 7 8 (by omega)]

theorem slice_take23_off (bs : List (BitVec 8)) (off : Nat) (h : off + 23 ≤ bs.length) :
    (readSlice bs off 16).take 15 ++ readSlice bs (off + 15) 8 = readSlice bs off 23 := by
  have ht : (readSlice bs off 16).take 15 = readSlice bs off 15 := by unfold readSlice; simp [List.take_take]
  rw [ht, readSlice_adj_append bs off 15 8 (by omega)]

theorem leBytes32_word32_readSlice4 (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length) :
    leBytes32 (word32OfBytesLE (readSlice bs off 4) 0) = readSlice bs off 4 := by
  have hlen : (readSlice bs off 4).length = 4 := readSlice_length h
  rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem leBytes16_word16_readSlice2 (bs : List (BitVec 8)) (off : Nat) (h : off + 2 ≤ bs.length) :
    leBytes16 (word16OfBytesLE (readSlice bs off 2) 0) = readSlice bs off 2 := by
  have hlen : (readSlice bs off 2).length = 2 := readSlice_length h
  rw [Carbon.Pure.leBytes16_word16OfBytesLE (by omega)]; simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem byte_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have h1 : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases eq : readSlice bs off 1 with _ | ⟨b, _ | _⟩ <;> simp_all

theorem readSlice_zero_all (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    readSlice bs 0 n = bs := by
  subst h; unfold readSlice; simp

structure UcParts {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (uc : EkSentCt1Received (spqrAuthApi F)) where
  (capRk : Nat) (bufRk : BitVec 64) (capMk : Nat) (bufMk : BitVec 64)
  (capDk : Nat) (bufDk : BitVec 64) (capCt1 : Nat) (bufCt1 : BitVec 64)
  (rk_le : uc.auth.rootKey.length ≤ capRk) (rk63 : capRk < 2 ^ 63)
  (rk_ne : bufRk ≠ 0#64) (rk_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
  (mk_le : uc.auth.macKey.length ≤ capMk) (mk63 : capMk < 2 ^ 63)
  (mk_ne : bufMk ≠ 0#64) (mk_bnd : bufMk.toNat + capMk ≤ 2 ^ 64)
  (dk_le : uc.dk.length ≤ capDk) (dk63 : capDk < 2 ^ 63)
  (dk_ne : bufDk ≠ 0#64) (dk_bnd : bufDk.toNat + capDk ≤ 2 ^ 64)
  (ct_le : uc.ct1.length ≤ capCt1) (ct63 : capCt1 < 2 ^ 63)
  (ct_ne : bufCt1 ≠ 0#64) (ct_bnd : bufCt1.toNat + capCt1 ≤ 2 ^ 64)

@[expose] def UcParts.liveHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : UcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsTo up.bufRk .full uc.auth.rootKey ∗
    ptsToUninit (up.bufRk + BitVec.ofNat 64 uc.auth.rootKey.length) (up.capRk - uc.auth.rootKey.length) ∗
    m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsTo up.bufMk .full uc.auth.macKey ∗
    ptsToUninit (up.bufMk + BitVec.ofNat 64 uc.auth.macKey.length) (up.capMk - uc.auth.macKey.length) ∗
    m.Block up.bufMk up.capMk) ∗
  (if up.capDk = 0 then emp else ptsTo up.bufDk .full uc.dk ∗
    ptsToUninit (up.bufDk + BitVec.ofNat 64 uc.dk.length) (up.capDk - uc.dk.length) ∗
    m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsTo up.bufCt1 .full uc.ct1 ∗
    ptsToUninit (up.bufCt1 + BitVec.ofNat 64 uc.ct1.length) (up.capCt1 - uc.ct1.length) ∗
    m.Block up.bufCt1 up.capCt1)

@[expose] def UcParts.dropHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : UcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsToUninit up.bufRk up.capRk ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)

theorem UcParts.reclaimHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : UcParts m uc) :
    up.liveHeaps ⊢ |==> up.dropHeaps := by
  have := up.rk63; have := up.mk63; have := up.dk63; have := up.ct63
  exact bupd_seq (reclaim_ite_buf m up.bufRk uc.auth.rootKey up.capRk up.rk_le (by omega))
    (bupd_seq (reclaim_ite_buf m up.bufMk uc.auth.macKey up.capMk up.mk_le (by omega))
      (bupd_seq (reclaim_ite_buf m up.bufDk uc.dk up.capDk up.dk_le (by omega))
        (reclaim_ite_buf m up.bufCt1 uc.ct1 up.capCt1 up.ct_le (by omega))))

theorem open_ucOwn_in {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (src : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F))
    (hperm : P ⊢ UnchunkedEkSentCt1ReceivedOwn m.Block src .full uc ∗ R)
    (hk : ∀ up : UcParts m uc,
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsToU64 src .full (BitVec.ofNat 64 up.capRk) ∗
            ptsToU64 (src + 0x08#64) .full up.bufRk ∗
            ptsToU64 (src + 0x10#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
            ptsToU64 (src + 0x18#64) .full (BitVec.ofNat 64 up.capMk) ∗
            ptsToU64 (src + 0x20#64) .full up.bufMk ∗
            ptsToU64 (src + 0x28#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
            ptsToU64 (src + 0x30#64) .full (BitVec.ofNat 64 up.capDk) ∗
            ptsToU64 (src + 0x38#64) .full up.bufDk ∗
            ptsToU64 (src + 0x40#64) .full (BitVec.ofNat 64 uc.dk.length) ∗
            ptsToU64 (src + 0x48#64) .full (BitVec.ofNat 64 up.capCt1) ∗
            ptsToU64 (src + 0x50#64) .full up.bufCt1 ∗
            ptsToU64 (src + 0x58#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
            ptsToU64 (src + 0x60#64) .full uc.epoch ∗
            up.liveHeaps) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold UnchunkedEkSentCt1ReceivedOwn AuthenticatorOwn
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun _ => Reaches.exists_left fun _ => ?_
  refine open_byteVec_in m src uc.auth.rootKey (by sep_frame; exact Entails.rfl)
    fun capRk bufRk _ hrk_le hrk63 hrk_ne hrk_bnd => ?_
  refine open_byteVec_in m (src + 24#64) uc.auth.macKey (by sep_frame; exact Entails.rfl)
    fun capMk bufMk _ hmk_le hmk63 hmk_ne hmk_bnd => ?_
  refine open_byteVec_in m (src + 0x30#64) uc.dk (by sep_frame; exact Entails.rfl)
    fun capDk bufDk _ hdk_le hdk63 hdk_ne hdk_bnd => ?_
  refine open_byteVec_in m (src + 0x48#64) uc.ct1 (by sep_frame; exact Entails.rfl)
    fun capCt1 bufCt1 _ hct_le hct63 hct_ne hct_bnd => ?_
  let up : UcParts m uc :=
    UcParts.mk capRk bufRk capMk bufMk capDk bufDk capCt1 bufCt1
      hrk_le hrk63 hrk_ne hrk_bnd hmk_le hmk63 hmk_ne hmk_bnd
      hdk_le hdk63 hdk_ne hdk_bnd hct_le hct63 hct_ne hct_bnd
  refine jump_join (hk up) ?_
  dsimp only [up, UcParts.liveHeaps]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_perm

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (ekW0 : BitVec 64) (ekTail48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜ekW0 = vecNoneNicheWord⌝
  | some epb =>
    ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ ekW0 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (ekTail48.take 44)

theorem unpack_optPolyEncoderPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ ekW0 : BitVec 64, ∃ₛ ekTail48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ ekTail48.length = 48⌝ ∗
        ptsTo ptr .full (leBytes64 ekW0 ++ ekTail48) ∗
        OptEncHeap block opt ekW0 ekTail48 := by
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn, OptEncHeap]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨hbnd, htail⟩
    have hm : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail) =
        (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) := by
      rw [ptsTo_append (by simp [htail]), leBytes64_length]; rfl
    rw [← hm]
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left ⟨hbnd, htail⟩
      (Carbon.pure_sepConj_intro_right rfl Entails.rfl)
  | some epb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, OptEncHeap]
    refine Entails.trans (unpack_protoPolyEncoderOwn block ptr (pbToProtoPolyEncoder epb)) ?_
    apply sepExists_elim; intro cap0; apply sepExists_elim; intro mid44; apply sepExists_elim; intro pad4
    apply pure_sepConj_elim_left; intro ⟨hbnd, hc0, hmid, hpad⟩
    have hm1 : ptsTo (ptr + 8#64) .full (mid44 ++ pad4) =
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) := by
      rw [ptsTo_append (by simp [hmid, hpad]), hmid,
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl]
    have hm0 : ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap0) ++ (mid44 ++ pad4)) =
        (ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗ ptsTo (ptr + 8#64) .full (mid44 ++ pad4)) := by
      rw [ptsTo_append (by simp [hmid, hpad]), leBytes64_length]; rfl
    have htake : (mid44 ++ pad4).take 44 = mid44 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hmid.symm), List.take_of_length_le (Nat.le_of_eq hmid)]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
    refine Entails.trans ?_ (sepExists_intro _ (mid44 ++ pad4))
    rw [htake, hm0, hm1]
    refine pure_sepConj_intro_left ⟨hbnd, by simp [hmid, hpad]⟩ ?_
    refine Entails.trans (show _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4)) ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 mid44 by sep_perm) ?_
    refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ cap0))
    exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem repack_optPolyEncoder_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (ekW0 : BitVec 64) (ekTail48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (htail : ekTail48.length = 48) :
    (ptsToU64 dst .full ekW0 ∗ ptsTo (dst + 8#64) .full ekTail48 ∗
      OptEncHeap block (some epb) ekW0 ekTail48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]
  conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hw0⟩; subst hw0
  have hsplit : ekTail48 = ekTail48.take 44 ++ ekTail48.drop 44 := (List.take_append_drop 44 ekTail48).symm
  have ht44 : (ekTail48.take 44).length = 44 := by simp [List.length_take, htail]
  have hd4 : (ekTail48.drop 44).length = 4 := by simp [List.length_drop, htail]
  conv in ptsTo (dst + 8#64) .full ekTail48 => rw [hsplit]
  rw [ptsTo_append (by simp [ht44, hd4]), ht44,
    show (dst + 8#64) + BitVec.ofNat 64 44 = dst + 0x34#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢
    ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗ ptsTo (dst + 8#64) .full (ekTail48.take 44) ∗
    ptsTo (dst + 0x34#64) .full (ekTail48.drop 44) ∗
    ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (ekTail48.take 44) by sep_perm) ?_
  exact repack_protoPolyEncoderOwn block dst (pbToProtoPolyEncoder epb) cap0
    (ekTail48.take 44) (ekTail48.drop 44) hdst hd4

theorem open_reloc_ucPB_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (src : BitVec 64) (u : V1State.Unchunked.EkSentCt1Received)
    (hperm : P ⊢ UnchunkedEkSentCt1ReceivedPBOwn m.Block src .full u ∗ R)
    (hk : ∀ (capDk : Nat) (uTail96 : List (BitVec 8)) (H : SepProp),
      capDk < 2 ^ 63 → uTail96.length = 96 →
      (∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) ∗ H) ⊢
          UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u) →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsTo src .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) ∗ H) ∗ R) post) :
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
    set uTail96 := leBytes64 bufDk ++ leBytes64 (BitVec.ofNat 64 u.dk.length) ++
      leBytes64 (BitVec.ofNat 64 capCt1) ++ leBytes64 bufCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++
      leBytes64 vecNoneNicheWord ++ tail40 ++ leBytes64 u.epoch
    have hr_pts : ∀ p : BitVec 64, ptsTo p .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) =
        (ptsToU64 p .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 (p + 8#64) .full bufDk ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.dk.length) ∗
          ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗ ptsToU64 ((p + 0x18#64) + 8#64) .full bufCt1 ∗
          ptsToU64 ((p + 0x18#64) + 16#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
          ptsToU64 (p + 0x30#64) .full vecNoneNicheWord ∗ ptsTo ((p + 0x30#64) + 8#64) .full tail40 ∗
          ptsToU64 (p + 0x60#64) .full u.epoch) := fun p => by
      dsimp only [uTail96]; simp only [List.append_assoc]
      iterate 7 rw [ptsTo_append (by simp [htail40]), leBytes64_length]
      rw [ptsTo_append (by simp [htail40]), htail40]
      simp only [BitVec.add_assoc]; rfl
    refine jump_join (hk capDk uTail96
      ((if capDk = 0 then emp else ptsTo bufDk .full u.dk ∗
          ptsToUninit (bufDk + BitVec.ofNat 64 u.dk.length) (capDk - u.dk.length) ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsTo bufCt1 .full u.ct1 ∗
          ptsToUninit (bufCt1 + BitVec.ofNat 64 u.ct1.length) (capCt1 - u.ct1.length) ∗ m.Block bufCt1 capCt1))
      hdk63 (by simp [uTail96, htail40]) fun dst hdst => ?_) (by rw [hr_pts src]; sep_perm)
    rw [hr_pts dst]; unfold UnchunkedEkSentCt1ReceivedPBOwn; simp only [hauth, OptProtoAuthenticatorOwn]
    refine pure_sepConj_intro_left hdst ?_
    have hp_dk := pack_byteVec_hdr m dst u.dk capDk bufDk (by omega) hdk_le hdk63 hdk_ne hdk_bnd
    have hp_ct := pack_byteVec_hdr m (dst + 0x18#64) u.ct1 capCt1 bufCt1
      (add_ofNat_bound hdst (by decide)) hct_le hct63 hct_ne hct_bnd
    have hp_au : (ptsToU64 (dst + 0x30#64) .full vecNoneNicheWord ∗ ptsTo ((dst + 0x30#64) + 8#64) .full tail40) ⊢
        ∃ₛ t : List (BitVec 8), ⌜(dst + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧ t.length = 40⌝ ∗
          ptsToU64 (dst + 0x30#64) .full vecNoneNicheWord ∗ ptsTo ((dst + 0x30#64) + 8#64) .full t := by
      refine Entails.trans ?_ (sepExists_intro _ tail40)
      exact pure_sepConj_intro_left ⟨add_ofNat_bound hdst (by decide), htail40⟩ Entails.rfl
    sep_rw [hp_dk]; sep_rw [hp_ct]; sep_rw [hp_au]; sep_perm
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine open_protoAuth_in m.Block (src + 0x30#64) a (by sep_frame; exact Entails.rfl) fun _ => ?_
    refine open_byteVec_in m (src + 0x30#64) a.rootKey (by sep_frame; exact Entails.rfl)
      fun capRk bufRk _ hrk_le hrk63 hrk_ne hrk_bnd => ?_
    refine open_byteVec_in m ((src + 0x30#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
      fun capMk bufMk _ hmk_le hmk63 hmk_ne hmk_bnd => ?_
    set uTail96 := leBytes64 bufDk ++ leBytes64 (BitVec.ofNat 64 u.dk.length) ++
      leBytes64 (BitVec.ofNat 64 capCt1) ++ leBytes64 bufCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++
      leBytes64 (BitVec.ofNat 64 capRk) ++ leBytes64 bufRk ++ leBytes64 (BitVec.ofNat 64 a.rootKey.length) ++
      leBytes64 (BitVec.ofNat 64 capMk) ++ leBytes64 bufMk ++ leBytes64 (BitVec.ofNat 64 a.macKey.length) ++
      leBytes64 u.epoch
    have hr_pts : ∀ p : BitVec 64, ptsTo p .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) =
        (ptsToU64 p .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 (p + 8#64) .full bufDk ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.dk.length) ∗
          ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗ ptsToU64 ((p + 0x18#64) + 8#64) .full bufCt1 ∗
          ptsToU64 ((p + 0x18#64) + 16#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
          ptsToU64 (p + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗ ptsToU64 ((p + 0x30#64) + 8#64) .full bufRk ∗
          ptsToU64 ((p + 0x30#64) + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 ((p + 0x30#64) + 24#64) .full (BitVec.ofNat 64 capMk) ∗
          ptsToU64 (((p + 0x30#64) + 24#64) + 8#64) .full bufMk ∗
          ptsToU64 (((p + 0x30#64) + 24#64) + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          ptsToU64 (p + 0x60#64) .full u.epoch) := fun p => by
      dsimp only [uTail96]; simp only [List.append_assoc]
      iterate 12 rw [ptsTo_append (by simp), leBytes64_length]
      simp only [BitVec.add_assoc]; rfl
    refine jump_join (hk capDk uTail96
      ((if capDk = 0 then emp else ptsTo bufDk .full u.dk ∗
          ptsToUninit (bufDk + BitVec.ofNat 64 u.dk.length) (capDk - u.dk.length) ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsTo bufCt1 .full u.ct1 ∗
          ptsToUninit (bufCt1 + BitVec.ofNat 64 u.ct1.length) (capCt1 - u.ct1.length) ∗ m.Block bufCt1 capCt1) ∗
        (if capRk = 0 then emp else ptsTo bufRk .full a.rootKey ∗
          ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block bufRk capRk) ∗
        (if capMk = 0 then emp else ptsTo bufMk .full a.macKey ∗
          ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block bufMk capMk))
      hdk63 (by simp [uTail96]) fun dst hdst => ?_) (by rw [hr_pts src]; sep_perm)
    rw [hr_pts dst]; unfold UnchunkedEkSentCt1ReceivedPBOwn; simp only [hauth, OptProtoAuthenticatorOwn,
      ProtoAuthenticatorOwn]
    refine pure_sepConj_intro_left hdst ?_
    have hp_dk := pack_byteVec_hdr m dst u.dk capDk bufDk (by omega) hdk_le hdk63 hdk_ne hdk_bnd
    have hp_ct := pack_byteVec_hdr m (dst + 0x18#64) u.ct1 capCt1 bufCt1
      (add_ofNat_bound hdst (by decide)) hct_le hct63 hct_ne hct_bnd
    have hd48 : (dst + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hdst (by decide)
    have hp_rk := pack_byteVec_hdr m (dst + 0x30#64) a.rootKey capRk bufRk (by omega) hrk_le hrk63 hrk_ne hrk_bnd
    have hp_mk := pack_byteVec_hdr m ((dst + 0x30#64) + 24#64) a.macKey capMk bufMk
      (add_ofNat_bound hd48 (by decide)) hmk_le hmk63 hmk_ne hmk_bnd
    sep_rw [hp_dk]; sep_rw [hp_ct]; sep_rw [hp_rk]; sep_rw [hp_mk]
    refine Entails.trans (show _ ⊢ SpqrByteVecOwn m.Block dst .full u.dk ∗
      SpqrByteVecOwn m.Block (dst + 0x18#64) .full u.ct1 ∗
      (SpqrByteVecOwn m.Block (dst + 0x30#64) .full a.rootKey ∗
        SpqrByteVecOwn m.Block ((dst + 0x30#64) + 24#64) .full a.macKey) ∗
      ptsToU64 (dst + 0x60#64) .full u.epoch by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hd48 Entails.rfl)))

/-! ## 3. 1-Call Error Continuations (`0x1320`, `0x1020`, `0x1308`, `0x12f4`, `0x12e8`) -/

theorem arm3_err_1320 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1320#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x27 rb.x24 rb.x20 err ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsret_al := hb.hsret_al; have hsret_bnd := hb.hsret_bnd
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  sym_steps to 0x286c
  have herr_pack := pack_spqrErr_3u64 (sretPtr + 8#64) rb.x27 rb.x24 rb.x20 err
    (add_ofNat_bound hsret_bnd (by decide))
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc] at herr_pack ⊢
  refine reaches_rw_in herr_pack (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
      pa sa hcode hb.hsp0 hb.hsp980 hsret_bnd herr ?_ rfl rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcsF _

theorem arm3_err_1020 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ekW0 : BitVec 64)
    (ekTail48 : List (BitVec 8)) (optEk : Option PolynomialEncoder)
    (pb : V1State) (err : Error) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hek48 : ekTail48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1020#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0x5e8 ∗
        ptsToU64 (sp0 + 0x5e8#64) .full ekW0 ∗ ptsTo (sp0 + 0x5f0#64) .full ekTail48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ OptEncHeap m.Block optEk ekW0 ekTail48 ∗
        SpqrErrWitness rb.x27 rb.x24 rb.x20 err ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have h5e8_bnd : ((rb0.sp - 0x980#64) + 0x5e8#64).toNat + 0x38 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1028
  sym_branch hcond
  · cases optEk with
    | none =>
      dsimp only [OptEncHeap]
      refine Reaches.mono_pre (show _ ⊢ ⌜ekW0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun hek0 => ?_)
      subst hek0
      have h5f0 : ((rb0.sp - 0x980#64) + 0x5e8#64) + 8#64 = (rb0.sp - 0x980#64) + 0x5f0#64 := by
        rw [BitVec.add_assoc]; rfl
      have hfg := forget_optNiche_none ((rb0.sp - 0x980#64) + 0x5e8#64) vecNoneNicheWord ekTail48 0x38
        (by decide) (by omega)
      rw [h5f0] at hfg
      refine reaches_bupd_in hfg (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x5e8 0x38 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x620 0x2f0 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine jump_join (arm3_err_1320 deps rb0 _ pbPtr sretPtr pb err physAvail slotsAvail pa sa
        hcode hb herr ?_ rfl rfl hpa hsa) (by sep_perm)
      exact csStatesFrame_step hcsF _
    | some epb =>
      dsimp only [OptEncHeap]
      conv in (∃ₛ _ : Nat, _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun cap0 => Reaches.exists_left fun ⟨hc0, hw0⟩ => ?_
      exact False.elim (ofNat64_ne_nicheMinus1 hc0 (hw0 ▸ (cmn_minus1_beq_iff ekW0).mp hcond))
  · cases optEk with
    | none =>
      dsimp only [OptEncHeap]
      refine Reaches.mono_pre (show _ ⊢ ⌜ekW0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun hek0 => ?_)
      subst hek0; exfalso; revert hcond; decide
    | some epb =>
      have hrep := repack_optPolyEncoder_some m.Block ((rb0.sp - 0x980#64) + 0x5e8#64)
        epb ekW0 ekTail48 h5e8_bnd hek48
      rw [show ((rb0.sp - 0x980#64) + 0x5e8#64) + 8#64 = (rb0.sp - 0x980#64) + 0x5f0#64 by
        rw [BitVec.add_assoc]; rfl] at hrep
      refine reaches_rw_in hrep (by sep_frame; exact Entails.rfl) ?_
      have _hven := hpl.ven_states_from_pb 0x1034 (by decide)
      have hsn_drop : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by
        unfold statesSubStackNeed; omega
      sym_steps to 0x1034
      sym_call (deps.drop_proto_poly_enc_ok ((rb0.sp - 0x980#64) + 0x5e8#64)
        (pbToProtoPolyEncoder epb) pa sa)
      have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
      refine reaches_rw_in (dropGlue_post_weaken m ((rb0.sp - 0x980#64) + 0x5e8#64) 0x38 pa sa)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1320
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x5e8 0x38 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x620 0x2f0 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine jump_join (arm3_err_1320 deps rb0 _ pbPtr sretPtr pb err physAvail slotsAvail pa sa
        hcode hb herr ?_ rfl rfl hpa hsa) (by sep_perm)
      exact csStatesFrame_step hcs1 _

theorem arm3_err_1308 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufCt1 : BitVec 64)
    (capCt1 : Nat) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcct1_63 : capCt1 < 2 ^ 63) (hct1_ne : bufCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx27 : rb.x27 = BitVec.ofNat 64 capCt1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1308#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0xe8 ∗
        ptsToU64 (sp0 + 0xe8#64) .full bufCt1 ∗ ptsToUninit (sp0 + 0xf0#64) 0x820 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have he8_bnd : ((rb0.sp - 0x980#64) + 0xe8#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hsn_dealloc : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x1318 (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x27 := BitVec.ofNat 64 capCt1 } := by
    cases rb; subst hsp hx19 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1308
  sym_branch hcond
  · have hc0 : capCt1 = 0 := cbz_zero_of_lt hcct1_63 hcond
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe8#64) bufCt1)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xf0 0x820 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine intro_stateDecode_cur ?_
    refine jump_join (arm3_err_1320 deps rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail pa sa
      hcode hb herr ?_ rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hc_ne : capCt1 ≠ 0 := cbz_ne_zero hcond
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1318
    sym_call (dealloc_no_refund_ok deps bufCt1 capCt1 pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1320
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe8#64) bufCt1)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xf0 0x820 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine intro_stateDecode_cur ?_
    refine jump_join (arm3_err_1320 deps rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail pa sa
      hcode hb herr ?_ rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcs1 _

theorem arm3_err_12f4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufDk bufCt1 : BitVec 64)
    (capDk capCt1 : Nat) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcdk63 : capDk < 2 ^ 63) (hdk_ne : bufDk ≠ 0#64)
    (hcct1_63 : capCt1 < 2 ^ 63) (hct1_ne : bufCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = bufDk)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk) (hx27 : rb.x27 = BitVec.ofNat 64 capCt1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x12f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0xe8 ∗
        ptsToU64 (sp0 + 0xe8#64) .full bufCt1 ∗ ptsToUninit (sp0 + 0xf0#64) 0x820 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capDk = 0 then emp else ptsToUninit bufDk capDk ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16
  have hsn_dealloc : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x1304 (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := bufDk,
        x26 := BitVec.ofNat 64 capDk, x27 := BitVec.ofNat 64 capCt1 } := by
    cases rb; subst hsp hx19 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x12f4
  sym_branch hcond
  · have hdk0 : capDk = 0 := cbz_zero_of_lt hcdk63 hcond
    subst hdk0; simp only [↓reduceIte, emp_sepConj]
    refine jump_join (arm3_err_1308 deps rb0 _ pbPtr sretPtr bufCt1 capCt1 pb physAvail slotsAvail pa sa
      hpl hcode hb herr hcct1_63 hct1_ne ?_ rfl rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hdk_ne0 : capDk ≠ 0 := cbz_ne_zero hcond
    simp only [hdk_ne0, ↓reduceIte]
    sym_steps to 0x1304
    sym_call (dealloc_no_refund_ok deps bufDk capDk pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    refine jump_join (arm3_err_1308 deps rb0 _ pbPtr sretPtr bufCt1 capCt1 pb physAvail slotsAvail pa sa
      hpl hcode hb herr hcct1_63 hct1_ne ?_ rfl rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcs1 _

theorem arm3_err_12e8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufMk bufDk bufCt1 : BitVec 64)
    (capMk capDk capCt1 : Nat) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcmk_ne : capMk ≠ 0) (hmk_ne : bufMk ≠ 0#64)
    (hcdk63 : capDk < 2 ^ 63) (hdk_ne : bufDk ≠ 0#64)
    (hcct1_63 : capCt1 < 2 ^ 63) (hct1_ne : bufCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = bufMk) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = bufDk)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk) (hx27 : rb.x27 = BitVec.ofNat 64 capCt1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x12e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0xe8 ∗
        ptsToU64 (sp0 + 0xe8#64) .full bufCt1 ∗ ptsToUninit (sp0 + 0xf0#64) 0x820 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
        (if capDk = 0 then emp else ptsToUninit bufDk capDk ∗ m.Block bufDk capDk) ∗
        (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsn_dealloc : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x12f0 (by decide)
  simp only [hcmk_ne, ↓reduceIte]
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := bufMk, x19 := sretPtr,
        x20 := BitVec.ofNat 64 capMk, x22 := bufDk,
        x26 := BitVec.ofNat 64 capDk, x27 := BitVec.ofNat 64 capCt1 } := by
    cases rb; subst hsp hx0 hx19 hx20 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x12f0
  sym_call (dealloc_no_refund_ok deps bufMk capMk pa sa)
  have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
  refine jump_join (arm3_err_12f4 deps rb0 _ pbPtr sretPtr bufDk bufCt1 capDk capCt1
    pb physAvail slotsAvail pa sa hpl hcode hb herr hcdk63 hdk_ne hcct1_63 hct1_ne
    ?_ rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
  exact csStatesFrame_step hcs1 _

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a
