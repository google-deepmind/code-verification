/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Helpers
import LibsignalBinary.Proofs.Spqr.TopApiV1Encode
import LibsignalBinary.Proofs.Spqr.TopApiV1StatesRecv
import LibsignalBinary.Proofs.Spqr.TopApiV1Chain
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecv
import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux

/-!
# SPQR `spqr::recv` Panic V1 & Greater Arm Continuations (`Cli.LinkSpqrPanics2`)

Machine-code panic continuations from `+0x318` (V1 `States::recv` and `Chain::recv_key` panics) and
`+0x25c` (Greater-version `Chain::recv_key` panic) for `spqrRecvAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac Entails MachineRegs Qp Reaches SepPersistent SepProp StackBelow
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn ptsTo_append
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left sepImp_mp_symm)
open Carbon.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Chain Epoch Message MlKem MsgPreamble States V1Recv
  chainFrom decodeState decodeVarintLoop decode_varint msgPreamble pbToPqRatchetState
  spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk)
open CryptoVerification.SpqrV1Sync.SendTotal (BOk RecvSmallTight)
open CryptoVerification.SpqrV1Sync.TopSync (topPb)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn OptChainPBOwn
  OptVersionNegotiationPBOwn ChainOwn ChainResultOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus3Word V1StatePBOwn
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec_frameX16 spqrDecodeStateSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn StatesResultOwn
  statesFromPbSpec_frameX16 statesFromPbSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec_frameX16 statesRecvCt1AckByteSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement OptVnRefOwn
  chainFromPbSpec_frameX16 chainFromPbSpec_frameX30 chainNewSpec_frameX16 chainNewSpec_frameX30
  chainFromSpec_frameX16 chainFromSpec_frameX30 chainAddEpochSpec_frameX16 chainAddEpochSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps
  messageDeserializeCt1AckByteSpec_frameX16 messageDeserializeCt1AckByteSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn optVnPB_to_word optVnWord_to_pb)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (spF_off_ok spF_self_ok reaches_unpack_budget_4th)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers (reaches_pull_pure_any
  reaches_front3 reaches_front4)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (messageOwnCt1AckByte_unpack_tag_tail39
  messageOwn_to_uninit chainOwn_unpack_word0 statesOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (OptEpochResidualOwn optEpochSecretOwn_unpack
  optEpochResidual_repack_some)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (OptVnHalfResidualOwn optVnWordOwn_split_ref)
open LibsignalBinary.Proofs.Spqr.TopApiV1Encode (reaches_entails_4th reaches_exists_4th
  reaches_pure_head_4th reaches_bupd_4th reaches_forget_4th reaches_forget_u64_4th
  reaches_merge_uninit_4th)
open LibsignalBinary.Proofs.Spqr.TopApiV1StatesRecv (ptsTo_920_split_24_896)
open LibsignalBinary.Proofs.Spqr.TopApiV1Chain (ptsTo_pair128 ptsTo_80_split_24_56
  add_one_ne_zero_of_ne_niche)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopWitness TopStateTightW)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (reaches_false_of_call)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 (statesWf_of_bok statesRootKeyMaxOk_of_bok
  statesRecvCt1AckBytePanicSpec statesRecvCt1AckBytePanicSpec_frameX16 statesRecvCt1AckBytePanicSpec_frameX30)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 (TopRecvPanicCase chainRecvKeyPanicBudgetSpec
  chainRecvKeyPanicBudgetSpec_frameX16 chainRecvKeyPanicBudgetSpec_frameX30
  spqrRecvPanicBranchCost split_uninit_off)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  spqrDecodeStateSpec_frameX16 spqrDecodeStateSpec_frameX30
  messageDeserializeCt1AckByteSpec_frameX16 messageDeserializeCt1AckByteSpec_frameX30
  statesFromPbSpec_frameX16 statesFromPbSpec_frameX30 statesRecvCt1AckByteSpec_frameX16
  statesRecvCt1AckBytePanicSpec_frameX16 statesRecvCt1AckBytePanicSpec_frameX30
  statesRecvCt1AckByteSpec_frameX30 chainFromPbSpec_frameX16 chainFromPbSpec_frameX30
  chainNewSpec_frameX16 chainNewSpec_frameX30 chainFromSpec_frameX16 chainFromSpec_frameX30
  chainAddEpochSpec_frameX16 chainAddEpochSpec_frameX30
  chainRecvKeyPanicBudgetSpec_frameX16 chainRecvKeyPanicBudgetSpec_frameX30

/-! ## 1. Byte-Slice & 39-Byte Message-Tail Helpers -/

theorem bytes_eq_leBytes64 {bs : List (BitVec 8)} (h : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := by
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_word128_eq {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem tag_cmp_ff_false {tag : BitVec 8} (hne : tag ≠ 0xff#8) :
    (BitVec.zeroExtend 32 tag == 0xff#32) = false := by revert tag hne; decide

private theorem ptsTo_39_split_exists (b : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 39) :
    ∃ b15a b1 b15b b8end : List (BitVec 8),
      b15a.length = 15 ∧ b1.length = 1 ∧ b15b.length = 15 ∧ b8end.length = 8 ∧
      bs = b15a ++ ((b1 ++ b15b) ++ b8end) ∧
      ptsTo (b + 0x799#64) .full bs =
        (ptsTo (b + 0x799#64) .full b15a ∗ ptsTo (b + 0x7a8#64) .full (b1 ++ b15b) ∗
          ptsTo (b + 0x7b8#64) .full b8end) := by
  let b15a := bs.take 15; let b1 := (bs.drop 15).take 1; let b15b := (bs.drop 16).take 15; let b8end := bs.drop 31
  have hl15a : b15a.length = 15 := by simp [b15a, h]
  have hl1 : b1.length = 1 := by simp [b1, h]
  have hl15b : b15b.length = 15 := by simp [b15b, h]
  have hl8 : b8end.length = 8 := by simp [b8end, h]
  have hbs : bs = b15a ++ ((b1 ++ b15b) ++ b8end) := by
    dsimp only [b15a, b1, b15b, b8end]
    have hd16 : (bs.drop 15).drop 1 = bs.drop 16 := by rw [List.drop_drop]
    have hd31 : (bs.drop 16).drop 15 = bs.drop 31 := by rw [List.drop_drop]
    rw [List.append_assoc, ← hd31, List.take_append_drop 15 (bs.drop 16), ← hd16, List.take_append_drop 1 (bs.drop 15), List.take_append_drop 15 bs]
  refine ⟨b15a, b1, b15b, b8end, hl15a, hl1, hl15b, hl8, hbs, ?_⟩
  have ha1 : (b + 0x799#64) + 15#64 = b + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (b + 0x7a8#64) + 16#64 = b + 0x7b8#64 := by rw [BitVec.add_assoc]; rfl
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [hl15a, hl1, hl15b, hl8]), hl15a, ha1,
      ptsTo_append (by simp [hl1, hl15b, hl8]), (by simp [hl1, hl15b] : (b1 ++ b15b).length = 16), ha2]

private theorem ptsTo_reassoc_15_1_15 (b o0 o15 o16 : BitVec 64) {b15a b1 b15b : List (BitVec 8)}
    (ha : b15a.length = 15) (h1 : b1.length = 1) (hb : b15b.length = 15)
    (ho15 : o0 + 15#64 = o15 := by rfl) (ho16 : o15 + 1#64 = o16 := by rfl) :
    (ptsTo (b + o0) .full b15a ∗ ptsTo (b + o15) .full (b1 ++ b15b)) =
      (ptsTo (b + o0) .full (b15a ++ b1) ∗ ptsTo (b + o16) .full b15b) := by
  have hp1 : (b + o15) + 1#64 = b + o16 := by subst ho16; rw [BitVec.add_assoc]
  have hp2 : (b + o0) + 15#64 = b + o15 := by subst ho15; rw [BitVec.add_assoc]
  rw [ptsTo_append (by simp [h1, hb]), h1, hp1, ← sepConj_assoc]
  conv_rhs => rw [ptsTo_append (by simp [ha, h1]), ha, hp2]

private theorem ptsTo_39_fold_dst (b : BitVec 64) {bs b15a b1 b15b b8end : List (BitVec 8)}
    (hbs_eq : bs = b15a ++ ((b1 ++ b15b) ++ b8end))
    (ha : b15a.length = 15) (h1 : b1.length = 1) (hb : b15b.length = 15) (h8 : b8end.length = 8) :
    (ptsTo (b + 0x379#64) .full b15a ∗ ptsTo (b + 0x388#64) .full (b1 ++ b15b) ∗
      ptsTo (b + 0x398#64) .full b8end) = ptsTo (b + 0x379#64) .full bs := by
  have hp1 : (b + 0x379#64) + 15#64 = b + 0x388#64 := by rw [BitVec.add_assoc]; rfl
  have hp2 : (b + 0x388#64) + 16#64 = b + 0x398#64 := by rw [BitVec.add_assoc]; rfl
  conv_rhs => rw [hbs_eq, ptsTo_append (by simp [ha, h1, hb, h8]), ha, hp1,
    ptsTo_append (by simp [h1, hb, h8]), (by simp [h1, hb] : (b1 ++ b15b).length = 16), hp2]

private theorem split_v1_budget {u a b c tot : Nat} (h : u + (a + b + c) ≤ tot) :
    a ≤ tot - u ∧ ∀ p1, tot - u - a ≤ p1 → b ≤ p1 ∧ ∀ p2, p1 - b ≤ p2 → c ≤ p2 :=
  ⟨by omega, fun _ hp1 => ⟨by omega, fun _ hp2 => by omega⟩⟩

private theorem split_ok_budget {a b c d tot : Nat} (h : a + b + (c + d) ≤ tot) :
    a ≤ tot ∧ ∀ p3, tot - a ≤ p3 → b ≤ p3 ∧ ∀ p4, p3 - b ≤ p4 → c + d ≤ p4 :=
  ⟨by omega, fun _ hp3 => ⟨by omega, fun _ hp4 => by omega⟩⟩

private theorem decode_varint_length_le {xs ys : List (BitVec 8)} {v : BitVec 64}
    (h : decode_varint xs = .ok (v, ys)) : ys.length ≤ xs.length := by
  have hl : ∀ n a (bs : List (BitVec 8)), decodeVarintLoop n a bs = some (v, ys) → ys.length ≤ bs.length := by
    intro n a bs; induction bs generalizing n a with
    | nil => intro h0; cases h0
    | cons x xs' ih =>
      intro h0; rw [CryptoVerification.LibsignalSpqrV1.decodeVarintLoop.eq_2] at h0
      by_cases hb : (x &&& 0x80#8) = 0#8
      · simp only [hb, ↓reduceIte] at h0; injection h0 with hp; cases hp; exact Nat.le_succ _
      · simp only [hb, ↓reduceIte] at h0; by_cases hn : n + 1 = CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN
        · simp only [hn, ↓reduceIte] at h0; cases h0
        · simp only [hn, ↓reduceIte] at h0; exact Nat.le_succ_of_le (ih _ _ h0)
  rw [CryptoVerification.LibsignalSpqrV1.decode_varint.eq_1] at h
  cases hloop : decodeVarintLoop 0 0#64 xs with
  | none => rw [hloop] at h; cases h
  | some p => rw [hloop] at h; injection h with hp; subst hp; exact hl 0 0#64 xs hloop

/-! ## 2. V1 Continuation (`+0x318`) & Greater Continuation (`+0x25c`) -/

set_option maxHeartbeats 800000 in
private theorem recv_panic_v1_from_6d4 (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat) (rkPanicSN : Nat) (abortPre : SepProp)
    (rb cur6d4 : MachineRegs) (sn0 pa3 sa3 : Nat) (sretPtr idx64 : BitVec 64)
    (w : TopWitness F) (mp : MsgPreamble) (rOut : V1Recv spqrPolyApi (spqrAuthApi F))
    (ch1 : Chain) (sec1 : Nat → List (BitVec 8)) (R_rest : SepProp)
    (hpl : SpqrTopApiPlacement pl) (hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl)
    (hchain_recv_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN))
    (h16 : 16 ≤ (rb.sp - 0x1380#64).toNat) (hal : (rb.sp - 0x1380#64).toNat % 16 = 0)
    (hbnd : (rb.sp - 0x1380#64).toNat + 0x1380 < 2 ^ 64) (hsn_cf : d.chainFromSN ≤ sn0 - 0x1380)
    (hsn_cae : d.chainAddEpochSN ≤ sn0 - 0x1380) (hsn_rkp : rkPanicSN ≤ sn0 - 0x1380)
    (hw3_idx : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 idx64)) = mp.index)
    (hep_nz : mp.epoch ≠ 0#64) (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
    (hadd : (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1)
    (hok1 : ChainOk F w.authKey w.dir sec1 w.sendCtr w.recvSet ch1) (hsm1 : RecvSmallTight ch1)
    (hrk_pan : (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true)
    (hcf_pa : d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? ≤ pa3)
    (hrest_pa4 : ∀ p4, pa3 - d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? ≤ p4 →
      (match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) + rkPanicPhys ch1 (mp.epoch - 1#64) mp.index ≤ p4)
    (hcf_sa : d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? ≤ sa3)
    (hrest_sa4 : ∀ s4, sa3 - d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? ≤ s4 →
      (match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) + rkPanicSlots ch1 (mp.epoch - 1#64) mp.index ≤ s4)
    (hs4 : cur6d4.sp = rb.sp - 0x1380#64) (hx29_4 : cur6d4.x29 = rb.sp - 0x60#64) (hx19_4 : cur6d4.x19 = sretPtr)
    (hx21_4 : cur6d4.x21 = idx64) (hx22_4 : cur6d4.x22 = mp.epoch) (hx24_4 : cur6d4.x24 = (rb.sp - 0x1380#64) + 0x790#64)
    (hx25_4 : cur6d4.x25 = (rb.sp - 0x1380#64) + 0x160#64) (hx26_4 : cur6d4.x26 = (rb.sp - 0x1380#64) + 0xef8#64)
    (hx27_4 : cur6d4.x27 = (rb.sp - 0x1380#64) + 0x790#64) (hx28_4 : cur6d4.x28 = 0#64) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x6d4#64)
      (ctx ∗ regsOwn cur6d4 ∗ StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380) ∗
        StatesRecvResultOwn m.Block ((rb.sp - 0x1380#64) + 0x790#64) .full (.ok rOut) ∗
        OptVersionNegotiationPBOwn m.Block ((rb.sp - 0x1380#64) + 0x160#64) .full w.vn? ∗
        OptChainPBOwn m.Block ((rb.sp - 0x1380#64) + 0x190#64) .full (w.ch?.map Chain.intoPb) ∗
        ptsToUninit ((rb.sp - 0x1380#64) + 0x3a0#64) (0x790 - 0x3a0) ∗
        ptsToUninit ((rb.sp - 0x1380#64) + 0xb50#64) 0x3a8 ∗ ptsToUninit ((rb.sp - 0x1380#64) + 0x1298#64) 0x58 ∗
        m.Heap pa3 sa3 ∗ abortPre ∗ R_rest) (fun _ => ⌜False⌝) := by
  let fp := rb.sp - 0x60#64; have hven_700 := hpl.ven_0x700; have hven_748 := hpl.ven_0x748
  have hven_7bc := hpl.ven_0x7bc; have hven_7d4 := hpl.ven_0x7d4
  have hfp_sub : ∀ (off1 off2 : BitVec 64), (0x1320#64 : BitVec 64) - off1 = off2 → fp - off1 = (rb.sp - 0x1380#64) + off2 := by
    intro off1 off2 ho; rw [← ho]; dsimp only [fp]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_assoc rb.sp (-0x1380#64) 0x1320#64]; rfl
  obtain ⟨h160_nz, h160_al, _⟩ := spF_off_ok 0x160 0x160 h16 hal hbnd; obtain ⟨h190_nz, h190_al, h190_bnd50⟩ := spF_off_ok 0x190 0x50 h16 hal hbnd
  obtain ⟨h3d0_nz, h3d0_al, _⟩ := spF_off_ok 0x3d0 0x3a0 h16 hal hbnd; obtain ⟨h790_nz3, h790_al3, _⟩ := spF_off_ok 0x790 0x3c0 h16 hal hbnd
  obtain ⟨h1298_nz, h1298_al, h1298_bnd58⟩ := spF_off_ok 0x1298 0x58 h16 hal hbnd
  conv in regsOwn _ => rw [show cur6d4 = { cur6d4 with
      sp := rb.sp - 0x1380#64, x29 := fp, x19 := sretPtr, x21 := idx64, x22 := mp.epoch,
      x24 := (rb.sp - 0x1380#64) + 0x790#64, x25 := (rb.sp - 0x1380#64) + 0x160#64,
      x26 := (rb.sp - 0x1380#64) + 0xef8#64, x27 := (rb.sp - 0x1380#64) + 0x790#64, x28 := 0#64 } by
    cases cur6d4; dsimp [fp] at hs4 hx29_4 hx19_4 hx21_4 hx22_4 hx24_4 hx25_4 hx26_4 hx27_4 hx28_4 ⊢
    subst hs4 hx29_4 hx19_4 hx21_4 hx22_4 hx24_4 hx25_4 hx26_4 hx27_4 hx28_4; rfl]
  dsimp only [StatesRecvResultOwn]
  rw [show ((rb.sp - 0x1380#64) + 0x790#64) + 0x3a0#64 = (rb.sp - 0x1380#64) + 0xb30#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (statesOwn_unpack_word0 m.Block ((rb.sp - 0x1380#64) + 0x790#64) rOut.state) ?_
  refine reaches_exists_4th fun stW0' => reaches_exists_4th fun stTail' => reaches_exists_4th fun Hst' => ?_
  simp only [sepConj_assoc]; refine reaches_pure_head_4th fun ⟨_, hstW0'_ne, hst920', _⟩ => ?_
  have h798' : ((rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (rb.sp - 0x1380#64) + 0x798#64 := by rw [BitVec.add_assoc]; rfl
  rw [h798', ptsTo_920_split_24_896 (rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 hst920']
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (optEpochSecretOwn_unpack m.Block ((rb.sp - 0x1380#64) + 0xb30#64) rOut.key) ?_
  refine reaches_exists_4th fun epW0 => reaches_exists_4th fun epW1 => reaches_exists_4th fun epQ2 => ?_
  simp only [sepConj_assoc]; refine reaches_pure_head_4th fun hep_iff => ?_
  have hb38 : ((rb.sp - 0x1380#64) + 0xb30#64) + 8#64 = (rb.sp - 0x1380#64) + 0xb38#64 := by rw [BitVec.add_assoc]; rfl
  have hb40 : ((rb.sp - 0x1380#64) + 0xb30#64) + 16#64 = (rb.sp - 0x1380#64) + 0xb40#64 := by rw [BitVec.add_assoc]; rfl
  rw [hb38, hb40,
      split_uninit_off (rb.sp - 0x1380#64) 0x3a0#64 0x3c0#64 0x20 (0x790 - 0x3c0) (0x790 - 0x3a0),
      split_uninit_off (rb.sp - 0x1380#64) 0x3c0#64 0x3d0#64 0x10 (0x790 - 0x3d0) (0x790 - 0x3c0),
      split_uninit_off (rb.sp - 0x1380#64) 0x3d0#64 0x3f0#64 0x20 (0x790 - 0x3f0) (0x790 - 0x3d0),
      split_uninit_off (rb.sp - 0x1380#64) 0x3f0#64 0x770#64 0x380 0x20 (0x790 - 0x3f0),
      split_uninit_off (rb.sp - 0x1380#64) 0x770#64 0x788#64 24 8 0x20,
      split_uninit_off (rb.sp - 0x1380#64) 0x770#64 0x780#64 16 8 24,
      split_uninit_off (rb.sp - 0x1380#64) 0x3d0#64 0x3d8#64 8 24 0x20,
      split_uninit_off (rb.sp - 0x1380#64) 0x3d8#64 0x3e8#64 16 8 24]
  have hd896' : (stTail'.drop 24).length = 896 := by simp [hst920']
  have h3f0_bnd : ((rb.sp - 0x1380#64) + 0x3f0#64).toNat + 896 ≤ 2 ^ 64 := (spF_off_ok 0x3f0 896 h16 hal hbnd).2.2
  have h7b0_bnd' : ((rb.sp - 0x1380#64) + 0x7b0#64).toNat + 896 ≤ 2 ^ 64 := (spF_off_ok 0x7b0 896 h16 hal hbnd).2.2
  have hx9_ff : ((rb.sp - 0x1380#64) + 0x2d9#64) + 0xff#64 = (rb.sp - 0x1380#64) + 0x3d8#64 := by rw [BitVec.add_assoc]; rfl
  rw [← h798']; simp only [sepConj_assoc]
  sym_steps to 0x6ec; sym_branch hbeq_sr
  · exfalso; rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hstW0'_ne)] at hbeq_sr; cases hbeq_sr
  · sym_steps; rw [h798']
    sym_call (d.memcpy_ok .full (stTail'.drop 24))
    rw [← hx9_ff]; sym_steps to 0x72c; rw [hx9_ff]
    sym_branch hcbz_ep
    · exact absurd (by simpa [beq_iff_eq] using hcbz_ep) hep_nz
    · refine reaches_front3 ctx (regsOwn _) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
      refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x770#64) 16 (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0x780#64) 8 (by sep_frame; exact Entails.rfl) $
        reaches_forget_u64_4th ((rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7b0#64) 896 (by sep_frame; exact Entails.rfl) (hlen := hd896') $
        reaches_forget_u64_4th ((rb.sp - 0x1380#64) + 0xb30#64) (by sep_frame; exact Entails.rfl) $
        reaches_forget_u64_4th ((rb.sp - 0x1380#64) + 0xb38#64) (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0xb40#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x770#64 0x780#64 16 8 24 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x770#64 0x788#64 24 8 0x20 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 896 0x3a0 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb30#64 0xb38#64 8 8 16 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb30#64 0xb40#64 16 16 0x20 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0xb30#64 0x3a0 0x20 0x3c0 (by sep_frame; exact Entails.rfl) ?_
      rw [split_uninit_off (rb.sp - 0x1380#64) 0x790#64 0x7e8#64 0x58 (0x3c0 - 0x58) 0x3c0]
      have h790_bnd58 : ((rb.sp - 0x1380#64) + 0x790#64).toNat + 0x58 ≤ 2 ^ 64 := (spF_off_ok 0x790 0x58 h16 hal hbnd).2.2
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (optVnPB_to_word m.Block ((rb.sp - 0x1380#64) + 0x160#64) w.vn?) ?_
      refine reaches_exists_4th fun vnW2 => ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (optVnWordOwn_split_ref m.Block ((rb.sp - 0x1380#64) + 0x160#64) vnW2 w.vn? h160_nz h160_al) ?_
      refine reaches_exists_4th fun optVnPtr => ?_
      simp only [sepConj_assoc]
      refine reaches_pure_head_4th fun ⟨_, hopt_eq⟩ => ?_
      sym_steps
      refine reaches_entails_4th (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
        (sepImp_mp_symm (ptsToU64 ((rb.sp - 0x1380#64) + 0x160#64) (.own Qp.half) vnW2)
          (OptVnRefOwn m.Block optVnPtr (.own Qp.half) w.vn? ∗
            OptVnHalfResidualOwn m.Block ((rb.sp - 0x1380#64) + 0x160#64) vnW2 w.vn?)) ?_
      simp only [sepConj_assoc]
      have hx2_cf : (if (vnW2 + 1#64 == 0#64) then 0#64 else (rb.sp - 0x1380#64) + 0x160#64) = optVnPtr := by
        rw [hopt_eq]; by_cases hn : vnW2 = vecNoneNicheWord
        · subst hn; rfl
        · simp only [hn, ↓reduceIte, beq_false_of_ne (add_one_ne_zero_of_ne_niche hn), Bool.false_eq_true]
      rw [hx2_cf]
      sym_call (d.chain_from_ok ((rb.sp - 0x1380#64) + 0x790#64) ((rb.sp - 0x1380#64) + 0x190#64)
        optVnPtr (.own Qp.half) (w.ch?.map Chain.intoPb) w.vn? pa3 sa3)
      refine reaches_unpack_budget_4th fun pa4 sa4 ⟨hpa4, hsa4⟩ => ?_
      rw [hcf]; dsimp only [ChainResultOwn]
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (chainOwn_unpack_word0 m.Block ((rb.sp - 0x1380#64) + 0x790#64) w.chE) ?_
      refine reaches_exists_4th fun chW0 => reaches_exists_4th fun chTail80 => reaches_exists_4th fun HchE => ?_
      simp only [sepConj_assoc]
      refine reaches_pure_head_4th fun ⟨_, hchW0_ne, hch80_len, hch_rec⟩ => ?_
      have hx26_3c0 : ((rb.sp - 0x1380#64) + 0xef8#64) + 0x3c0#64 = (rb.sp - 0x1380#64) + 0x12b8#64 := by rw [BitVec.add_assoc]; rfl
      have hx26_3e0 : ((rb.sp - 0x1380#64) + 0xef8#64) + 0x3e0#64 = (rb.sp - 0x1380#64) + 0x12d8#64 := by rw [BitVec.add_assoc]; rfl
      have hfp88 := hfp_sub 0x88#64 0x1298#64 rfl
      have hfp80 := hfp_sub 0x80#64 0x12a0#64 rfl
      have hfp70 := hfp_sub 0x70#64 0x12b0#64 rfl
      have hfp38 := hfp_sub 0x38#64 0x12e8#64 rfl
      rw [h798', ptsTo_80_split_24_56 (rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 0x7c0#64 0x7d0#64 0x7e0#64 hch80_len,
          split_uninit_off (rb.sp - 0x1380#64) 0xb50#64 0xb68#64 24 (0x3a8 - 24) 0x3a8,
          split_uninit_off (rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 8 24,
          split_uninit_off (rb.sp - 0x1380#64) 0x1298#64 0x12a0#64 8 80 0x58,
          split_uninit_off (rb.sp - 0x1380#64) 0x12a0#64 0x12b0#64 16 64 80,
          split_uninit_off (rb.sp - 0x1380#64) 0x12b0#64 0x12b8#64 8 56 64,
          split_uninit_off (rb.sp - 0x1380#64) 0x12b8#64 0x12d8#64 32 24 56,
          split_uninit_off (rb.sp - 0x1380#64) 0x12d8#64 0x12e8#64 16 8 24]
      rw [← h798', ← hx26_3c0, ← hx26_3e0, ← hfp88, ← hfp80, ← hfp70, ← hfp38]
      simp only [sepConj_assoc]; sym_steps to 0x764; sym_branch hbeq_ch
      · exfalso; rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hchW0_ne)] at hbeq_ch; cases hbeq_ch
      · sym_steps to 0x7a0; rw [h798', hx26_3c0, hx26_3e0, hfp88, hfp80, hfp70, hfp38]
        refine reaches_front3 ctx (regsOwn _) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
        have hch_fold : (ptsTo ((rb.sp - 0x1380#64) + 0x1298#64) .full (leBytes64 chW0) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chTail80.take 24) 0)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x12b0#64) .full (leBytes64 (word64OfBytesLE ((chTail80.take 24).drop 16) 0)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x12b8#64) .full (leBytes128 (word128OfBytesLE (chTail80.drop 24) 0) ++ leBytes128 (word128OfBytesLE (chTail80.drop 24) 16)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x12d8#64) .full (leBytes128 (word128OfBytesLE (chTail80.drop 24) 32)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x12e8#64) .full (leBytes64 (word64OfBytesLE (chTail80.drop 24) 48)) ∗ HchE) ⊢
            ChainOwn m.Block ((rb.sp - 0x1380#64) + 0x1298#64) .full w.chE := by
          rw [ptsTo_pair128, show ((rb.sp - 0x1380#64) + 0x12b8#64) + 16#64 = (rb.sp - 0x1380#64) + 0x12c8#64 by rw [BitVec.add_assoc]; rfl]
          refine Entails.trans ?_ (hch_rec ((rb.sp - 0x1380#64) + 0x1298#64) h1298_bnd58)
          dsimp only [ptsToU64]
          rw [show ((rb.sp - 0x1380#64) + 0x1298#64) + 8#64 = (rb.sp - 0x1380#64) + 0x12a0#64 by rw [BitVec.add_assoc]; rfl,
              ptsTo_80_split_24_56 (rb.sp - 0x1380#64) 0x12a0#64 0x12b0#64 0x12b8#64 0x12c8#64 0x12d8#64 0x12e8#64 hch80_len]
          sep_perm
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hch_fold $
          reaches_forget_u64_4th ((rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) $
          reaches_forget_4th ((rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) $
          reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) $
          reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7b0#64) 16 (by sep_frame; exact Entails.rfl) $
          reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7c0#64) 16 (by sep_frame; exact Entails.rfl) $
          reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7d0#64) 16 (by sep_frame; exact Entails.rfl) $
          reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7e0#64) 8 (by sep_frame; exact Entails.rfl) $
          reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x7d0#64 0x7e0#64 16 8 24 (by sep_frame; exact Entails.rfl) $
          reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x7c0#64 0x7d0#64 16 24 40 (by sep_frame; exact Entails.rfl) $
          reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x7b0#64 0x7c0#64 16 40 56 (by sep_frame; exact Entails.rfl) $
          reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) $
          reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 32 (by sep_frame; exact Entails.rfl) $
          reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x7b0#64 32 56 88 (by sep_frame; exact Entails.rfl) ?_
        have h790_bnd20 : ((rb.sp - 0x1380#64) + 0x790#64).toNat + 0x20 ≤ 2 ^ 64 := (spF_off_ok 0x790 0x20 h16 hal hbnd).2.2
        rw [split_uninit_off (rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 0x38 0x58]
        have hkey_pa := hrest_pa4 pa4 hpa4; have hkey_sa := hrest_sa4 sa4 hsa4
        have hw3_orr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 idx64)) = mp.index := by simpa using hw3_idx
        cases hkey : rOut.key with
        | none =>
          have hep_niche : epW0 = vecNoneNicheWord := hep_iff.mpr hkey
          subst hep_niche; rw [hkey] at hadd hkey_pa hkey_sa; injection hadd with hch_eq; subst hch_eq
          dsimp only at hkey_pa hkey_sa; simp only [sepConj_assoc]
          sym_steps to 0x7c0; sym_steps; rw [hfp88]
          have hrk_pa : rkPanicPhys w.chE (mp.epoch - 1#64) mp.index ≤ pa4 := by omega
          have hrk_sa : rkPanicSlots w.chE (mp.epoch - 1#64) mp.index ≤ sa4 := by omega
          sym_call (hchain_recv_panic ((rb.sp - 0x1380#64) + 0x790#64) ((rb.sp - 0x1380#64) + 0x1298#64)
            w.chE (mp.epoch - 1#64) mp.index pa4 sa4 hok1 hsm1)
          exact reaches_false_of_call
        | some es =>
          have hep_ne : epW0 ≠ vecNoneNicheWord := fun h => by rw [hep_iff] at h; rw [h] at hkey; cases hkey
          rw [hkey] at hadd hkey_pa hkey_sa; dsimp only at hadd hkey_pa hkey_sa
          simp only [sepConj_assoc]; sym_branch hbeq_ep
          · exfalso; rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hep_ne)] at hbeq_ep; cases hbeq_ep
          · sym_steps; rw [hfp88]
            refine reaches_front3 ctx (regsOwn _) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
            have hespack : (ptsTo ((rb.sp - 0x1380#64) + 0x790#64) .full (leBytes64 epW0) ∗
                ptsTo ((rb.sp - 0x1380#64) + 0x798#64) .full (leBytes64 epW1) ∗
                ptsTo ((rb.sp - 0x1380#64) + 0x7a0#64) .full (leBytes128 epQ2) ∗
                OptEpochResidualOwn m.Block epW0 epW1 epQ2 (some es)) ⊢
                EpochSecretOwn m.Block ((rb.sp - 0x1380#64) + 0x790#64) .full es := by
              rw [show (rb.sp - 0x1380#64) + 0x798#64 = ((rb.sp - 0x1380#64) + 0x790#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
                  show (rb.sp - 0x1380#64) + 0x7a0#64 = ((rb.sp - 0x1380#64) + 0x790#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
              exact optEpochResidual_repack_some m.Block ((rb.sp - 0x1380#64) + 0x790#64) epW0 epW1 epQ2 es h790_bnd20
            refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hespack ?_
            have hae_pa : d.chainAddEpochPhys w.chE es ≤ pa4 := Nat.le_trans (Nat.le_add_right _ _) hkey_pa
            have hae_sa : d.chainAddEpochSlots w.chE es ≤ sa4 := Nat.le_trans (Nat.le_add_right _ _) hkey_sa
            sym_call (d.chain_add_epoch_ok ((rb.sp - 0x1380#64) + 0x1298#64) ((rb.sp - 0x1380#64) + 0x790#64) w.chE ch1 es pa4 sa4)
            refine reaches_unpack_budget_4th fun pa5 sa5 ⟨hpa5, hsa5⟩ => ?_
            simp only [sepConj_assoc]; sym_steps; rw [hfp88]
            have hrk_pa : rkPanicPhys ch1 (mp.epoch - 1#64) mp.index ≤ pa5 := by omega
            have hrk_sa : rkPanicSlots ch1 (mp.epoch - 1#64) mp.index ≤ sa5 := by omega
            sym_call (hchain_recv_panic ((rb.sp - 0x1380#64) + 0x790#64) ((rb.sp - 0x1380#64) + 0x1298#64)
              ch1 (mp.epoch - 1#64) mp.index pa5 sa5 hok1 hsm1)
            exact reaches_false_of_call

set_option maxHeartbeats 800000 in
/-- Steps `spqrRecvAtom` from `+0x318` on `mp.version = 1#8` through `Message::deserialize`,
`States::from_pb`, and either `States::recv` panic (`v1States`) or `Chain::recv_key` panic (`v1Chain`). -/
theorem recv_panic_v1_from_318 (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp)
    (rb cur318 : MachineRegs) (sn0 : Nat) (stateVecPtr sretPtr remPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs rest1 rest2 : List (BitVec 8)) (w : TopWitness F) (mp : MsgPreamble) (idx64 vnWord : BitVec 64)
    (R_frame : SepProp) (physAvail slotsAvail : Nat)
    (hpl : SpqrTopApiPlacement pl) (hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl)
    (hstates_panic : ∀ outPtr selfPtr msgPtr dqM st msg pa sa,
      BOk st → (st.recv K msg).isPanic = true →
      AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqM st msg abortPre
          pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN))
    (hchain_recv_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN))
    (h16 : 16 ≤ (rb.sp - 0x1380#64).toNat) (hal : (rb.sp - 0x1380#64).toNat % 16 = 0)
    (hbnd : (rb.sp - 0x1380#64).toNat + 0x1380 < 2 ^ 64) (hsn16 : 16 ≤ sn0 - 0x1380)
    (hsn_md : d.msgDeserSN ≤ sn0 - 0x1380) (hsn_fpb : d.statesFromPbSN ≤ sn0 - 0x1380)
    (hsn_sr : d.statesRecvSN ≤ sn0 - 0x1380) (hsn_cf : d.chainFromSN ≤ sn0 - 0x1380)
    (hsn_cae : d.chainAddEpochSN ≤ sn0 - 0x1380) (hsn_sp : statesPanicSN ≤ sn0 - 0x1380)
    (hsn_rkp : rkPanicSN ≤ sn0 - 0x1380) (hw : TopStateTightW F K stateBs w) (hmsg_lt61 : msgBs.length < 2 ^ 61)
    (hmp : msgPreamble msgBs = .ok mp) (hms_eq : msgBs = mp.version :: rest1)
    (hd1 : decode_varint rest1 = .ok (mp.epoch, rest2)) (hd2 : decode_varint rest2 = .ok (idx64, mp.remaining))
    (hw3_idx : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 idx64)) = mp.index)
    (hrem_ptr : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hdec_top : decodeState (spqrDeps F K) stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hphys : spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
      statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys rkPanicPhys stateBs msgBs ≤ physAvail)
    (hslots : spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
      statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots rkPanicSlots stateBs msgBs ≤ slotsAvail)
    (hv1 : mp.version = 1#8) (hs3 : cur318.sp = rb.sp - 0x1380#64) (hx29_3 : cur318.x29 = rb.sp - 0x60#64)
    (hx19_3 : cur318.x19 = sretPtr) (hx22_3 : cur318.x22 = mp.epoch) (hx21_3 : cur318.x21 = idx64)
    (hx24_3 : cur318.x24 = remPtr) (hx23_3 : cur318.x23 = BitVec.ofNat 64 mp.remaining.length)
    (hx27_3 : cur318.x27 = (rb.sp - 0x1380#64) + 0x790#64) (hcase_v1 : TopRecvPanicCase F K w mp) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x318#64)
      (ctx ∗ regsOwn cur318 ∗ StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380) ∗
        OptVnWordOwn m.Block (rb.sp - 0x1380#64) vnWord w.vn? ∗
        OptChainPBOwn m.Block ((rb.sp - 0x1380#64) + 0x30#64) .full (w.ch?.map Chain.intoPb) ∗
        OptPqRatchetInnerPBOwn m.Block ((rb.sp - 0x1380#64) + 0x80#64) .full (some (.v1 w.st.into_pb)) ∗
        ptsToUninit ((rb.sp - 0x1380#64) + 0x160#64) 0x11c0 ∗
        ptsTo remPtr dqMsg mp.remaining ∗
        m.Heap (physAvail - d.decodePhys stateBs) (slotsAvail - d.decodeSlots stateBs) ∗ abortPre ∗
        (ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn m.Block stateVecPtr dqSt stateBs ∗ R_frame))
      (fun _ => ⌜False⌝) := by
  let fp := rb.sp - 0x60#64; let pa := physAvail - d.decodePhys stateBs
  let sa := slotsAvail - d.decodeSlots stateBs; let statePb := topPb w.st w.vn? w.ch?
  have hven_324 := hpl.ven_0x324; have hven_618 := hpl.ven_0x618; have hven_66c := hpl.ven_0x66c
  have hven_6a8 := hpl.ven_0x6a8; have hven_6d0 := hpl.ven_0x6d0; have hrel := recvRelocFacts_ok F m.Block
  have hfp_sub : ∀ (off1 off2 : BitVec 64), (0x1320#64 : BitVec 64) - off1 = off2 → fp - off1 = (rb.sp - 0x1380#64) + off2 := by
    intro off1 off2 ho; rw [← ho]; dsimp only [fp]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        ← BitVec.add_assoc, BitVec.add_assoc rb.sp (-0x1380#64) 0x1320#64]; rfl
  obtain ⟨_, _, hsp0_bnd⟩ := spF_self_ok 0x160 h16 hal hbnd
  obtain ⟨_, _, h160_bnd⟩ := spF_off_ok 0x160 0x160 h16 hal hbnd
  obtain ⟨h1e0_nz, h1e0_al, h1e0_bnd⟩ := spF_off_ok 0x1e0 0xe0 h16 hal hbnd
  obtain ⟨h370_nz, h370_al, h370_bnd30⟩ := spF_off_ok 0x370 0x30 h16 hal hbnd
  obtain ⟨h790_nz3, h790_al3, h790_bnd3c0⟩ := spF_off_ok 0x790 0x3c0 h16 hal hbnd
  have h790_bnd30 : ((rb.sp - 0x1380#64) + 0x790#64).toNat + 0x30 ≤ 2 ^ 64 := (spF_off_ok 0x790 0x30 h16 hal hbnd).2.2
  obtain ⟨hb50_nz, hb50_al, _⟩ := spF_off_ok 0xb50 0x3a8 h16 hal hbnd
  obtain ⟨hef8_nz, hef8_al, hef8_bnd3a0⟩ := spF_off_ok 0xef8 0x3a0 h16 hal hbnd
  unfold spqrRecvPanicBranchCost at hphys hslots
  rw [hmp, hdec_top] at hphys hslots; dsimp only at hphys hslots
  have hpack_pq : (OptVnWordOwn m.Block (rb.sp - 0x1380#64) vnWord w.vn? ∗
      OptChainPBOwn m.Block ((rb.sp - 0x1380#64) + 0x30#64) .full (w.ch?.map Chain.intoPb) ∗
      OptPqRatchetInnerPBOwn m.Block ((rb.sp - 0x1380#64) + 0x80#64) .full (some (.v1 w.st.into_pb))) ⊢
      PqRatchetStatePBOwn m.Block (rb.sp - 0x1380#64) .full (pbToPqRatchetState statePb) := by
    unfold PqRatchetStatePBOwn pbToPqRatchetState; dsimp only [statePb, topPb]
    exact pure_sepConj_intro_left hsp0_bnd (sepConj_mono_left _ (optVnWord_to_pb m.Block (rb.sp - 0x1380#64) vnWord w.vn?))
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_pq ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (hrel.reloc_pq_pb (pbToPqRatchetState statePb) (rb.sp - 0x1380#64) hsp0_bnd) ?_
  refine reaches_exists_4th fun pqBs => reaches_exists_4th fun Hpq => ?_
  simp only [sepConj_assoc]
  refine reaches_pull_pure_any (pqBs.length = 352 ∧ ∀ dst : BitVec 64, dst.toNat + 0x160 ≤ 2 ^ 64 →
      (ptsTo dst .full pqBs ∗ Hpq) ⊢ PqRatchetStatePBOwn m.Block dst .full (pbToPqRatchetState statePb))
    (by sep_frame; exact Entails.rfl) fun ⟨hpq_len, hpq_rec⟩ => ?_
  rw [split_uninit_off (rb.sp - 0x1380#64) 0x160#64 0x2c0#64 0x160 0x1060 0x11c0]
  conv in regsOwn _ => rw [show cur318 = { cur318 with sp := rb.sp - 0x1380#64, x29 := fp, x19 := sretPtr, x27 := (rb.sp - 0x1380#64) + 0x790#64 } by
    cases cur318; dsimp [fp] at hs3 hx29_3 hx19_3 hx27_3 ⊢; subst hs3 hx29_3 hx19_3 hx27_3; rfl]
  simp only [sepConj_assoc]; sym_steps
  try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 352#64) = 352#64 from rfl]
  have hlen_pq : pqBs.length = (352#64 : BitVec 64).toNat := hpq_len
  sym_call (d.memcpy_ok .full pqBs)
  refine reaches_forget_4th (rb.sp - 0x1380#64) 0x160 (by sep_frame; exact Entails.rfl) ?_ (hlen := hpq_len)
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hpq_rec _ h160_bnd) ?_
  unfold PqRatchetStatePBOwn pbToPqRatchetState; dsimp only [statePb, topPb, Option.map]
  refine reaches_pull_pure_any (((rb.sp - 0x1380#64) + 0x160#64).toNat + 0x160 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  have ha190 : ((rb.sp - 0x1380#64) + 0x160#64) + 0x30#64 = (rb.sp - 0x1380#64) + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  have ha1e0 : ((rb.sp - 0x1380#64) + 0x160#64) + 0x80#64 = (rb.sp - 0x1380#64) + 0x1e0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha190, ha1e0]; sym_bind_regs rPostPq
  refine reaches_front4 ctx (regsOwn rPostPq) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380))
    (OptPqRatchetInnerPBOwn m.Block ((rb.sp - 0x1380#64) + 0x1e0#64) .full (some (.v1 w.st.into_pb)))
    (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
  refine hrel.inner_word0 h1e0_bnd fun w8_0 bs216 Hin1 hbs216 hw8_iff _ hrec_in1 => ?_
  have hw8_ne : w8_0 ≠ nicheMinus3Word := fun hz => by cases hw8_iff.mp hz
  have hw8_add : w8_0 + 3#64 ≠ 0#64 := by
    unfold nicheMinus3Word at hw8_ne; intro hz; apply hw8_ne
    have := congrArg (· - 3#64) hz; simpa [BitVec.add_sub_cancel] using this
  have hw8_bne : (w8_0 + 3#64 != 0#64) = true := bne_iff_ne.mpr hw8_add
  unfold ptsToU64
  sym_steps to 0x604
  have hrec_pb : (ptsTo ((rb.sp - 0x1380#64) + 0x1e0#64) .full (leBytes64 w8_0) ∗
      ptsTo (((rb.sp - 0x1380#64) + 0x1e0#64) + 8#64) .full bs216 ∗ Hin1) ⊢
      V1StatePBOwn m.Block ((rb.sp - 0x1380#64) + 0x1e0#64) .full w.st.into_pb := by
    have h := hrec_in1 _ h1e0_bnd; unfold OptPqRatchetInnerPBOwn at h; exact h
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hrec_pb ?_
  have hv1_comm : ∃ sckaMsg, Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg ∧
      States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st ∧
      ((w.st.recv K sckaMsg).isPanic = true ∨
        ∃ rOut ch1 secret1, w.st.recv K sckaMsg = .ok rOut ∧ mp.epoch ≠ 0#64 ∧
          chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE ∧
          (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1 ∧
          ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1 ∧ RecvSmallTight ch1 ∧
          (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true) := by
    cases hcase_v1 with
    | greater hgt => exfalso; rw [hv1] at hgt; exact absurd hgt (by decide)
    | v1States sckaMsg _ hdes hfp hpan => exact ⟨sckaMsg, hdes, hfp, .inl hpan⟩
    | v1Chain sckaMsg rOut ch1 sec1 _ hdes hfp hsr hep_nz hcf hadd hok1 hsm1 hpan =>
      exact ⟨sckaMsg, hdes, hfp, .inr ⟨rOut, ch1, sec1, hsr, hep_nz, hcf, hadd, hok1, hsm1, hpan⟩⟩
  obtain ⟨sckaMsg, hdes, hfp, hv1_br⟩ := hv1_comm
  rw [hv1] at hphys hslots; simp only [↓reduceIte, topPb] at hphys hslots
  rw [hdes] at hphys hslots; dsimp only at hphys hslots
  rw [hfp] at hphys hslots; dsimp only at hphys hslots
  obtain ⟨hmd_pa, hrest_pa⟩ := split_v1_budget hphys
  obtain ⟨hmd_sa, hrest_sa⟩ := split_v1_budget hslots
  clear hphys hslots
  have hrem_lt61 : mp.remaining.length < 2 ^ 61 :=
    Nat.lt_of_le_of_lt (by rw [hms_eq, List.length_cons]; have := decode_varint_length_le hd1; have := decode_varint_length_le hd2; omega) hmsg_lt61
  rw [split_uninit_off (rb.sp - 0x1380#64) 0x2c0#64 0x790#64 0x4d0 (0x1320 - 0x790) 0x1060,
      split_uninit_off (rb.sp - 0x1380#64) 0x790#64 0x7c0#64 0x30 (0x1320 - 0x7c0) (0x1320 - 0x790)]
  simp only [sepConj_assoc]; sym_steps
  rw [hx22_3, hx24_3, hx23_3]
  sym_call (d.msg_deserialize_ok ((rb.sp - 0x1380#64) + 0x790#64) remPtr dqMsg mp.epoch mp.remaining pa sa)
  refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
  rw [hdes]; dsimp only [MessageDeserializeOutOwnCt1AckByte]
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (messageOwnCt1AckByte_unpack_tag_tail39 ((rb.sp - 0x1380#64) + 0x790#64) sckaMsg) ?_
  refine reaches_exists_4th fun msgTag => reaches_exists_4th fun tail39 => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_head_4th fun ⟨_, htag_ne, htail39, hmsg_rec⟩ => ?_
  have h798 : ((rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (rb.sp - 0x1380#64) + 0x798#64 := by rw [BitVec.add_assoc]; rfl
  have h799 : ((rb.sp - 0x1380#64) + 0x790#64) + 9#64 = (rb.sp - 0x1380#64) + 0x799#64 := by rw [BitVec.add_assoc]; rfl
  have hx27_18 : ((rb.sp - 0x1380#64) + 0x790#64) + 0x18#64 = (rb.sp - 0x1380#64) + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_ef : ((rb.sp - 0x1380#64) + 0x2c0#64) + 0xef#64 = (rb.sp - 0x1380#64) + 0x3af#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_b9 : ((rb.sp - 0x1380#64) + 0x2c0#64) + 0xb9#64 = (rb.sp - 0x1380#64) + 0x379#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_c8 : ((rb.sp - 0x1380#64) + 0x2c0#64) + 0xc8#64 = (rb.sp - 0x1380#64) + 0x388#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨b15a, b1, b15b, b8end, hl15a, hl1, hl15b, hl8', htail_eq, h39_split⟩ :=
    ptsTo_39_split_exists (rb.sp - 0x1380#64) htail39
  rw [h798, h799, h39_split]
  have hl_q0 : (b1 ++ b15b).length = 16 := by simp [hl1, hl15b]
  have hl_q1 : (b15a ++ b1).length = 16 := by simp [hl15a, hl1]
  rw [split_uninit_off (rb.sp - 0x1380#64) 0x2c0#64 0x370#64 0xb0 (0x790 - 0x370) 0x4d0,
      split_uninit_off (rb.sp - 0x1380#64) 0x370#64 0x378#64 8 (0x790 - 0x378) (0x790 - 0x370),
      split_uninit_off (rb.sp - 0x1380#64) 0x378#64 0x379#64 1 (0x790 - 0x379) (0x790 - 0x378),
      split_uninit_off (rb.sp - 0x1380#64) 0x379#64 0x389#64 16 (0x790 - 0x389) (0x790 - 0x379),
      split_uninit_off (rb.sp - 0x1380#64) 0x389#64 0x398#64 15 (0x790 - 0x398) (0x790 - 0x389),
      split_uninit_off (rb.sp - 0x1380#64) 0x398#64 0x3a0#64 8 (0x790 - 0x3a0) (0x790 - 0x398),
      split_uninit_off (rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 15 (0x790 - 0x3af) (0x790 - 0x3a0),
      split_uninit_off (rb.sp - 0x1380#64) 0x3af#64 0x3bf#64 16 (0x790 - 0x3bf) (0x790 - 0x3af)]
  simp only [sepConj_assoc]; sym_steps to 0x624; sym_branch hbeq_ff
  · exfalso; change (BitVec.zeroExtend 32 msgTag == 0xff#32) = true at hbeq_ff
    rw [tag_cmp_ff_false htag_ne] at hbeq_ff; cases hbeq_ff
  · rw [← hx27_18]; sym_steps to 0x62c; rw [hx27_18]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (Entails.of_eq (ptsTo_reassoc_15_1_15 (rb.sp - 0x1380#64) 0x799#64 0x7a8#64 0x7a9#64 hl15a hl1 hl15b)) ?_
    rw [← h799, ← hx10_ef]; simp only [sepConj_assoc]; sym_steps to 0x64c
    rw [h799, hx10_ef, leBytes128_word128_eq hl_q0]
    have h3af_split : ptsTo ((rb.sp - 0x1380#64) + 0x3af#64) .full (b1 ++ b15b) =
        (ptsTo ((rb.sp - 0x1380#64) + 0x3af#64) .full b1 ∗ ptsTo ((rb.sp - 0x1380#64) + 0x3b0#64) .full b15b) := by
      rw [ptsTo_append (by simp [hl1, hl15b]), hl1, show ((rb.sp - 0x1380#64) + 0x3af#64) + 1#64 = (rb.sp - 0x1380#64) + 0x3b0#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq h3af_split) ?_
    refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x3af#64) 1 (by sep_frame; exact Entails.rfl) ?_ hl1
    refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 15 1 16 (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x654; rw [leBytes128_word128_eq hl_q1]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (Entails.of_eq (ptsTo_reassoc_15_1_15 (rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 0x3b0#64 hl15a hl1 hl15b).symm) ?_
    rw [← hx10_ef, ← hx10_b9]; simp only [sepConj_assoc]; sym_steps to 0x668
    rw [hx10_ef, hx10_b9, leBytes128_word128_eq hl_q1, ← bytes_eq_leBytes64 hl8']
    have h379_split : ptsTo ((rb.sp - 0x1380#64) + 0x379#64) .full (b15a ++ b1) =
        (ptsTo ((rb.sp - 0x1380#64) + 0x379#64) .full b15a ∗ ptsTo ((rb.sp - 0x1380#64) + 0x388#64) .full b1) := by
      rw [ptsTo_append (by simp [hl15a, hl1]), hl15a, show ((rb.sp - 0x1380#64) + 0x379#64) + 15#64 = (rb.sp - 0x1380#64) + 0x388#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq h379_split) ?_
    refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x388#64) 1 (by sep_frame; exact Entails.rfl) ?_ hl1
    refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x388#64 0x389#64 1 15 16 (by sep_frame; exact Entails.rfl) ?_
    rw [← hx10_c8]; sym_steps; rw [hx10_c8, leBytes128_word128_eq hl_q0]
    have hmsg_fold : (ptsTo ((rb.sp - 0x1380#64) + 0x370#64) .full (leBytes64 sckaMsg.epoch) ∗
        ptsTo ((rb.sp - 0x1380#64) + 0x378#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 msgTag)] ∗
        ptsTo ((rb.sp - 0x1380#64) + 0x379#64) .full b15a ∗
        ptsTo ((rb.sp - 0x1380#64) + 0x388#64) .full (b1 ++ b15b) ∗
        ptsTo ((rb.sp - 0x1380#64) + 0x398#64) .full b8end) ⊢
        MessageOwnCt1AckByte ((rb.sp - 0x1380#64) + 0x370#64) .full sckaMsg := by
      have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 msgTag) = msgTag := by ext i hi; simp
      have ha378 : ((rb.sp - 0x1380#64) + 0x370#64) + 8#64 = (rb.sp - 0x1380#64) + 0x378#64 := by rw [BitVec.add_assoc]; rfl
      have ha379 : ((rb.sp - 0x1380#64) + 0x370#64) + 9#64 = (rb.sp - 0x1380#64) + 0x379#64 := by rw [BitVec.add_assoc]; rfl
      dsimp only [ptsToU64, ptsToU8] at hmsg_rec
      rw [htr8, ptsTo_39_fold_dst (rb.sp - 0x1380#64) htail_eq hl15a hl1 hl15b hl8', ← ha378, ← ha379]
      exact hmsg_rec ((rb.sp - 0x1380#64) + 0x370#64) h370_bnd30
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hmsg_fold $
      reaches_forget_4th ((rb.sp - 0x1380#64) + 0x3a0#64) 15 (by sep_frame; exact Entails.rfl) (hlen := hl15a) $
      reaches_forget_4th ((rb.sp - 0x1380#64) + 0x3af#64) 16 (by sep_frame; exact Entails.rfl) (hlen := hl_q0) $
      reaches_forget_u64_4th ((rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) $
      reaches_forget_4th ((rb.sp - 0x1380#64) + 0x798#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) (hlen := rfl) $
      reaches_forget_4th ((rb.sp - 0x1380#64) + 0x799#64) 16 (by sep_frame; exact Entails.rfl) (hlen := hl_q1) $
      reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7a9#64) 15 (by sep_frame; exact Entails.rfl) (hlen := hl15b) $
      reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7b8#64) 8 (by sep_frame; exact Entails.rfl) (hlen := hl8') $
      reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x7a9#64 0x7b8#64 15 8 23 (by sep_frame; exact Entails.rfl) $
      reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x799#64 0x7a9#64 16 23 39 (by sep_frame; exact Entails.rfl) $
      reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x798#64 0x799#64 1 39 40 (by sep_frame; exact Entails.rfl) $
      reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x798#64 8 40 0x30 (by sep_frame; exact Entails.rfl) $
      reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x7c0#64 0x30 (0x1320 - 0x7c0) (0x1320 - 0x790) (by sep_frame; exact Entails.rfl) $
      reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 15 16 0x1f (by sep_frame; exact Entails.rfl) $
      reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x3a0#64 0x3bf#64 0x1f (0x790 - 0x3bf) (0x790 - 0x3a0) (by sep_frame; exact Entails.rfl) ?_
    rw [split_uninit_off (rb.sp - 0x1380#64) 0x790#64 0xb50#64 0x3c0 (0x1320 - 0xb50) (0x1320 - 0x790),
        split_uninit_off (rb.sp - 0x1380#64) 0xb50#64 0xef0#64 0x3a0 (0x1320 - 0xef0) (0x1320 - 0xb50),
        split_uninit_off (rb.sp - 0x1380#64) 0xef0#64 0xef8#64 8 (0x1320 - 0xef8) (0x1320 - 0xef0),
        split_uninit_off (rb.sp - 0x1380#64) 0xef8#64 0x1298#64 0x3a0 0x88 (0x1320 - 0xef8),
        split_uninit_off (rb.sp - 0x1380#64) 0x1298#64 0x12f0#64 0x58 0x30 0x88,
        split_uninit_off (rb.sp - 0x1380#64) 0x12f0#64 0x1308#64 24 24 0x30,
        split_uninit_off (rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 8 24]
    simp only [sepConj_assoc]
    obtain ⟨hfpb_pa, hrest_pa2⟩ := hrest_pa pa1 hpa1
    obtain ⟨hfpb_sa, hrest_sa2⟩ := hrest_sa sa1 hsa1
    sym_call (d.states_from_pb_ok ((rb.sp - 0x1380#64) + 0x1e0#64) ((rb.sp - 0x1380#64) + 0xb50#64) w.st.into_pb pa1 sa1)
    refine reaches_unpack_budget_4th fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
    refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x1e0#64 0x2c0#64 0xe0 0xb0 0x190 (by sep_frame; exact Entails.rfl) ?_
    rw [hfp]; dsimp only [StatesResultOwn]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (statesOwn_unpack_word0 m.Block ((rb.sp - 0x1380#64) + 0xb50#64) w.st) ?_
    refine reaches_exists_4th fun stW0 => reaches_exists_4th fun stTail => reaches_exists_4th fun Hst => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun ⟨_, hstW0_ne, hst920, hst_rec⟩ => ?_
    have hb58 : ((rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (rb.sp - 0x1380#64) + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
    have ha_ef8 : ((rb.sp - 0x1380#64) + 0xef8#64) + 8#64 = (rb.sp - 0x1380#64) + 0xf00#64 := by rw [BitVec.add_assoc]; rfl
    rw [hb58, ptsTo_920_split_24_896 (rb.sp - 0x1380#64) 0xb58#64 0xb68#64 0xb70#64 hst920,
        split_uninit_off (rb.sp - 0x1380#64) 0xef8#64 0xf18#64 0x20 0x380 0x3a0,
        split_uninit_off (rb.sp - 0x1380#64) 0xef8#64 0xf00#64 8 24 0x20,
        split_uninit_off (rb.sp - 0x1380#64) 0xf00#64 0xf10#64 16 8 24]
    have hd896 : (stTail.drop 24).length = 896 := by simp [hst920]
    have hf18_bnd : ((rb.sp - 0x1380#64) + 0xf18#64).toNat + 896 ≤ 2 ^ 64 := (spF_off_ok 0xf18 896 h16 hal hbnd).2.2
    have hb70_bnd : ((rb.sp - 0x1380#64) + 0xb70#64).toNat + 896 ≤ 2 ^ 64 := (spF_off_ok 0xb70 896 h16 hal hbnd).2.2
    have hfp30 := hfp_sub 0x30#64 0x12f0#64 rfl
    have hfp20 := hfp_sub 0x20#64 0x1300#64 rfl
    rw [← hb58, ← hfp30, ← hfp20]; simp only [sepConj_assoc]
    sym_steps to 0x68c; sym_branch hbeq_fp
    · exfalso; rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hstW0_ne)] at hbeq_fp; cases hbeq_fp
    · sym_steps; rw [hb58]
      sym_call (d.memcpy_ok .full (stTail.drop 24))
      rw [← ha_ef8]; sym_steps; rw [ha_ef8, hfp30, hfp20]
      refine reaches_front3 ctx (regsOwn _) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
      have hst_fold : (ptsTo ((rb.sp - 0x1380#64) + 0xef8#64) .full (leBytes64 stW0) ∗
          ptsTo ((rb.sp - 0x1380#64) + 0xf00#64) .full (leBytes128 (word128OfBytesLE (stTail.take 24) 0)) ∗
          ptsTo ((rb.sp - 0x1380#64) + 0xf10#64) .full (leBytes64 (word64OfBytesLE ((stTail.take 24).drop 16) 0)) ∗
          ptsTo ((rb.sp - 0x1380#64) + 0xf18#64) .full (stTail.drop 24) ∗ Hst) ⊢
          StatesOwn m.Block ((rb.sp - 0x1380#64) + 0xef8#64) .full w.st := by
        refine Entails.trans ?_ (hst_rec ((rb.sp - 0x1380#64) + 0xef8#64) hef8_bnd3a0)
        dsimp only [ptsToU64]; rw [ha_ef8, ptsTo_920_split_24_896 (rb.sp - 0x1380#64) 0xf00#64 0xf10#64 0xf18#64 hst920]; sep_perm
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hst_fold ?_
      refine reaches_forget_u64_4th ((rb.sp - 0x1380#64) + 0xb50#64) (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0xb58#64) 16 (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0xb68#64) 8 (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0xb70#64) 896 (by sep_frame; exact Entails.rfl) (hlen := hd896) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0x12f0#64) 16 (by sep_frame; exact Entails.rfl) $
        reaches_forget_4th ((rb.sp - 0x1380#64) + 0x1300#64) 8 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 8 24 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 24 0x20 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb50#64 0xb70#64 0x20 896 0x3a0 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb50#64 0xef0#64 0x3a0 8 0x3a8 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 8 24 (by sep_frame; exact Entails.rfl) $
        reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x12f0#64 0x1308#64 24 24 0x30 (by sep_frame; exact Entails.rfl) ?_
      have htail_pa := hrest_pa2 pa2 hpa2; have htail_sa := hrest_sa2 sa2 hsa2
      rcases hv1_br with hsr_pan | ⟨rOut, ch1, sec1, hsr_ok, hep_nz, hcf, hadd, hok1, hsm1, hrk_pan⟩
      · cases hsr_eq : w.st.recv K sckaMsg with
        | ok _ => rw [hsr_eq] at hsr_pan; cases hsr_pan
        | error e => cases e with
          | err _ => rw [hsr_eq] at hsr_pan; cases hsr_pan
          | panic _ =>
            rw [hsr_eq] at htail_pa htail_sa; dsimp only at htail_pa htail_sa
            have hsp_pa : statesPanicPhys w.st sckaMsg ≤ pa2 := htail_pa; have hsp_sa : statesPanicSlots w.st sckaMsg ≤ sa2 := htail_sa
            have hbok_st : BOk w.st := hw.hbok.1
            sym_call (hstates_panic ((rb.sp - 0x1380#64) + 0x790#64) ((rb.sp - 0x1380#64) + 0xef8#64)
              ((rb.sp - 0x1380#64) + 0x370#64) .full w.st sckaMsg pa2 sa2 hbok_st hsr_pan)
            exact reaches_false_of_call
      · rw [hsr_ok] at htail_pa htail_sa; dsimp only at htail_pa htail_sa; rw [hcf] at htail_pa htail_sa; dsimp only at htail_pa htail_sa
        have htail_pa' : d.statesRecvPhys w.st sckaMsg + d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
            ((match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) + rkPanicPhys ch1 (mp.epoch - 1#64) mp.index) ≤ pa2 := by
          cases hk : rOut.key <;> simp only [hk] at hadd htail_pa ⊢
          · rw [← Except.ok.inj hadd]; exact htail_pa
          · rw [hadd] at htail_pa; exact htail_pa
        have htail_sa' : d.statesRecvSlots w.st sckaMsg + d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
            ((match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) + rkPanicSlots ch1 (mp.epoch - 1#64) mp.index) ≤ sa2 := by
          cases hk : rOut.key <;> simp only [hk] at hadd htail_sa ⊢
          · rw [← Except.ok.inj hadd]; exact htail_sa
          · rw [hadd] at htail_sa; exact htail_sa
        obtain ⟨hsr_pa, hrest_pa3⟩ := split_ok_budget htail_pa'; obtain ⟨hsr_sa, hrest_sa3⟩ := split_ok_budget htail_sa'
        have hrk_max := statesRootKeyMaxOk_of_bok hw.hbok.1; have hnpan_sr : !(w.st.recv K sckaMsg).isPanic = true := by rw [hsr_ok]; rfl
        have hnpan_sr' : (w.st.recv K sckaMsg).isPanic = false := by rw [hsr_ok]; rfl
        sym_call (d.states_recv_ok ((rb.sp - 0x1380#64) + 0x790#64) ((rb.sp - 0x1380#64) + 0xef8#64) ((rb.sp - 0x1380#64) + 0x370#64) .full w.st sckaMsg pa2 sa2 (statesWf_of_bok hw.hbok.1))
        refine reaches_unpack_budget_4th fun pa3 sa3 ⟨hpa3, hsa3⟩ => ?_
        refine reaches_bupd_4th (by sep_frame; exact Entails.rfl) (messageOwn_to_uninit ((rb.sp - 0x1380#64) + 0x370#64) sckaMsg) ?_
        refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x1e0#64 0x370#64 0x190 0x30 0x1c0 (by sep_frame; exact Entails.rfl) ?_
        rw [hsr_ok]; sym_bind_regs cur6d4
        obtain ⟨hcf_pa, hrest_pa4⟩ := hrest_pa3 pa3 hpa3; obtain ⟨hcf_sa, hrest_sa4⟩ := hrest_sa3 sa3 hsa3
        exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl))
          (recv_panic_v1_from_6d4 F K m d rkPanicPhys rkPanicSlots rkPanicSN abortPre
            rb cur6d4 sn0 pa3 sa3 sretPtr idx64 w mp rOut ch1 sec1 _
            hpl hcode_recv hchain_recv_panic h16 hal hbnd hsn_cf hsn_cae hsn_rkp
            hw3_idx hep_nz hcf hadd hok1 hsm1 hrk_pan hcf_pa hrest_pa4 hcf_sa hrest_sa4
            rfl rfl rfl hx21_3 rfl rfl rfl rfl rfl rfl)

end LibsignalBinary.Proofs.Cli.LinkSpqrPanics2
