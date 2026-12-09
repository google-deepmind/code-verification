/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiVDecBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiPreambleBase

/-!
# SPQR v1.6.0 `spqr::recv` VDec Preamble Proof (`TopApiVDecPreamble`)

Verifies `B0..B16` of `spqrTopRecvIR` (stack probe, empty-message fast path `B16`, two LEB128
varint loops `B3..B4` and `B9..B11`, and `.msgDecode` exit via `B15`), handing off to `B17`
whenever `msgPreamble e.msgBs = .ok mp` in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
  ptsTo_append emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem MsgPreamble
  spqrDeps spqrHkdfWith decodeVarintLoop decode_varint msgPreamble recv
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvBranchCost recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiPreambleBase (
  varint_acc_step_eq bv64_ofNat_sub bv64_ofNat_add bv64_ofNat_eq_iff
  lsr32_eq_zero_iff mvn_add_rem
  decodeVarint_done_of_bit7_false decodeVarint_err_of_bit7_true_at_max
  decodeVarintLoop_step_of_bit7_true_lt
  msgPreamble_err_of_epoch_err msgPreamble_err_of_epoch_zero
  msgPreamble_err_of_index_err msgPreamble_err_of_index_ge32 msgPreamble_ok_of_index_lt32
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv TopApiReaches uninit_merge uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (forget_u64 cleanup_b15)
open GeneratedLean.VDec.SpqrTopRecvDecomp (spqrTopRecvIR)
open VDec.IR (Val CalleeEnv AllocaId IRReaches)

/-! ## 1. Pure Helpers -/

private abbrev sbfmByte32 (b : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 (BitVec.truncate 32
    (evalBitfield RegWidth.W32 BitfieldOp.SBFM 0#64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 7))

private theorem sbfmByte32_bit31 (b : BitVec 8) :
    (sbfmByte32 b).getLsbD 31 = b.getLsbD 7 := by
  revert b; decide

private theorem zext64_zext32_b8 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) = BitVec.zeroExtend 64 b := by
  revert b; decide

private theorem condHolds_cc_subPState (a b : BitVec 64) :
    ConditionHolds .CC (AtomSep.subPState a b) = decide (a < b) := by
  simp only [ConditionHolds, AtomSep.subPState_c]
  by_cases h : a < b
  · have hnot : ¬ (b ≤ a) := BitVec.not_le.mpr h
    simp [h, hnot]
  · have hle : b ≤ a := BitVec.not_lt.mp h
    simp [h, hle]

private theorem csel_cc_min10 {n : Nat} (hn : n < 2 ^ 64) :
    (if ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 10#64) = true
     then BitVec.ofNat 64 n else BitVec.zeroExtend 64 10#32) =
      BitVec.ofNat 64 (min 10 n) := by
  rw [condHolds_cc_subPState]
  by_cases h : n < 10
  · have hlt : BitVec.ofNat 64 n < 10#64 := by
      simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    have hmin : min 10 n = n := by omega
    simp [hlt, hmin]
  · have hlt : ¬ (BitVec.ofNat 64 n < 10#64) := by
      simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    have hmin : min 10 n = 10 := by omega
    simp [hlt, hmin]

private theorem msgPreamble_nil_eq :
    msgPreamble [] = .ok { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] } := rfl

private theorem msgPreamble_singleton_err (b : BitVec 8) :
    msgPreamble [b] = .error .msgDecode := rfl

private theorem recv_of_preamble_err (F : ShaCompress) (K : MlKem) (stateBs msgBs : List (BitVec 8))
    (hmp : msgPreamble msgBs = .error .msgDecode) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err .msgDecode) := by
  unfold recv; rw [hmp]; rfl

private theorem recvPhysNeed_of_preamble_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    (stateBs msgBs : List (BitVec 8)) (hmp : msgPreamble msgBs = .error .msgDecode) :
    recvPhysNeed d stateBs msgBs = 0 := by
  unfold recvPhysNeed recvBranchCost; rw [hmp]

private theorem recvSlotsNeed_of_preamble_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    (stateBs msgBs : List (BitVec 8)) (hmp : msgPreamble msgBs = .error .msgDecode) :
    recvSlotsNeed d stateBs msgBs = 0 := by
  unfold recvSlotsNeed recvBranchCost; rw [hmp]

private theorem ptsTo_split_prefix (p : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (hlen : xs.length + ys.length ≤ 2 ^ 64) :
    ptsTo p dq (xs ++ ys) = (ptsTo p dq xs ∗ ptsTo (p + BitVec.ofNat 64 xs.length) dq ys) :=
  ptsTo_append (addr := p) (dq := dq) (bs1 := xs) (bs2 := ys) hlen

private theorem ptsTo_split_cons (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : (b :: rest).length ≤ 2 ^ 64) :
    ptsTo p dq (b :: rest) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq rest) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := rest)
    (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)
  simpa [ptsToU8] using h

private theorem ptsTo_getElem_split (p : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 8)) (b : BitVec 8) (ys : List (BitVec 8))
    (hlen : (xs ++ b :: ys).length ≤ 2 ^ 64) :
    ptsTo p dq (xs ++ b :: ys) =
      (ptsTo p dq xs ∗ ptsToU8 (p + BitVec.ofNat 64 xs.length) dq b ∗
        ptsTo (p + BitVec.ofNat 64 (xs.length + 1)) dq ys) := by
  have h1 := ptsTo_split_prefix p dq xs (b :: ys) (by simpa [List.length_append] using hlen)
  have h2 := ptsTo_split_cons (p + BitVec.ofNat 64 xs.length) dq b ys
    (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
  have ha : (p + BitVec.ofNat 64 xs.length) + 1#64 = p + BitVec.ofNat 64 (xs.length + 1) := by
    rw [BitVec.add_assoc, bv64_ofNat_add]
  rw [h1, h2, ha]

/-! ## 2. Varint Loop 2 (`B9..B14`), Varint Loop 1 (`B3..B8`), & Entry `B0..B16` -/

private structure PreambleCtx where
  callees : CalleeEnv
  ab : AllocaId → BitVec 64
  retPost : List Val → SepProp
  tailPost : List Val → SepProp
  block : BitVec 64 → Nat → SepProp
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqMsg : Dfrac
  msgBs : List (BitVec 8)
  hmsg_lt61 : msgBs.length < 2 ^ 61
  R : SepProp

private abbrev PreambleReaches (e : PreambleCtx) (b : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches spqrTopRecvIR e.callees e.ab e.retPost b args P e.tailPost

section PreambleGen

/-- `B12..B14`: post-Loop-2 checks (`bit31`, `index < 2^32`, remaining slice pointer/length)
handoff to `B17` or `B15`. -/
private theorem preamble_b12 (e : PreambleCtx)
    {msgBuf : BitVec 64} {ver : BitVec 8} {pref1 rest1 rest2 vpref vtail : List (BitVec 8)}
    {bLast : BitVec 8} {epoch index64 sb : BitVec 64} {msgHdr : SepProp}
    (hmsg : e.msgBs = ver :: rest1)
    (hrest1 : rest1 = pref1 ++ rest2)
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hepoch_nz : epoch ≠ 0#64)
    (hrest2 : rest2 = vpref ++ bLast :: vtail)
    (hsb : sb = sbfmByte32 bLast)
    (hdone : bLast.getLsbD 7 = false → decode_varint rest2 = .ok (index64, vtail))
    (herr : bLast.getLsbD 7 = true → decode_varint rest2 = .error .msgDecode)
    (hbuf_nz : msgBuf ≠ 0#64)
    (hbuf_bnd : msgBuf.toNat + e.msgBs.length ≤ 2 ^ 64)
    (hrepack_full : (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ⊢
      SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs)
    (hB15 : msgPreamble e.msgBs = .error .msgDecode →
      PreambleReaches e 15 [.i64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
         .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
         .i64 (BitVec.zeroExtend 64 mp.index)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    PreambleReaches e 12
      [.i64 sb, .i64 e.sretPtr, .i64 index64, .i64 (BitVec.ofNat 64 (pref1.length + (vpref.length + 1))),
       .i64 (msgBuf + 1#64), .i64 (BitVec.ofNat 64 e.msgBs.length),
       .i64 e.stateVecPtr, .i64 (BitVec.zeroExtend 64 ver), .i64 epoch]
      (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) := by
  have hlt := e.hmsg_lt61
  ir_enter
  ir_branch_bv hbr
  · have hb7 : bLast.getLsbD 7 = true := by rw [hsb, sbfmByte32_bit31] at hbr; exact hbr
    have hmp : msgPreamble e.msgBs = .error .msgDecode := by
      rw [hmsg]; exact msgPreamble_err_of_index_err hepoch hepoch_nz (herr hb7)
    ir_sep_apply hrepack_full
    exact IRReaches.conseq (by sep_frame) (hB15 hmp)
  · have hb7 : bLast.getLsbD 7 = false := by rw [hsb, sbfmByte32_bit31] at hbr; exact hbr
    have hidx := hdone hb7
    ir_enter
    ir_branch_bv hbr32
    · have hne : index64 >>> 32 ≠ 0#64 := fun h => by rw [h] at hbr32; exact absurd hbr32 (by decide)
      have hnlt : ¬ (index64.toNat < 2 ^ 32) := mt (lsr32_eq_zero_iff index64).mpr hne
      have hmp : msgPreamble e.msgBs = .error .msgDecode := by
        rw [hmsg]; exact msgPreamble_err_of_index_ge32 hepoch hepoch_nz hidx hnlt
      ir_sep_apply hrepack_full
      exact IRReaches.conseq (by sep_frame) (hB15 hmp)
    · have hzero : index64 >>> 32 = 0#64 := eq_of_beq (by simpa using hbr32)
      have hlt32 : index64.toNat < 2 ^ 32 := (lsr32_eq_zero_iff index64).mp hzero
      have hmp : msgPreamble e.msgBs =
          .ok { version := ver, epoch := epoch, index := index64.setWidth 32, remaining := vtail } := by
        rw [hmsg]; exact msgPreamble_ok_of_index_lt32 hepoch hepoch_nz hidx hlt32
      have htot : e.msgBs.length = 1 + (pref1.length + (vpref.length + 1)) + vtail.length := by
        rw [hmsg, List.length_cons, hrest1, List.length_append, hrest2, List.length_append,
          List.length_cons]; omega
      ir_enter
      have hrem_len : ~~~BitVec.ofNat 64 (pref1.length + (vpref.length + 1)) +
          BitVec.ofNat 64 e.msgBs.length = BitVec.ofNat 64 vtail.length :=
        mvn_add_rem htot (by omega)
      have hrem_ptr : (msgBuf + 1#64) + BitVec.ofNat 64 (pref1.length + (vpref.length + 1)) =
          msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1))) := by
        rw [BitVec.add_assoc]; congr 1
        exact bv64_ofNat_add
      have hidx_eq : index64 = BitVec.zeroExtend 64 (index64.setWidth 32) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]; omega
      let prefAll : List (BitVec 8) := ver :: (pref1 ++ vpref ++ [bLast])
      have hpref_len : prefAll.length = 1 + (pref1.length + (vpref.length + 1)) := by
        simp [prefAll, List.length_append]; omega
      have hmsg_eq : e.msgBs = prefAll ++ vtail := by
        simp [prefAll, hmsg, hrest1, hrest2, List.append_assoc]
      have hsplit : ptsTo msgBuf e.dqMsg e.msgBs =
          (ptsTo msgBuf e.dqMsg prefAll ∗
            ptsTo (msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1)))) e.dqMsg vtail) := by
        rw [← hpref_len, hmsg_eq]
        exact ptsTo_split_prefix msgBuf e.dqMsg prefAll vtail (by rw [← List.length_append, ← hmsg_eq]; omega)
      have hrem_ok : vtail ≠ [] →
          msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1))) ≠ 0#64 ∧
          (msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1)))).toNat + vtail.length ≤ 2 ^ 64 := by
        intro hne
        have hvpos : 0 < vtail.length := List.length_pos_of_ne_nil hne
        have hnz' : 0 < msgBuf.toNat := Nat.pos_of_ne_zero fun h0 =>
          hbuf_nz (BitVec.eq_of_toNat_eq (by simpa using h0))
        constructor
        · intro hz
          have ht : (msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1)))).toNat = 0 := by
            rw [hz]; rfl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hrepack_rem :
          (ptsTo (msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1)))) e.dqMsg vtail ∗
            (ptsTo msgBuf e.dqMsg prefAll ∗ msgHdr)) ⊢
          SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs := by
        refine Entails.trans (by rw [hsplit]; sep_frame :
          _ ⊢ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) hrepack_full
      have h17 := hB17 { version := ver, epoch := epoch, index := index64.setWidth 32, remaining := vtail }
        (msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1))))
        (ptsTo msgBuf e.dqMsg prefAll ∗ msgHdr) hmp (by dsimp only; omega) hrem_ok hrepack_rem
      rw [hrem_len, hrem_ptr, hidx_eq]
      ir_sep_rw [hsplit]
      exact IRReaches.conseq (by sep_frame) h17

/-- Loop 2 (`B9..B11`): LEB128 decode of `index` from `rest2` (at most `min 10 rest2.length` steps). -/
private theorem preamble_loop2 (e : PreambleCtx)
    {msgBuf : BitVec 64} {ver : BitVec 8} {pref1 rest1 rest2 : List (BitVec 8)}
    {epoch : BitVec 64} {msgHdr : SepProp}
    (hmsg : e.msgBs = ver :: rest1)
    (hrest1 : rest1 = pref1 ++ rest2)
    (hpref1_pos : 1 ≤ pref1.length)
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hepoch_nz : epoch ≠ 0#64)
    (hbuf_nz : msgBuf ≠ 0#64)
    (hbuf_bnd : msgBuf.toNat + e.msgBs.length ≤ 2 ^ 64)
    (hrepack_full : (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ⊢
      SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs)
    (hB15 : msgPreamble e.msgBs = .error .msgDecode →
      PreambleReaches e 15 [.i64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
         .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
         .i64 (BitVec.zeroExtend 64 mp.index)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    ∀ (fuel : Nat) (j : Nat) (vpref vcur : List (BitVec 8)) (acc : BitVec 64),
      fuel = min 10 rest2.length - j →
      j < min 10 rest2.length →
      rest2 = vpref ++ vcur →
      vpref.length = j →
      decodeVarintLoop 0 0#64 rest2 = decodeVarintLoop j acc vcur →
      PreambleReaches e 9
        [.i64 (BitVec.ofNat 64 (e.msgBs.length - 2)),
         .i64 (BitVec.ofNat 64 (pref1.length - 1 + j)),
         .i64 (msgBuf + 1#64),
         .i64 (BitVec.ofNat 64 (pref1.length + j)),
         .i64 (BitVec.ofNat 64 (j + 1)),
         .i64 (BitVec.ofNat 64 (min 10 rest2.length)),
         .i64 (BitVec.ofNat 64 (7 * j)),
         .i64 acc,
         .i64 e.sretPtr,
         .i64 (BitVec.ofNat 64 e.msgBs.length),
         .i64 e.stateVecPtr,
         .i64 (BitVec.zeroExtend 64 ver),
         .i64 epoch]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) := by
  have hlt := e.hmsg_lt61
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ hfuel hj; omega
  | succ fuel' ih =>
    intro j vpref vcur acc hfuel hj hvsplit hvpref hinv
    have hrest2_len : rest2.length = j + vcur.length := by
      rw [hvsplit, List.length_append, hvpref]
    cases vcur with
    | nil => simp at hrest2_len; omega
    | cons b vtail =>
      have htot : e.msgBs.length = 1 + pref1.length + rest2.length := by
        rw [hmsg, List.length_cons, hrest1, List.length_append]; omega
      ir_enter
      ir_branch_bv hbr_oob
      · exfalso
        have heq := (bv64_ofNat_eq_iff (by omega) (by omega)).mp (eq_of_beq hbr_oob)
        omega
      · ir_enter
        let prefB : List (BitVec 8) := ver :: (pref1 ++ vpref)
        have hprefB_len : prefB.length = 1 + pref1.length + j := by
          simp [prefB, List.length_append, hvpref]; omega
        have hmsg_b : e.msgBs = prefB ++ b :: vtail := by
          simp only [prefB, hmsg, hrest1, hvsplit, List.cons_append, List.append_assoc]
        have haddr : (msgBuf + 1#64) + BitVec.ofNat 64 (pref1.length + j) =
            msgBuf + BitVec.ofNat 64 prefB.length := by
          rw [hprefB_len, BitVec.add_assoc]; congr 1
          rw [bv64_ofNat_add]; congr 1; omega
        have hsplit_b : ptsTo msgBuf e.dqMsg e.msgBs =
            (ptsTo msgBuf e.dqMsg prefB ∗
              ptsToU8 ((msgBuf + 1#64) + BitVec.ofNat 64 (pref1.length + j)) e.dqMsg b ∗
              ptsTo (msgBuf + BitVec.ofNat 64 (prefB.length + 1)) e.dqMsg vtail) := by
          rw [haddr, hmsg_b]
          exact ptsTo_getElem_split msgBuf e.dqMsg prefB b vtail (by rw [← hmsg_b]; omega)
        have hrejoin_b :
            (ptsToU8 ((msgBuf + 1#64) + BitVec.ofNat 64 (pref1.length + j)) e.dqMsg b ∗
              (ptsTo msgBuf e.dqMsg prefB ∗
                ptsTo (msgBuf + BitVec.ofNat 64 (prefB.length + 1)) e.dqMsg vtail)) ⊢
            ptsTo msgBuf e.dqMsg e.msgBs := by
          rw [hsplit_b]; sep_frame
        ir_sep_rw [hsplit_b]
        ir_steps
        have hacc' : ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) &&& 0x7f#64) <<<
            ((BitVec.ofNat 64 (7 * j)).toNat % 64)) ||| acc =
            acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * j)) := by
          rw [zext64_zext32_b8]; exact varint_acc_step_eq acc b (by omega)
        have hstep_x10 : BitVec.ofNat 64 (pref1.length + j) + 1#64 =
            BitVec.ofNat 64 (pref1.length + (j + 1)) := by
          rw [bv64_ofNat_add, Nat.add_assoc]
        ir_branch_bv hbr_max
        · ir_sep_apply hrejoin_b
          have hge : min 10 rest2.length ≤ j + 1 := by
            have hle := hbr_max; simp [BitVec.toNat_ofNat] at hle; omega
          have hmax : j + 1 = min 10 rest2.length := by omega
          rw [hacc', hstep_x10, ← hvpref]
          exact IRReaches.conseq (by sep_frame)
            (preamble_b12 e hmsg hrest1 hepoch hepoch_nz hvsplit rfl
              (fun hb => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb)
              (fun hb => decodeVarint_err_of_bit7_true_at_max hvsplit hvpref hinv hb hmax)
              hbuf_nz hbuf_bnd hrepack_full hB15 hB17)
        · ir_sep_apply hrejoin_b
          have hlt_max : j + 1 < min 10 rest2.length := by
            have hle := hbr_max; simp [BitVec.toNat_ofNat] at hle; omega
          ir_enter
          ir_branch_bv hbr_bit
          · have hb7 : b.getLsbD 7 = true := by rw [sbfmByte32_bit31] at hbr_bit; exact hbr_bit
            have hinv' := decodeVarintLoop_step_of_bit7_true_lt hinv hb7 (by omega)
            have hvsplit' : rest2 = (vpref ++ [b]) ++ vtail := by
              rw [hvsplit, List.append_assoc, List.singleton_append]
            have hvpref' : (vpref ++ [b]).length = j + 1 := by simp [hvpref]
            have hsh : BitVec.ofNat 64 (7 * j) + 7#64 = BitVec.ofNat 64 (7 * (j + 1)) := by
              rw [bv64_ofNat_add, Nat.mul_add_one]
            have hx15 : BitVec.ofNat 64 (j + 1) + 1#64 = BitVec.ofNat 64 (j + 1 + 1) :=
              bv64_ofNat_add
            have hx12 : BitVec.ofNat 64 (pref1.length - 1 + j) + 1#64 =
                BitVec.ofNat 64 (pref1.length - 1 + (j + 1)) := by
              rw [bv64_ofNat_add, Nat.add_assoc]
            rw [hacc', hstep_x10, hsh, hx15, hx12]
            exact IRReaches.conseq (by sep_frame)
              (ih (j + 1) (vpref ++ [b]) vtail _ (by omega) hlt_max hvsplit' hvpref' hinv')
          · have hb7 : b.getLsbD 7 = false := by rw [sbfmByte32_bit31] at hbr_bit; exact hbr_bit
            rw [hacc', hstep_x10, ← hvpref]
            exact IRReaches.conseq (by sep_frame)
              (preamble_b12 e hmsg hrest1 hepoch hepoch_nz hvsplit rfl
                (fun _ => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb7)
                (fun h => absurd h (by rw [hb7]; decide))
                hbuf_nz hbuf_bnd hrepack_full hB15 hB17)

/-- `B5..B8`: post-Loop-1 checks (`bit31`, `epoch ≠ 0`, `rest2 ≠ []`) then Loop 2 (`B9..B14`). -/
private theorem preamble_b5 (e : PreambleCtx)
    {msgBuf : BitVec 64} {ver : BitVec 8} {rest1 vpref vtail : List (BitVec 8)}
    {bLast : BitVec 8} {epoch sb : BitVec 64} {msgHdr : SepProp}
    (hmsg : e.msgBs = ver :: rest1)
    (hrest1 : rest1 = vpref ++ bLast :: vtail)
    (hsb : sb = sbfmByte32 bLast)
    (hdone : bLast.getLsbD 7 = false → decode_varint rest1 = .ok (epoch, vtail))
    (herr : bLast.getLsbD 7 = true → decode_varint rest1 = .error .msgDecode)
    (hbuf_nz : msgBuf ≠ 0#64)
    (hbuf_bnd : msgBuf.toNat + e.msgBs.length ≤ 2 ^ 64)
    (hrepack_full : (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ⊢
      SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs)
    (hB15 : msgPreamble e.msgBs = .error .msgDecode →
      PreambleReaches e 15 [.i64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
         .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
         .i64 (BitVec.zeroExtend 64 mp.index)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    PreambleReaches e 5
      [.i64 sb, .i64 e.sretPtr, .i64 epoch, .i64 (BitVec.ofNat 64 e.msgBs.length),
       .i64 (BitVec.ofNat 64 (1 + (vpref.length + 1))),
       .i64 (msgBuf + 1#64), .i64 e.stateVecPtr, .i64 (BitVec.zeroExtend 64 ver)]
      (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) := by
  have hlt := e.hmsg_lt61
  ir_enter
  ir_branch_bv hbr
  · have hb7 : bLast.getLsbD 7 = true := by rw [hsb, sbfmByte32_bit31] at hbr; exact hbr
    have hmp : msgPreamble e.msgBs = .error .msgDecode := by
      rw [hmsg]; exact msgPreamble_err_of_epoch_err (herr hb7)
    ir_sep_apply hrepack_full
    exact IRReaches.conseq (by sep_frame) (hB15 hmp)
  · have hb7 : bLast.getLsbD 7 = false := by rw [hsb, sbfmByte32_bit31] at hbr; exact hbr
    have hepoch := hdone hb7
    ir_enter
    ir_branch_bv hbr_ep
    · have hz : epoch = 0#64 := eq_of_beq hbr_ep
      subst hz
      have hmp : msgPreamble e.msgBs = .error .msgDecode := by
        rw [hmsg]; exact msgPreamble_err_of_epoch_zero hepoch
      ir_sep_apply hrepack_full
      exact IRReaches.conseq (by sep_frame) (hB15 hmp)
    · have hnz : epoch ≠ 0#64 := fun h => by rw [h] at hbr_ep; exact absurd hbr_ep (by decide)
      have htot : e.msgBs.length = 1 + (vpref.length + 1) + vtail.length := by
        rw [hmsg, List.length_cons, hrest1, List.length_append, List.length_cons]; omega
      ir_enter
      ir_branch_bv hbr_ls
      · have hle : e.msgBs.length ≤ 1 + (vpref.length + 1) := by
          have h := hbr_ls; simp [BitVec.toNat_ofNat] at h; omega
        have hvtail0 : vtail = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hvtail0
        have hmp : msgPreamble e.msgBs = .error .msgDecode := by
          rw [hmsg]; exact msgPreamble_err_of_index_err hepoch hnz rfl
        ir_sep_apply hrepack_full
        exact IRReaches.conseq (by sep_frame) (hB15 hmp)
      · have hgt : 1 + (vpref.length + 1) < e.msgBs.length := by
          have h := hbr_ls; simp [BitVec.toNat_ofNat] at h; omega
        ir_enter
        have hrem2_sub : BitVec.ofNat 64 e.msgBs.length - BitVec.ofNat 64 (1 + (vpref.length + 1)) =
            BitVec.ofNat 64 vtail.length := by
          rw [bv64_ofNat_sub (by omega) (by omega)]; congr 1; omega
        have hsub1 : BitVec.ofNat 64 (1 + (vpref.length + 1)) - 1#64 =
            BitVec.ofNat 64 (vpref.length + 1) := by
          rw [bv64_ofNat_sub (by omega) (by omega)]; congr 1; omega
        have hsub2 : BitVec.ofNat 64 (1 + (vpref.length + 1)) - 2#64 =
            BitVec.ofNat 64 vpref.length := by
          rw [bv64_ofNat_sub (by omega) (by omega)]; congr 1; omega
        have hsub_len2 : BitVec.ofNat 64 e.msgBs.length - 2#64 =
            BitVec.ofNat 64 (e.msgBs.length - 2) :=
          bv64_ofNat_sub (by omega) (by omega)
        have hpref1_eq : rest1 = (vpref ++ [bLast]) ++ vtail := by
          rw [hrest1, List.append_assoc, List.singleton_append]
        have hpref1_len : (vpref ++ [bLast]).length = vpref.length + 1 := by simp
        rw [hrem2_sub, csel_cc_min10 (by omega), hsub1, hsub2, hsub_len2]
        have hstep := preamble_loop2 e hmsg hpref1_eq (by simp) hepoch hnz
          hbuf_nz hbuf_bnd hrepack_full hB15 hB17 (min 10 vtail.length) 0 [] vtail 0#64
          (by omega) (by omega) rfl rfl rfl
        simpa [hpref1_len] using hstep

/-- Loop 1 (`B3..B4`): LEB128 decode of `epoch` from `rest1` (at most `min 10 rest1.length` steps). -/
private theorem preamble_loop1 (e : PreambleCtx)
    {msgBuf : BitVec 64} {ver : BitVec 8} {rest1 : List (BitVec 8)} {msgHdr : SepProp}
    (hmsg : e.msgBs = ver :: rest1)
    (hbuf_nz : msgBuf ≠ 0#64)
    (hbuf_bnd : msgBuf.toNat + e.msgBs.length ≤ 2 ^ 64)
    (hrepack_full : (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ⊢
      SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs)
    (hB15 : msgPreamble e.msgBs = .error .msgDecode →
      PreambleReaches e 15 [.i64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
         .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
         .i64 (BitVec.zeroExtend 64 mp.index)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    ∀ (fuel : Nat) (i : Nat) (vpref vcur : List (BitVec 8)) (acc : BitVec 64),
      fuel = min 10 rest1.length - i →
      i < min 10 rest1.length →
      rest1 = vpref ++ vcur →
      vpref.length = i →
      decodeVarintLoop 0 0#64 rest1 = decodeVarintLoop i acc vcur →
      PreambleReaches e 3
        [.i64 msgBuf,
         .i64 (BitVec.ofNat 64 (i + 1)),
         .i64 (BitVec.ofNat 64 (min 10 rest1.length)),
         .i64 (BitVec.ofNat 64 (7 * i)),
         .i64 acc,
         .i64 e.sretPtr,
         .i64 (BitVec.ofNat 64 e.msgBs.length),
         .i64 (msgBuf + 1#64),
         .i64 e.stateVecPtr,
         .i64 (BitVec.zeroExtend 64 ver)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) := by
  have hlt := e.hmsg_lt61
  intro fuel
  induction fuel with
  | zero => intro i _ _ _ hfuel hi; omega
  | succ fuel' ih =>
    intro i vpref vcur acc hfuel hi hvsplit hvpref hinv
    have hrest1_len : rest1.length = i + vcur.length := by
      rw [hvsplit, List.length_append, hvpref]
    cases vcur with
    | nil => simp at hrest1_len; omega
    | cons b vtail =>
      ir_enter
      let prefB : List (BitVec 8) := ver :: vpref
      have hprefB_len : prefB.length = i + 1 := by simp [prefB, hvpref]
      have hmsg_b : e.msgBs = prefB ++ b :: vtail := by
        simp only [prefB, hmsg, hvsplit, List.cons_append]
      have hsplit_b : ptsTo msgBuf e.dqMsg e.msgBs =
          (ptsTo msgBuf e.dqMsg prefB ∗
            ptsToU8 (msgBuf + BitVec.ofNat 64 (i + 1)) e.dqMsg b ∗
            ptsTo (msgBuf + BitVec.ofNat 64 (i + 2)) e.dqMsg vtail) := by
        have h := ptsTo_getElem_split msgBuf e.dqMsg prefB b vtail (by rw [← hmsg_b]; omega)
        simpa [hprefB_len, hmsg_b] using h
      have hrejoin_b :
          (ptsToU8 (msgBuf + BitVec.ofNat 64 (i + 1)) e.dqMsg b ∗
            (ptsTo msgBuf e.dqMsg prefB ∗
              ptsTo (msgBuf + BitVec.ofNat 64 (i + 2)) e.dqMsg vtail)) ⊢
          ptsTo msgBuf e.dqMsg e.msgBs := by
        rw [hsplit_b]; sep_frame
      ir_sep_rw [hsplit_b]
      ir_steps
      have hacc' : ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) &&& 0x7f#64) <<<
          ((BitVec.ofNat 64 (7 * i)).toNat % 64)) ||| acc =
          acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i)) := by
        rw [zext64_zext32_b8]; exact varint_acc_step_eq acc b (by omega)
      have hidx_next : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (1 + (i + 1)) := by
        rw [bv64_ofNat_add]; congr 1; omega
      ir_branch_bv hbr_max
      · ir_sep_apply hrejoin_b
        have hge : min 10 rest1.length ≤ i + 1 := by
          have h := hbr_max; simp [BitVec.toNat_ofNat] at h; omega
        have hmax : i + 1 = min 10 rest1.length := by omega
        rw [hacc', hidx_next, ← hvpref]
        exact IRReaches.conseq (by sep_frame)
          (preamble_b5 e hmsg hvsplit rfl
            (fun hb => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb)
            (fun hb => decodeVarint_err_of_bit7_true_at_max hvsplit hvpref hinv hb hmax)
            hbuf_nz hbuf_bnd hrepack_full hB15 hB17)
      · ir_sep_apply hrejoin_b
        have hlt_max : i + 1 < min 10 rest1.length := by
          have h := hbr_max; simp [BitVec.toNat_ofNat] at h; omega
        ir_enter
        ir_branch_bv hbr_bit
        · have hb7 : b.getLsbD 7 = true := by rw [sbfmByte32_bit31] at hbr_bit; exact hbr_bit
          have hinv' := decodeVarintLoop_step_of_bit7_true_lt hinv hb7 (by omega)
          have hvsplit' : rest1 = (vpref ++ [b]) ++ vtail := by
            rw [hvsplit, List.append_assoc, List.singleton_append]
          have hvpref' : (vpref ++ [b]).length = i + 1 := by simp [hvpref]
          have hsh : BitVec.ofNat 64 (7 * i) + 7#64 = BitVec.ofNat 64 (7 * (i + 1)) := by
            rw [bv64_ofNat_add, Nat.mul_add_one]
          have hidx' : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 1 + 1) :=
            bv64_ofNat_add
          rw [hacc', hsh, hidx']
          exact IRReaches.conseq (by sep_frame)
            (ih (i + 1) (vpref ++ [b]) vtail _ (by omega) hlt_max hvsplit' hvpref' hinv')
        · have hb7 : b.getLsbD 7 = false := by rw [sbfmByte32_bit31] at hbr_bit; exact hbr_bit
          rw [hacc', hidx_next, ← hvpref]
          exact IRReaches.conseq (by sep_frame)
            (preamble_b5 e hmsg hvsplit rfl
              (fun _ => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb7)
              (fun h => absurd h (by rw [hb7]; decide))
              hbuf_nz hbuf_bnd hrepack_full hB15 hB17)

private theorem preamble_b0_ctx (e : PreambleCtx)
    (hB15 : msgPreamble e.msgBs = .error .msgDecode →
      PreambleReaches e 15 [.i64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
         .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
         .i64 (BitVec.zeroExtend 64 mp.index)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    PreambleReaches e 0 [.i64 e.sretPtr, .i64 e.stateVecPtr, .i64 e.msgVecPtr]
      (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R) := by
  have hlt := e.hmsg_lt61
  ir_sep_apply (show SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ⊢
      ∃ₛ (cap : Nat) (msgBuf : BitVec 64),
        ⌜e.msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ e.msgBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          msgBuf ≠ 0#64 ∧ msgBuf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 e.msgVecPtr e.dqMsg (BitVec.ofNat 64 cap) ∗
        ptsToU64 (e.msgVecPtr + 8#64) e.dqMsg msgBuf ∗
        ptsToU64 (e.msgVecPtr + 16#64) e.dqMsg (BitVec.ofNat 64 e.msgBs.length) ∗
        (if cap = 0 then emp else ptsTo msgBuf e.dqMsg e.msgBs ∗
          (if e.dqMsg = .full then
            ptsToUninit (msgBuf + BitVec.ofNat 64 e.msgBs.length) (cap - e.msgBs.length) ∗
            e.block msgBuf cap
          else emp)) by
    unfold SpqrByteVecOwn; exact Entails.rfl)
  ir_exists cap; ir_exists msgBuf
  ir_pure_left ⟨hmsg_hb, hlen_cap, hcap_lt, hbuf_nz, hbuf_cap⟩
  ir_enter; ir_steps
  ir_branch_bv hbr_zero
  · -- `msgBs = []`: forget stack probe, then `B16 -> B17`
    ir_sep_apply (forget_u64 (e.ab 0 + 800#64) 0#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 800 8 4088 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 800 4096 (by decide))
    have hlen0 : e.msgBs.length = 0 := by
      have h0 := congrArg BitVec.toNat (eq_of_beq hbr_zero)
      simp only [BitVec.toNat_ofNat] at h0; omega
    have hnil : e.msgBs = [] := List.eq_nil_of_length_eq_zero hlen0
    have hmp : msgPreamble e.msgBs =
        .ok { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] } := by
      rw [hnil]; exact msgPreamble_nil_eq
    ir_enter
    have hrepack0 :
        (ptsTo 1#64 e.dqMsg [] ∗
          (ptsToU64 e.msgVecPtr e.dqMsg (BitVec.ofNat 64 cap) ∗
            ptsToU64 (e.msgVecPtr + 8#64) e.dqMsg msgBuf ∗
            ptsToU64 (e.msgVecPtr + 16#64) e.dqMsg (BitVec.ofNat 64 e.msgBs.length) ∗
            (if cap = 0 then emp else ptsTo msgBuf e.dqMsg e.msgBs ∗
              (if e.dqMsg = .full then
                ptsToUninit (msgBuf + BitVec.ofNat 64 e.msgBs.length) (cap - e.msgBs.length) ∗
                e.block msgBuf cap
              else emp)))) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs := by
      have hemp : ptsTo 1#64 e.dqMsg [] = emp := AtomSep.ptsTo_nil _ _
      rw [hemp, emp_sepConj]
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ msgBuf)
      exact pure_sepConj_intro_left ⟨hmsg_hb, hlen_cap, hcap_lt, hbuf_nz, hbuf_cap⟩ Entails.rfl
    have h17 := hB17 { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] }
      1#64 _ hmp (by decide) (fun h => absurd rfl h) hrepack0
    dsimp only at h17
    rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj] at h17
    have h17' : PreambleReaches e 17
        [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 0#32),
         .i64 0#64, .i64 (BitVec.zeroExtend 64 1#32), .i64 0#64,
         .i64 (BitVec.zeroExtend 64 0#32)] _ := h17
    exact IRReaches.conseq (by sep_frame) h17'
  · -- `msgBs ≠ []`: forget stack probe, then `B1..`
    ir_sep_apply (forget_u64 (e.ab 0 + 800#64) 0#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 800 8 4088 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 800 4096 (by decide))
    have hlen_pos : 0 < e.msgBs.length := by
      by_contra h0
      have hz : e.msgBs.length = 0 := by omega
      rw [hz] at hbr_zero; exact absurd hbr_zero (by decide)
    have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    let msgHdr : SepProp :=
      ptsToU64 e.msgVecPtr e.dqMsg (BitVec.ofNat 64 cap) ∗
      ptsToU64 (e.msgVecPtr + 8#64) e.dqMsg msgBuf ∗
      ptsToU64 (e.msgVecPtr + 16#64) e.dqMsg (BitVec.ofNat 64 e.msgBs.length) ∗
      (if e.dqMsg = .full then
        ptsToUninit (msgBuf + BitVec.ofNat 64 e.msgBs.length) (cap - e.msgBs.length) ∗
        e.block msgBuf cap
      else emp)
    have hrepack_full : (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ msgBuf)
      refine pure_sepConj_intro_left ⟨hmsg_hb, hlen_cap, hcap_lt, hbuf_nz, hbuf_cap⟩ ?_
      simp only [hcap_ne, ↓reduceIte, msgHdr]; sep_frame
    cases hmsg : e.msgBs with
    | nil => simp [hmsg] at hlen_pos
    | cons ver rest1 =>
      rw [← hmsg]
      ir_enter
      ir_branch_bv hbr_one
      · have hlen1 : e.msgBs.length = 1 := by
          have h1 := congrArg BitVec.toNat (eq_of_beq hbr_one)
          simp only [BitVec.toNat_ofNat] at h1; omega
        have hr1 : rest1 = [] := List.eq_nil_of_length_eq_zero (by rw [hmsg] at hlen1; simpa using hlen1)
        subst hr1
        have hmp : msgPreamble e.msgBs = .error .msgDecode := by
          rw [hmsg]; exact msgPreamble_singleton_err ver
        ir_sep_apply (show (ptsTo msgBuf e.dqMsg e.msgBs ∗
            ptsToU64 e.msgVecPtr e.dqMsg (BitVec.ofNat 64 cap) ∗
            ptsToU64 (e.msgVecPtr + 8#64) e.dqMsg msgBuf ∗
            ptsToU64 (e.msgVecPtr + 16#64) e.dqMsg (BitVec.ofNat 64 e.msgBs.length) ∗
            (if e.dqMsg = .full then
              ptsToUninit (msgBuf + BitVec.ofNat 64 e.msgBs.length) (cap - e.msgBs.length) ∗
              e.block msgBuf cap else emp)) ⊢
            SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs from hrepack_full)
        exact IRReaches.conseq (by sep_frame) (hB15 hmp)
      · have hlen_ge2 : 2 ≤ e.msgBs.length := by
          by_contra hlt2
          have h1 : e.msgBs.length = 1 := by omega
          rw [h1] at hbr_one; exact absurd hbr_one (by decide)
        have hr1_len : rest1.length = e.msgBs.length - 1 := by rw [hmsg, List.length_cons]; omega
        ir_enter
        have hsplit0 : ptsTo msgBuf e.dqMsg e.msgBs =
            (ptsToU8 msgBuf e.dqMsg ver ∗ ptsTo (msgBuf + 1#64) e.dqMsg rest1) := by
          rw [hmsg]; exact ptsTo_split_cons msgBuf e.dqMsg ver rest1 (by rw [← hmsg]; omega)
        have hrejoin0 : (ptsToU8 msgBuf e.dqMsg ver ∗ ptsTo (msgBuf + 1#64) e.dqMsg rest1) ⊢
            ptsTo msgBuf e.dqMsg e.msgBs := by
          rw [hsplit0]; exact Entails.rfl
        ir_sep_rw [hsplit0]
        ir_steps
        ir_sep_apply hrejoin0
        have hsub1 : BitVec.ofNat 64 e.msgBs.length - 1#64 = BitVec.ofNat 64 rest1.length := by
          rw [bv64_ofNat_sub (by omega) (by omega), hr1_len]
        rw [hsub1, csel_cc_min10 (by omega), zext64_zext32_b8]
        have hloop := preamble_loop1 e hmsg hbuf_nz (by omega) hrepack_full hB15 hB17
          (min 10 rest1.length) 0 [] rest1 0#64 (by omega) (by omega) rfl rfl rfl
        have hloop' : PreambleReaches e 3
            [.i64 msgBuf, .i64 (BitVec.zeroExtend 64 1#32), .i64 (BitVec.ofNat 64 (min 10 rest1.length)),
             .i64 (0#64 ||| 0#64), .i64 (0#64 ||| 0#64), .i64 e.sretPtr,
             .i64 (BitVec.ofNat 64 e.msgBs.length), .i64 (msgBuf + 1#64),
             .i64 e.stateVecPtr, .i64 (BitVec.zeroExtend 64 ver)]
            (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) := hloop
        exact IRReaches.conseq (by dsimp only [msgHdr]; sep_frame) hloop'

/-- Callee-agnostic entry `B0..B16`: parses `msgPreamble msgBs`, handing off to `hB15` on
`.error .msgDecode` or to `hB17` on `.ok mp`. -/
theorem preamble_b0_gen (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (retPost tailPost : List Val → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqMsg : Dfrac)
    (msgBs : List (BitVec 8)) (hmsg_lt61 : msgBs.length < 2 ^ 61) (R : SepProp)
    (hB15 : msgPreamble msgBs = .error .msgDecode →
      IRReaches spqrTopRecvIR callees ab retPost 15 [.i64 sretPtr]
        (ptsToUninit (ab 0) 4896 ∗ SpqrByteVecOwn block msgVecPtr dqMsg msgBs ∗ R) tailPost)
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn block msgVecPtr dqMsg msgBs) →
      IRReaches spqrTopRecvIR callees ab retPost 17
        [.i64 stateVecPtr, .i64 sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
         .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
         .i64 (BitVec.zeroExtend 64 mp.index)]
        (ptsToUninit (ab 0) 4896 ∗ ptsTo remPtr dqMsg mp.remaining ∗ msgRest ∗ R) tailPost) :
    IRReaches spqrTopRecvIR callees ab retPost 0 [.i64 sretPtr, .i64 stateVecPtr, .i64 msgVecPtr]
      (ptsToUninit (ab 0) 4896 ∗ SpqrByteVecOwn block msgVecPtr dqMsg msgBs ∗ R) tailPost :=
  preamble_b0_ctx ⟨callees, ab, retPost, tailPost, block, stateVecPtr, msgVecPtr, sretPtr, dqMsg,
    msgBs, hmsg_lt61, R⟩ hB15 hB17

end PreambleGen

section PreambleBlocks

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}

/-- Framed caller resources excluding `SpqrByteVecOwn` of `e.msgVecPtr`. -/
@[expose] def frameNoMsg (e : TopApiVDecEnv F K m d) : SepProp :=
  ctx ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗ e.extraPre

private theorem frameNoMsg_pack (e : TopApiVDecEnv F K m d) :
    (frameNoMsg e ∗ SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) ⊢ e.frame := by
  unfold frameNoMsg TopApiVDecEnv.frame; sep_frame

private theorem frame_unpack_msg (e : TopApiVDecEnv F K m d) :
    e.frame ⊢ frameNoMsg e ∗ SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs := by
  unfold frameNoMsg TopApiVDecEnv.frame; sep_frame

private theorem cleanup_b15_preamble (e : TopApiVDecEnv F K m d)
    (hmp : msgPreamble e.msgBs = .error .msgDecode) :
    TopApiReaches e 15 [.i64 e.sretPtr]
      (e.frame ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
        m.Heap e.physAvail e.slotsAvail) := by
  have hrecv := recv_of_preamble_err F K e.stateBs e.msgBs hmp
  have hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ e.physAvail := by
    rw [recvPhysNeed_of_preamble_err d e.stateBs e.msgBs hmp]; omega
  have hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ e.slotsAvail := by
    rw [recvSlotsNeed_of_preamble_err d e.stateBs e.msgBs hmp]; omega
  exact cleanup_b15 e hrecv hpa hsa

/-- Entry `B0..B16`: parses `msgPreamble e.msgBs`, returning `.msgDecode` via `B15` on error or
transferring to `B17` on `.ok mp`. -/
theorem preamble_b0 (e : TopApiVDecEnv F K m d)
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) →
      TopApiReaches e 17
        [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
         .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
         .i64 (BitVec.zeroExtend 64 mp.index)]
        (frameNoMsg e ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
          ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ m.Heap e.physAvail e.slotsAvail)) :
    TopApiReaches e 0 [.i64 e.sretPtr, .i64 e.stateVecPtr, .i64 e.msgVecPtr]
      (e.frame ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
        m.Heap e.physAvail e.slotsAvail) := by
  ir_sep_apply (frame_unpack_msg e)
  exact IRReaches.conseq (by sep_frame)
    (preamble_b0_gen (TopApiVDecBase.topApiCallees F K pl m d) e.ab e.retPost e.tailPost m.Block
      e.stateVecPtr e.msgVecPtr e.sretPtr e.dqMsg e.msgBs e.hmsg_lt61
      (frameNoMsg e ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap e.physAvail e.slotsAvail)
      (fun hmp => by
        ir_sep_apply (frameNoMsg_pack e)
        exact IRReaches.conseq (by sep_frame) (cleanup_b15_preamble e hmp))
      (fun mp remPtr msgRest hmp hrem_lt hrem_ok hrepack =>
        IRReaches.conseq (by sep_frame) (hB17 mp remPtr msgRest hmp hrem_lt hrem_ok hrepack)))

end PreambleBlocks

end LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
