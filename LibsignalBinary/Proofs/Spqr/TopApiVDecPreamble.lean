/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiPreambleBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5TopRecvDecomp

/-!
# SPQR v1.6.0 `spqr::recv` ProofLib V5 Preamble Proof (`TopApiVDecPreamble`)

Verifies `B0..B16` of `GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2` (stack probe,
empty-message fast path `B16`, two LEB128 varint loops `B3..B4` and `B9..B11`, and `.msgDecode`
exit via `B15`), handing off to `B17` whenever `msgPreamble e.msgBs = .ok mp` in
([LibsignalBinary](../../../README.md)).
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
open ProofLib.V4 (Val BlockId AllocaId)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch)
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
  TopApiVDecEnv TopApiReaches
  uninit_split uninit_split_off uninit_merge uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (cleanup_b15)
open GeneratedLean.VDec.SpqrV5TopRecvDecomp (spqrTopRecv_l2)

/-! ## 1. Pure Helpers -/

private abbrev sbfmByte32 (b : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b <<< 24).sshiftRight 24)

private theorem sbfmByte32_test31 (b : BitVec 8) :
    ((sbfmByte32 b &&& 0x80000000#64) != 0#64) = b.getLsbD 7 := by
  revert b; decide

private theorem select_ult_min10 {n : Nat} (hn : n < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 n) 10#64 then BitVec.ofNat 64 n else 10#64) =
      BitVec.ofNat 64 (min 10 n) := by
  by_cases h : n < 10
  · have hlt : BitVec.ult (BitVec.ofNat 64 n) 10#64 = true := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    have hmin : min 10 n = n := by omega
    simp [hlt, hmin]
  · have hlt : BitVec.ult (BitVec.ofNat 64 n) 10#64 = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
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
  prog : MidProg
  ext : Arm64EnvCtx
  cfg : Arm64CallCfg
  onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop
  ab : AllocaId → BitVec 64
  post : List Val → SepProp
  tailPost : List Val → SepProp
  block : BitVec 64 → Nat → SepProp
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqMsg : Dfrac
  msgBs : List (BitVec 8)
  hmsg_lt61 : msgBs.length < 2 ^ 61
  R : SepProp

private abbrev PreambleCtx.ctxBlock (e : PreambleCtx) : MidBlockCtx arm64V4Arch .erased where
  prog := e.prog
  ext := e.ext
  cfg := e.cfg
  onExit := e.onExit
  fn := spqrTopRecv_l2
  ab := e.ab
  post := e.post
  tailPost := e.tailPost

private abbrev PreambleWP (e : PreambleCtx) (b : BlockId) (args : List Val) : SepProp :=
  e.ctxBlock.wpBlk b args

private abbrev PreambleReaches (e : PreambleCtx) (b : BlockId) (args : List Val) (P : SepProp) : Prop :=
  P ⊢ PreambleWP e b args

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
      PreambleReaches e 15 [.int .w64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
         .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
         .int .w64 (BitVec.zeroExtend 64 mp.version)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) ⊢
      PreambleWP e 12
        [.int .w64 (msgBuf + 1#64),
         .int .w64 e.stateVecPtr,
         .int .w64 e.sretPtr,
         .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.ofNat 64 e.msgBs.length),
         .int .w64 index64,
         .int .w64 epoch,
         .int .w64 (BitVec.zeroExtend 64 ver),
         .int .w64 (BitVec.ofNat 64 (pref1.length + (vpref.length + 1))),
         .int .w64 sb] := by
  have hlt := e.hmsg_lt61
  prog_steps_block
  prog_branch
  · rename_i hbr
    have hb7 : bLast.getLsbD 7 = true := by
      rw [hsb, sbfmByte32_test31] at hbr; exact hbr
    have hmp : msgPreamble e.msgBs = .error .msgDecode := by
      rw [hmsg]; exact msgPreamble_err_of_index_err hepoch hepoch_nz (herr hb7)
    exact Entails.trans (by
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ∗ e.R) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _ hrepack_full)) (hB15 hmp)
  · rename_i hbr
    have hb7 : bLast.getLsbD 7 = false := by
      rw [hsb, sbfmByte32_test31] at hbr; simpa using hbr
    have hidx := hdone hb7
    prog_steps_block
    prog_branch
    · rename_i hbr32
      have hne : index64 >>> 32 ≠ 0#64 := fun h => by
        rw [h] at hbr32; exact absurd hbr32 (by decide)
      have hnlt : ¬ (index64.toNat < 2 ^ 32) := mt (lsr32_eq_zero_iff index64).mpr hne
      have hmp : msgPreamble e.msgBs = .error .msgDecode := by
        rw [hmsg]; exact msgPreamble_err_of_index_ge32 hepoch hepoch_nz hidx hnlt
      exact Entails.trans (by
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ∗ e.R) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ hrepack_full)) (hB15 hmp)
    · rename_i hbr32
      have hzero : index64 >>> 32 = 0#64 := by
        have h : (index64 >>> 32 == 0#64) = true := by simpa using hbr32
        exact eq_of_beq h
      have hlt32 : index64.toNat < 2 ^ 32 := (lsr32_eq_zero_iff index64).mp hzero
      have hmp : msgPreamble e.msgBs =
          .ok { version := ver, epoch := epoch, index := index64.setWidth 32, remaining := vtail } := by
        rw [hmsg]; exact msgPreamble_ok_of_index_lt32 hepoch hepoch_nz hidx hlt32
      have htot : e.msgBs.length = 1 + (pref1.length + (vpref.length + 1)) + vtail.length := by
        rw [hmsg, List.length_cons, hrest1, List.length_append, hrest2, List.length_append,
          List.length_cons]; omega
      prog_steps_block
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
        refine Entails.trans (by rw [hsplit]; sep_perm :
          _ ⊢ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) hrepack_full
      have h17 := hB17 { version := ver, epoch := epoch, index := index64.setWidth 32, remaining := vtail }
        (msgBuf + BitVec.ofNat 64 (1 + (pref1.length + (vpref.length + 1))))
        (ptsTo msgBuf e.dqMsg prefAll ∗ msgHdr) hmp (by dsimp only; omega) hrem_ok hrepack_rem
      rw [hrem_len, hrem_ptr, hidx_eq]
      exact Entails.trans (by rw [hsplit]; sep_perm) h17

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
      PreambleReaches e 15 [.int .w64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
         .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
         .int .w64 (BitVec.zeroExtend 64 mp.version)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    ∀ (fuel : Nat) (j : Nat) (vpref vcur : List (BitVec 8)) (acc : BitVec 64),
      fuel = min 10 rest2.length - j →
      j < min 10 rest2.length →
      rest2 = vpref ++ vcur →
      vpref.length = j →
      decodeVarintLoop 0 0#64 rest2 = decodeVarintLoop j acc vcur →
      (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) ⊢
        PreambleWP e 9
          [.int .w64 (msgBuf + 1#64),
           .int .w64 e.stateVecPtr,
           .int .w64 e.sretPtr,
           .int .w64 (e.ab 0 + 4896#64),
           .int .w64 (BitVec.ofNat 64 e.msgBs.length),
           .int .w64 acc,
           .int .w64 epoch,
           .int .w64 (BitVec.zeroExtend 64 ver),
           .int .w64 (BitVec.ofNat 64 (pref1.length + j)),
           .int .w64 (BitVec.ofNat 64 (7 * j)),
           .int .w64 (BitVec.ofNat 64 (pref1.length - 1 + j)),
           .int .w64 (BitVec.ofNat 64 (e.msgBs.length - 2)),
           .int .w64 (BitVec.ofNat 64 (min 10 rest2.length)),
           .int .w64 (BitVec.ofNat 64 (j + 1))] := by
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
      prog_steps_block
      prog_branch_false by
        rw [beq_eq_false_iff_ne]
        intro h
        have heq := (bv64_ofNat_eq_iff (by omega) (by omega)).mp h
        omega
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
      rw [hsplit_b]
      prog_steps_block
      have hacc' : ((BitVec.zeroExtend 64 b &&& 0x7f#64) <<<
          ((BitVec.ofNat 64 (7 * j)).toNat % 64)) ||| acc =
          acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * j)) :=
        varint_acc_step_eq acc b (by omega)
      have hstep_x10 : BitVec.ofNat 64 (pref1.length + j) + 1#64 =
          BitVec.ofNat 64 (pref1.length + (j + 1)) := by
        rw [bv64_ofNat_add, Nat.add_assoc]
      prog_branch
      · rename_i hbr_max
        have hge : min 10 rest2.length ≤ j + 1 := by
          have hle := hbr_max; simp [BitVec.ule, BitVec.toNat_ofNat] at hle; omega
        have hmax : j + 1 = min 10 rest2.length := by omega
        refine Entails.trans (show _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R by
          rw [hsplit_b]; sep_perm) ?_
        rw [hacc', hstep_x10, ← hvpref]
        exact preamble_b12 e hmsg hrest1 hepoch hepoch_nz hvsplit rfl
          (fun hb => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb)
          (fun hb => decodeVarint_err_of_bit7_true_at_max hvsplit hvpref hinv hb hmax)
          hbuf_nz hbuf_bnd hrepack_full hB15 hB17
      · rename_i hbr_max
        have hlt_max : j + 1 < min 10 rest2.length := by
          have hle := hbr_max; simp [BitVec.ule, BitVec.toNat_ofNat] at hle; omega
        prog_steps_block
        prog_branch
        · rename_i hbr_bit
          have hb7 : b.getLsbD 7 = true := by
            rw [sbfmByte32_test31] at hbr_bit; exact hbr_bit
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
          refine Entails.trans (show _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R by
            rw [hsplit_b]; sep_perm) ?_
          rw [hacc', hstep_x10, hsh, hx15, hx12]
          exact ih (j + 1) (vpref ++ [b]) vtail _ (by omega) hlt_max hvsplit' hvpref' hinv'
        · rename_i hbr_bit
          have hb7 : b.getLsbD 7 = false := by
            rw [sbfmByte32_test31] at hbr_bit; simpa using hbr_bit
          refine Entails.trans (show _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R by
            rw [hsplit_b]; sep_perm) ?_
          rw [hacc', hstep_x10, ← hvpref]
          exact preamble_b12 e hmsg hrest1 hepoch hepoch_nz hvsplit rfl
            (fun _ => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb7)
            (fun h => absurd h (by rw [hb7]; decide))
            hbuf_nz hbuf_bnd hrepack_full hB15 hB17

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
      PreambleReaches e 15 [.int .w64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
         .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
         .int .w64 (BitVec.zeroExtend 64 mp.version)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) ⊢
      PreambleWP e 5
        [.int .w64 (msgBuf + 1#64),
         .int .w64 e.stateVecPtr,
         .int .w64 e.sretPtr,
         .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.ofNat 64 e.msgBs.length),
         .int .w64 epoch,
         .int .w64 (BitVec.zeroExtend 64 ver),
         .int .w64 (BitVec.ofNat 64 (1 + (vpref.length + 1))),
         .int .w64 sb] := by
  have hlt := e.hmsg_lt61
  prog_steps_block
  prog_branch
  · rename_i hbr
    have hb7 : bLast.getLsbD 7 = true := by
      rw [hsb, sbfmByte32_test31] at hbr; exact hbr
    have hmp : msgPreamble e.msgBs = .error .msgDecode := by
      rw [hmsg]; exact msgPreamble_err_of_epoch_err (herr hb7)
    exact Entails.trans (by
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ∗ e.R) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _ hrepack_full)) (hB15 hmp)
  · rename_i hbr
    have hb7 : bLast.getLsbD 7 = false := by
      rw [hsb, sbfmByte32_test31] at hbr; simpa using hbr
    have hepoch := hdone hb7
    prog_steps_block
    prog_branch
    · rename_i hbr_ep
      have hz : epoch = 0#64 := eq_of_beq hbr_ep
      subst hz
      have hmp : msgPreamble e.msgBs = .error .msgDecode := by
        rw [hmsg]; exact msgPreamble_err_of_epoch_zero hepoch
      exact Entails.trans (by
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ∗ e.R) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ hrepack_full)) (hB15 hmp)
    · rename_i hbr_ep
      have hnz : epoch ≠ 0#64 := fun h => by rw [h] at hbr_ep; exact absurd hbr_ep (by decide)
      have htot : e.msgBs.length = 1 + (vpref.length + 1) + vtail.length := by
        rw [hmsg, List.length_cons, hrest1, List.length_append, List.length_cons]; omega
      prog_steps_block
      prog_branch
      · rename_i hbr_ls
        have hle : e.msgBs.length ≤ 1 + (vpref.length + 1) := by
          have h := hbr_ls; simp [BitVec.ule, BitVec.toNat_ofNat] at h; omega
        have hvtail0 : vtail = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hvtail0
        have hmp : msgPreamble e.msgBs = .error .msgDecode := by
          rw [hmsg]; exact msgPreamble_err_of_index_err hepoch hnz rfl
        exact Entails.trans (by
          refine Entails.trans (by sep_perm :
            _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ∗ e.R) ?_
          exact sepConj_mono_right _ (sepConj_mono_left _ hrepack_full)) (hB15 hmp)
      · rename_i hbr_ls
        have hgt : 1 + (vpref.length + 1) < e.msgBs.length := by
          have h := hbr_ls; simp [BitVec.ule, BitVec.toNat_ofNat] at h; omega
        prog_steps_block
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
        rw [hrem2_sub, select_ult_min10 (by omega), hsub1, hsub2, hsub_len2]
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
      PreambleReaches e 15 [.int .w64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
         .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
         .int .w64 (BitVec.zeroExtend 64 mp.version)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    ∀ (fuel : Nat) (i : Nat) (vpref vcur : List (BitVec 8)) (acc : BitVec 64),
      fuel = min 10 rest1.length - i →
      i < min 10 rest1.length →
      rest1 = vpref ++ vcur →
      vpref.length = i →
      decodeVarintLoop 0 0#64 rest1 = decodeVarintLoop i acc vcur →
      (ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R) ⊢
        PreambleWP e 3
          [.int .w64 (msgBuf + 1#64),
           .int .w64 e.stateVecPtr,
           .int .w64 e.sretPtr,
           .int .w64 (e.ab 0 + 4896#64),
           .int .w64 (BitVec.ofNat 64 e.msgBs.length),
           .int .w64 acc,
           .int .w64 (BitVec.zeroExtend 64 ver),
           .int .w64 (BitVec.ofNat 64 (7 * i)),
           .int .w64 msgBuf,
           .int .w64 (BitVec.ofNat 64 (min 10 rest1.length)),
           .int .w64 (BitVec.ofNat 64 (i + 1))] := by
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
      rw [hsplit_b]
      prog_steps_block
      have hacc' : ((BitVec.zeroExtend 64 b &&& 0x7f#64) <<<
          ((BitVec.ofNat 64 (7 * i)).toNat % 64)) ||| acc =
          acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i)) :=
        varint_acc_step_eq acc b (by omega)
      have hidx_next : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (1 + (i + 1)) := by
        rw [bv64_ofNat_add]; congr 1; omega
      prog_branch
      · rename_i hbr_max
        have hge : min 10 rest1.length ≤ i + 1 := by
          have h := hbr_max; simp [BitVec.ule, BitVec.toNat_ofNat] at h; omega
        have hmax : i + 1 = min 10 rest1.length := by omega
        refine Entails.trans (show _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R by
          rw [hsplit_b]; sep_perm) ?_
        rw [hacc', hidx_next, ← hvpref]
        exact preamble_b5 e hmsg hvsplit rfl
          (fun hb => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb)
          (fun hb => decodeVarint_err_of_bit7_true_at_max hvsplit hvpref hinv hb hmax)
          hbuf_nz hbuf_bnd hrepack_full hB15 hB17
      · rename_i hbr_max
        have hlt_max : i + 1 < min 10 rest1.length := by
          have h := hbr_max; simp [BitVec.ule, BitVec.toNat_ofNat] at h; omega
        prog_steps_block
        prog_branch
        · rename_i hbr_bit
          have hb7 : b.getLsbD 7 = true := by
            rw [sbfmByte32_test31] at hbr_bit; exact hbr_bit
          have hinv' := decodeVarintLoop_step_of_bit7_true_lt hinv hb7 (by omega)
          have hvsplit' : rest1 = (vpref ++ [b]) ++ vtail := by
            rw [hvsplit, List.append_assoc, List.singleton_append]
          have hvpref' : (vpref ++ [b]).length = i + 1 := by simp [hvpref]
          have hsh : BitVec.ofNat 64 (7 * i) + 7#64 = BitVec.ofNat 64 (7 * (i + 1)) := by
            rw [bv64_ofNat_add, Nat.mul_add_one]
          have hidx' : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 1 + 1) :=
            bv64_ofNat_add
          refine Entails.trans (show _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R by
            rw [hsplit_b]; sep_perm) ?_
          rw [hacc', hsh, hidx']
          exact ih (i + 1) (vpref ++ [b]) vtail _ (by omega) hlt_max hvsplit' hvpref' hinv'
        · rename_i hbr_bit
          have hb7 : b.getLsbD 7 = false := by
            rw [sbfmByte32_test31] at hbr_bit; simpa using hbr_bit
          refine Entails.trans (show _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr ∗ e.R by
            rw [hsplit_b]; sep_perm) ?_
          rw [hacc', hidx_next, ← hvpref]
          exact preamble_b5 e hmsg hvsplit rfl
            (fun _ => by rw [hvpref]; exact decodeVarint_done_of_bit7_false hinv hb7)
            (fun h => absurd h (by rw [hb7]; decide))
            hbuf_nz hbuf_bnd hrepack_full hB15 hB17

private theorem preamble_b0_ctx (e : PreambleCtx)
    (hB15 : msgPreamble e.msgBs = .error .msgDecode →
      PreambleReaches e 15 [.int .w64 e.sretPtr]
        (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R))
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble e.msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs) →
      PreambleReaches e 17
        [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
         .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
         .int .w64 (BitVec.zeroExtend 64 mp.version)]
        (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ e.R)) :
    (ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn e.block e.msgVecPtr e.dqMsg e.msgBs ∗ e.R) ⊢
      PreambleWP e 0 [.int .w64 e.sretPtr, .int .w64 e.stateVecPtr, .int .w64 e.msgVecPtr] := by
  have hlt := e.hmsg_lt61
  -- Unpack `SpqrByteVecOwn` and split `ab 0` for the stack probe store at `ab 0 + 800`.
  unfold SpqrByteVecOwn
  ipm enter as [hAb, ⟨cap, msgBuf, [pure hVecPure, hCap, hBufPtr, hLen, hData]⟩, hR]
  rcases hVecPure with ⟨hmsg_hb, hlen_cap, hcap_lt, hbuf_nz, hbuf_cap⟩
  ipm have [hAbLo, hAbHi] consuming hAb by uninit_split (e.ab 0) 800 4096 (by decide)
  ipm have [hProbe, hAbTail] consuming hAbHi by uninit_split_off (e.ab 0) 800 8 4088 (by decide)
  ipm exit
  prog_enter
  prog_pure_n 3
  prog_store
  -- Immediately forget the stack probe store and re-merge `ab 0` before the `msgLen` load absorbs `|==>`.
  ipm enter as [hProbeW, _, [[[[[hCap, hBufPtr], hLen], hData], hR], hAbLo], hAbTail]
  ipm update hProbeU consuming hProbeW by
    (show ptsTo (e.ab 0 + 800#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ⊢
        |==> ptsToUninit (e.ab 0 + 800#64) 8 from
      AtomSep.ptsTo_uninit_of_full (e.ab 0 + 800#64) (Val.encodeLE .w64 (.int .w64 0#64)))
  ipm have hAbHi consuming [hProbeU, hAbTail] by uninit_merge_off (e.ab 0) 800 8 4088 (by decide)
  ipm have hAbFull consuming [hAbLo, hAbHi] by uninit_merge (e.ab 0) 800 4096 (by decide)
  ipm exit
  rw [AtomSep.pers_emp, emp_sepConj]
  change _ ∗ ptsToUninit (e.ab 0) 4896 ⊢ _
  prog_steps_block
  by_cases hbr_zero : (BitVec.ofNat 64 e.msgBs.length == 0#64) = true
  · -- `msgBs = []`: `B16 -> B17`
    rw [ite_eq_left hbr_zero]
    have hlen0 : e.msgBs.length = 0 := by
      have h0 := congrArg BitVec.toNat (eq_of_beq hbr_zero)
      simp only [BitVec.toNat_ofNat] at h0; omega
    have hnil : e.msgBs = [] := List.eq_nil_of_length_eq_zero hlen0
    have hmp : msgPreamble e.msgBs =
        .ok { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] } := by
      rw [hnil]; exact msgPreamble_nil_eq
    prog_steps_block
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
    exact Entails.trans (by sep_perm) h17
  · -- `msgBs ≠ []`: `B1 -> B2 -> B3`
    rw [ite_eq_right hbr_zero]
    have hlen_pos : 0 < e.msgBs.length := by
      by_contra h0
      have hz : e.msgBs.length = 0 := by omega
      rw [hz] at hbr_zero; exact absurd (by decide : (BitVec.ofNat 64 0 == 0#64) = true) hbr_zero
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
      simp only [hcap_ne, ↓reduceIte, msgHdr]; sep_perm
    cases hmsg : e.msgBs with
    | nil => simp [hmsg] at hlen_pos
    | cons ver rest1 =>
      rw [← hmsg]
      prog_steps_block
      by_cases hbr_one : (BitVec.ofNat 64 e.msgBs.length == 1#64) = true
      · rw [ite_eq_left hbr_one]
        have hlen1 : e.msgBs.length = 1 := by
          have h1 := congrArg BitVec.toNat (eq_of_beq hbr_one)
          simp only [BitVec.toNat_ofNat] at h1; omega
        have hr1 : rest1 = [] := List.eq_nil_of_length_eq_zero (by rw [hmsg] at hlen1; simpa using hlen1)
        subst hr1
        have hmp : msgPreamble e.msgBs = .error .msgDecode := by
          rw [hmsg]; exact msgPreamble_singleton_err ver
        exact Entails.trans (by
          refine Entails.trans (by dsimp only [msgHdr]; sep_perm :
            _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ (ptsTo msgBuf e.dqMsg e.msgBs ∗ msgHdr) ∗ e.R) ?_
          exact sepConj_mono_right _ (sepConj_mono_left _ hrepack_full)) (hB15 hmp)
      · rw [ite_eq_right hbr_one]
        have hlen_ge2 : 2 ≤ e.msgBs.length := by
          by_contra hlt2
          have h1 : e.msgBs.length = 1 := by omega
          rw [h1] at hbr_one; exact absurd (by decide : (BitVec.ofNat 64 1 == 1#64) = true) hbr_one
        have hr1_len : rest1.length = e.msgBs.length - 1 := by rw [hmsg, List.length_cons]; omega
        have hsplit0 : ptsTo msgBuf e.dqMsg e.msgBs =
            (ptsToU8 msgBuf e.dqMsg ver ∗ ptsTo (msgBuf + 1#64) e.dqMsg rest1) := by
          rw [hmsg]; exact ptsTo_split_cons msgBuf e.dqMsg ver rest1 (by rw [← hmsg]; omega)
        rw [hsplit0]
        prog_steps_block
        have hsub1 : BitVec.ofNat 64 e.msgBs.length - 1#64 = BitVec.ofNat 64 rest1.length := by
          rw [bv64_ofNat_sub (by omega) (by omega), hr1_len]
        rw [hsub1, select_ult_min10 (by omega)]
        have hloop := preamble_loop1 e hmsg hbuf_nz (by omega) hrepack_full hB15 hB17
          (min 10 rest1.length) 0 [] rest1 0#64 (by omega) (by omega) rfl rfl rfl
        exact Entails.trans (by rw [hsplit0]; dsimp only [msgHdr]; sep_perm) hloop

/-- Callee-agnostic V5 entry `B0..B16`: parses `msgPreamble msgBs`, handing off to `hB15` on
`.error .msgDecode` or to `hB17` on `.ok mp`. -/
theorem preamble_b0_gen
    (c : MidBlockCtx arm64V4Arch .erased)
    (hFn : c.fn = spqrTopRecv_l2)
    (block : BitVec 64 → Nat → SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqMsg : Dfrac)
    (msgBs : List (BitVec 8)) (hmsg_lt61 : msgBs.length < 2 ^ 61) (R : SepProp)
    (hB15 : msgPreamble msgBs = .error .msgDecode →
      (ptsToUninit (c.ab 0) 4896 ∗ SpqrByteVecOwn block msgVecPtr dqMsg msgBs ∗ R) ⊢
        c.wpBlk 15 [.int .w64 sretPtr])
    (hB17 : ∀ (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp),
      msgPreamble msgBs = .ok mp →
      mp.remaining.length < 2 ^ 63 →
      (mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64) →
      ((ptsTo remPtr dqMsg mp.remaining ∗ msgRest) ⊢
        SpqrByteVecOwn block msgVecPtr dqMsg msgBs) →
      (ptsToUninit (c.ab 0) 4896 ∗ ptsTo remPtr dqMsg mp.remaining ∗ msgRest ∗ R) ⊢
        c.wpBlk 17
          [.int .w64 stateVecPtr, .int .w64 sretPtr, .int .w64 (c.ab 0 + 4896#64),
           .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
           .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
           .int .w64 (BitVec.zeroExtend 64 mp.version)]) :
    (ptsToUninit (c.ab 0) 4896 ∗ SpqrByteVecOwn block msgVecPtr dqMsg msgBs ∗ R) ⊢
      c.wpBlk 0 [.int .w64 sretPtr, .int .w64 stateVecPtr, .int .w64 msgVecPtr] := by
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn hB15 hB17 ⊢
    subst hFn
    exact preamble_b0_ctx
      ⟨prog, ext, cfg, onExit, ab, post, tailPost, block, stateVecPtr, msgVecPtr, sretPtr, dqMsg,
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

omit [SepPersistent ctx] in
private theorem frameNoMsg_pack (e : TopApiVDecEnv F K m d) :
    (frameNoMsg e ∗ SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) ⊢ e.frame := by
  unfold frameNoMsg TopApiVDecEnv.frame; sep_perm

omit [SepPersistent ctx] in
private theorem frame_unpack_msg (e : TopApiVDecEnv F K m d) :
    e.frame ⊢ frameNoMsg e ∗ SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs := by
  unfold frameNoMsg TopApiVDecEnv.frame; sep_perm

private theorem cleanup_b15_preamble (e : TopApiVDecEnv F K m d)
    (hmp : msgPreamble e.msgBs = .error .msgDecode) :
    TopApiReaches e 15 [.int .w64 e.sretPtr]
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
        [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
         .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
         .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
         .int .w64 (BitVec.zeroExtend 64 mp.version)]
        (frameNoMsg e ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
          ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗ m.Heap e.physAvail e.slotsAvail)) :
    TopApiReaches e 0 [.int .w64 e.sretPtr, .int .w64 e.stateVecPtr, .int .w64 e.msgVecPtr]
      (e.frame ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
        m.Heap e.physAvail e.slotsAvail) := by
  refine Entails.trans (by
    refine Entails.trans (sepConj_mono_left _ (frame_unpack_msg e)) ?_
    sep_perm : _ ⊢ ptsToUninit (e.ab 0) 4896 ∗ SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      (frameNoMsg e ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap e.physAvail e.slotsAvail)) ?_
  exact preamble_b0_gen e.ctxBlock rfl m.Block
    e.stateVecPtr e.msgVecPtr e.sretPtr e.dqMsg e.msgBs e.hmsg_lt61
    (frameNoMsg e ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap e.physAvail e.slotsAvail)
    (fun hmp => Entails.trans (by
      refine Entails.trans (by sep_perm :
        _ ⊢ (frameNoMsg e ∗ SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) ∗
          ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
          m.Heap e.physAvail e.slotsAvail) ?_
      exact sepConj_mono_left _ (frameNoMsg_pack e)) (cleanup_b15_preamble e hmp))
    (fun mp remPtr msgRest hmp hrem_lt hrem_ok hrepack =>
      Entails.trans (by sep_perm) (hB17 mp remPtr msgRest hmp hrem_lt hrem_ok hrepack))

end PreambleBlocks

end LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
