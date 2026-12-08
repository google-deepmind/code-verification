/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.High.Fuse
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1A
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1B

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 `V1State` Arms Part C & Dispatcher (`ProtoEncodeStateVDecV1C`)

Verifies `headerReceived` (`B136`), `ekReceivedCt1Sampled` (`B143`), and the `B88` `.rodata`
jump-table switch dispatcher `b88_v1_switch_ok` covering all 11 `V1State.InnerState` arms over
`pqEncIR` (`ProofLib.VDec.V2`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit addPState subPState
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint64Field encodeBytesField
  encodeMessage encodeOptMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecJtAtom SpqrByteVecCapOwn uninit_split_at encodeMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice bv64_len_toNat bv64_dst_bound
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (msg_wrap_eq ofNat_add_comm_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  PqEncWP PqEncDeps pq_conseq symAddr_jt
  pq_wpOps_load16_u32_slice pq_wpOps_nil_switch pq_wpSwitch_of_find
  pq_call_encLen pq_call_varint pq_call_memcpy pq_call_msgFixed
  pack_ex_pure pack_byteVec
  encodeVarint_length_eq encodeKey_1_varint encodeKey_3_lenDelim
  encodeUint64Field_zero encodeUint64Field_ne_zero encodeBytesField_zero encodeBytesField_ne_zero
  hw_varint_vdec hi_msg_wrap ls_msg_wrap cs_add_ofNat
  eq_cap_add1 sub_hi_false sub_eq_false_of_lt
  wp_pull_ex wp_pull_pure wp_peek_byteVec wp_peek_optAuth wp_peek_optPolyDec wp_peek_optPolyEnc
  V1Word0Spec b261_polyDec_ok b285_polyEnc_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1A (
  arm_keysUnsampled_ok arm_ekSentCt1Received_ok arm_ct1Acknowledged_ok
  arm_headerSent_ok arm_ct1Received_ok arm_ct1Sampled_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1B (
  arm_noHeaderReceived_ok arm_ct2Sampled_ok arm_keysSampled_ok
)
open VDec.IR (Val)

/-! ## 1. Local V2 Peek Helpers -/

private theorem wp_peek_optUcHdrRecv {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderReceived)
    (hperm : P ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptUnchunkedHeaderReceivedPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide)
        (by dsimp only [OptUnchunkedHeaderReceivedPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some u =>
    dsimp only [UnchunkedHeaderReceivedPBOwn]; refine wp_pull_pure fun hp => ?_
    refine wp_peek_byteVec p dq u.hdr (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ OptProtoAuthenticatorOwn block (p + 0x18#64) dq u.auth ∗ ptsToU64 (p + 0x48#64) dq u.epoch
    refine pq_conseq (by dsimp only [rest]; sep_perm) (hk (BitVec.ofNat 64 cap) rest (eq_cap_add1 hcap) ?_)
    dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn, rest]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep))

private theorem wp_peek_optUcCt1SentEkRecv {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1SentEkReceived)
    (hperm : P ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide)
        (by dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some u =>
    dsimp only [UnchunkedCt1SentEkReceivedPBOwn]; refine wp_pull_pure fun hp => ?_
    refine wp_peek_byteVec p dq u.es (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.ek ∗
      SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗ ptsToU64 (p + 0x78#64) dq u.epoch
    refine pq_conseq (by dsimp only [rest]; sep_perm) (hk (BitVec.ofNat 64 cap) rest (eq_cap_add1 hcap) ?_)
    dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn, rest]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep))

/-- Local macro to encode a protobuf `bytes` field (length-check branch + tag byte + varint + memcpy). -/
local macro "step_bytes_field" deps:ident m:ident dq:ident ab:ident bufPtr:ident cap:ident hvf:ident hcap63:ident hnil:ident
    fieldAddr:term "," fieldPtrOff:term "," fieldLenOff:term ","
    fieldVal:term "," tag32:term "," tagByte:term "," curB:ident "," hcurB_fit:ident ","
    onZero:tactic "," onNonZero:tactic : tactic =>
  `(tactic| (
    have hsplit_v : SpqrByteVecOwn ($m).Block ($fieldAddr) $dq ($fieldVal) =
        (∃ₛ c, ∃ₛ p, ⌜($fieldAddr).toNat + 24 ≤ 2 ^ 64 ∧ ($fieldVal).length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
          ptsToU64 ($fieldAddr) $dq (BitVec.ofNat 64 c) ∗
          ptsToU64 ($fieldPtrOff) $dq p ∗
          ptsToU64 ($fieldLenOff) $dq (BitVec.ofNat 64 ($fieldVal).length) ∗
          (if c = 0 then emp else ptsTo p $dq ($fieldVal) ∗
            if $dq = .full then ptsToUninit (p + BitVec.ofNat 64 ($fieldVal).length) (c - ($fieldVal).length) ∗ ($m).Block p c else emp)) := by
      unfold SpqrByteVecOwn
      have ha1 : ($fieldAddr) + 8#64 = $fieldPtrOff := by rw [BitVec.add_assoc]; rfl
      have ha2 : ($fieldAddr) + 16#64 = $fieldLenOff := by rw [BitVec.add_assoc]; rfl
      rw [ha1, ha2]
    rw [hsplit_v]
    pq_exists dC; pq_exists dP; pq_pure_left hdP
    have hrep_v : (ptsToU64 ($fieldAddr) $dq (BitVec.ofNat 64 dC) ∗
        ptsToU64 ($fieldPtrOff) $dq dP ∗
        ptsToU64 ($fieldLenOff) $dq (BitVec.ofNat 64 ($fieldVal).length) ∗
        (if dC = 0 then emp else ptsTo dP $dq ($fieldVal) ∗
          if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp)) ⊢
        SpqrByteVecOwn ($m).Block ($fieldAddr) $dq ($fieldVal) := by
      have ha1 : ($fieldAddr) + 8#64 = $fieldPtrOff := by rw [BitVec.add_assoc]; rfl
      have ha2 : ($fieldAddr) + 16#64 = $fieldLenOff := by rw [BitVec.add_assoc]; rfl
      rw [← ha1, ← ha2]; exact pack_byteVec (block := ($m).Block) (dq := $dq) hdP
    pq_enter; pq_steps; pq_branch_bv hv0
    · have hlen0 : ($fieldVal).length = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hv0)
        simp only [BitVec.toNat_ofNat] at ht; omega
      have $hnil : ($fieldVal) = [] := List.eq_nil_of_length_eq_zero hlen0
      pq_sep_rw [hrep_v]
      $onZero
    · have hlen_nz : ($fieldVal).length ≠ 0 := fun h => by rw [h] at hv0; simp at hv0
      have hbf := encodeBytesField_ne_zero ($tag32) ($fieldVal) hlen_nz
      rw [show encodeKey ($tag32) .lengthDelimited = [$tagByte] by decide] at hbf
      have hbf_len : ($curB).length + 1 + (encodeVarint (BitVec.ofNat 64 ($fieldVal).length)).length + ($fieldVal).length ≤ $cap := by
        have htmp := $hcurB_fit
        rw [hbf] at htmp; simp only [List.length_append, List.length_singleton] at htmp; omega
      have hdC_nz : dC ≠ 0 := by omega
      have hite_v : (if dC = 0 then emp else ptsTo dP $dq ($fieldVal) ∗
          if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp) =
          (ptsTo dP $dq ($fieldVal) ∗
            if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp) :=
        ite_eq_right (fun h => absurd h hdC_nz)
      rw [hite_v]
      open_vec_push $bufPtr $cap $hvf $curB
      pq_enter; pq_steps
      close_vec_byte $curB, $tagByte, $hvf
      pq_call_var $deps, (BitVec.ofNat 64 ($fieldVal).length), ($ab 0 + 12#64), $bufPtr, $cap, ($curB ++ [$tagByte])
      · set curNext := ($curB ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($fieldVal).length)
        have hcurNext_len : curNext.length = ($curB).length + 1 + (encodeVarint (BitVec.ofNat 64 ($fieldVal).length)).length := by
          simp only [curNext, List.length_append, List.length_singleton]
        pq_sep_rw [spqrByteVecCapOwn_drop_pure $cap curNext (by omega)]
        pq_sep_rw [uninit_split_at $bufPtr curNext.length ($fieldVal).length $cap (by omega) ($hvf).2.2.2]
        pq_steps
        rw [sub_hi_false (by omega) $hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        have hlen_bv : (BitVec.ofNat 64 ($fieldVal).length).toNat = ($fieldVal).length :=
          bv64_len_toNat hdP.2.1 hdP.2.2.1
        pq_sep_rw [show ptsToUninit ($bufPtr + BitVec.ofNat 64 curNext.length) ($fieldVal).length ⊢
          ptsToUninit ($bufPtr + BitVec.ofNat 64 curNext.length) (BitVec.ofNat 64 ($fieldVal).length).toNat
          from by rw [hlen_bv]; exact Entails.rfl]
        pq_enter; pq_steps
        pq_call_cpy $deps, ($fieldVal)
        · pq_steps
          pq_sep_rw [spqrByteVecCapOwn_close_slice curNext ($fieldVal) (by omega) $hvf (by omega)]
          have hrep_v' : (ptsToU64 ($fieldAddr) $dq (BitVec.ofNat 64 dC) ∗
              ptsToU64 ($fieldPtrOff) $dq dP ∗
              ptsToU64 ($fieldLenOff) $dq (BitVec.ofNat 64 ($fieldVal).length) ∗
              (ptsTo dP $dq ($fieldVal) ∗
                if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp)) ⊢
              SpqrByteVecOwn ($m).Block ($fieldAddr) $dq ($fieldVal) := by
            rw [← hite_v]; exact hrep_v
          pq_sep_rw [hrep_v']
          have hnext_eq : curNext ++ ($fieldVal) = $curB ++ encodeBytesField ($tag32) ($fieldVal) := by
            rw [hbf]; simp only [curNext, List.append_assoc]
          rw [hnext_eq];
          $onNonZero
        · exact ⟨hlen_bv.symm, bv64_dst_bound (Nat.pos_of_ne_zero hlen_nz) (by omega) $hcap63 ($hvf).2.2.2,
            by rw [hlen_bv]; omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
  ))

/-! ## 5. Arm 6: `headerReceived` (`B136..B138`, `B178..B180`, `B246..B260`, `B261`) -/

theorem arm_headerReceived_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.HeaderReceived) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 136
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v =
      [0x3a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderReceived.encodeRaw v).length) ++
        V1State.Chunked.HeaderReceived.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 7#32 .lengthDelimited = [0x3a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.HeaderReceived.encodeRaw 7#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.HeaderReceived.encodeRaw v =
      encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc).length
  set decLen := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hraw_len : (V1State.Chunked.HeaderReceived.encodeRaw v).length = ucLen + decLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedHeaderReceivedPBOwn]; pq_pure_left hcp
  have ha_dec : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_dec]
  refine wp_peek_optUcHdrRecv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl)
    fun wUc ucRest heqUc hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  have hb179 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 179
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr]
        (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
          OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x3a#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyDec (selfPtr + 0xd8#64) dq v.receivingEk (by sep_frame; exact Entails.rfl)
      fun wDec decRest heqDec _ hdecRep => ?_
    have hb247 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 247
          [.i64 (BitVec.ofNat 64 decLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
            .i64 wDec, .i64 outVecPtr, .i64 selfPtr, .i64 (selfPtr + 0xd8#64)]
          (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
            OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x3a#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.HeaderReceived.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x3a#8])
      · set cur1 := (curBs ++ [0x3a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderReceived.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.HeaderReceived.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb259 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 259
              [.i64 wDec, .i64 outVecPtr, .i64 (selfPtr + 0xd8#64)]
              (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk) ⊢
              ChunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedHeaderReceivedPBOwn]; rw [ha_dec]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases hdec : v.receivingEk with
          | none =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.HeaderReceived.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc := by
                rw [hraw, hdec]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [hdec] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some d =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            dsimp only [OptPolyDecoderPBOwn]; pq_enter
            refine pq_conseq (P' := PolynomialDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq d ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ Frame))
              (by sep_perm) (b261_polyDec_ok deps (tag := 2#32) (by decide) (by decide) (by decide) ?_ ?_)
            · have hd : (encodeMessage PolynomialDecoder.encodeRaw 2#32 d).length = decLen := by
                simp only [decLen, hdec, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, hd]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialDecoder.encodeRaw 2#32 d =
                curBs ++ encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.HeaderReceived.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialDecoder.encodeRaw 2#32 d := by
                rw [hraw, hdec]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_d : (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                PolynomialDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq d) ⊢
                ChunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [hdec] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_d]; exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb259; simp only [encodeOptMessage, List.append_nil] at hb259
          exact pq_conseq (by sep_perm) hb259
        | some u =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) +
              V1State.Unchunked.HeaderReceived.encodedLen u := by
            simp only [ucLen, huc, encodeOptMessage]
            exact encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
          dsimp only [OptUnchunkedHeaderReceivedPBOwn]
          open_vec_push bufPtr cap hvf cur1
          pq_enter; pq_steps
          close_vec_byte cur1, 0x0a#8, hvf
          pq_call_enc (deps.fnSpec_encLen_17 (selfPtr + 0x88#64) u)
          · pq_steps
            pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
            · set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u))
              have hcurU_len : curU.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) := by
                simp only [curU, List.length_append, List.length_singleton, encodeVarint_length_eq]
              have hu_len_eq : (V1State.Unchunked.HeaderReceived.encodeRaw u).length =
                  V1State.Unchunked.HeaderReceived.encodedLen u := rfl
              have hu_enc : V1State.Unchunked.HeaderReceived.encodeRaw u =
                  encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                    encodeBytesField 3#32 u.hdr := rfl
              have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u =
                  curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                    encodeBytesField 3#32 u.hdr := by
                unfold encodeMessage; dsimp only
                rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
                simp only [curU, List.append_assoc]
              have huc_fit : (cur1 ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u).length ≤ cap := by
                rw [List.length_append, show (encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u).length = ucLen by simp [ucLen, huc, encodeOptMessage]]; omega
              dsimp only [UnchunkedHeaderReceivedPBOwn]; pq_pure_left hpU
              have ha_au : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
              have ha_ep : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha_au, ha_ep]
              have hpack_u : (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.hdr ∗
                  OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                  ptsToU64 (selfPtr + 0xd0#64) dq u.epoch) ⊢
                  OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
                dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]; rw [ha_au, ha_ep]
                exact pure_sepConj_intro_left hpU Entails.rfl
              -- B255: encode u.hdr (field 3, 0x1a)
              have hb255 : ∀ (curB : List (BitVec 8)),
                  curB = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 255
                    [.i64 selfPtr, .i64 wDec, .i64 outVecPtr, .i64 (selfPtr + 0xd8#64)]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.hdr ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
                      OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
                intro curB hcurB
                have hfitB : curB.length + (encodeBytesField 3#32 u.hdr).length ≤ cap := by
                  rw [huc_msg_eq, ← hcurB, List.length_append] at huc_fit; exact huc_fit
                step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
                  (selfPtr + 0x88#64), (selfPtr + 0x90#64), (selfPtr + 0x98#64),
                  u.hdr, 3#32, 0x1a#8, curB, hfitB,
                  (pq_sep_rw [hpack_u]; rw [huc] at hb259; dsimp only [encodeOptMessage] at hb259
                   rw [huc_msg_eq, ← hcurB, hnil, encodeBytesField_zero, List.append_nil] at hb259
                   exact pq_conseq (by sep_perm) hb259),
                  (pq_sep_rw [hpack_u]; rw [huc] at hb259; dsimp only [encodeOptMessage] at hb259
                   rw [huc_msg_eq, ← hcurB] at hb259
                   exact pq_conseq (by sep_perm) hb259)
              -- B253: encode u.auth
              have hb253 : ∀ (curA : List (BitVec 8)),
                  curA = curU ++ encodeUint64Field 1#32 u.epoch →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 253
                    [.i64 selfPtr, .i64 wDec, .i64 outVecPtr, .i64 (selfPtr + 0xd8#64)]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.hdr ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
                      OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
                intro curA hcurA
                refine wp_peek_optAuth (selfPtr + 0xa0#64) dq u.auth (by sep_frame; exact Entails.rfl) fun wA aRest heqA _ _ haRep => ?_
                pq_enter; pq_steps
                cases hauth : u.auth with
                | none =>
                  rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                  rw [heqA]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  pq_sep_rw [haRep]
                  exact pq_conseq (by sep_perm) (hb255 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))
                | some a =>
                  rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                  rw [heqA]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  rw [hauth] at haRep; pq_sep_rw [haRep]; dsimp only [OptProtoAuthenticatorOwn]
                  pq_enter
                  pq_call_fix (deps.fnSpec_auth (selfPtr + 0xa0#64) (ab 0 + 12#64) bufPtr a cap curA)
                  · pq_steps
                    have hnext := hb255 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) (by rw [hcurA, hauth]; rfl)
                    rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
                    exact pq_conseq (by sep_perm) hnext
                  · exact ⟨rfl, rfl, by
                      rw [huc_msg_eq, ← hcurA, hauth] at huc_fit
                      simp only [encodeOptMessage, List.length_append] at huc_fit; omega⟩
              -- B250 epilogue: epoch
              pq_steps; pq_branch_bv hep0
              · have hz : u.epoch = 0#64 := beq_iff_eq.mp hep0
                exact pq_conseq (by sep_perm) (hb253 curU (by rw [hz, encodeUint64Field_zero, List.append_nil]))
              · have hne : u.epoch ≠ 0#64 := fun h => by rw [h] at hep0; simp at hep0
                have hep_eq : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
                  rw [encodeUint64Field_ne_zero 1#32 u.epoch hne, encodeKey_1_varint]
                have hep_len : curU.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
                  rw [huc_msg_eq, hep_eq] at huc_fit; simp only [List.length_append, List.length_singleton] at huc_fit; omega
                open_vec_push bufPtr cap hvf curU
                pq_enter; pq_steps
                close_vec_byte curU, 0x08#8, hvf
                pq_call_var deps, u.epoch, (ab 0 + 12#64), bufPtr, cap, (curU ++ [0x08#8])
                · pq_steps
                  exact pq_conseq (by sep_perm)
                    (hb253 ((curU ++ [0x08#8]) ++ encodeVarint u.epoch) (by rw [hep_eq, List.append_assoc]))
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
          · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases hdec : v.receivingEk with
    | none =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hdecRep]
      have hdl0 : decLen = 0 := by simp [decLen, hdec, encodeOptMessage]
      rw [hdl0] at hb247
      pq_enter; exact pq_conseq (by sep_perm) hb247
    | some d =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [hdec] at hdecRep; pq_sep_rw [hdecRep]; dsimp only [OptPolyDecoderPBOwn]
      have hdl_eq : decLen = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen d)) +
          PolynomialDecoder.encodedLen d := by
        simp only [decLen, hdec, encodeOptMessage]
        exact encodeMessage_length PolynomialDecoder.encodeRaw 2#32 d ⟨by decide, by decide⟩
      pq_enter
      pq_call_enc (deps.fnSpec_encLen_23 (selfPtr + 0xd8#64) d)
      · pq_steps
        rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [msg_wrap_eq, ← hdl_eq]
        rw [hdec] at hb247; dsimp only [OptPolyDecoderPBOwn] at hb247
        exact pq_conseq (by sep_perm) hb247
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x3a#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb179
    pq_enter; exact pq_conseq (by sep_perm) hb179
  | some u =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x3a#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]; dsimp only [OptUnchunkedHeaderReceivedPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) +
        V1State.Unchunked.HeaderReceived.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_17 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb179; dsimp only [OptUnchunkedHeaderReceivedPBOwn] at hb179
      exact pq_conseq (by sep_perm) hb179
    · exact ⟨rfl, by omega⟩

/-! ## 6. Arm 8: `ekReceivedCt1Sampled` (`B143..B145`, `B182..B184`, `B262..B284`, `B285`) -/

theorem arm_ekReceivedCt1Sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.EkReceivedCt1Sampled) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedEkReceivedCt1SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 143
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedEkReceivedCt1SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v =
      [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length) ++
        V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 9#32 .lengthDelimited = [0x4a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v =
      encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc).length
  set encLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1).length
  have hraw_len : (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length = ucLen + encLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; pq_pure_left hcp
  have ha_enc : (selfPtr + 0x88#64) + 0x80#64 = selfPtr + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_enc]
  refine wp_peek_optUcCt1SentEkRecv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl)
    fun wUc ucRest heqUc hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  have hb183 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 183
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr]
        (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
          OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyEnc (selfPtr + 0x108#64) dq v.sendingCt1 (by sep_frame; exact Entails.rfl)
      fun wEnc encRest heqEnc _ hencRep => ?_
    have hb263 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 263
          [.i64 (BitVec.ofNat 64 encLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
            .i64 wEnc, .i64 outVecPtr, .i64 selfPtr]
          (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
            OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x4a#8])
      · set cur1 := (curBs ++ [0x4a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb283 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 283
              [.i64 wEnc, .i64 outVecPtr, .i64 selfPtr]
              (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1) ⊢
              ChunkedEkReceivedCt1SampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; rw [ha_enc]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases henc : v.sendingCt1 with
          | none =>
            rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
            rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc := by
                rw [hraw, henc]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [henc] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some e =>
            rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
            rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            dsimp only [OptPolyEncoderPBOwn]; pq_enter
            refine pq_conseq (P' := PolynomialEncoderPBOwn m.Block (selfPtr + 0x108#64) dq e ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ Frame))
              (by sep_perm) (b285_polyEnc_ok deps ?_ ?_)
            · have he : (encodeMessage PolynomialEncoder.encodeRaw 2#32 e).length = encLen := by
                simp only [encLen, henc, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, he]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialEncoder.encodeRaw 2#32 e =
                curBs ++ encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialEncoder.encodeRaw 2#32 e := by
                rw [hraw, henc]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_e : (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                PolynomialEncoderPBOwn m.Block (selfPtr + 0x108#64) dq e) ⊢
                ChunkedEkReceivedCt1SampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [henc] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_e]; exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb283; simp only [encodeOptMessage, List.append_nil] at hb283
          exact pq_conseq (by sep_perm) hb283
        | some u =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) +
              V1State.Unchunked.Ct1SentEkReceived.encodedLen u := by
            simp only [ucLen, huc, encodeOptMessage]
            exact encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
          dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
          open_vec_push bufPtr cap hvf cur1
          pq_enter; pq_steps
          close_vec_byte cur1, 0x0a#8, hvf
          pq_call_enc (deps.fnSpec_encLen_12 (selfPtr + 0x88#64) u)
          · pq_steps
            pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
            · set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u))
              have hcurU_len : curU.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) := by
                simp only [curU, List.length_append, List.length_singleton, encodeVarint_length_eq]
              have hu_len_eq : (V1State.Unchunked.Ct1SentEkReceived.encodeRaw u).length =
                  V1State.Unchunked.Ct1SentEkReceived.encodedLen u := rfl
              have hu_enc : V1State.Unchunked.Ct1SentEkReceived.encodeRaw u =
                  encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                    encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1 := rfl
              have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u =
                  curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                    encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1 := by
                unfold encodeMessage; dsimp only
                rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
                simp only [curU, List.append_assoc]
              have huc_fit : (cur1 ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u).length ≤ cap := by
                rw [List.length_append, show (encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u).length = ucLen by simp [ucLen, huc, encodeOptMessage]]; omega
              dsimp only [UnchunkedCt1SentEkReceivedPBOwn]; pq_pure_left hpU
              have ha_ek : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
              have ha_ct1 : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
              have ha_au : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
              have ha_ep : (selfPtr + 0x88#64) + 0x78#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha_ek, ha_ct1, ha_au, ha_ep]
              have hpack_u : (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.es ∗
                  SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.ek ∗
                  SpqrByteVecOwn m.Block (selfPtr + 0xb8#64) dq u.ct1 ∗
                  OptProtoAuthenticatorOwn m.Block (selfPtr + 0xd0#64) dq u.auth ∗
                  ptsToU64 (selfPtr + 0x100#64) dq u.epoch) ⊢
                  OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
                dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]
                rw [ha_ek, ha_ct1, ha_au, ha_ep]
                exact pure_sepConj_intro_left hpU Entails.rfl
              -- B279: encode u.ct1 (field 5, 0x2a)
              have hb279 : ∀ (curD : List (BitVec 8)),
                  curD = curU ++ encodeUint64Field 1#32 u.epoch ++
                    encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                    encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 279
                    [.i64 selfPtr, .i64 wEnc, .i64 outVecPtr]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.es ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.ek ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xb8#64) dq u.ct1 ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xd0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗
                      OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curD ∗ Frame) tailPost := by
                intro curD hcurD
                have hfitD : curD.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
                  rw [huc_msg_eq, ← hcurD, List.length_append] at huc_fit; exact huc_fit
                step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
                  (selfPtr + 0xb8#64), (selfPtr + 0xc0#64), (selfPtr + 0xc8#64),
                  u.ct1, 5#32, 0x2a#8, curD, hfitD,
                  (pq_sep_rw [hpack_u]; rw [huc] at hb283; dsimp only [encodeOptMessage] at hb283
                   rw [huc_msg_eq, ← hcurD, hnil, encodeBytesField_zero, List.append_nil] at hb283
                   exact pq_conseq (by sep_perm) hb283),
                  (pq_sep_rw [hpack_u]; rw [huc] at hb283; dsimp only [encodeOptMessage] at hb283
                   rw [huc_msg_eq, ← hcurD] at hb283
                   exact pq_conseq (by sep_perm) hb283)
              -- B275: encode u.ek (field 4, 0x22)
              have hb275 : ∀ (curC : List (BitVec 8)),
                  curC = curU ++ encodeUint64Field 1#32 u.epoch ++
                    encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.es →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 275
                    [.i64 selfPtr, .i64 wEnc, .i64 outVecPtr]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.es ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.ek ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xb8#64) dq u.ct1 ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xd0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗
                      OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curC ∗ Frame) tailPost := by
                intro curC hcurC
                have hfitC : curC.length + (encodeBytesField 4#32 u.ek).length ≤ cap := by
                  rw [huc_msg_eq, ← hcurC] at huc_fit; simp only [List.length_append] at huc_fit; omega
                step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
                  (selfPtr + 0xa0#64), (selfPtr + 0xa8#64), (selfPtr + 0xb0#64),
                  u.ek, 4#32, 0x22#8, curC, hfitC,
                  (exact pq_conseq (by sep_perm) (hb279 curC (by rw [hcurC, hnil, encodeBytesField_zero, List.append_nil]))),
                  (exact pq_conseq (by sep_perm) (hb279 (curC ++ encodeBytesField 4#32 u.ek) (by rw [hcurC])))
              -- B271: encode u.es (field 3, 0x1a)
              have hb271 : ∀ (curB : List (BitVec 8)),
                  curB = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 271
                    [.i64 selfPtr, .i64 wEnc, .i64 outVecPtr]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.es ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.ek ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xb8#64) dq u.ct1 ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xd0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗
                      OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
                intro curB hcurB
                have hfitB : curB.length + (encodeBytesField 3#32 u.es).length ≤ cap := by
                  rw [huc_msg_eq, ← hcurB] at huc_fit; simp only [List.length_append] at huc_fit; omega
                step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
                  (selfPtr + 0x88#64), (selfPtr + 0x90#64), (selfPtr + 0x98#64),
                  u.es, 3#32, 0x1a#8, curB, hfitB,
                  (exact pq_conseq (by sep_perm) (hb275 curB (by rw [hcurB, hnil, encodeBytesField_zero, List.append_nil]))),
                  (exact pq_conseq (by sep_perm) (hb275 (curB ++ encodeBytesField 3#32 u.es) (by rw [hcurB])))
              -- B269: encode u.auth
              have hb269 : ∀ (curA : List (BitVec 8)),
                  curA = curU ++ encodeUint64Field 1#32 u.epoch →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 269
                    [.i64 selfPtr, .i64 wEnc, .i64 outVecPtr]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.es ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.ek ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xb8#64) dq u.ct1 ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xd0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗
                      OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
                intro curA hcurA
                refine wp_peek_optAuth (selfPtr + 0xd0#64) dq u.auth (by sep_frame; exact Entails.rfl) fun wA aRest heqA _ _ haRep => ?_
                pq_enter; pq_steps
                cases hauth : u.auth with
                | none =>
                  rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                  rw [heqA]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  pq_sep_rw [haRep]
                  exact pq_conseq (by sep_perm) (hb271 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))
                | some a =>
                  rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                  rw [heqA]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  rw [hauth] at haRep; pq_sep_rw [haRep]; dsimp only [OptProtoAuthenticatorOwn]
                  pq_enter
                  pq_call_fix (deps.fnSpec_auth (selfPtr + 0xd0#64) (ab 0 + 12#64) bufPtr a cap curA)
                  · pq_steps
                    have hnext := hb271 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) (by rw [hcurA, hauth]; rfl)
                    rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
                    exact pq_conseq (by sep_perm) hnext
                  · exact ⟨rfl, rfl, by
                      rw [huc_msg_eq, ← hcurA, hauth] at huc_fit
                      simp only [encodeOptMessage, List.length_append] at huc_fit; omega⟩
              -- B266 epilogue: epoch
              pq_steps; pq_branch_bv hep0
              · have hz : u.epoch = 0#64 := beq_iff_eq.mp hep0
                exact pq_conseq (by sep_perm) (hb269 curU (by rw [hz, encodeUint64Field_zero, List.append_nil]))
              · have hne : u.epoch ≠ 0#64 := fun h => by rw [h] at hep0; simp at hep0
                have hep_eq : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
                  rw [encodeUint64Field_ne_zero 1#32 u.epoch hne, encodeKey_1_varint]
                have hep_len : curU.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
                  rw [huc_msg_eq, hep_eq] at huc_fit; simp only [List.length_append, List.length_singleton] at huc_fit; omega
                open_vec_push bufPtr cap hvf curU
                pq_enter; pq_steps
                close_vec_byte curU, 0x08#8, hvf
                pq_call_var deps, u.epoch, (ab 0 + 12#64), bufPtr, cap, (curU ++ [0x08#8])
                · pq_steps
                  exact pq_conseq (by sep_perm)
                    (hb269 ((curU ++ [0x08#8]) ++ encodeVarint u.epoch) (by rw [hep_eq, List.append_assoc]))
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
          · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases henc : v.sendingCt1 with
    | none =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hencRep]
      have hel0 : encLen = 0 := by simp [encLen, henc, encodeOptMessage]
      rw [hel0] at hb263
      pq_enter; exact pq_conseq (by sep_perm) hb263
    | some e =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [henc] at hencRep; pq_sep_rw [hencRep]; dsimp only [OptPolyEncoderPBOwn]
      have hel_eq : encLen = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen e)) +
          PolynomialEncoder.encodedLen e := by
        simp only [encLen, henc, encodeOptMessage]
        exact encodeMessage_length PolynomialEncoder.encodeRaw 2#32 e ⟨by decide, by decide⟩
      pq_enter
      pq_call_enc (deps.fnSpec_encLen_16 (selfPtr + 0x108#64) e)
      · pq_steps
        rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [msg_wrap_eq, ← hel_eq]
        rw [henc] at hb263; dsimp only [OptPolyEncoderPBOwn] at hb263
        exact pq_conseq (by sep_perm) hb263
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x4a#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb183
    pq_enter; exact pq_conseq (by sep_perm) hb183
  | some u =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x4a#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) +
        V1State.Unchunked.Ct1SentEkReceived.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_12 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb183; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn] at hb183
      exact pq_conseq (by sep_perm) hb183
    · exact ⟨rfl, by omega⟩

/-! ## 7. `B88` Jump-Table Switch Dispatcher (All 11 `V1State::InnerState` Arms) -/

private def jtTarget (idx : Nat) : BitVec 64 :=
  match idx with
  | 0 => 0x0#64 | 1 => 0xd5#64 | 2 => 0x46#64 | 3 => 0x9c#64 | 4 => 0x14#64
  | 5 => 0xee#64 | 6 => 0xfd#64 | 7 => 0xb5#64 | 8 => 0x125#64 | 9 => 0x2d#64 | _ => 0x116#64

private theorem jt_entry_val (idx : Nat) (hlt : idx < 11) :
    ((Arm64.word16OfBytesLE pqRatchetEncodeToVecJtAtom.bytes (2 * idx)).zeroExtend 32).zeroExtend 64 =
      jtTarget idx := by
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
  clear hlt
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem jt_bytes_len : pqRatchetEncodeToVecJtAtom.bytes.length = 22 := by decide

theorem b88_v1_switch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr w0 : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (s : V1State.InnerState) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hw0 : V1Word0Spec ⟨some s⟩ w0)
    (hfit : curBs.length + (V1State.InnerState.encode s).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ V1State.InnerState.encode s) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 88
      [.i64 w0, .i64 selfPtr, .i64 (selfPtr + 0x80#64), .i64 outVecPtr]
      (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
        Frame) tailPost := by
  have hstep : ∀ (idx : Nat) (_hlt : idx < 11) (tgt : VDec.IR.BlockId) (targs : List Nat) (armVals : List Val),
      (if ConditionHolds .CC (subPState (w0 ^^^ 0x8000000000000000#64) 0xb#64) = true
       then w0 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 0x7#32) = BitVec.ofNat 64 idx →
      ([(0x0#64, 89, [15, 13]), (0xd5#64, 129, [15, 13]), (0x46#64, 101, [15, 13]),
        (0x9c#64, 117, [15, 13]), (0x14#64, 93, [15, 13]), (0xee#64, 133, [15, 13]),
        (0xfd#64, 136, [15, 13]), (0xb5#64, 121, [14, 16, 15, 13]), (0x125#64, 143, [15, 13]),
        (0x2d#64, 97, [15, 13]), (0x116#64, 140, [15, 13])].find? (fun c => decide (jtTarget idx = c.1)) =
        some (jtTarget idx, tgt, targs)) →
      (VDec.IR.envGetList
        [Val.i64 (jtTarget idx),
         Val.i32 (BitVec.zeroExtend 32 (Arm64.word16OfBytesLE pqRatchetEncodeToVecJtAtom.bytes (2 * idx))),
         Val.i64 (pl.atomAddr pqRatchetEncodeToVecJtAtom.id + BitVec.ofNat 64 idx <<< 1),
         Val.i64 (BitVec.ofNat 64 idx <<< 1), Val.i64 (pl.atomAddr pqRatchetEncodeToVecJtAtom.id),
         Val.i64 (BitVec.ofNat 64 idx), Val.i64 (BitVec.zeroExtend 64 0x7#32),
         Val.flags (subPState (w0 ^^^ 0x8000000000000000#64) 0xb#64),
         Val.i64 ((w0 ^^^ 0x8000000000000000#64) - 0xb#64), Val.i64 0xb#64, Val.i32 0x7#32,
         Val.i64 (w0 ^^^ 0x8000000000000000#64), Val.i64 0x8000000000000000#64,
         Val.i64 outVecPtr, Val.i64 (selfPtr + 0x80#64), Val.i64 selfPtr, Val.i64 w0] targs = armVals) →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post tgt armVals
        (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame)
        tailPost →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 88
        [.i64 w0, .i64 selfPtr, .i64 (selfPtr + 0x80#64), .i64 outVecPtr]
        (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
          Frame) tailPost := by
    intro idx hlt tgt targs armVals hidx hfind hvals harm
    pq_enter
    rw [hidx, symAddr_jt pl aSN]
    have hshl : (BitVec.ofNat 64 idx) <<< (1 : Nat) = BitVec.ofNat 64 (2 * idx) := by
      have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
          idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
      clear hlt hidx hfind hvals harm
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine pq_wpOps_load16_u32_slice (base := pl.atomAddr pqRatchetEncodeToVecJtAtom.id)
      (dq := .discarded) (fullBs := pqRatchetEncodeToVecJtAtom.bytes) (idx := idx)
      (R := V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame)
      (hent := ?_) (haddr := ?_) (hbnd := by rw [jt_bytes_len]; omega)
      (hnext := ?_)
    · sep_perm
    · dsimp only [VDec.IR.envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.getD]
      rw [hshl]
    pq_steps
    refine pq_wpOps_nil_switch ?_
    dsimp only [VDec.IR.envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.getD]
    rw [jt_entry_val idx hlt]
    refine pq_wpSwitch_of_find hfind ?_
    rw [hvals]
    exact pq_conseq
      (by sep_perm : _ ⊢ (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
      (pq_conseq (sepConj_elim_left _ _) harm)
  have ha88 : (selfPtr + 0x80#64) + 8#64 = selfPtr + 0x88#64 := by rw [BitVec.add_assoc]; rfl
  cases s with
  | ct1Sampled v =>
    refine hstep 7 (by decide) 121 [14, 16, 15, 13] [.i64 (selfPtr + 0x80#64), .i64 w0, .i64 selfPtr, .i64 outVecPtr]
      (by rw [hw0.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    exact arm_ct1Sampled_ok deps v hvf hw0.2.2.2 hfit hk
  | keysUnsampled v =>
    refine hstep 0 (by decide) 89 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_keysUnsampled_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | keysSampled v =>
    refine hstep 1 (by decide) 129 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_keysSampled_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | headerSent v =>
    refine hstep 2 (by decide) 101 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_headerSent_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | ct1Received v =>
    refine hstep 3 (by decide) 117 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_ct1Received_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | ekSentCt1Received v =>
    refine hstep 4 (by decide) 93 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_ekSentCt1Received_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | noHeaderReceived v =>
    refine hstep 5 (by decide) 133 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_noHeaderReceived_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | headerReceived v =>
    refine hstep 6 (by decide) 136 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_headerReceived_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | ekReceivedCt1Sampled v =>
    refine hstep 8 (by decide) 143 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_ekReceivedCt1Sampled_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | ct1Acknowledged v =>
    refine hstep 9 (by decide) 97 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_ct1Acknowledged_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk
  | ct2Sampled v =>
    refine hstep 10 (by decide) 140 [15, 13] [.i64 selfPtr, .i64 outVecPtr] (by rw [hw0.2]; decide) (by decide) rfl ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢
    pq_exists tail; pq_pure_left hvp; rw [ha88]
    refine pq_conseq (by sep_perm) (arm_ct2Sampled_ok deps v hvf hfit ?_)
    refine pq_conseq (by
      rw [← ha88]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x80#64) dq _ ∗ _ ∗ _) ∗ _)
        (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) hk

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C
