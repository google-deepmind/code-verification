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

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 `V1State` Arms Part B (`ProtoEncodeStateVDecV1B`)

Verifies `noHeaderReceived` (`B133`), `ct2Sampled` (`B140`), and `keysSampled` (`B129`) over
`pqEncIR` (`ProofLib.VDec.V2`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1B

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit addPState subPState
  sepConj_assoc sepConj_mono_left sepConj_mono_right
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
  nicheMinus2Word OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysSampledPBOwn ChunkedNoHeaderReceivedPBOwn ChunkedCt2SampledPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  SpqrByteVecCapOwn uninit_split_at encodeMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice bv64_len_toNat bv64_dst_bound
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (msg_wrap_eq ofNat_add_comm_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  PqEncWP PqEncDeps pq_conseq
  pq_call_encLen pq_call_varint pq_call_memcpy pq_call_msgFixed
  pack_ex_pure pack_byteVec
  encodeVarint_length_eq encodeKey_1_varint encodeKey_3_lenDelim
  encodeUint64Field_zero encodeUint64Field_ne_zero encodeBytesField_zero encodeBytesField_ne_zero
  hw_varint_vdec hi_msg_wrap ls_msg_wrap cs_add_ofNat
  eq_cap_add1 eq_cap_add2 ne_cap_add2 sub_hi_false sub_eq_false_of_lt
  wp_pull_ex wp_pull_pure wp_peek_byteVec wp_peek_optAuth wp_peek_optPolyDec wp_peek_optPolyEnc
  b220_polyDec_ok b285_polyEnc_ok b286_polyEnc_ok
)
open VDec.IR (Val)

/-! ## 1. Local V2 Peek Helpers -/

private theorem wp_peek_optUcHdrSent {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderSent)
    (hperm : P ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptUnchunkedHeaderSentPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide)
        (by dsimp only [OptUnchunkedHeaderSentPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some u =>
    dsimp only [UnchunkedHeaderSentPBOwn]; refine wp_pull_pure fun hp => ?_
    refine wp_peek_byteVec p dq u.ek (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.dk ∗
      OptProtoAuthenticatorOwn block (p + 0x30#64) dq u.auth ∗ ptsToU64 (p + 0x60#64) dq u.epoch
    refine pq_conseq (by dsimp only [rest]; sep_perm) (hk (BitVec.ofNat 64 cap) rest (eq_cap_add1 hcap) ?_)
    dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn, rest]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep))

private theorem wp_peek_optUcNoHdrRecv {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.NoHeaderReceived)
    (hperm : P ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .NE (addPState w 2#64) = opt.isSome →
      ConditionHolds .EQ (addPState w 2#64) = opt.isNone →
      (∀ u, opt = some u → ConditionHolds .EQ (addPState w 1#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) (by decide) (by decide) (fun _ h => nomatch h)
        (by dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some u =>
    dsimp only [UnchunkedNoHeaderReceivedPBOwn]; refine wp_pull_pure fun hp => ?_
    refine wp_peek_optAuth p dq u.auth (by sep_frame; exact Entails.rfl) fun w arest heq1 heq2 hne2 harep => ?_
    let rest := arest ∗ ptsToU64 (p + 0x30#64) dq u.epoch
    refine pq_conseq (by dsimp only [rest]; sep_perm)
      (hk w rest hne2 heq2 (fun _ hu => by cases hu; exact heq1) ?_)
    dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, rest]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ arest) ∗ _) (sepConj_mono_left _ harep))

private theorem wp_peek_optUcCt2Sent {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct2Sent)
    (hperm : P ⊢ OptUnchunkedCt2SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .NE (addPState w 2#64) = opt.isSome →
      ConditionHolds .EQ (addPState w 2#64) = opt.isNone →
      (∀ u, opt = some u → ConditionHolds .EQ (addPState w 1#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt2SentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptUnchunkedCt2SentPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) (by decide) (by decide) (fun _ h => nomatch h)
        (by dsimp only [OptUnchunkedCt2SentPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some u =>
    dsimp only [UnchunkedCt2SentPBOwn]; refine wp_pull_pure fun hp => ?_
    refine wp_peek_optAuth p dq u.auth (by sep_frame; exact Entails.rfl) fun w arest heq1 heq2 hne2 harep => ?_
    let rest := arest ∗ ptsToU64 (p + 0x30#64) dq u.epoch
    refine pq_conseq (by dsimp only [rest]; sep_perm)
      (hk w rest hne2 heq2 (fun _ hu => by cases hu; exact heq1) ?_)
    dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn, rest]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ arest) ∗ _) (sepConj_mono_left _ harep))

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

/-! ## 2. Arm 5: `noHeaderReceived` (`B133..B135`, `B154..B156`, `B186..B196`, `B220`) -/

theorem arm_noHeaderReceived_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.NoHeaderReceived) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 133
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v =
      [0x32#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw v).length) ++
        V1State.Chunked.NoHeaderReceived.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 6#32 .lengthDelimited = [0x32#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.NoHeaderReceived.encodeRaw v =
      encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc).length
  set decLen := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr).length
  have hraw_len : (V1State.Chunked.NoHeaderReceived.encodeRaw v).length = ucLen + decLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedNoHeaderReceivedPBOwn]; pq_pure_left hcp
  have ha_uc : (selfPtr + 0x88#64) + 0x28#64 = selfPtr + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_uc]
  refine wp_peek_optUcNoHdrRecv (selfPtr + 0xb0#64) dq v.uc (by sep_frame; exact Entails.rfl)
    fun wUc ucRest hne2Uc heq2Uc heq1Auth hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  have hb155 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 155
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr, .i64 (selfPtr + 0xb0#64)]
        (OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗
          OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x32#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyDec (selfPtr + 0x88#64) dq v.receivingHdr (by sep_frame; exact Entails.rfl)
      fun wDec decRest heqDec _ hdecRep => ?_
    have hb187 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 187
          [.i64 (BitVec.ofNat 64 decLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
            .i64 wDec, .i64 outVecPtr, .i64 selfPtr, .i64 (selfPtr + 0xb0#64)]
          (OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗
            OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x32#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x32#8])
      · set cur1 := (curBs ++ [0x32#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb195 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 195
              [.i64 wDec, .i64 outVecPtr, .i64 selfPtr]
              (OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗
                OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗
              OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc) ⊢
              ChunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedNoHeaderReceivedPBOwn]; rw [ha_uc]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases hdec : v.receivingHdr with
          | none =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.NoHeaderReceived.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc := by
                rw [hraw, hdec]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [hdec] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some d =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            dsimp only [OptPolyDecoderPBOwn]; pq_enter
            refine pq_conseq (P' := PolynomialDecoderPBOwn m.Block (selfPtr + 0x88#64) dq d ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗ Frame))
              (by sep_perm) (b220_polyDec_ok deps ?_ ?_)
            · have hd : (encodeMessage PolynomialDecoder.encodeRaw 2#32 d).length = decLen := by
                simp only [decLen, hdec, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, hd]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialDecoder.encodeRaw 2#32 d =
                curBs ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.NoHeaderReceived.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialDecoder.encodeRaw 2#32 d := by
                rw [hraw, hdec]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_d : (PolynomialDecoderPBOwn m.Block (selfPtr + 0x88#64) dq d ∗
                OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc) ⊢
                ChunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [hdec] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_d]; exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heq2Uc; dsimp only [Option.isNone] at heq2Uc
          rw [heq2Uc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb195; simp only [encodeOptMessage, List.append_nil] at hb195
          exact pq_conseq (by sep_perm) hb195
        | some u =>
          rw [huc] at heq2Uc; dsimp only [Option.isNone] at heq2Uc
          rw [heq2Uc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          have heqAuth := heq1Auth u huc
          have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)) +
              V1State.Unchunked.NoHeaderReceived.encodedLen u := by
            simp only [ucLen, huc, encodeOptMessage]
            exact encodeMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
          dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
          open_vec_push bufPtr cap hvf cur1
          pq_enter; pq_steps
          close_vec_byte cur1, 0x0a#8, hvf
          pq_call_enc (deps.fnSpec_encLen_27 (selfPtr + 0xb0#64) u)
          · pq_steps
            pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
            · set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u))
              have hcurU_len : curU.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)) := by
                simp only [curU, List.length_append, List.length_singleton, encodeVarint_length_eq]
              have hu_len_eq : (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length =
                  V1State.Unchunked.NoHeaderReceived.encodedLen u := rfl
              have hu_enc : V1State.Unchunked.NoHeaderReceived.encodeRaw u =
                  encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
              have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u =
                  curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := by
                unfold encodeMessage; dsimp only
                rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
                simp only [curU, List.append_assoc]
              dsimp only [UnchunkedNoHeaderReceivedPBOwn]; pq_pure_left hpU
              have ha_ep : (selfPtr + 0xb0#64) + 0x30#64 = selfPtr + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha_ep]
              have hb193 : ∀ (curA : List (BitVec 8)),
                  curA = curU ++ encodeUint64Field 1#32 u.epoch →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 193
                    [.i64 wUc, .i64 wDec, .i64 (selfPtr + 0xb0#64), .i64 outVecPtr, .i64 selfPtr]
                    (OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0xe0#64) dq u.epoch ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
                intro curA hcurA
                have hpack_u : (OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb0#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xe0#64) dq u.epoch) ⊢
                    OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq (some u) := by
                  dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]; rw [ha_ep]
                  exact pure_sepConj_intro_left hpU Entails.rfl
                pq_enter
                cases hauth : u.auth with
                | none =>
                  rw [hauth] at heqAuth; dsimp only [Option.isNone] at heqAuth
                  rw [heqAuth]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  rw [hauth] at hpack_u; pq_sep_rw [hpack_u]
                  rw [huc] at hb195; dsimp only [encodeOptMessage] at hb195
                  rw [huc_msg_eq, ← hcurA, hauth] at hb195; simp only [encodeOptMessage, List.append_nil] at hb195
                  exact pq_conseq (by sep_perm) hb195
                | some a =>
                  rw [hauth] at heqAuth; dsimp only [Option.isNone] at heqAuth
                  rw [heqAuth]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  dsimp only [OptProtoAuthenticatorOwn]; pq_enter
                  pq_call_fix (deps.fnSpec_auth (selfPtr + 0xb0#64) (ab 0 + 12#64) bufPtr a cap curA)
                  · pq_steps
                    rw [hauth] at hpack_u; dsimp only [OptProtoAuthenticatorOwn] at hpack_u
                    pq_sep_rw [hpack_u]
                    rw [huc] at hb195; dsimp only [encodeOptMessage] at hb195
                    rw [huc_msg_eq, ← hcurA, hauth] at hb195; dsimp only [encodeOptMessage] at hb195
                    exact pq_conseq (by sep_perm) hb195
                  · exact ⟨rfl, rfl, by
                      have : (cur1 ++ encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length ≤ cap := by
                        rw [List.length_append, show (encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length = ucLen by simp [ucLen, huc, encodeOptMessage]]; omega
                      rw [huc_msg_eq, ← hcurA, hauth] at this; simp only [encodeOptMessage, List.length_append] at this; omega⟩
              pq_steps; pq_branch_bv hep0
              · have hz : u.epoch = 0#64 := beq_iff_eq.mp hep0
                exact pq_conseq (by sep_perm) (hb193 curU (by rw [hz, encodeUint64Field_zero, List.append_nil]))
              · have hne : u.epoch ≠ 0#64 := fun h => by rw [h] at hep0; simp at hep0
                have hep_eq : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
                  rw [encodeUint64Field_ne_zero 1#32 u.epoch hne, encodeKey_1_varint]
                have hep_len : curU.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
                  have : (cur1 ++ encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length ≤ cap := by
                    rw [List.length_append, show (encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length = ucLen by simp [ucLen, huc, encodeOptMessage]]; omega
                  rw [huc_msg_eq, hep_eq] at this; simp only [List.length_append, List.length_singleton] at this; omega
                open_vec_push bufPtr cap hvf curU
                pq_enter; pq_steps
                close_vec_byte curU, 0x08#8, hvf
                pq_call_var deps, u.epoch, (ab 0 + 12#64), bufPtr, cap, (curU ++ [0x08#8])
                · pq_steps
                  exact pq_conseq (by sep_perm)
                    (hb193 ((curU ++ [0x08#8]) ++ encodeVarint u.epoch) (by rw [hep_eq, List.append_assoc]))
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
          · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases hdec : v.receivingHdr with
    | none =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hdecRep]
      have hdl0 : decLen = 0 := by simp [decLen, hdec, encodeOptMessage]
      rw [hdl0] at hb187
      pq_enter; exact pq_conseq (by sep_perm) hb187
    | some d =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [hdec] at hdecRep; pq_sep_rw [hdecRep]; dsimp only [OptPolyDecoderPBOwn]
      have hdl_eq : decLen = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen d)) +
          PolynomialDecoder.encodedLen d := by
        simp only [decLen, hdec, encodeOptMessage]
        exact encodeMessage_length PolynomialDecoder.encodeRaw 2#32 d ⟨by decide, by decide⟩
      pq_enter
      pq_call_enc (deps.fnSpec_encLen_23 (selfPtr + 0x88#64) d)
      · pq_steps
        rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [msg_wrap_eq, ← hdl_eq]
        rw [hdec] at hb187; dsimp only [OptPolyDecoderPBOwn] at hb187
        exact pq_conseq (by sep_perm) hb187
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at hne2Uc; dsimp only [Option.isSome] at hne2Uc
    rw [hne2Uc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x32#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb155
    pq_enter; exact pq_conseq (by sep_perm) hb155
  | some u =>
    rw [huc] at hne2Uc; dsimp only [Option.isSome] at hne2Uc
    rw [hne2Uc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x32#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)) +
        V1State.Unchunked.NoHeaderReceived.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_27 (selfPtr + 0xb0#64) u)
    · pq_steps
      rw [hw_varint_vdec, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb155; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn] at hb155
      exact pq_conseq (by sep_perm) hb155
    · exact ⟨rfl, by omega⟩

/-! ## 3. Arm 10: `ct2Sampled` (`B140..B142`, `B158..B160`, `B197..B207`, `B285`) -/

theorem arm_ct2Sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.Ct2Sampled) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedCt2SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 140
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedCt2SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v =
      [0x5a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw v).length) ++
        V1State.Chunked.Ct2Sampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 11#32 .lengthDelimited = [0x5a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.Ct2Sampled.encodeRaw v =
      encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2 := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc).length
  set encLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2).length
  have hraw_len : (V1State.Chunked.Ct2Sampled.encodeRaw v).length = ucLen + encLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedCt2SampledPBOwn]; pq_pure_left hcp
  have ha_uc : (selfPtr + 0x88#64) + 0x38#64 = selfPtr + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_uc]
  refine wp_peek_optUcCt2Sent (selfPtr + 0xc0#64) dq v.uc (by sep_frame; exact Entails.rfl)
    fun wUc ucRest hne2Uc heq2Uc heq1Auth hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  have hb159 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 159
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr, .i64 (selfPtr + 0xc0#64)]
        (OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗
          OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x5a#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyEnc (selfPtr + 0x88#64) dq v.sendingCt2 (by sep_frame; exact Entails.rfl)
      fun wEnc encRest heqEnc _ hencRep => ?_
    have hb198 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 198
          [.i64 (BitVec.ofNat 64 encLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
            .i64 wEnc, .i64 outVecPtr, .i64 selfPtr, .i64 (selfPtr + 0xc0#64)]
          (OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗
            OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x5a#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x5a#8])
      · set cur1 := (curBs ++ [0x5a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb206 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 206
              [.i64 wEnc, .i64 outVecPtr, .i64 selfPtr]
              (OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗
                OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗
              OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc) ⊢
              ChunkedCt2SampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedCt2SampledPBOwn]; rw [ha_uc]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases henc : v.sendingCt2 with
          | none =>
            rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
            rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.Ct2Sampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc := by
                rw [hraw, henc]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [henc] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some e =>
            rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
            rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            dsimp only [OptPolyEncoderPBOwn]; pq_enter
            refine pq_conseq (P' := PolynomialEncoderPBOwn m.Block (selfPtr + 0x88#64) dq e ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗ Frame))
              (by sep_perm) (b285_polyEnc_ok deps ?_ ?_)
            · have he : (encodeMessage PolynomialEncoder.encodeRaw 2#32 e).length = encLen := by
                simp only [encLen, henc, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, he]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialEncoder.encodeRaw 2#32 e =
                curBs ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.Ct2Sampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialEncoder.encodeRaw 2#32 e := by
                rw [hraw, henc]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_e : (PolynomialEncoderPBOwn m.Block (selfPtr + 0x88#64) dq e ∗
                OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc) ⊢
                ChunkedCt2SampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [henc] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_e]; exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heq2Uc; dsimp only [Option.isNone] at heq2Uc
          rw [heq2Uc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb206; simp only [encodeOptMessage, List.append_nil] at hb206
          exact pq_conseq (by sep_perm) hb206
        | some u =>
          rw [huc] at heq2Uc; dsimp only [Option.isNone] at heq2Uc
          rw [heq2Uc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          have heqAuth := heq1Auth u huc
          have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)) +
              V1State.Unchunked.Ct2Sent.encodedLen u := by
            simp only [ucLen, huc, encodeOptMessage]
            exact encodeMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u ⟨by decide, by decide⟩
          dsimp only [OptUnchunkedCt2SentPBOwn]
          open_vec_push bufPtr cap hvf cur1
          pq_enter; pq_steps
          close_vec_byte cur1, 0x0a#8, hvf
          pq_call_enc (deps.fnSpec_encLen_13 (selfPtr + 0xc0#64) u)
          · pq_steps
            pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
            · set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u))
              have hcurU_len : curU.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)) := by
                simp only [curU, List.length_append, List.length_singleton, encodeVarint_length_eq]
              have hu_len_eq : (V1State.Unchunked.Ct2Sent.encodeRaw u).length =
                  V1State.Unchunked.Ct2Sent.encodedLen u := rfl
              have hu_enc : V1State.Unchunked.Ct2Sent.encodeRaw u =
                  encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
              have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u =
                  curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := by
                unfold encodeMessage; dsimp only
                rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
                simp only [curU, List.append_assoc]
              dsimp only [UnchunkedCt2SentPBOwn]; pq_pure_left hpU
              have ha_ep : (selfPtr + 0xc0#64) + 0x30#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha_ep]
              have hb204 : ∀ (curA : List (BitVec 8)),
                  curA = curU ++ encodeUint64Field 1#32 u.epoch →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 204
                    [.i64 wUc, .i64 wEnc, .i64 (selfPtr + 0xc0#64), .i64 outVecPtr, .i64 selfPtr]
                    (OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xc0#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0xf0#64) dq u.epoch ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
                intro curA hcurA
                have hpack_u : (OptProtoAuthenticatorOwn m.Block (selfPtr + 0xc0#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xf0#64) dq u.epoch) ⊢
                    OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq (some u) := by
                  dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; rw [ha_ep]
                  exact pure_sepConj_intro_left hpU Entails.rfl
                pq_enter
                cases hauth : u.auth with
                | none =>
                  rw [hauth] at heqAuth; dsimp only [Option.isNone] at heqAuth
                  rw [heqAuth]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  rw [hauth] at hpack_u; pq_sep_rw [hpack_u]
                  rw [huc] at hb206; dsimp only [encodeOptMessage] at hb206
                  rw [huc_msg_eq, ← hcurA, hauth] at hb206; simp only [encodeOptMessage, List.append_nil] at hb206
                  exact pq_conseq (by sep_perm) hb206
                | some a =>
                  rw [hauth] at heqAuth; dsimp only [Option.isNone] at heqAuth
                  rw [heqAuth]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  dsimp only [OptProtoAuthenticatorOwn]; pq_enter
                  pq_call_fix (deps.fnSpec_auth (selfPtr + 0xc0#64) (ab 0 + 12#64) bufPtr a cap curA)
                  · pq_steps
                    rw [hauth] at hpack_u; dsimp only [OptProtoAuthenticatorOwn] at hpack_u
                    pq_sep_rw [hpack_u]
                    rw [huc] at hb206; dsimp only [encodeOptMessage] at hb206
                    rw [huc_msg_eq, ← hcurA, hauth] at hb206; dsimp only [encodeOptMessage] at hb206
                    exact pq_conseq (by sep_perm) hb206
                  · exact ⟨rfl, rfl, by
                      have : (cur1 ++ encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length ≤ cap := by
                        rw [List.length_append, show (encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length = ucLen by simp [ucLen, huc, encodeOptMessage]]; omega
                      rw [huc_msg_eq, ← hcurA, hauth] at this; simp only [encodeOptMessage, List.length_append] at this; omega⟩
              pq_steps; pq_branch_bv hep0
              · have hz : u.epoch = 0#64 := beq_iff_eq.mp hep0
                exact pq_conseq (by sep_perm) (hb204 curU (by rw [hz, encodeUint64Field_zero, List.append_nil]))
              · have hne : u.epoch ≠ 0#64 := fun h => by rw [h] at hep0; simp at hep0
                have hep_eq : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
                  rw [encodeUint64Field_ne_zero 1#32 u.epoch hne, encodeKey_1_varint]
                have hep_len : curU.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
                  have : (cur1 ++ encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length ≤ cap := by
                    rw [List.length_append, show (encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length = ucLen by simp [ucLen, huc, encodeOptMessage]]; omega
                  rw [huc_msg_eq, hep_eq] at this; simp only [List.length_append, List.length_singleton] at this; omega
                open_vec_push bufPtr cap hvf curU
                pq_enter; pq_steps
                close_vec_byte curU, 0x08#8, hvf
                pq_call_var deps, u.epoch, (ab 0 + 12#64), bufPtr, cap, (curU ++ [0x08#8])
                · pq_steps
                  exact pq_conseq (by sep_perm)
                    (hb204 ((curU ++ [0x08#8]) ++ encodeVarint u.epoch) (by rw [hep_eq, List.append_assoc]))
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
          · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases henc : v.sendingCt2 with
    | none =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hencRep]
      have hel0 : encLen = 0 := by simp [encLen, henc, encodeOptMessage]
      rw [hel0] at hb198
      pq_enter; exact pq_conseq (by sep_perm) hb198
    | some e =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [henc] at hencRep; pq_sep_rw [hencRep]; dsimp only [OptPolyEncoderPBOwn]
      have hel_eq : encLen = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen e)) +
          PolynomialEncoder.encodedLen e := by
        simp only [encLen, henc, encodeOptMessage]
        exact encodeMessage_length PolynomialEncoder.encodeRaw 2#32 e ⟨by decide, by decide⟩
      pq_enter
      pq_call_enc (deps.fnSpec_encLen_16 (selfPtr + 0x88#64) e)
      · pq_steps
        rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [msg_wrap_eq, ← hel_eq]
        rw [henc] at hb198; dsimp only [OptPolyEncoderPBOwn] at hb198
        exact pq_conseq (by sep_perm) hb198
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at hne2Uc; dsimp only [Option.isSome] at hne2Uc
    rw [hne2Uc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x5a#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb159
    pq_enter; exact pq_conseq (by sep_perm) hb159
  | some u =>
    rw [huc] at hne2Uc; dsimp only [Option.isSome] at hne2Uc
    rw [hne2Uc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x5a#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]; dsimp only [OptUnchunkedCt2SentPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)) +
        V1State.Unchunked.Ct2Sent.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_13 (selfPtr + 0xc0#64) u)
    · pq_steps
      rw [hw_varint_vdec, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb159; dsimp only [OptUnchunkedCt2SentPBOwn] at hb159
      exact pq_conseq (by sep_perm) hb159
    · exact ⟨rfl, by omega⟩

/-! ## 4. Arm 1: `keysSampled` (`B129..B131`, `B174..B176`, `B227..B245`, `B286`) -/

theorem arm_keysSampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.KeysSampled) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedKeysSampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 129
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedKeysSampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v =
      [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysSampled.encodeRaw v).length) ++
        V1State.Chunked.KeysSampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 2#32 .lengthDelimited = [0x12#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.KeysSampled.encodeRaw 2#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.KeysSampled.encodeRaw v =
      encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc).length
  set encLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr).length
  have hraw_len : (V1State.Chunked.KeysSampled.encodeRaw v).length = ucLen + encLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedKeysSampledPBOwn]; pq_pure_left hcp
  have ha_enc : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_enc]
  refine wp_peek_optUcHdrSent (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl)
    fun wUc ucRest heqUc hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  have hb175 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 175
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr]
        (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
          OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x12#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyEnc (selfPtr + 0xf0#64) dq v.sendingHdr (by sep_frame; exact Entails.rfl)
      fun wEnc encRest heqEnc _ hencRep => ?_
    have hb228 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 228
          [.i64 (BitVec.ofNat 64 encLen), .i64 (BitVec.ofNat 64 ucLen), .i64 wUc,
            .i64 wEnc, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64), .i64 selfPtr]
          (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
            OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x12#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.KeysSampled.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x12#8])
      · set cur1 := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysSampled.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysSampled.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb244 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 244
              [.i64 wEnc, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
              (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr) ⊢
              ChunkedKeysSampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedKeysSampledPBOwn]; rw [ha_enc]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases henc : v.sendingHdr with
          | none =>
            rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
            rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.KeysSampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc := by
                rw [hraw, henc]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [henc] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some e =>
            rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
            rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            dsimp only [OptPolyEncoderPBOwn]; pq_enter
            refine pq_conseq (P' := PolynomialEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq e ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ Frame))
              (by sep_perm) (b286_polyEnc_ok deps ?_ ?_)
            · have he : (encodeMessage PolynomialEncoder.encodeRaw 2#32 e).length = encLen := by
                simp only [encLen, henc, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, he]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialEncoder.encodeRaw 2#32 e =
                curBs ++ encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.KeysSampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialEncoder.encodeRaw 2#32 e := by
                rw [hraw, henc]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_e : (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                PolynomialEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq e) ⊢
                ChunkedKeysSampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [henc] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_e]; exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb244; simp only [encodeOptMessage, List.append_nil] at hb244
          exact pq_conseq (by sep_perm) hb244
        | some u =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) +
              V1State.Unchunked.HeaderSent.encodedLen u := by
            simp only [ucLen, huc, encodeOptMessage]
            exact encodeMessage_length V1State.Unchunked.HeaderSent.encodeRaw 1#32 u ⟨by decide, by decide⟩
          dsimp only [OptUnchunkedHeaderSentPBOwn]
          open_vec_push bufPtr cap hvf cur1
          pq_enter; pq_steps
          close_vec_byte cur1, 0x0a#8, hvf
          pq_call_enc (deps.fnSpec_encLen_22 (selfPtr + 0x88#64) u)
          · pq_steps
            pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
            · set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u))
              have hcurU_len : curU.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) := by
                simp only [curU, List.length_append, List.length_singleton, encodeVarint_length_eq]
              have hu_len_eq : (V1State.Unchunked.HeaderSent.encodeRaw u).length =
                  V1State.Unchunked.HeaderSent.encodedLen u := rfl
              have hu_enc : V1State.Unchunked.HeaderSent.encodeRaw u =
                  encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                    encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk := rfl
              have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 u =
                  curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                    encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk := by
                unfold encodeMessage; dsimp only
                rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
                simp only [curU, List.append_assoc]
              have huc_fit : (cur1 ++ encodeMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 u).length ≤ cap := by
                rw [List.length_append, show (encodeMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 u).length = ucLen by simp [ucLen, huc, encodeOptMessage]]; omega
              dsimp only [UnchunkedHeaderSentPBOwn]; pq_pure_left hpU
              have ha_dk : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
              have ha_au : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
              have ha_ep : (selfPtr + 0x88#64) + 0x60#64 = selfPtr + 0xe8#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha_dk, ha_au, ha_ep]
              have hpack_u : (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.ek ∗
                  SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.dk ∗
                  OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb8#64) dq u.auth ∗
                  ptsToU64 (selfPtr + 0xe8#64) dq u.epoch) ⊢
                  OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
                dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]; rw [ha_dk, ha_au, ha_ep]
                exact pure_sepConj_intro_left hpU Entails.rfl
              -- B240: encode u.dk (field 4, 0x22)
              have hb240 : ∀ (curC : List (BitVec 8)),
                  curC = curU ++ encodeUint64Field 1#32 u.epoch ++
                    encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.ek →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 240
                    [.i64 selfPtr, .i64 wEnc, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.ek ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.dk ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb8#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0xe8#64) dq u.epoch ∗
                      OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curC ∗ Frame) tailPost := by
                intro curC hcurC
                have hfitC : curC.length + (encodeBytesField 4#32 u.dk).length ≤ cap := by
                  rw [huc_msg_eq, ← hcurC, List.length_append] at huc_fit; exact huc_fit
                step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
                  (selfPtr + 0xa0#64), (selfPtr + 0xa8#64), (selfPtr + 0xb0#64),
                  u.dk, 4#32, 0x22#8, curC, hfitC,
                  (pq_sep_rw [hpack_u]; rw [huc] at hb244; dsimp only [encodeOptMessage] at hb244
                   rw [huc_msg_eq, ← hcurC, hnil, encodeBytesField_zero, List.append_nil] at hb244
                   exact pq_conseq (by sep_perm) hb244),
                  (pq_sep_rw [hpack_u]; rw [huc] at hb244; dsimp only [encodeOptMessage] at hb244
                   rw [huc_msg_eq, ← hcurC] at hb244
                   exact pq_conseq (by sep_perm) hb244)
              -- B236: encode u.ek (field 3, 0x1a)
              have hb236 : ∀ (curB : List (BitVec 8)),
                  curB = curU ++ encodeUint64Field 1#32 u.epoch ++
                    encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 236
                    [.i64 selfPtr, .i64 wEnc, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.ek ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.dk ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb8#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0xe8#64) dq u.epoch ∗
                      OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
                intro curB hcurB
                have hfitB : curB.length + (encodeBytesField 3#32 u.ek).length ≤ cap := by
                  rw [huc_msg_eq, ← hcurB] at huc_fit; simp only [List.length_append] at huc_fit; omega
                step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
                  (selfPtr + 0x88#64), (selfPtr + 0x90#64), (selfPtr + 0x98#64),
                  u.ek, 3#32, 0x1a#8, curB, hfitB,
                  (exact pq_conseq (by sep_perm) (hb240 curB (by rw [hcurB, hnil, encodeBytesField_zero, List.append_nil]))),
                  (exact pq_conseq (by sep_perm) (hb240 (curB ++ encodeBytesField 3#32 u.ek) (by rw [hcurB])))
              -- B234: encode u.auth
              have hb234 : ∀ (curA : List (BitVec 8)),
                  curA = curU ++ encodeUint64Field 1#32 u.epoch →
                  PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 234
                    [.i64 selfPtr, .i64 wEnc, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
                    (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.ek ∗
                      SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.dk ∗
                      OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb8#64) dq u.auth ∗
                      ptsToU64 (selfPtr + 0xe8#64) dq u.epoch ∗
                      OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗
                      SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
                intro curA hcurA
                refine wp_peek_optAuth (selfPtr + 0xb8#64) dq u.auth (by sep_frame; exact Entails.rfl) fun wA aRest heqA _ _ haRep => ?_
                pq_enter; pq_steps
                cases hauth : u.auth with
                | none =>
                  rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                  rw [heqA]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  pq_sep_rw [haRep]
                  exact pq_conseq (by sep_perm) (hb236 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))
                | some a =>
                  rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                  rw [heqA]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  rw [hauth] at haRep; pq_sep_rw [haRep]; dsimp only [OptProtoAuthenticatorOwn]
                  pq_enter
                  pq_call_fix (deps.fnSpec_auth (selfPtr + 0xb8#64) (ab 0 + 12#64) bufPtr a cap curA)
                  · pq_steps
                    have hnext := hb236 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) (by rw [hcurA, hauth]; rfl)
                    rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
                    exact pq_conseq (by sep_perm) hnext
                  · exact ⟨rfl, rfl, by
                      rw [huc_msg_eq, ← hcurA, hauth] at huc_fit
                      simp only [encodeOptMessage, List.length_append] at huc_fit; omega⟩
              -- B231 epilogue: epoch
              pq_steps; pq_branch_bv hep0
              · have hz : u.epoch = 0#64 := beq_iff_eq.mp hep0
                exact pq_conseq (by sep_perm) (hb234 curU (by rw [hz, encodeUint64Field_zero, List.append_nil]))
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
                    (hb234 ((curU ++ [0x08#8]) ++ encodeVarint u.epoch) (by rw [hep_eq, List.append_assoc]))
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
          · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases henc : v.sendingHdr with
    | none =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hencRep]
      have hel0 : encLen = 0 := by simp [encLen, henc, encodeOptMessage]
      rw [hel0] at hb228
      pq_enter; exact pq_conseq (by sep_perm) hb228
    | some e =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [henc] at hencRep; pq_sep_rw [hencRep]; dsimp only [OptPolyEncoderPBOwn]
      have hel_eq : encLen = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen e)) +
          PolynomialEncoder.encodedLen e := by
        simp only [encLen, henc, encodeOptMessage]
        exact encodeMessage_length PolynomialEncoder.encodeRaw 2#32 e ⟨by decide, by decide⟩
      pq_enter
      pq_call_enc (deps.fnSpec_encLen_16 (selfPtr + 0xf0#64) e)
      · pq_steps
        rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [msg_wrap_eq, ← hel_eq]
        rw [henc] at hb228; dsimp only [OptPolyEncoderPBOwn] at hb228
        exact pq_conseq (by sep_perm) hb228
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x12#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb175
    pq_enter; exact pq_conseq (by sep_perm) hb175
  | some u =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x12#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]; dsimp only [OptUnchunkedHeaderSentPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) +
        V1State.Unchunked.HeaderSent.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.HeaderSent.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_22 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb175; dsimp only [OptUnchunkedHeaderSentPBOwn] at hb175
      exact pq_conseq (by sep_perm) hb175
    · exact ⟨rfl, by omega⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1B
