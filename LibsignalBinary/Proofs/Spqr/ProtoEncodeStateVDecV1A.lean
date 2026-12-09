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
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 `V1State` Arms Part A (`ProtoEncodeStateVDecV1A`)

Verifies the first 6 `V1State.InnerState` switch arms over `pqEncIR` (`ProofLib.VDec.V2`):
- `keysUnsampled` (`B89`),
- `ekSentCt1Received` (`B93`),
- `ct1Acknowledged` (`B97`),
- `headerSent` (`B101`),
- `ct1Received` (`B117`),
- `ct1Sampled` (`B121`),
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1A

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
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedHeaderSentPBOwn ChunkedCt1ReceivedPBOwn
  ChunkedEkSentCt1ReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedCt1AcknowledgedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  SpqrByteVecCapOwn uninit_split_at encodeMessage_length encodeOptMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice bv64_len_toNat bv64_dst_bound
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (msg_wrap_eq ofNat_add_eq ofNat_add_comm_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  PqEncWP PqEncDeps pq_conseq
  pq_call_encLen pq_call_varint pq_call_memcpy pq_call_msgFixed
  pack_ex_pure pack_byteVec
  encodeVarint_length_eq encodeKey_1_varint encodeKey_3_lenDelim
  encodeUint64Field_zero encodeUint64Field_ne_zero encodeBytesField_zero encodeBytesField_ne_zero
  hw_varint_vdec hi_msg_wrap ls_msg_wrap cs_add_ofNat
  eq_cap_add1 eq_cap_add2 ne_cap_add1 ne_cap_add2 sub_hi_false sub_eq_false_of_lt
  wp_pull_ex wp_pull_pure wp_peek_optAuth
  wp_peek_optUcEkSentCt1Recv wp_peek_optUcCt1Sent wp_peek_optPolyDec wp_peek_optPolyEnc
  b128_polyDec_ok b220_polyDec_ok b261_polyDec_ok b286_polyEnc_ok
)
open VDec.IR (Val)

/-! ## 2. Arm 0: `keysUnsampled` (`B89..B92`, `B147..B153`) -/

theorem arm_keysUnsampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.KeysUnsampled) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 89
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) ++
        V1State.Chunked.KeysUnsampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v ⟨by decide, by decide⟩
  dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn] at hk ⊢
  cases huc : v.uc with
  | none =>
    rw [huc] at hk
    have hraw : V1State.Chunked.KeysUnsampled.encodeRaw v = [] := by
      unfold V1State.Chunked.KeysUnsampled.encodeRaw; rw [huc]; rfl
    have henc0 : encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v = [0x0a#8, 0x00#8] := by
      rw [henc_msg, hraw]; decide
    rw [henc0] at hfit hk
    have hfit2 : curBs.length + 2 ≤ cap := by simpa using hfit
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => ?_
    open_vec_push bufPtr cap hvf curBs
    pq_enter; pq_steps
    have hne : ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false := by decide
    rw [hne]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x0a#8, hvf
    pq_sep_rw [spqrByteVecCapOwn_drop_pure cap (curBs ++ [0x0a#8]) (by omega)]
    pq_sep_rw [uninit_split_at bufPtr (curBs ++ [0x0a#8]).length 1 cap
      (by simp only [List.length_append, List.length_singleton]; omega) hvf.2.2.2]
    pq_enter; pq_steps
    have h1eq : BitVec.ofNat 64 curBs.length + 1#64 = BitVec.ofNat 64 (curBs ++ [0x0a#8]).length := by
      simp only [List.length_append, List.length_singleton]; exact ofNat_add_eq curBs.length 1
    rw [h1eq, sub_eq_false_of_lt (by simp only [List.length_append, List.length_singleton]; omega) hvf.2.1]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    pq_enter; pq_steps
    close_vec_byte (curBs ++ [0x0a#8]), 0x00#8, hvf
    have hrep : (ptsToU64 (selfPtr + 0x88#64) dq nicheMinus2Word ∗
        ptsTo ((selfPtr + 0x88#64) + 8#64) dq tail) ⊢
        ∃ₛ x, ⌜(selfPtr + 0x88#64).toNat + 56 ≤ 2 ^ 64 ∧ x.length = 48⌝ ∗
          ptsToU64 (selfPtr + 0x88#64) dq nicheMinus2Word ∗ ptsTo ((selfPtr + 0x88#64) + 8#64) dq x :=
      pack_ex_pure tail hp Entails.rfl
    pq_sep_rw [hrep]
    exact pq_conseq (by simp only [List.append_assoc]; sep_perm) hk
  | some u =>
    rw [huc] at hk; dsimp only at hk
    have hraw : V1State.Chunked.KeysUnsampled.encodeRaw v =
        encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u := by
      unfold V1State.Chunked.KeysUnsampled.encodeRaw; rw [huc]; rfl
    have hulen := encodeMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u ⟨by decide, by decide⟩
    have hu_len_eq : (V1State.Unchunked.KeysUnsampled.encodeRaw u).length =
        V1State.Unchunked.KeysUnsampled.encodedLen u := rfl
    have hraw_len : (V1State.Chunked.KeysUnsampled.encodeRaw v).length =
        1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
          V1State.Unchunked.KeysUnsampled.encodedLen u := by
      rw [hraw, hulen, hu_len_eq]
    have hcap63 := hvf.2.1
    dsimp only [UnchunkedKeysUnsampledPBOwn]
    refine wp_pull_pure fun hup => ?_
    refine wp_peek_optAuth (selfPtr + 0x88#64) dq u.auth (by sep_frame; exact Entails.rfl) fun w0 arest heq1 _ hne2 harep => ?_
    open_vec_push bufPtr cap hvf curBs
    pq_enter; pq_steps
    rw [hne2]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x0a#8, hvf
    have hrepackU : (ptsToU64 (selfPtr + 0x88#64) dq w0 ∗ arest ∗
        ptsToU64 ((selfPtr + 0x88#64) + 0x30#64) dq u.epoch) ⊢
        UnchunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq u := by
      dsimp only [UnchunkedKeysUnsampledPBOwn]
      refine pure_sepConj_intro_left hup ?_
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 0x88#64) dq w0 ∗ arest) ∗ _)
        (sepConj_mono_left _ harep)
    pq_sep_rw [hrepackU]
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_15 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [msg_wrap_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x0a#8])
      · set cur1 := (curBs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        pq_sep_rw [spqrByteVecCapOwn_drop_pure cap cur1 (by omega)]
        pq_sep_rw [uninit_split_at bufPtr cur1.length 1 cap (by omega) hvf.2.2.2]
        pq_steps
        rw [sub_eq_false_of_lt (by omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        pq_enter; pq_steps
        close_vec_byte cur1, 0x0a#8, hvf
        pq_call_enc (deps.fnSpec_encLen_15 (selfPtr + 0x88#64) u)
        · pq_steps
          pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
          · set cur2 := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))
            have hcur2_len : cur2.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) := by
              simp only [cur2, List.length_append, List.length_singleton, encodeVarint_length_eq]
            have hu_enc : V1State.Unchunked.KeysUnsampled.encodeRaw u =
                encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
            have hfull_eq : curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v =
                cur2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := by
              rw [henc_msg]; dsimp only [cur2, cur1]
              have htail : V1State.Chunked.KeysUnsampled.encodeRaw v =
                  [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) ++
                    (encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) := by
                rw [hraw]; unfold encodeMessage; dsimp only
                rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
              simp only [List.append_assoc]; congr 1; congr 1
              rw [htail]; simp only [List.append_assoc]
            dsimp only [UnchunkedKeysUnsampledPBOwn]
            pq_pure_left hup2
            have ha_ep : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by
              rw [BitVec.add_assoc]; rfl
            rw [ha_ep]
            have h152 : ∀ (cur3 : List (BitVec 8)),
                cur3 = cur2 ++ encodeUint64Field 1#32 u.epoch →
                PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 152
                  [.i64 w0, .i64 outVecPtr, .i64 selfPtr]
                  (OptProtoAuthenticatorOwn m.Block (selfPtr + 0x88#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xb8#64) dq u.epoch ∗
                    SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap cur3 ∗ Frame) tailPost := by
              intro cur3 hcur3
              have hrep_fin : (OptProtoAuthenticatorOwn m.Block (selfPtr + 0x88#64) dq u.auth ∗
                  ptsToU64 (selfPtr + 0xb8#64) dq u.epoch) ⊢
                  UnchunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq u := by
                dsimp only [UnchunkedKeysUnsampledPBOwn]; rw [ha_ep]
                exact pure_sepConj_intro_left hup2 Entails.rfl
              pq_enter
              cases hauth : u.auth with
              | none =>
                rw [hauth] at heq1 hfull_eq
                dsimp only [Option.isNone] at heq1; rw [heq1]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                dsimp only [encodeOptMessage] at hfull_eq; rw [List.append_nil] at hfull_eq
                rw [hcur3, ← hfull_eq]; rw [hauth] at hrep_fin; pq_sep_rw [hrep_fin]
                exact pq_conseq (by sep_perm) hk
              | some a =>
                rw [hauth] at heq1 hfull_eq
                dsimp only [Option.isNone] at heq1; rw [heq1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                dsimp only [OptProtoAuthenticatorOwn]
                pq_enter
                pq_call_fix (deps.fnSpec_auth (selfPtr + 0x88#64) (ab 0 + 12#64) bufPtr a cap cur3)
                · pq_steps
                  have hcur_eq : cur3 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a =
                      curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v := by
                    rw [hcur3, hfull_eq]; rfl
                  rw [hcur_eq]
                  rw [hauth] at hrep_fin; dsimp only [OptProtoAuthenticatorOwn] at hrep_fin
                  pq_sep_rw [hrep_fin]
                  exact pq_conseq (by sep_perm) hk
                · exact ⟨rfl, rfl, by
                    have : (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap := by
                      rw [List.length_append]; omega
                    rw [hfull_eq, ← hcur3] at this; simp only [encodeOptMessage, List.length_append] at this; omega⟩
            pq_steps; pq_branch_bv hep0
            · have hz : u.epoch = 0#64 := beq_iff_eq.mp hep0
              exact pq_conseq (by sep_perm) (h152 cur2 (by rw [hz, encodeUint64Field_zero, List.append_nil]))
            · have hne : u.epoch ≠ 0#64 := fun h => by rw [h] at hep0; simp at hep0
              have hep_eq : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
                rw [encodeUint64Field_ne_zero 1#32 u.epoch hne, encodeKey_1_varint]
              have hep_len : cur2.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
                have : (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap := by
                  rw [List.length_append]; omega
                rw [hfull_eq, hep_eq] at this; simp only [List.length_append, List.length_singleton] at this; omega
              open_vec_push bufPtr cap hvf cur2
              pq_enter; pq_steps
              close_vec_byte cur2, 0x08#8, hvf
              pq_call_var deps, u.epoch, (ab 0 + 12#64), bufPtr, cap, (cur2 ++ [0x08#8])
              · pq_steps
                exact pq_conseq (by sep_perm)
                  (h152 ((cur2 ++ [0x08#8]) ++ encodeVarint u.epoch) (by rw [hep_eq, List.append_assoc]))
              · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
          · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
        · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    · exact ⟨rfl, by omega⟩

/-! ## 3. Arm 4: `ekSentCt1Received` (`B93..B95`, `B162..B164`, `B208..B213`, `B261`) -/

theorem arm_ekSentCt1Received_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.EkSentCt1Received) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 93
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v =
      [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw v).length) ++
        V1State.Chunked.EkSentCt1Received.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 5#32 .lengthDelimited = [0x2a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.EkSentCt1Received.encodeRaw v =
      encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2 := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length
  set decLen := (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2).length
  have hraw_len : (V1State.Chunked.EkSentCt1Received.encodeRaw v).length = ucLen + decLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedEkSentCt1ReceivedPBOwn]
  refine wp_pull_pure fun hcp => ?_
  have ha_dec : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_dec]
  refine wp_peek_optUcEkSentCt1Recv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc ucRest heqUc hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  -- Factor B163 (after ucLen is computed)
  have hb163 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 163
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr]
        (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
          OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2 ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x2a#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyDec (selfPtr + 0xf0#64) dq v.receivingCt2 (by sep_frame; exact Entails.rfl) fun wDec decRest heqDec _ hdecRep => ?_
    have hb209 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 209
          [.i64 (BitVec.ofNat 64 decLen), .i64 (BitVec.ofNat 64 ucLen),
            .i64 wUc, .i64 wDec, .i64 selfPtr, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
          (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
            OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2 ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x2a#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x2a#8])
      · set cur1 := (curBs ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb212 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 212
              [.i64 wDec, .i64 outVecPtr, .i64 (selfPtr + 0xf0#64)]
              (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2 ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2) ⊢
              ChunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; rw [ha_dec]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases hdec : v.receivingCt2 with
          | none =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.EkSentCt1Received.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc := by
                rw [hraw, hdec]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [hdec] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some d =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            dsimp only [OptPolyDecoderPBOwn]
            pq_enter
            refine pq_conseq (P' := PolynomialDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq d ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ Frame))
              (by sep_perm) (b261_polyDec_ok deps (tag := 3#32) (by decide) (by decide) (by decide) ?_ ?_)
            · have hd : (encodeMessage PolynomialDecoder.encodeRaw 3#32 d).length = decLen := by
                simp only [decLen, hdec, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, hd]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialDecoder.encodeRaw 3#32 d =
                curBs ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.EkSentCt1Received.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialDecoder.encodeRaw 3#32 d := by
                rw [hraw, hdec]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_d : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                PolynomialDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq d) ⊢
                ChunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [hdec] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_d]
            exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb212; simp only [encodeOptMessage, List.append_nil] at hb212
          exact pq_conseq (by sep_perm) hb212
        | some u =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
          pq_enter
          pq_call_fix (deps.fnSpec_ucEkCt1 (selfPtr + 0x88#64) (ab 0 + 12#64) bufPtr u cap cur1)
          · pq_steps
            rw [huc] at hb212; dsimp only [encodeOptMessage, OptUnchunkedEkSentCt1ReceivedPBOwn] at hb212
            exact pq_conseq (by sep_perm) hb212
          · exact ⟨rfl, rfl, by
              have hu_le : (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length = ucLen := by
                simp only [ucLen, huc, encodeOptMessage]
              omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases hdec : v.receivingCt2 with
    | none =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hdecRep]
      have hdl0 : decLen = 0 := by simp [decLen, hdec, encodeOptMessage]
      rw [hdl0] at hb209
      pq_enter; exact pq_conseq (by sep_perm) hb209
    | some d =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [hdec] at hdecRep; pq_sep_rw [hdecRep]
      dsimp only [OptPolyDecoderPBOwn]
      have hdl_eq : decLen = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen d)) +
          PolynomialDecoder.encodedLen d := by
        simp only [decLen, hdec, encodeOptMessage]
        exact encodeMessage_length PolynomialDecoder.encodeRaw 3#32 d ⟨by decide, by decide⟩
      pq_enter
      pq_call_enc (deps.fnSpec_encLen_23 (selfPtr + 0xf0#64) d)
      · pq_steps
        rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [msg_wrap_eq, ← hdl_eq]
        rw [hdec] at hb209; dsimp only [OptPolyDecoderPBOwn] at hb209
        exact pq_conseq (by sep_perm) hb209
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x2a#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb163
    pq_enter; exact pq_conseq (by sep_perm) hb163
  | some u =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x2a#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
        V1State.Unchunked.EkSentCt1Received.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_26 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb163; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn] at hb163
      exact pq_conseq (by sep_perm) hb163
    · exact ⟨rfl, by omega⟩

/-! ## 4. Arm 9: `ct1Acknowledged` (`B97..B99`, `B166..B168`, `B214..B219`, `B220`) -/

theorem arm_ct1Acknowledged_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.Ct1Acknowledged) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedCt1AcknowledgedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 97
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedCt1AcknowledgedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v =
      [0x52#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length) ++
        V1State.Chunked.Ct1Acknowledged.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 10#32 .lengthDelimited = [0x52#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.Ct1Acknowledged.encodeRaw v =
      encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length
  set decLen := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hraw_len : (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length = ucLen + decLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedCt1AcknowledgedPBOwn]
  refine wp_pull_pure fun hcp => ?_
  have ha_dec : (selfPtr + 0x88#64) + 0x80#64 = selfPtr + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_dec]
  refine wp_peek_optUcCt1Sent (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc ucRest heqUc hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  have hb167 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 167
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr]
        (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
          OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x52#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyDec (selfPtr + 0x108#64) dq v.receivingEk (by sep_frame; exact Entails.rfl) fun wDec decRest heqDec _ hdecRep => ?_
    have hb215 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 215
          [.i64 (BitVec.ofNat 64 decLen), .i64 (BitVec.ofNat 64 ucLen),
            .i64 wUc, .i64 wDec, .i64 selfPtr, .i64 outVecPtr]
          (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
            OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x52#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x52#8])
      · set cur1 := (curBs ++ [0x52#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb218 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 218
              [.i64 wDec, .i64 outVecPtr, .i64 selfPtr]
              (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk) ⊢
              ChunkedCt1AcknowledgedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedCt1AcknowledgedPBOwn]; rw [ha_dec]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases hdec : v.receivingEk with
          | none =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.Ct1Acknowledged.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc := by
                rw [hraw, hdec]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [hdec] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some d =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            dsimp only [OptPolyDecoderPBOwn]
            pq_enter
            refine pq_conseq (P' := PolynomialDecoderPBOwn m.Block (selfPtr + 0x108#64) dq d ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ Frame))
              (by sep_perm) (b220_polyDec_ok deps ?_ ?_)
            · have hd : (encodeMessage PolynomialDecoder.encodeRaw 2#32 d).length = decLen := by
                simp only [decLen, hdec, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, hd]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialDecoder.encodeRaw 2#32 d =
                curBs ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.Ct1Acknowledged.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialDecoder.encodeRaw 2#32 d := by
                rw [hraw, hdec]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_d : (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                PolynomialDecoderPBOwn m.Block (selfPtr + 0x108#64) dq d) ⊢
                ChunkedCt1AcknowledgedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [hdec] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_d]
            exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb218; simp only [encodeOptMessage, List.append_nil] at hb218
          exact pq_conseq (by sep_perm) hb218
        | some u =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          dsimp only [OptUnchunkedCt1SentPBOwn]
          pq_enter
          pq_call_fix (deps.fnSpec_ucCt1Sent (selfPtr + 0x88#64) (ab 0 + 12#64) bufPtr u cap cur1)
          · pq_steps
            rw [huc] at hb218; dsimp only [encodeOptMessage, OptUnchunkedCt1SentPBOwn] at hb218
            exact pq_conseq (by sep_perm) hb218
          · exact ⟨rfl, rfl, by
              have hu_le : (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length = ucLen := by
                simp only [ucLen, huc, encodeOptMessage]
              omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases hdec : v.receivingEk with
    | none =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hdecRep]
      have hdl0 : decLen = 0 := by simp [decLen, hdec, encodeOptMessage]
      rw [hdl0] at hb215
      pq_enter; exact pq_conseq (by sep_perm) hb215
    | some d =>
      rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
      rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [hdec] at hdecRep; pq_sep_rw [hdecRep]
      dsimp only [OptPolyDecoderPBOwn]
      have hdl_eq : decLen = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen d)) +
          PolynomialDecoder.encodedLen d := by
        simp only [decLen, hdec, encodeOptMessage]
        exact encodeMessage_length PolynomialDecoder.encodeRaw 2#32 d ⟨by decide, by decide⟩
      pq_enter
      pq_call_enc (deps.fnSpec_encLen_23 (selfPtr + 0x108#64) d)
      · pq_steps
        rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [msg_wrap_eq, ← hdl_eq]
        rw [hdec] at hb215; dsimp only [OptPolyDecoderPBOwn] at hb215
        exact pq_conseq (by sep_perm) hb215
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x52#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb167
    pq_enter; exact pq_conseq (by sep_perm) hb167
  | some u =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x52#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]
    dsimp only [OptUnchunkedCt1SentPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) +
        V1State.Unchunked.Ct1Sent.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_21 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb167; dsimp only [OptUnchunkedCt1SentPBOwn] at hb167
      exact pq_conseq (by sep_perm) hb167
    · exact ⟨rfl, by omega⟩

/-! ## 5. Arm 2: `headerSent` (`B101..B116`, `B128`) -/

theorem arm_headerSent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.HeaderSent) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 101
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v =
      [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodeRaw v).length) ++
        V1State.Chunked.HeaderSent.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 3#32 .lengthDelimited = [0x1a#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.HeaderSent.encodeRaw 3#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.HeaderSent.encodeRaw v =
      encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 := rfl
  have hch_len_eq : (V1State.Chunked.HeaderSent.encodeRaw v).length =
      V1State.Chunked.HeaderSent.encodedLen v := rfl
  have hcap63 := hvf.2.1
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  close_vec_byte curBs, 0x1a#8, hvf
  pq_call_enc (deps.fnSpec_encLen_24 (selfPtr + 0x88#64) v)
  · pq_steps
    pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x1a#8])
    · set cur1 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v))
      have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)) := by
        simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
      dsimp only [ChunkedHeaderSentPBOwn]
      pq_pure_left hcp
      have ha_se : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
      have ha_rc : (selfPtr + 0x88#64) + 0x88#64 = selfPtr + 0x110#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_se, ha_rc]
      have hb113 :
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 113
            [.i64 selfPtr, .i64 outVecPtr]
            (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                (cur1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc) ∗ Frame)
            tailPost := by
        set cur2 := cur1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc
        have hb115 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 115
              [.i64 selfPtr, .i64 outVecPtr]
              (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
                OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk) ∗ Frame)
              tailPost := by
          have hpack_ch : (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1) ⊢
              ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedHeaderSentPBOwn]; rw [ha_se, ha_rc]
            exact pure_sepConj_intro_left hcp Entails.rfl
          refine wp_peek_optPolyDec (selfPtr + 0x110#64) dq v.receivingCt1 (by sep_frame; exact Entails.rfl) fun wDec decRest heqDec _ hdecRep => ?_
          pq_enter; pq_steps
          cases hdec : v.receivingCt1 with
          | none =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            pq_sep_rw [hdecRep]
            have heq_bs : cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk =
                curBs ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v := by
              rw [henc_msg]; dsimp only [cur2, cur1]
              have ht : V1State.Chunked.HeaderSent.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
                    encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk := by
                rw [hraw, hdec]; simp only [encodeOptMessage, List.append_nil]
              rw [← hch_len_eq, ht]; simp only [List.append_assoc]
            rw [heq_bs]; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some d =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            rw [hdec] at hdecRep; pq_sep_rw [hdecRep]; dsimp only [OptPolyDecoderPBOwn]
            pq_enter
            refine pq_conseq (P' := PolynomialDecoderPBOwn m.Block (selfPtr + 0x110#64) dq d ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk) ∗
                (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                  OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗ Frame))
              (by sep_perm) (b128_polyDec_ok deps ?_ ?_)
            · have hle : cur1.length + (V1State.Chunked.HeaderSent.encodeRaw v).length ≤ cap := by
                rw [hcur1_len, ← hch_len_eq]; omega
              rw [hraw, hdec] at hle
              simp only [cur2, encodeOptMessage, List.length_append] at hle ⊢; omega
            have heq_bs : (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk) ++
                encodeMessage PolynomialDecoder.encodeRaw 3#32 d =
                curBs ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v := by
              rw [henc_msg]; dsimp only [cur2, cur1]
              have ht : V1State.Chunked.HeaderSent.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
                    encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++
                    encodeMessage PolynomialDecoder.encodeRaw 3#32 d := by
                rw [hraw, hdec]; rfl
              rw [← hch_len_eq, ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_d : (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
                PolynomialDecoderPBOwn m.Block (selfPtr + 0x110#64) dq d) ⊢
                ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [hdec] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_d]; exact pq_conseq (by sep_perm) hk
        refine wp_peek_optPolyEnc (selfPtr + 0xd8#64) dq v.sendingEk (by sep_frame; exact Entails.rfl) fun wEnc encRest heqEnc _ hencRep => ?_
        pq_enter; pq_steps
        cases henc : v.sendingEk with
        | none =>
          rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
          rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [henc] at hencRep; pq_sep_rw [hencRep]
          rw [henc] at hb115; simp only [encodeOptMessage, List.append_nil] at hb115
          exact pq_conseq (by sep_perm) hb115
        | some e =>
          rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
          rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          rw [henc] at hencRep; pq_sep_rw [hencRep]; dsimp only [OptPolyEncoderPBOwn]
          pq_enter
          pq_call_fix (deps.fnSpec_polyEnc (selfPtr + 0xd8#64) (ab 0 + 12#64) bufPtr e cap cur2)
          · pq_steps
            rw [henc] at hb115; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hb115
            exact pq_conseq (by sep_perm) hb115
          · exact ⟨rfl, rfl, by
              have : cur1.length + (V1State.Chunked.HeaderSent.encodeRaw v).length ≤ cap := by
                rw [hcur1_len, ← hch_len_eq]; omega
              rw [hraw, henc] at this; simp only [cur2, encodeOptMessage, List.length_append] at this ⊢; omega⟩
      cases huc : v.uc with
      | none =>
        dsimp only [OptUnchunkedEkSentPBOwn]
        pq_exists tailU; pq_pure_left hpU
        pq_steps
        have h1 : ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true := by decide
        rw [h1]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        have hrepU : (ptsToU64 (selfPtr + 0x88#64) dq vecNoneNicheWord ∗
            ptsTo ((selfPtr + 0x88#64) + 8#64) dq tailU) ⊢
            OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq none := by
          dsimp only [OptUnchunkedEkSentPBOwn]; exact pack_ex_pure tailU hpU Entails.rfl
        pq_sep_rw [hrepU]
        rw [huc] at hb113; simp only [encodeOptMessage, List.append_nil] at hb113
        exact pq_conseq (by sep_perm) hb113
      | some u =>
        dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]
        pq_pure_left hpU
        have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
          have : cur1.length + (V1State.Chunked.HeaderSent.encodeRaw v).length ≤ cap := by
            rw [hcur1_len, ← hch_len_eq]; omega
          rw [hraw, huc] at this; simp only [encodeOptMessage, List.length_append] at this; omega
        have hu_mlen := encodeMessage_length V1State.Unchunked.EkSent.encodeRaw 1#32 u ⟨by decide, by decide⟩
        have hu_len_eq : (V1State.Unchunked.EkSent.encodeRaw u).length = V1State.Unchunked.EkSent.encodedLen u := rfl
        have hu_enc : V1State.Unchunked.EkSent.encodeRaw u =
            encodeUint64Field 1#32 u.epoch ++
              encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
              encodeBytesField 3#32 u.dk := rfl
        dsimp only [SpqrByteVecOwn]
        pq_exists dCap; pq_exists dkBuf; pq_pure_left hdkP
        pq_steps
        rw [eq_cap_add1 hdkP.2.2.1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        have hrepackDk := pack_byteVec (block := m.Block) (dq := dq) hdkP
        have hrepackU : (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
            OptProtoAuthenticatorOwn m.Block ((selfPtr + 0x88#64) + 0x18#64) dq u.auth ∗
            ptsToU64 ((selfPtr + 0x88#64) + 0x48#64) dq u.epoch) ⊢
            UnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq u :=
          pure_sepConj_intro_left hpU Entails.rfl
        pq_sep_rw [hrepackDk]; pq_sep_rw [hrepackU]
        open_vec_push bufPtr cap hvf cur1
        pq_enter; pq_steps
        close_vec_byte cur1, 0x0a#8, hvf
        pq_call_enc (deps.fnSpec_encLen_25 (selfPtr + 0x88#64) u)
        · pq_steps
          pq_call_var deps, (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
          · set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u))
            have hcurU_len : curU.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)) := by
              simp only [curU, List.length_append, List.length_singleton, encodeVarint_length_eq]
            have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u =
                curU ++ encodeUint64Field 1#32 u.epoch ++
                  encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                  encodeBytesField 3#32 u.dk := by
              unfold encodeMessage; dsimp only
              rw [show encodeKey 1#32 .lengthDelimited = [0x0a#8] by decide, hu_len_eq, hu_enc]
              simp only [curU, List.append_assoc]
            dsimp only [UnchunkedEkSentPBOwn]
            pq_pure_left hpU2
            have ha_au : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
            have ha_ep : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha_au, ha_ep]
            -- Factor B109 (encode u.dk bytes field)
            have hb109 : ∀ (curB : List (BitVec 8)),
                curB = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
                PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 109
                  [.i64 selfPtr, .i64 outVecPtr]
                  (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
                    OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
                    OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
                    OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
                    SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curB ∗ Frame) tailPost := by
              intro curB hcurB
              have hcurB_fit : curB.length + (encodeBytesField 3#32 u.dk).length ≤ cap := by
                have : (cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
                  rw [List.length_append]; omega
                rw [huc_msg_eq, ← hcurB, List.length_append] at this; exact this
              have hrepackU_fin : (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
                  OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                  ptsToU64 (selfPtr + 0xd0#64) dq u.epoch) ⊢
                  OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
                dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; rw [ha_au, ha_ep]
                exact pure_sepConj_intro_left hpU2 Entails.rfl
              dsimp only [SpqrByteVecOwn]
              refine wp_pull_ex fun dC => wp_pull_ex fun dP => wp_pull_pure fun hdP => ?_
              have ha_dlen : (selfPtr + 0x88#64) + 16#64 = selfPtr + 0x98#64 := by rw [BitVec.add_assoc]; rfl
              have ha_dptr : (selfPtr + 0x88#64) + 8#64 = selfPtr + 0x90#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha_dptr, ha_dlen]
              have hrep_dk : (ptsToU64 (selfPtr + 0x88#64) dq (BitVec.ofNat 64 dC) ∗
                  ptsToU64 (selfPtr + 0x90#64) dq dP ∗
                  ptsToU64 (selfPtr + 0x98#64) dq (BitVec.ofNat 64 u.dk.length) ∗
                  (if dC = 0 then emp else ptsTo dP dq u.dk ∗
                    if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 u.dk.length) (dC - u.dk.length) ∗ m.Block dP dC else emp)) ⊢
                  SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk := by
                rw [← ha_dptr, ← ha_dlen]; exact pack_byteVec (block := m.Block) (dq := dq) hdP
              pq_enter; pq_steps; pq_branch_bv hdk0
              · have hlen0 : u.dk.length = 0 := by
                  have ht := congrArg BitVec.toNat (beq_iff_eq.mp hdk0)
                  simp only [BitVec.toNat_ofNat] at ht; omega
                have hnil : u.dk = [] := List.eq_nil_of_length_eq_zero hlen0
                pq_sep_rw [hrep_dk]; pq_sep_rw [hrepackU_fin]
                rw [huc] at hb113; dsimp only [encodeOptMessage] at hb113
                rw [huc_msg_eq, ← hcurB, hnil, encodeBytesField_zero, List.append_nil] at hb113
                exact pq_conseq (by sep_perm) hb113
              · have hlen_nz : u.dk.length ≠ 0 := fun h => by rw [h] at hdk0; simp at hdk0
                have hbf := encodeBytesField_ne_zero 3#32 u.dk hlen_nz
                rw [encodeKey_3_lenDelim] at hbf
                have hbf_len : curB.length + 1 + (encodeVarint (BitVec.ofNat 64 u.dk.length)).length + u.dk.length ≤ cap := by
                  rw [hbf] at hcurB_fit; simp only [List.length_append, List.length_singleton] at hcurB_fit; omega
                have hdC_nz : dC ≠ 0 := by omega
                have hite_dk : (if dC = 0 then emp else ptsTo dP dq u.dk ∗
                    if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 u.dk.length) (dC - u.dk.length) ∗ m.Block dP dC else emp) =
                    (ptsTo dP dq u.dk ∗
                      if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 u.dk.length) (dC - u.dk.length) ∗ m.Block dP dC else emp) :=
                  ite_eq_right (fun h => absurd h hdC_nz)
                rw [hite_dk]
                open_vec_push bufPtr cap hvf curB
                pq_enter; pq_steps
                close_vec_byte curB, 0x1a#8, hvf
                pq_call_var deps, (BitVec.ofNat 64 u.dk.length), (ab 0 + 12#64), bufPtr, cap, (curB ++ [0x1a#8])
                · set curB2 := (curB ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 u.dk.length)
                  have hcurB2_len : curB2.length = curB.length + 1 + (encodeVarint (BitVec.ofNat 64 u.dk.length)).length := by
                    simp only [curB2, List.length_append, List.length_singleton]
                  pq_sep_rw [spqrByteVecCapOwn_drop_pure cap curB2 (by omega)]
                  pq_sep_rw [uninit_split_at bufPtr curB2.length u.dk.length cap (by omega) hvf.2.2.2]
                  pq_steps
                  rw [sub_hi_false (by omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  have hlen_bv : (BitVec.ofNat 64 u.dk.length).toNat = u.dk.length :=
                    bv64_len_toNat hdP.2.1 hdP.2.2.1
                  pq_sep_rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 curB2.length) u.dk.length ⊢
                    ptsToUninit (bufPtr + BitVec.ofNat 64 curB2.length) (BitVec.ofNat 64 u.dk.length).toNat
                    from by rw [hlen_bv]; exact Entails.rfl]
                  pq_enter; pq_steps
                  pq_call_cpy deps, u.dk
                  · pq_steps
                    pq_sep_rw [spqrByteVecCapOwn_close_slice curB2 u.dk (by omega) hvf (by omega)]
                    have hrep_dk' : (ptsToU64 (selfPtr + 0x88#64) dq (BitVec.ofNat 64 dC) ∗
                        ptsToU64 (selfPtr + 0x90#64) dq dP ∗
                        ptsToU64 (selfPtr + 0x98#64) dq (BitVec.ofNat 64 u.dk.length) ∗
                        (ptsTo dP dq u.dk ∗
                          if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 u.dk.length) (dC - u.dk.length) ∗ m.Block dP dC else emp)) ⊢
                        SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk := by
                      rw [← hite_dk]; exact hrep_dk
                    pq_sep_rw [hrep_dk']; pq_sep_rw [hrepackU_fin]
                    rw [huc] at hb113; dsimp only [encodeOptMessage] at hb113
                    have hfin_eq : curB2 ++ u.dk = cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u := by
                      rw [huc_msg_eq, ← hcurB, hbf]; simp only [curB2, List.append_assoc]
                    rw [hfin_eq]; exact pq_conseq (by sep_perm) hb113
                  · exact ⟨hlen_bv.symm, bv64_dst_bound (Nat.pos_of_ne_zero hlen_nz) (by omega) hcap63 hvf.2.2.2,
                      by rw [hlen_bv]; omega⟩
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            -- Factor B107 (encode u.auth)
            have hb107 : ∀ (curA : List (BitVec 8)),
                curA = curU ++ encodeUint64Field 1#32 u.epoch →
                PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 107
                  [.i64 selfPtr, .i64 outVecPtr]
                  (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗
                    OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗
                    ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
                    OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
                    OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
                    SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curA ∗ Frame) tailPost := by
              intro curA hcurA
              refine wp_peek_optAuth (selfPtr + 0xa0#64) dq u.auth (by sep_frame; exact Entails.rfl) fun wA aRest heqA _ _ haRep => ?_
              pq_enter; pq_steps
              cases hauth : u.auth with
              | none =>
                rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                rw [heqA]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                pq_sep_rw [haRep]
                exact pq_conseq (by sep_perm)
                  (hb109 curA (by rw [hcurA, hauth]; simp [encodeOptMessage]))
              | some a =>
                rw [hauth] at heqA; dsimp only [Option.isNone] at heqA
                rw [heqA]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                rw [hauth] at haRep; pq_sep_rw [haRep]; dsimp only [OptProtoAuthenticatorOwn]
                pq_enter
                pq_call_fix (deps.fnSpec_auth (selfPtr + 0xa0#64) (ab 0 + 12#64) bufPtr a cap curA)
                · pq_steps
                  have hnext := hb109 (curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a)
                    (by rw [hcurA, hauth]; rfl)
                  rw [hauth] at hnext; dsimp only [OptProtoAuthenticatorOwn] at hnext
                  exact pq_conseq (by sep_perm) hnext
                · exact ⟨rfl, rfl, by
                    have : (cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
                      rw [List.length_append]; omega
                    rw [huc_msg_eq, ← hcurA, hauth] at this
                    simp only [encodeOptMessage, List.length_append] at this; omega⟩
            -- B104 epilogue: branch on u.epoch == 0
            pq_steps; pq_branch_bv hep0
            · have hz : u.epoch = 0#64 := beq_iff_eq.mp hep0
              exact pq_conseq (by sep_perm)
                (hb107 curU (by rw [hz, encodeUint64Field_zero, List.append_nil]))
            · have hne : u.epoch ≠ 0#64 := fun h => by rw [h] at hep0; simp at hep0
              have hep_eq : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
                rw [encodeUint64Field_ne_zero 1#32 u.epoch hne, encodeKey_1_varint]
              have hep_len : curU.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
                have : (cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
                  rw [List.length_append]; omega
                rw [huc_msg_eq, hep_eq] at this; simp only [List.length_append, List.length_singleton] at this; omega
              open_vec_push bufPtr cap hvf curU
              pq_enter; pq_steps
              close_vec_byte curU, 0x08#8, hvf
              pq_call_var deps, u.epoch, (ab 0 + 12#64), bufPtr, cap, (curU ++ [0x08#8])
              · pq_steps
                exact pq_conseq (by sep_perm)
                  (hb107 ((curU ++ [0x08#8]) ++ encodeVarint u.epoch) (by rw [hep_eq, List.append_assoc]))
              · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
          · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hu_len_eq]; omega⟩
        · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega⟩
  · exact ⟨rfl, by rw [← hch_len_eq]; omega⟩

/-! ## 6. Arm 3: `ct1Received` (`B117..B119`, `B170..B172`, `B221..B226`, `B245`, `B286`) -/

theorem arm_ct1Received_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.Ct1Received) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 117
      [.i64 selfPtr, .i64 outVecPtr]
      (ChunkedCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v =
      [0x22#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw v).length) ++
        V1State.Chunked.Ct1Received.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 4#32 .lengthDelimited = [0x22#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.Ct1Received.encodeRaw 4#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.Ct1Received.encodeRaw v =
      encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk := rfl
  set ucLen := (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length
  set encLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length
  have hraw_len : (V1State.Chunked.Ct1Received.encodeRaw v).length = ucLen + encLen := by
    rw [hraw, List.length_append]
  have hcap63 := hvf.2.1
  dsimp only [ChunkedCt1ReceivedPBOwn]
  refine wp_pull_pure fun hcp => ?_
  have ha_enc : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_enc]
  refine wp_peek_optUcEkSentCt1Recv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc ucRest heqUc hucRep => ?_
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  have hb171 :
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 171
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 ucLen), .i64 wUc, .i64 outVecPtr]
        (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
          OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x22#8]) ∗ Frame) tailPost := by
    refine wp_peek_optPolyEnc (selfPtr + 0xf0#64) dq v.sendingEk (by sep_frame; exact Entails.rfl) fun wEnc encRest heqEnc hneEnc hencRep => ?_
    have hb222 :
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 222
          [.i64 (BitVec.ofNat 64 encLen), .i64 (BitVec.ofNat 64 ucLen),
            .i64 wUc, .i64 wEnc, .i64 selfPtr, .i64 (selfPtr + 0xf0#64), .i64 outVecPtr]
          (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
            OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk ∗
            SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap (curBs ++ [0x22#8]) ∗ Frame) tailPost := by
      pq_enter
      rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [ofNat_add_comm_eq, ← hraw_len]
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw v).length), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x22#8])
      · set cur1 := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw v).length)
        have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw v).length) := by
          simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
        have hb225 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 225
              [.i64 wEnc, .i64 (selfPtr + 0xf0#64), .i64 outVecPtr]
              (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗ Frame)
              tailPost := by
          pq_enter
          have hpack_ch : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk) ⊢
              ChunkedCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
            dsimp only [ChunkedCt1ReceivedPBOwn]; rw [ha_enc]
            exact pure_sepConj_intro_left hcp Entails.rfl
          cases henc : v.sendingEk with
          | none =>
            rw [henc] at hneEnc; dsimp only [Option.isSome] at hneEnc
            rw [hneEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            pq_enter
            have heq_bs : cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc =
                curBs ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.Ct1Received.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc := by
                rw [hraw, henc]; simp only [encodeOptMessage, List.append_nil]
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]; rw [henc] at hpack_ch; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some e =>
            rw [henc] at hneEnc; dsimp only [Option.isSome] at hneEnc
            rw [hneEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            dsimp only [OptPolyEncoderPBOwn]
            pq_enter
            refine pq_conseq (P' := PolynomialEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq e ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗
                (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ Frame))
              (by sep_perm) (b286_polyEnc_ok deps ?_ ?_)
            · have he : (encodeMessage PolynomialEncoder.encodeRaw 2#32 e).length = encLen := by
                simp only [encLen, henc, encodeOptMessage]
              have hu : (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length = ucLen := rfl
              rw [List.length_append, hu, he]; omega
            have heq_bs : (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ++
                encodeMessage PolynomialEncoder.encodeRaw 2#32 e =
                curBs ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v := by
              rw [henc_msg]; dsimp only [cur1]
              have ht : V1State.Chunked.Ct1Received.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++
                    encodeMessage PolynomialEncoder.encodeRaw 2#32 e := by
                rw [hraw, henc]; rfl
              rw [ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_e : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗
                PolynomialEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq e) ⊢
                ChunkedCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by
              rw [henc] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_e]; exact pq_conseq (by sep_perm) hk
        pq_steps
        cases huc : v.uc with
        | none =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [huc] at hb225; simp only [encodeOptMessage, List.append_nil] at hb225
          exact pq_conseq (by sep_perm) hb225
        | some u =>
          rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
          rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
          pq_enter
          pq_call_fix (deps.fnSpec_ucEkCt1 (selfPtr + 0x88#64) (ab 0 + 12#64) bufPtr u cap cur1)
          · pq_steps
            rw [huc] at hb225; dsimp only [encodeOptMessage, OptUnchunkedEkSentCt1ReceivedPBOwn] at hb225
            exact pq_conseq (by sep_perm) hb225
          · exact ⟨rfl, rfl, by
              have hu_le : (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length = ucLen := by
                simp only [ucLen, huc, encodeOptMessage]
              omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
    pq_enter; pq_steps
    cases henc : v.sendingEk with
    | none =>
      rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
      rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [hencRep]
      have hel0 : encLen = 0 := by simp [encLen, henc, encodeOptMessage]
      rw [hel0] at hb222
      pq_enter; exact pq_conseq (by sep_perm) hb222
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
        rw [henc] at hb222; dsimp only [OptPolyEncoderPBOwn] at hb222
        exact pq_conseq (by sep_perm) hb222
      · exact ⟨rfl, by omega⟩
  cases huc : v.uc with
  | none =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    close_vec_byte curBs, 0x22#8, hvf
    pq_sep_rw [hucRep]
    have hul0 : ucLen = 0 := by simp [ucLen, huc, encodeOptMessage]
    rw [hul0] at hb171
    pq_enter; exact pq_conseq (by sep_perm) hb171
  | some u =>
    rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
    rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    close_vec_byte curBs, 0x22#8, hvf
    rw [huc] at hucRep; pq_sep_rw [hucRep]; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    have hul_eq : ucLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
        V1State.Unchunked.EkSentCt1Received.encodedLen u := by
      simp only [ucLen, huc, encodeOptMessage]
      exact encodeMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u ⟨by decide, by decide⟩
    pq_enter
    pq_call_enc (deps.fnSpec_encLen_26 (selfPtr + 0x88#64) u)
    · pq_steps
      rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [msg_wrap_eq, ← hul_eq]
      rw [huc] at hb171; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn] at hb171
      exact pq_conseq (by sep_perm) hb171
    · exact ⟨rfl, by omega⟩

/-! ## 7. Arm 7: `ct1Sampled` (`B121..B127`, `B128`) -/

theorem arm_ct1Sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr w0 : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (v : V1State.Chunked.Ct1Sampled) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (heqUc : ConditionHolds .EQ (addPState w0 1#64) = v.uc.isNone)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 121
      [.i64 (selfPtr + 0x80#64), .i64 w0, .i64 selfPtr, .i64 outVecPtr]
      (ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v =
      [0x42#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodeRaw v).length) ++
        V1State.Chunked.Ct1Sampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 8#32 .lengthDelimited = [0x42#8] by decide]
  have hmlen := encodeMessage_length V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v ⟨by decide, by decide⟩
  have hraw : V1State.Chunked.Ct1Sampled.encodeRaw v =
      encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk := rfl
  have hch_len_eq : (V1State.Chunked.Ct1Sampled.encodeRaw v).length =
      V1State.Chunked.Ct1Sampled.encodedLen v := rfl
  have hcap63 := hvf.2.1
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  close_vec_byte curBs, 0x42#8, hvf
  pq_call_enc (deps.fnSpec_encLen_20 (selfPtr + 0x80#64) v)
  · pq_steps
    pq_call_var deps, (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x42#8])
    · set cur1 := (curBs ++ [0x42#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v))
      have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)) := by
        simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
      dsimp only [ChunkedCt1SampledPBOwn]
      pq_pure_left hcp
      have ha_se : (selfPtr + 0x80#64) + 0x80#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
      have ha_re : (selfPtr + 0x80#64) + 0xb8#64 = selfPtr + 0x138#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_se, ha_re]
      have hb124 :
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 124
            [.i64 selfPtr, .i64 outVecPtr]
            (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0x138#64) dq v.receivingEk ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗ Frame)
            tailPost := by
        set cur2 := cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc
        have hb126 :
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 126
              [.i64 selfPtr, .i64 outVecPtr]
              (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗
                OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
                OptPolyDecoderPBOwn m.Block (selfPtr + 0x138#64) dq v.receivingEk ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1) ∗ Frame)
              tailPost := by
          have hpack_ch : (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗
              OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
              OptPolyDecoderPBOwn m.Block (selfPtr + 0x138#64) dq v.receivingEk) ⊢
              ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v := by
            dsimp only [ChunkedCt1SampledPBOwn]; rw [ha_se, ha_re]
            exact pure_sepConj_intro_left hcp Entails.rfl
          refine wp_peek_optPolyDec (selfPtr + 0x138#64) dq v.receivingEk (by sep_frame; exact Entails.rfl) fun wDec decRest heqDec _ hdecRep => ?_
          pq_enter; pq_steps
          cases hdec : v.receivingEk with
          | none =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
            pq_sep_rw [hdecRep]
            have heq_bs : cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 =
                curBs ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v := by
              rw [henc_msg]; dsimp only [cur2, cur1]
              have ht : V1State.Chunked.Ct1Sampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                    encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 := by
                rw [hraw, hdec]; simp only [encodeOptMessage, List.append_nil]
              rw [← hch_len_eq, ht]; simp only [List.append_assoc]
            rw [heq_bs]; pq_sep_rw [hpack_ch]
            exact pq_conseq (by sep_perm) hk
          | some d =>
            rw [hdec] at heqDec; dsimp only [Option.isNone] at heqDec
            rw [heqDec]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            rw [hdec] at hdecRep; pq_sep_rw [hdecRep]; dsimp only [OptPolyDecoderPBOwn]
            pq_enter
            refine pq_conseq (P' := PolynomialDecoderPBOwn m.Block (selfPtr + 0x138#64) dq d ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
                  (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1) ∗
                (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗
                  OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗ Frame))
              (by sep_perm) (b128_polyDec_ok deps ?_ ?_)
            · have hle : cur1.length + (V1State.Chunked.Ct1Sampled.encodeRaw v).length ≤ cap := by
                rw [hcur1_len, ← hch_len_eq]; omega
              rw [hraw, hdec] at hle
              simp only [cur2, encodeOptMessage, List.length_append] at hle ⊢; omega
            have heq_bs : (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1) ++
                encodeMessage PolynomialDecoder.encodeRaw 3#32 d =
                curBs ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v := by
              rw [henc_msg]; dsimp only [cur2, cur1]
              have ht : V1State.Chunked.Ct1Sampled.encodeRaw v =
                  encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                    encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++
                    encodeMessage PolynomialDecoder.encodeRaw 3#32 d := by
                rw [hraw, hdec]; rfl
              rw [← hch_len_eq, ht]; simp only [List.append_assoc]
            rw [heq_bs]
            have hpack_d : (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗
                OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
                PolynomialDecoderPBOwn m.Block (selfPtr + 0x138#64) dq d) ⊢
                ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v := by
              rw [hdec] at hpack_ch; exact hpack_ch
            pq_sep_rw [hpack_d]; exact pq_conseq (by sep_perm) hk
        refine wp_peek_optPolyEnc (selfPtr + 0x100#64) dq v.sendingCt1 (by sep_frame; exact Entails.rfl) fun wEnc encRest heqEnc _ hencRep => ?_
        pq_enter; pq_steps
        cases henc : v.sendingCt1 with
        | none =>
          rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
          rw [heqEnc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [henc] at hencRep; pq_sep_rw [hencRep]
          rw [henc] at hb126; simp only [encodeOptMessage, List.append_nil] at hb126
          exact pq_conseq (by sep_perm) hb126
        | some e =>
          rw [henc] at heqEnc; dsimp only [Option.isNone] at heqEnc
          rw [heqEnc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          rw [henc] at hencRep; pq_sep_rw [hencRep]; dsimp only [OptPolyEncoderPBOwn]
          pq_enter
          pq_call_fix (deps.fnSpec_polyEnc (selfPtr + 0x100#64) (ab 0 + 12#64) bufPtr e cap cur2)
          · pq_steps
            rw [henc] at hb126; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hb126
            exact pq_conseq (by sep_perm) hb126
          · exact ⟨rfl, rfl, by
              have : cur1.length + (V1State.Chunked.Ct1Sampled.encodeRaw v).length ≤ cap := by
                rw [hcur1_len, ← hch_len_eq]; omega
              rw [hraw, henc] at this; simp only [cur2, encodeOptMessage, List.length_append] at this ⊢; omega⟩
      pq_steps
      cases huc : v.uc with
      | none =>
        rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
        rw [heqUc]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [huc] at hb124; simp only [encodeOptMessage, List.append_nil] at hb124
        exact pq_conseq (by sep_perm) hb124
      | some u =>
        rw [huc] at heqUc; dsimp only [Option.isNone] at heqUc
        rw [heqUc]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        dsimp only [OptUnchunkedCt1SentPBOwn]
        pq_enter
        pq_call_fix (deps.fnSpec_ucCt1Sent (selfPtr + 0x80#64) (ab 0 + 12#64) bufPtr u cap cur1)
        · pq_steps
          rw [huc] at hb124; dsimp only [encodeOptMessage, OptUnchunkedCt1SentPBOwn] at hb124
          exact pq_conseq (by sep_perm) hb124
        · exact ⟨rfl, rfl, by
            have : cur1.length + (V1State.Chunked.Ct1Sampled.encodeRaw v).length ≤ cap := by
              rw [hcur1_len, ← hch_len_eq]; omega
            rw [hraw, huc] at this; simp only [encodeOptMessage, List.length_append] at this; omega⟩
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega⟩
  · exact ⟨rfl, by rw [← hch_len_eq]; omega⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1A
