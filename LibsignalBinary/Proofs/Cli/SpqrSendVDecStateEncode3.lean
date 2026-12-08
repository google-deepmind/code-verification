/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Syntax
public import ProofLib.VDec.IR.WP
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2 -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.CliSpqrSendDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs

/-!
# VDec `spqr::send::<Coins>` `V1State` Inner Encoding Part 2 & `B210` Dispatch (`Cli.SpqrSendVDecStateEncode3`)

Proves the remaining 5 `V1State.InnerState` protobuf encoding arms (`noHeaderReceived`,
`ct2Sampled`, `headerReceived`, `keysSampled`, `ekReceivedCt1Sampled`) and the `B210` `.switch`
dispatcher `b210_encode_v1_inner_ok` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn SpqrByteVecCapOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at bv64_cap_ne_len
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  VecCapFacts prostEncodedLenSpec prostMsgEncodeFixedTagCapSpec
  spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (
  hw_clz_lsr6_eq_varintLen ofNat_add_comm_eq msg_wrap_eq
  cmn_one_ofNat_false adds_ofNat_hs_false msg_wrap_ls_false msg_wrap_hi_false
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (cliSpqrSendCallees)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2 (
  V1InnerWord0 cliSpqrSendCallees_symAddr_62 encodeVarint_length_eq encodeMessage_length
  encodeBytesField_eq_of_ne_zero encodeBytesField_eq_nil_of_zero
  encodeUint64Field_eq_nil_of_zero encodeUint64Field_eq_of_ne_zero
  sub_hi_false hw_clz_wrap_eq cc_xor_msb_false spqrByteVecOwn_unfold varintLen_le_ten
  optAuth_word0_ne_minus1 polyEnc_peek_cap polyDec_peek_cap byteVec_peek_cap optAuth_peek_word0
  b478_enc_polydec_tag2 b502_enc_polyenc_tag2
  enc_arm_keysUnsampled enc_arm_ct1Sampled enc_arm_headerSent
  enc_arm_ekSentCt1Received enc_arm_ct1Acknowledged enc_arm_ct1Received
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 1. Local Encoding Macros -/

local macro "enc_open_push" bufPtr:ident capS:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS $curBs (by (try simp only [List.length_append, List.length_singleton]); omega)]
    ir_sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $capS (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    ir_enter; ir_steps; ir_branch_bv hcap_eq
    · exfalso; exact bv64_cap_ne_len (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.1 hcap_eq
  ))

local macro "enc_step_epoch" bufPtr:ident capS:ident hvf:ident ab:ident curBs:term "," ep:term "," hkNext:ident : tactic =>
  `(tactic| (
    ir_branch_bv hep0
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_nil_of_zero hep0, List.append_nil] at hk'
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_of_ne_zero hep0] at hk'
      have hlenEp : (encodeUint64Field 1#32 $ep).length = 1 + (encodeVarint $ep).length := by
        rw [encodeUint64Field_eq_of_ne_zero hep0]; simp [List.length_append]; omega
      enc_open_push $bufPtr $capS $hvf $curBs
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs 0x08#8 $hvf (by omega)]
        ir_call (prostEncodeVarintCapSpec $ep ($ab 0 + 0x590#64) $bufPtr $capS ($curBs ++ [0x08#8]))
        · ir_steps
          exact VDec.IR.IRReaches.conseq (by simp only [List.append_assoc]; sep_perm) hk'
        · exact ⟨$ep, $ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [0x08#8], rfl⟩
        · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
  ))

local macro "enc_step_opt_auth" m:ident bufPtr:ident capS:ident ab:ident curBs:term "," opt:term "," slot:term "," hkNext:ident : tactic =>
  `(tactic| (
    cases hopt : $opt:term with
    | none =>
      have hk' := $hkNext
      rw [hopt] at hk'
      dsimp only [encodeOptMessage] at hk'
      rw [List.append_nil] at hk'
      dsimp only [OptProtoAuthenticatorOwn]
      ir_exists tailA; ir_pure_left htailA
      ir_enter; ir_steps; ir_branch_bv hbrA
      · have hreA : (ptsToU64 $slot .full vecNoneNicheWord ∗ ptsTo ($slot + 8#64) .full tailA) ⊢
            OptProtoAuthenticatorOwn ($m).Block $slot .full none := by
          dsimp only [OptProtoAuthenticatorOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailA)
          exact pure_sepConj_intro_left htailA Entails.rfl
        ir_sep_rw [hreA]
        exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
      · exfalso; simp [vecNoneNicheWord] at hbrA
    | some auth =>
      have hk' := $hkNext
      rw [hopt] at hk'
      dsimp only [OptProtoAuthenticatorOwn, encodeOptMessage] at hk' ⊢
      ir_sep_rw [optAuth_word0_ne_minus1 ($m).Block $slot auth]
      ir_exists capA; ir_exists restA; ir_pure_left hcapA; ir_pure_left hbackA
      ir_enter; ir_steps; ir_branch_bv hbrA
      · exfalso; exact cmn_one_ofNat_false hcapA hbrA
      · ir_sep_rw [hbackA]
        ir_enter; ir_steps
        ir_call (prostMsgEncodeFixedTagCapSpec $slot ($ab 0 + 0x590#64) $bufPtr
          (ProtoAuthenticatorOwn ($m).Block $slot .full auth)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth) $capS $curBs 112)
        · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
        · exact ⟨$slot, $ab 0 + 0x590#64, $bufPtr, .full, auth, $capS, $curBs, rfl⟩
        · exact ⟨rfl, rfl, by
            have hleA : List.length $curBs + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth).length =
                List.length $curBs + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 ($opt)).length := by
              rw [hopt]; rfl
            omega⟩
  ))

local macro "enc_step_bytes_field" m:ident bufPtr:ident capS:ident hvf:ident ab:ident curBs:term "," tagByte:term "," xs:term "," slot:term "," hkNext:ident : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecOwn_unfold ($m).Block $slot $xs]
    ir_exists capF; ir_exists ptrF; ir_pure_left hcF
    ir_enter; ir_steps; ir_branch_bv hfz
    · have hk' := $hkNext
      rw [encodeBytesField_eq_nil_of_zero (by omega) hfz, List.append_nil] at hk'
      have hreF : (ptsToU64 $slot .full (BitVec.ofNat 64 capF) ∗
          ptsToU64 ($slot + 8#64) .full ptrF ∗
          ptsToU64 ($slot + 16#64) .full (BitVec.ofNat 64 (List.length $xs)) ∗
          (if capF = 0 then emp else ptsTo ptrF .full $xs ∗
            ptsToUninit (ptrF + BitVec.ofNat 64 (List.length $xs)) (capF - List.length $xs) ∗ ($m).Block ptrF capF)) ⊢
          SpqrByteVecOwn ($m).Block $slot .full $xs := by
        rw [spqrByteVecOwn_unfold]
        refine Entails.trans ?_ (sepExists_intro _ capF)
        refine Entails.trans ?_ (sepExists_intro _ ptrF)
        exact pure_sepConj_intro_left hcF Entails.rfl
      ir_sep_rw [hreF]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · have hfnz : List.length $xs ≠ 0 := by
        intro h; rw [h] at hfz; simp at hfz
      have hcapF_nz : capF ≠ 0 := by omega
      simp only [hcapF_nz, ite_false]
      have hk' := $hkNext
      rw [encodeBytesField_eq_of_ne_zero (by decide) hfz] at hk'
      try (rw [encodeBytesField_eq_of_ne_zero (by decide) hfz] at *; simp only [List.length_append, List.length_singleton] at *)
      enc_open_push $bufPtr $capS $hvf $curBs
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte $hvf (by (try simp only [List.length_append, List.length_singleton]); omega)]
        ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (List.length $xs)) ($ab 0 + 0x590#64) $bufPtr $capS ($curBs ++ [$tagByte]))
        · ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))) (by (try simp only [List.length_append, List.length_singleton]); omega)]
          ir_steps; ir_branch_bv hhi
          · exfalso
            simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi
            have := ($hvf).2.1
            omega
          · ir_sep_rw [uninit_split_at $bufPtr
              (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))))
              (List.length $xs) $capS
              (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
            have hlen_bv : (BitVec.ofNat 64 (List.length $xs)).toNat = List.length $xs := by
              rw [BitVec.toNat_ofNat]; omega
            ir_sep_rw [show ptsToUninit
                ($bufPtr + BitVec.ofNat 64 (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))))
                (List.length $xs) ⊢
              ptsToUninit
                ($bufPtr + BitVec.ofNat 64 (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))))
                (BitVec.ofNat 64 (List.length $xs)).toNat from by rw [hlen_bv]; exact Entails.rfl]
            ir_enter; ir_steps
            ir_call (memcpyUninitSpec .full $xs)
            · ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_slice
                ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))) $xs
                (by omega) $hvf (by (try simp only [List.length_append, List.length_singleton]); omega)]
              have hreF : (ptsToU64 $slot .full (BitVec.ofNat 64 capF) ∗
                  ptsToU64 ($slot + 8#64) .full ptrF ∗
                  ptsToU64 ($slot + 16#64) .full (BitVec.ofNat 64 (List.length $xs)) ∗
                  (ptsTo ptrF .full $xs ∗
                    ptsToUninit (ptrF + BitVec.ofNat 64 (List.length $xs)) (capF - List.length $xs) ∗ ($m).Block ptrF capF)) ⊢
                  SpqrByteVecOwn ($m).Block $slot .full $xs := by
                rw [spqrByteVecOwn_unfold]
                refine Entails.trans ?_ (sepExists_intro _ capF)
                refine Entails.trans ?_ (sepExists_intro _ ptrF)
                simp only [hcapF_nz, ite_false]
                exact pure_sepConj_intro_left hcF Entails.rfl
              ir_sep_rw [hreF]
              exact VDec.IR.IRReaches.conseq (by simp only [List.append_assoc]; sep_perm) hk'
            · exact ⟨.full, $xs, rfl⟩
            · exact ⟨hlen_bv.symm, by
                rw [hlen_bv, BitVec.toNat_add, BitVec.toNat_ofNat]
                simp only [List.length_append, List.length_singleton]
                have := ($hvf).2.1; have := ($hvf).2.2.2; omega,
                by rw [hlen_bv]; omega⟩
        · exact ⟨BitVec.ofNat 64 (List.length $xs), $ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [$tagByte], rfl⟩
        · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
  ))

/-! ## 2. Remaining 5 `V1State.InnerState` Arm Lemmas -/

set_option maxHeartbeats 800000 in
/-- Arm 5 (`B350..352 -> B371..373 -> B403..413 -> B478`): `V1State.InnerState.noHeaderReceived`. -/
private theorem enc_arm_noHeaderReceived {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.NoHeaderReceived) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.noHeaderReceived v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.noHeaderReceived v)) ∗
       ChunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 350
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.NoHeaderReceived.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr).length := by
    simp [V1State.Chunked.NoHeaderReceived.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedNoHeaderReceivedPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x28#64 = ab 0 + 0x1310#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.receivingHdr ∗
      OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full v.uc) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0x60 ≤ 2 ^ 64⌝ ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.receivingHdr ∗
       OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full v.uc) :=
    pure_sepConj_intro_left hbd Entails.rfl
  have hk404 : ∀ (wU wD : BitVec 64),
      ((wU + 2#64 == 0#64) = v.uc.isNone) →
      (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
      ((wD + 1#64 == 0#64) = v.receivingHdr.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 404
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wD,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x32#8]) ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.receivingHdr ∗
         OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full v.uc ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wD hwU hwUA hwD
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x32#8]))
      · set bs1 := bs0 ++ [0x32#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk412 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 412
            [.i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc) ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.receivingHdr ∗
             OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full v.uc ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_branch_bv hbrD
          · have hdNone : v.receivingHdr = none := by
              rw [hbrD] at hwD; cases h : v.receivingHdr with | none => rfl | some _ => simp [h] at hwD
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v := by
              have hk6 : encodeKey 6#32 .lengthDelimited = [0x32#8] := rfl
              simp only [bs1, encodeMessage, hk6, ← hraw_eq, V1State.Chunked.NoHeaderReceived.encodeRaw, hdNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hrec : v.receivingHdr with
            | none => rw [hrec] at hwD; simp [hbrD] at hwD
            | some pd =>
              rw [hrec] at hpack hk
              dsimp only [OptPolyDecoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b478_enc_polydec_tag2 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x12e8#64) bufPtr capS pd
                  (bs1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hrec] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialDecoder.encodeRaw 2#32 pd =
                  bs0 ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v := by
                have hk6 : encodeKey 6#32 .lengthDelimited = [0x32#8] := rfl
                simp only [bs1, encodeMessage, hk6, ← hraw_eq, V1State.Chunked.NoHeaderReceived.encodeRaw, hrec,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk412 ⊢; simp only [encodeOptMessage, List.append_nil] at hk412
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk412
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk412
            dsimp only [OptUnchunkedNoHeaderReceivedPBOwn] at hk412 ⊢
            have huc_msg_len := encodeMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 (by decide) u
            have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)) +
                V1State.Unchunked.NoHeaderReceived.encodedLen u := by
              simp only [l1, huc, encodeOptMessage, V1State.Unchunked.NoHeaderReceived.encodedLen]; exact huc_msg_len
            enc_open_push bufPtr capS hvf bs1
            · ir_enter; ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf (by omega)]
              ir_call (prostEncodedLenSpec (ab 0 + 0x1310#64) (UnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full u)
                (V1State.Unchunked.NoHeaderReceived.encodedLen u) 16)
              · ir_pure_left hr0; subst hr0
                ir_steps
                ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u))
                  (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
                · set bs2 := bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u))
                  have hbs2_len : bs2.length + (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length ≤ capS := by
                    have hm := encodeMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 (by decide) u
                    dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage, hm] at hbs1_len
                    simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq, V1State.Unchunked.NoHeaderReceived.encodedLen] at hbs1_len ⊢; omega
                  dsimp only [UnchunkedNoHeaderReceivedPBOwn] at hk412 ⊢
                  ir_pure_left hbu
                  have haddE : ab 0 + 0x1310#64 + 0x30#64 = ab 0 + 0x1340#64 := by bv_omega
                  rw [haddE] at hk412 ⊢
                  ir_steps
                  have hk410 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 410
                      [.i64 wU, .i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                       OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.receivingHdr ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1310#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1340#64) .full u.epoch ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hwUA' := hwUA u huc
                    have hpackU : (OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1310#64) .full u.auth ∗
                        ptsToU64 (ab 0 + 0x1340#64) .full u.epoch) ⊢
                        (⌜(ab 0 + 0x1310#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
                         OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1310#64) .full u.auth ∗
                         ptsToU64 (ab 0 + 0x1340#64) .full u.epoch) := pure_sepConj_intro_left hbu Entails.rfl
                    ir_enter; ir_branch_bv hbrA
                    · have haNone : u.auth = none := by
                        rw [hbrA] at hwUA'; cases h : u.auth with | none => rfl | some _ => simp [h] at hwUA'
                      have heq : bs2 ++ encodeUint64Field 1#32 u.epoch =
                          bs1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 (some u) := by
                        simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.NoHeaderReceived.encodeRaw,
                          haNone, V1State.Unchunked.NoHeaderReceived.encodedLen, List.append_nil, List.append_assoc]; rfl
                      rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU]; sep_perm) hk412
                    · cases hauth : u.auth with
                      | none => rw [hauth] at hwUA'; simp [hbrA] at hwUA'
                      | some auth =>
                        rw [hauth] at hpackU hk412
                        dsimp only [OptProtoAuthenticatorOwn] at hpackU hk412 ⊢
                        ir_enter
                        ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x1310#64) (ab 0 + 0x590#64) bufPtr
                          (ProtoAuthenticatorOwn m.Block (ab 0 + 0x1310#64) .full auth)
                          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth) capS (bs2 ++ encodeUint64Field 1#32 u.epoch) 112)
                        · ir_steps
                          have heq : bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth =
                              bs1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 (some u) := by
                            simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.NoHeaderReceived.encodeRaw,
                              hauth, V1State.Unchunked.NoHeaderReceived.encodedLen, List.append_assoc]; rfl
                          rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU]; sep_perm) hk412
                        · exact ⟨ab 0 + 0x1310#64, ab 0 + 0x590#64, bufPtr, .full, auth, capS, bs2 ++ encodeUint64Field 1#32 u.epoch, rfl⟩
                        · exact ⟨rfl, rfl, by dsimp only [V1State.Unchunked.NoHeaderReceived.encodeRaw] at hbs2_len; rw [hauth] at hbs2_len; simp only [encodeOptMessage, List.length_append] at hbs2_len ⊢; omega⟩
                  have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
                    dsimp only [V1State.Unchunked.NoHeaderReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                  enc_step_epoch bufPtr capS hvf ab bs2, u.epoch, hk410
                · exact ⟨BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u), ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
              · exact ⟨ab 0 + 0x1310#64, .full, u, rfl⟩
              · exact ⟨rfl, by omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x32#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  have hk372 : ∀ (wU : BitVec 64),
      ((wU + 2#64 == 0#64) = v.uc.isNone) →
      (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 372
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x32#8]) ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.receivingHdr ∗
         OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full v.uc ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU hwUA
    cases hrec : v.receivingHdr with
    | none =>
      rw [hrec] at hk404
      dsimp only [OptPolyDecoderPBOwn]
      ir_exists tailD; ir_pure_left htailD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · have hreD : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailD) ⊢
            OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptPolyDecoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailD)
          exact pure_sepConj_intro_left htailD Entails.rfl
        ir_sep_rw [hreD]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hrec, encodeOptMessage]
        rw [hl2] at hk404
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk404 wU vecNoneNicheWord hwU hwUA (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrD
    | some pd =>
      rw [hrec] at hk404
      dsimp only [OptPolyDecoderPBOwn] at hk404 ⊢
      ir_sep_rw [polyDec_peek_cap m.Block (ab 0 + 0x12e8#64) pd]
      ir_exists capD; ir_exists restD; ir_pure_left hcapD; ir_pure_left hbackD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · exfalso; exact cmn_one_ofNat_false hcapD hbrD
      · ir_sep_rw [hbackD]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) + PolynomialDecoder.encodedLen pd := by
          simp only [l2, hrec, encodeOptMessage, PolynomialDecoder.encodedLen]
          exact encodeMessage_length PolynomialDecoder.encodeRaw 2#32 (by decide) pd
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (PolynomialDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full pd)
          (PolynomialDecoder.encodedLen pd) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk404 wU (BitVec.ofNat 64 capD) hwU hwUA (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapD)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x12e8#64, .full, pd, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk372
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hne
      · exfalso; simp [nicheMinus2Word] at hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x32#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x1310#64) .full nicheMinus2Word ∗
            ptsTo (ab 0 + 0x1310#64 + 8#64) .full tailU) ⊢
            OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full none := by
          dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk372
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk372 nicheMinus2Word (by simp [nicheMinus2Word]) (fun _ h => by cases h))
    | some u =>
      rw [huc] at hk372
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn] at hk372
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]
      ir_pure_left hbu
      ir_sep_rw [optAuth_peek_word0 m.Block (ab 0 + 0x1310#64) u.auth]
      ir_exists w0; ir_exists rest0; ir_pure_left hw0; ir_pure_left hback0
      ir_enter; ir_steps; ir_branch_bv hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x32#8 hvf (by omega)]
        ir_sep_rw [hback0]
        have hreU : (OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1310#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x1310#64 + 0x30#64) .full u.epoch) ⊢
            UnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)) +
            V1State.Unchunked.NoHeaderReceived.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.NoHeaderReceived.encodedLen]
          exact encodeMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x1310#64) (UnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full u)
          (V1State.Unchunked.NoHeaderReceived.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hls
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hls
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)); simp [BitVec.toNat_ofNat] at hls; omega
          · rw [← hl1_eq]
            refine VDec.IR.IRReaches.conseq (by sep_perm) (hk372 w0 ?_ ?_)
            · simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (by intro h; exact hw0.1 (of_decide_eq_true (by simpa using h)))
            · intro u' hu'; cases hu'
              cases hauth : u.auth with
              | none => simp [hw0.2.1 hauth, vecNoneNicheWord]
              | some _ => obtain ⟨ca, hca, hw_eq⟩ := hw0.2.2 (by simp [hauth]); rw [hw_eq]; simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hca)
        · exact ⟨ab 0 + 0x1310#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩
      · exfalso; exact hw0.1 (of_decide_eq_true (by simpa using hne))

set_option maxHeartbeats 800000 in
/-- Arm 10 (`B357..359 -> B375..377 -> B414..424 -> B502`): `V1State.InnerState.ct2Sampled`. -/
private theorem enc_arm_ct2Sampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.Ct2Sampled) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ct2Sampled v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.ct2Sampled v)) ∗
       ChunkedCt2SampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 357
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedCt2SampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.Ct2Sampled.encodeRaw 11#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.Ct2Sampled.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2).length := by
    simp [V1State.Chunked.Ct2Sampled.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedCt2SampledPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x38#64 = ab 0 + 0x1320#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.sendingCt2 ∗
      OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full v.uc) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0x70 ≤ 2 ^ 64⌝ ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.sendingCt2 ∗
       OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full v.uc) :=
    pure_sepConj_intro_left hbd Entails.rfl
  have hk415 : ∀ (wU wE : BitVec 64),
      ((wU + 2#64 == 0#64) = v.uc.isNone) →
      (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
      ((wE + 1#64 == 0#64) = v.sendingCt2.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 415
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wE,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x5a#8]) ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.sendingCt2 ∗
         OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full v.uc ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wE hwU hwUA hwE
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x5a#8]))
      · set bs1 := bs0 ++ [0x5a#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk423 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 423
            [.i64 wE, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc) ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.sendingCt2 ∗
             OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full v.uc ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_branch_bv hbrE
          · have heNone : v.sendingCt2 = none := by
              rw [hbrE] at hwE; cases h : v.sendingCt2 with | none => rfl | some _ => simp [h] at hwE
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v := by
              have hk11 : encodeKey 11#32 .lengthDelimited = [0x5a#8] := rfl
              simp only [bs1, encodeMessage, hk11, ← hraw_eq, V1State.Chunked.Ct2Sampled.encodeRaw, heNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hpe : v.sendingCt2 with
            | none => rw [hpe] at hwE; simp [hbrE] at hwE
            | some pe =>
              rw [hpe] at hpack hk
              dsimp only [OptPolyEncoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b502_enc_polyenc_tag2 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x12e8#64) bufPtr capS pe
                  (bs1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hpe] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialEncoder.encodeRaw 2#32 pe =
                  bs0 ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v := by
                have hk11 : encodeKey 11#32 .lengthDelimited = [0x5a#8] := rfl
                simp only [bs1, encodeMessage, hk11, ← hraw_eq, V1State.Chunked.Ct2Sampled.encodeRaw, hpe,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk423 ⊢; simp only [encodeOptMessage, List.append_nil] at hk423
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk423
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk423
            dsimp only [OptUnchunkedCt2SentPBOwn] at hk423 ⊢
            have huc_msg_len := encodeMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 (by decide) u
            have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)) +
                V1State.Unchunked.Ct2Sent.encodedLen u := by
              simp only [l1, huc, encodeOptMessage, V1State.Unchunked.Ct2Sent.encodedLen]; exact huc_msg_len
            enc_open_push bufPtr capS hvf bs1
            · ir_enter; ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf (by omega)]
              ir_call (prostEncodedLenSpec (ab 0 + 0x1320#64) (UnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full u)
                (V1State.Unchunked.Ct2Sent.encodedLen u) 16)
              · ir_pure_left hr0; subst hr0
                ir_steps
                ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u))
                  (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
                · set bs2 := bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u))
                  have hbs2_len : bs2.length + (V1State.Unchunked.Ct2Sent.encodeRaw u).length ≤ capS := by
                    have hm := encodeMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 (by decide) u
                    dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage, hm] at hbs1_len
                    simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq, V1State.Unchunked.Ct2Sent.encodedLen] at hbs1_len ⊢; omega
                  dsimp only [UnchunkedCt2SentPBOwn] at hk423 ⊢
                  ir_pure_left hbu
                  have haddE : ab 0 + 0x1320#64 + 0x30#64 = ab 0 + 0x1350#64 := by bv_omega
                  rw [haddE] at hk423 ⊢
                  ir_steps
                  have hk421 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 421
                      [.i64 wU, .i64 wE, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.sendingCt2 ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1320#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1350#64) .full u.epoch ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hwUA' := hwUA u huc
                    have hpackU : (OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1320#64) .full u.auth ∗
                        ptsToU64 (ab 0 + 0x1350#64) .full u.epoch) ⊢
                        (⌜(ab 0 + 0x1320#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
                         OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1320#64) .full u.auth ∗
                         ptsToU64 (ab 0 + 0x1350#64) .full u.epoch) := pure_sepConj_intro_left hbu Entails.rfl
                    ir_enter; ir_branch_bv hbrA
                    · have haNone : u.auth = none := by
                        rw [hbrA] at hwUA'; cases h : u.auth with | none => rfl | some _ => simp [h] at hwUA'
                      have heq : bs2 ++ encodeUint64Field 1#32 u.epoch =
                          bs1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 (some u) := by
                        simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.Ct2Sent.encodeRaw,
                          haNone, V1State.Unchunked.Ct2Sent.encodedLen, List.append_nil, List.append_assoc]; rfl
                      rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU]; sep_perm) hk423
                    · cases hauth : u.auth with
                      | none => rw [hauth] at hwUA'; simp [hbrA] at hwUA'
                      | some auth =>
                        rw [hauth] at hpackU hk423
                        dsimp only [OptProtoAuthenticatorOwn] at hpackU hk423 ⊢
                        ir_enter
                        ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x1320#64) (ab 0 + 0x590#64) bufPtr
                          (ProtoAuthenticatorOwn m.Block (ab 0 + 0x1320#64) .full auth)
                          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth) capS (bs2 ++ encodeUint64Field 1#32 u.epoch) 112)
                        · ir_steps
                          have heq : bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth =
                              bs1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 (some u) := by
                            simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.Ct2Sent.encodeRaw,
                              hauth, V1State.Unchunked.Ct2Sent.encodedLen, List.append_assoc]; rfl
                          rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU]; sep_perm) hk423
                        · exact ⟨ab 0 + 0x1320#64, ab 0 + 0x590#64, bufPtr, .full, auth, capS, bs2 ++ encodeUint64Field 1#32 u.epoch, rfl⟩
                        · exact ⟨rfl, rfl, by dsimp only [V1State.Unchunked.Ct2Sent.encodeRaw] at hbs2_len; rw [hauth] at hbs2_len; simp only [encodeOptMessage, List.length_append] at hbs2_len ⊢; omega⟩
                  have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
                    dsimp only [V1State.Unchunked.Ct2Sent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                  enc_step_epoch bufPtr capS hvf ab bs2, u.epoch, hk421
                · exact ⟨BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u), ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
              · exact ⟨ab 0 + 0x1320#64, .full, u, rfl⟩
              · exact ⟨rfl, by omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x5a#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  have hk376 : ∀ (wU : BitVec 64),
      ((wU + 2#64 == 0#64) = v.uc.isNone) →
      (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 376
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x5a#8]) ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full v.sendingCt2 ∗
         OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full v.uc ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU hwUA
    cases hpe : v.sendingCt2 with
    | none =>
      rw [hpe] at hk415
      dsimp only [OptPolyEncoderPBOwn]
      ir_exists tailE; ir_pure_left htailE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · have hreE : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailE) ⊢
            OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptPolyEncoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailE)
          exact pure_sepConj_intro_left htailE Entails.rfl
        ir_sep_rw [hreE]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hpe, encodeOptMessage]
        rw [hl2] at hk415
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk415 wU vecNoneNicheWord hwU hwUA (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrE
    | some pe =>
      rw [hpe] at hk415
      dsimp only [OptPolyEncoderPBOwn] at hk415 ⊢
      ir_sep_rw [polyEnc_peek_cap m.Block (ab 0 + 0x12e8#64) pe]
      ir_exists capE; ir_exists restE; ir_pure_left hcapE; ir_pure_left hbackE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · exfalso; exact cmn_one_ofNat_false hcapE hbrE
      · ir_sep_rw [hbackE]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) + PolynomialEncoder.encodedLen pe := by
          simp only [l2, hpe, encodeOptMessage, PolynomialEncoder.encodedLen]
          exact encodeMessage_length PolynomialEncoder.encodeRaw 2#32 (by decide) pe
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (PolynomialEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full pe)
          (PolynomialEncoder.encodedLen pe) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk415 wU (BitVec.ofNat 64 capE) hwU hwUA (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapE)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x12e8#64, .full, pe, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk376
      dsimp only [OptUnchunkedCt2SentPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hne
      · exfalso; simp [nicheMinus2Word] at hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x5a#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x1320#64) .full nicheMinus2Word ∗
            ptsTo (ab 0 + 0x1320#64 + 8#64) .full tailU) ⊢
            OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full none := by
          dsimp only [OptUnchunkedCt2SentPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk376
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk376 nicheMinus2Word (by simp [nicheMinus2Word]) (fun _ h => by cases h))
    | some u =>
      rw [huc] at hk376
      dsimp only [OptUnchunkedCt2SentPBOwn] at hk376
      dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]
      ir_pure_left hbu
      ir_sep_rw [optAuth_peek_word0 m.Block (ab 0 + 0x1320#64) u.auth]
      ir_exists w0; ir_exists rest0; ir_pure_left hw0; ir_pure_left hback0
      ir_enter; ir_steps; ir_branch_bv hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x5a#8 hvf (by omega)]
        ir_sep_rw [hback0]
        have hreU : (OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1320#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x1320#64 + 0x30#64) .full u.epoch) ⊢
            UnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)) +
            V1State.Unchunked.Ct2Sent.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.Ct2Sent.encodedLen]
          exact encodeMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x1320#64) (UnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full u)
          (V1State.Unchunked.Ct2Sent.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hls
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hls
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)); simp [BitVec.toNat_ofNat] at hls; omega
          · rw [← hl1_eq]
            refine VDec.IR.IRReaches.conseq (by sep_perm) (hk376 w0 ?_ ?_)
            · simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (by intro h; exact hw0.1 (of_decide_eq_true (by simpa using h)))
            · intro u' hu'; cases hu'
              cases hauth : u.auth with
              | none => simp [hw0.2.1 hauth, vecNoneNicheWord]
              | some _ => obtain ⟨ca, hca, hw_eq⟩ := hw0.2.2 (by simp [hauth]); rw [hw_eq]; simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hca)
        · exact ⟨ab 0 + 0x1320#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩
      · exfalso; exact hw0.1 (of_decide_eq_true (by simpa using hne))

set_option maxHeartbeats 800000 in
/-- Arm 6 (`B353..355 -> B395..397 -> B463..477 -> B478`): `V1State.InnerState.headerReceived`. -/
private theorem enc_arm_headerReceived {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.HeaderReceived) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.headerReceived v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.headerReceived v)) ∗
       ChunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 353
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.HeaderReceived.encodeRaw 7#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.HeaderReceived.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length := by
    simp [V1State.Chunked.HeaderReceived.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedHeaderReceivedPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x50#64 = ab 0 + 0x1338#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
      OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0x78 ≤ 2 ^ 64⌝ ∗
       OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk) :=
    pure_sepConj_intro_left hbd Entails.rfl
  have hk464 : ∀ (wU wD : BitVec 64),
      ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wD + 1#64 == 0#64) = v.receivingEk.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 464
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wD,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x3a#8]) ∗
         OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wD hwU hwD
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x3a#8]))
      · set bs1 := bs0 ++ [0x3a#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk476 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 476
            [.i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_branch_bv hbrD
          · have hdNone : v.receivingEk = none := by
              rw [hbrD] at hwD; cases h : v.receivingEk with | none => rfl | some _ => simp [h] at hwD
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v := by
              have hk7 : encodeKey 7#32 .lengthDelimited = [0x3a#8] := rfl
              simp only [bs1, encodeMessage, hk7, ← hraw_eq, V1State.Chunked.HeaderReceived.encodeRaw, hdNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hrec : v.receivingEk with
            | none => rw [hrec] at hwD; simp [hbrD] at hwD
            | some pd =>
              rw [hrec] at hpack hk
              dsimp only [OptPolyDecoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b478_enc_polydec_tag2 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1338#64) bufPtr capS pd
                  (bs1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hrec] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialDecoder.encodeRaw 2#32 pd =
                  bs0 ++ encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v := by
                have hk7 : encodeKey 7#32 .lengthDelimited = [0x3a#8] := rfl
                simp only [bs1, encodeMessage, hk7, ← hraw_eq, V1State.Chunked.HeaderReceived.encodeRaw, hrec,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk476 ⊢; simp only [encodeOptMessage, List.append_nil] at hk476
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk476
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk476
            dsimp only [OptUnchunkedHeaderReceivedPBOwn] at hk476 ⊢
            have huc_msg_len := encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (by decide) u
            have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) +
                V1State.Unchunked.HeaderReceived.encodedLen u := by
              simp only [l1, huc, encodeOptMessage, V1State.Unchunked.HeaderReceived.encodedLen]; exact huc_msg_len
            enc_open_push bufPtr capS hvf bs1
            · ir_enter; ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf (by omega)]
              ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
                (V1State.Unchunked.HeaderReceived.encodedLen u) 16)
              · ir_pure_left hr0; subst hr0
                ir_steps
                ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u))
                  (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
                · set bs2 := bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u))
                  have hbs2_len : bs2.length + (V1State.Unchunked.HeaderReceived.encodeRaw u).length ≤ capS := by
                    have hm := encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (by decide) u
                    dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage, hm] at hbs1_len
                    simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq, V1State.Unchunked.HeaderReceived.encodedLen] at hbs1_len ⊢; omega
                  dsimp only [UnchunkedHeaderReceivedPBOwn] at hk476 ⊢
                  ir_pure_left hbu
                  have haddA : ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 := by bv_omega
                  have haddE : ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 := by bv_omega
                  rw [haddA, haddE] at hk476 ⊢
                  have hpackU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
                      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                      ptsToU64 (ab 0 + 0x1330#64) .full u.epoch) ⊢
                      (⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1330#64) .full u.epoch) := pure_sepConj_intro_left hbu Entails.rfl
                  ir_steps
                  have hk472 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 472
                      [.i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                         (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
                       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hk476' : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 476
                        [.i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                           (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                            encodeBytesField 3#32 u.hdr) ∗
                         SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
                         OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                         ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
                         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
                         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                      have heq : bs2 ++ encodeUint64Field 1#32 u.epoch ++
                          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.hdr =
                          bs1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (some u) := by
                        simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.HeaderReceived.encodeRaw,
                          V1State.Unchunked.HeaderReceived.encodedLen, List.append_assoc]; rfl
                      rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU]; sep_perm) hk476
                    have hcapH : (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
                        (encodeBytesField 3#32 u.hdr).length ≤ capS := by
                      dsimp only [V1State.Unchunked.HeaderReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_bytes_field m bufPtr capS hvf ab
                      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
                      0x1a#8, u.hdr, (ab 0 + 0x12e8#64), hk476'
                  have hk470 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 470
                      [.i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
                       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
                        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
                      dsimp only [V1State.Unchunked.HeaderReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_opt_auth m bufPtr capS ab (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1300#64), hk472
                  have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
                    dsimp only [V1State.Unchunked.HeaderReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                  enc_step_epoch bufPtr capS hvf ab bs2, u.epoch, hk470
                · exact ⟨BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u), ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
              · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
              · exact ⟨rfl, by omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x3a#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  have hk396 : ∀ (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 396
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x3a#8]) ∗
         OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU
    cases hrec : v.receivingEk with
    | none =>
      rw [hrec] at hk464
      dsimp only [OptPolyDecoderPBOwn]
      ir_exists tailD; ir_pure_left htailD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · have hreD : (ptsToU64 (ab 0 + 0x1338#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x1338#64 + 8#64) .full tailD) ⊢
            OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full none := by
          dsimp only [OptPolyDecoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailD)
          exact pure_sepConj_intro_left htailD Entails.rfl
        ir_sep_rw [hreD]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hrec, encodeOptMessage]
        rw [hl2] at hk464
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk464 wU vecNoneNicheWord hwU (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrD
    | some pd =>
      rw [hrec] at hk464
      dsimp only [OptPolyDecoderPBOwn] at hk464 ⊢
      ir_sep_rw [polyDec_peek_cap m.Block (ab 0 + 0x1338#64) pd]
      ir_exists capD; ir_exists restD; ir_pure_left hcapD; ir_pure_left hbackD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · exfalso; exact cmn_one_ofNat_false hcapD hbrD
      · ir_sep_rw [hbackD]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) + PolynomialDecoder.encodedLen pd := by
          simp only [l2, hrec, encodeOptMessage, PolynomialDecoder.encodedLen]
          exact encodeMessage_length PolynomialDecoder.encodeRaw 2#32 (by decide) pd
        ir_call (prostEncodedLenSpec (ab 0 + 0x1338#64) (PolynomialDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full pd)
          (PolynomialDecoder.encodedLen pd) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk464 wU (BitVec.ofNat 64 capD) hwU (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapD)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x1338#64, .full, pd, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk396
      dsimp only [OptUnchunkedHeaderReceivedPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x3a#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
            OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptUnchunkedHeaderReceivedPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk396
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk396 vecNoneNicheWord (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      rw [huc] at hk396
      dsimp only [OptUnchunkedHeaderReceivedPBOwn] at hk396
      dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
      ir_pure_left hbu
      ir_sep_rw [byteVec_peek_cap m.Block (ab 0 + 0x12e8#64) u.hdr]
      ir_exists capU; ir_exists restU; ir_pure_left hcapU; ir_pure_left hbackU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; exact cmn_one_ofNat_false hcapU hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x3a#8 hvf (by omega)]
        ir_sep_rw [hbackU]
        have hreU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x48#64) .full u.epoch) ⊢
            UnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) +
            V1State.Unchunked.HeaderReceived.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.HeaderReceived.encodedLen]
          exact encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
          (V1State.Unchunked.HeaderReceived.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl1_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk396 (BitVec.ofNat 64 capU) (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapU)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩

set_option maxHeartbeats 800000 in
/-- Arm 1 (`B346..348 -> B391..393 -> B444..462 -> B502`): `V1State.InnerState.keysSampled`. -/
private theorem enc_arm_keysSampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.KeysSampled) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.keysSampled v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.keysSampled v)) ∗
       ChunkedKeysSampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 346
      [.i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedKeysSampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.KeysSampled.encodeRaw 2#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.KeysSampled.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr).length := by
    simp [V1State.Chunked.KeysSampled.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedKeysSampledPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x68#64 = ab 0 + 0x1350#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
      OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
       OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr) :=
    pure_sepConj_intro_left hbd Entails.rfl
  have hk445 : ∀ (wU wE : BitVec 64),
      ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wE + 1#64 == 0#64) = v.sendingHdr.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 445
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wE,
         .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x12#8]) ∗
         OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wE hwU hwE
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x12#8]))
      · set bs1 := bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk461 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 461
            [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_branch_bv hbrE
          · have heNone : v.sendingHdr = none := by
              rw [hbrE] at hwE; cases h : v.sendingHdr with | none => rfl | some _ => simp [h] at hwE
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v := by
              have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
              simp only [bs1, encodeMessage, hk2, ← hraw_eq, V1State.Chunked.KeysSampled.encodeRaw, heNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hpe : v.sendingHdr with
            | none => rw [hpe] at hwE; simp [hbrE] at hwE
            | some pe =>
              rw [hpe] at hpack hk
              dsimp only [OptPolyEncoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b502_enc_polyenc_tag2 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1350#64) bufPtr capS pe
                  (bs1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hpe] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialEncoder.encodeRaw 2#32 pe =
                  bs0 ++ encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v := by
                have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
                simp only [bs1, encodeMessage, hk2, ← hraw_eq, V1State.Chunked.KeysSampled.encodeRaw, hpe,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk461 ⊢; simp only [encodeOptMessage, List.append_nil] at hk461
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk461
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk461
            dsimp only [OptUnchunkedHeaderSentPBOwn] at hk461 ⊢
            have huc_msg_len := encodeMessage_length V1State.Unchunked.HeaderSent.encodeRaw 1#32 (by decide) u
            have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) +
                V1State.Unchunked.HeaderSent.encodedLen u := by
              simp only [l1, huc, encodeOptMessage, V1State.Unchunked.HeaderSent.encodedLen]; exact huc_msg_len
            enc_open_push bufPtr capS hvf bs1
            · ir_enter; ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf (by omega)]
              ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
                (V1State.Unchunked.HeaderSent.encodedLen u) 16)
              · ir_pure_left hr0; subst hr0
                ir_steps
                ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u))
                  (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
                · set bs2 := bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u))
                  have hbs2_len : bs2.length + (V1State.Unchunked.HeaderSent.encodeRaw u).length ≤ capS := by
                    have hm := encodeMessage_length V1State.Unchunked.HeaderSent.encodeRaw 1#32 (by decide) u
                    dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage, hm] at hbs1_len
                    simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq, V1State.Unchunked.HeaderSent.encodedLen] at hbs1_len ⊢; omega
                  dsimp only [UnchunkedHeaderSentPBOwn] at hk461 ⊢
                  ir_pure_left hbu
                  have haddDk : ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 := by bv_omega
                  have haddA : ab 0 + 0x12e8#64 + 0x30#64 = ab 0 + 0x1318#64 := by bv_omega
                  have haddE : ab 0 + 0x12e8#64 + 0x60#64 = ab 0 + 0x1348#64 := by bv_omega
                  rw [haddDk, haddA, haddE] at hk461 ⊢
                  have hpackU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
                      SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
                      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗
                      ptsToU64 (ab 0 + 0x1348#64) .full u.epoch) ⊢
                      (⌜(ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1348#64) .full u.epoch) := pure_sepConj_intro_left hbu Entails.rfl
                  ir_steps
                  have hk457 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 457
                      [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                         (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                          encodeBytesField 3#32 u.ek) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1348#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hk461' : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 461
                        [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
                        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                           (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                            encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk) ∗
                         SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
                         SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
                         OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗
                         ptsToU64 (ab 0 + 0x1348#64) .full u.epoch ∗
                         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗
                         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                      have heq : bs2 ++ encodeUint64Field 1#32 u.epoch ++
                          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                          encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk =
                          bs1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u) := by
                        simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.HeaderSent.encodeRaw,
                          V1State.Unchunked.HeaderSent.encodedLen, List.append_assoc]; rfl
                      rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU]; sep_perm) hk461
                    have hcapDk : (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                        encodeBytesField 3#32 u.ek).length + (encodeBytesField 4#32 u.dk).length ≤ capS := by
                      dsimp only [V1State.Unchunked.HeaderSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_bytes_field m bufPtr capS hvf ab
                      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                       encodeBytesField 3#32 u.ek),
                      0x22#8, u.dk, (ab 0 + 0x1300#64), hk461'
                  have hk453 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 453
                      [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                         (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1348#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hcapEk : (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
                        (encodeBytesField 3#32 u.ek).length ≤ capS := by
                      dsimp only [V1State.Unchunked.HeaderSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_bytes_field m bufPtr capS hvf ab
                      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
                      0x1a#8, u.ek, (ab 0 + 0x12e8#64), hk457
                  have hk451 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 451
                      [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1348#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
                        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
                      dsimp only [V1State.Unchunked.HeaderSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_opt_auth m bufPtr capS ab (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1318#64), hk453
                  have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
                    dsimp only [V1State.Unchunked.HeaderSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                  enc_step_epoch bufPtr capS hvf ab bs2, u.epoch, hk451
                · exact ⟨BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u), ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
              · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
              · exact ⟨rfl, by omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x12#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  have hk392 : ∀ (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 392
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x12#8]) ∗
         OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU
    cases hpe : v.sendingHdr with
    | none =>
      rw [hpe] at hk445
      dsimp only [OptPolyEncoderPBOwn]
      ir_exists tailE; ir_pure_left htailE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · have hreE : (ptsToU64 (ab 0 + 0x1350#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x1350#64 + 8#64) .full tailE) ⊢
            OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full none := by
          dsimp only [OptPolyEncoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailE)
          exact pure_sepConj_intro_left htailE Entails.rfl
        ir_sep_rw [hreE]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hpe, encodeOptMessage]
        rw [hl2] at hk445
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk445 wU vecNoneNicheWord hwU (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrE
    | some pe =>
      rw [hpe] at hk445
      dsimp only [OptPolyEncoderPBOwn] at hk445 ⊢
      ir_sep_rw [polyEnc_peek_cap m.Block (ab 0 + 0x1350#64) pe]
      ir_exists capE; ir_exists restE; ir_pure_left hcapE; ir_pure_left hbackE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · exfalso; exact cmn_one_ofNat_false hcapE hbrE
      · ir_sep_rw [hbackE]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) + PolynomialEncoder.encodedLen pe := by
          simp only [l2, hpe, encodeOptMessage, PolynomialEncoder.encodedLen]
          exact encodeMessage_length PolynomialEncoder.encodeRaw 2#32 (by decide) pe
        ir_call (prostEncodedLenSpec (ab 0 + 0x1350#64) (PolynomialEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full pe)
          (PolynomialEncoder.encodedLen pe) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk445 wU (BitVec.ofNat 64 capE) hwU (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapE)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x1350#64, .full, pe, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk392
      dsimp only [OptUnchunkedHeaderSentPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x12#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
            OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptUnchunkedHeaderSentPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk392
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk392 vecNoneNicheWord (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      rw [huc] at hk392
      dsimp only [OptUnchunkedHeaderSentPBOwn] at hk392
      dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]
      ir_pure_left hbu
      ir_sep_rw [byteVec_peek_cap m.Block (ab 0 + 0x12e8#64) u.ek]
      ir_exists capU; ir_exists restU; ir_pure_left hcapU; ir_pure_left hbackU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; exact cmn_one_ofNat_false hcapU hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x12#8 hvf (by omega)]
        ir_sep_rw [hbackU]
        have hreU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.dk ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch) ⊢
            UnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) +
            V1State.Unchunked.HeaderSent.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.HeaderSent.encodedLen]
          exact encodeMessage_length V1State.Unchunked.HeaderSent.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
          (V1State.Unchunked.HeaderSent.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl1_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk392 (BitVec.ofNat 64 capU) (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapU)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩

set_option maxHeartbeats 800000 in
/-- Arm 8 (`B360..362 -> B399..401 -> B479..501 -> B502`): `V1State.InnerState.ekReceivedCt1Sampled`. -/
private theorem enc_arm_ekReceivedCt1Sampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.EkReceivedCt1Sampled) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ekReceivedCt1Sampled v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.ekReceivedCt1Sampled v)) ∗
       ChunkedEkReceivedCt1SampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 360
      [.i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedEkReceivedCt1SampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1).length := by
    simp [V1State.Chunked.EkReceivedCt1Sampled.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x80#64 = ab 0 + 0x1368#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
      OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0xb8 ≤ 2 ^ 64⌝ ∗
       OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1) :=
    pure_sepConj_intro_left hbd Entails.rfl
  have hk480 : ∀ (wU wE : BitVec 64),
      ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wE + 1#64 == 0#64) = v.sendingCt1.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 480
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wE,
         .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x4a#8]) ∗
         OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wE hwU hwE
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x4a#8]))
      · set bs1 := bs0 ++ [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk500 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 500
            [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_branch_bv hbrE
          · have heNone : v.sendingCt1 = none := by
              rw [hbrE] at hwE; cases h : v.sendingCt1 with | none => rfl | some _ => simp [h] at hwE
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v := by
              have hk9 : encodeKey 9#32 .lengthDelimited = [0x4a#8] := rfl
              simp only [bs1, encodeMessage, hk9, ← hraw_eq, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, heNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hpe : v.sendingCt1 with
            | none => rw [hpe] at hwE; simp [hbrE] at hwE
            | some pe =>
              rw [hpe] at hpack hk
              dsimp only [OptPolyEncoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b502_enc_polyenc_tag2 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1368#64) bufPtr capS pe
                  (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hpe] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialEncoder.encodeRaw 2#32 pe =
                  bs0 ++ encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v := by
                have hk9 : encodeKey 9#32 .lengthDelimited = [0x4a#8] := rfl
                simp only [bs1, encodeMessage, hk9, ← hraw_eq, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, hpe,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk500 ⊢; simp only [encodeOptMessage, List.append_nil] at hk500
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk500
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk500
            dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn] at hk500 ⊢
            have huc_msg_len := encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (by decide) u
            have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) +
                V1State.Unchunked.Ct1SentEkReceived.encodedLen u := by
              simp only [l1, huc, encodeOptMessage, V1State.Unchunked.Ct1SentEkReceived.encodedLen]; exact huc_msg_len
            enc_open_push bufPtr capS hvf bs1
            · ir_enter; ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf (by omega)]
              ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
                (V1State.Unchunked.Ct1SentEkReceived.encodedLen u) 16)
              · ir_pure_left hr0; subst hr0
                ir_steps
                ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u))
                  (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
                · set bs2 := bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u))
                  have hbs2_len : bs2.length + (V1State.Unchunked.Ct1SentEkReceived.encodeRaw u).length ≤ capS := by
                    have hm := encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (by decide) u
                    dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage, hm] at hbs1_len
                    simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq, V1State.Unchunked.Ct1SentEkReceived.encodedLen] at hbs1_len ⊢; omega
                  dsimp only [UnchunkedCt1SentEkReceivedPBOwn] at hk500 ⊢
                  ir_pure_left hbu
                  have haddEk : ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 := by bv_omega
                  have haddCt1 : ab 0 + 0x12e8#64 + 0x30#64 = ab 0 + 0x1318#64 := by bv_omega
                  have haddA : ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 := by bv_omega
                  have haddE : ab 0 + 0x12e8#64 + 0x78#64 = ab 0 + 0x1360#64 := by bv_omega
                  rw [haddEk, haddCt1, haddA, haddE] at hk500 ⊢
                  have hpackU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
                      SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗
                      SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
                      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗
                      ptsToU64 (ab 0 + 0x1360#64) .full u.epoch) ⊢
                      (⌜(ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1360#64) .full u.epoch) := pure_sepConj_intro_left hbu Entails.rfl
                  ir_steps
                  have hk496 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 496
                      [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                         (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                          encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1360#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hk500' : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 500
                        [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
                        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                           (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                            encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1) ∗
                         SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
                         SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗
                         SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
                         OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗
                         ptsToU64 (ab 0 + 0x1360#64) .full u.epoch ∗
                         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
                         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                      have heq : bs2 ++ encodeUint64Field 1#32 u.epoch ++
                          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                          encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1 =
                          bs1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u) := by
                        simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.Ct1SentEkReceived.encodeRaw,
                          V1State.Unchunked.Ct1SentEkReceived.encodedLen, List.append_assoc]; rfl
                      rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU]; sep_perm) hk500
                    have hcapCt1 : (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                        encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek).length + (encodeBytesField 5#32 u.ct1).length ≤ capS := by
                      dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_bytes_field m bufPtr capS hvf ab
                      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                       encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek),
                      0x2a#8, u.ct1, (ab 0 + 0x1318#64), hk500'
                  have hk492 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 492
                      [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                         (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                          encodeBytesField 3#32 u.es) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1360#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hcapEk : (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                        encodeBytesField 3#32 u.es).length + (encodeBytesField 4#32 u.ek).length ≤ capS := by
                      dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_bytes_field m bufPtr capS hvf ab
                      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                       encodeBytesField 3#32 u.es),
                      0x22#8, u.ek, (ab 0 + 0x1300#64), hk496
                  have hk488 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 488
                      [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                         (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1360#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hcapEs : (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
                        (encodeBytesField 3#32 u.es).length ≤ capS := by
                      dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_bytes_field m bufPtr capS hvf ab
                      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
                      0x1a#8, u.es, (ab 0 + 0x12e8#64), hk492
                  have hk486 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 486
                      [.i64 wE, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1360#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
                        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
                      dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_opt_auth m bufPtr capS ab (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1330#64), hk488
                  have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
                    dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
                  enc_step_epoch bufPtr capS hvf ab bs2, u.epoch, hk486
                · exact ⟨BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u), ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
              · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
              · exact ⟨rfl, by omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x4a#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  have hk400 : ∀ (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 400
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x4a#8]) ∗
         OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU
    cases hpe : v.sendingCt1 with
    | none =>
      rw [hpe] at hk480
      dsimp only [OptPolyEncoderPBOwn]
      ir_exists tailE; ir_pure_left htailE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · have hreE : (ptsToU64 (ab 0 + 0x1368#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x1368#64 + 8#64) .full tailE) ⊢
            OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full none := by
          dsimp only [OptPolyEncoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailE)
          exact pure_sepConj_intro_left htailE Entails.rfl
        ir_sep_rw [hreE]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hpe, encodeOptMessage]
        rw [hl2] at hk480
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk480 wU vecNoneNicheWord hwU (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrE
    | some pe =>
      rw [hpe] at hk480
      dsimp only [OptPolyEncoderPBOwn] at hk480 ⊢
      ir_sep_rw [polyEnc_peek_cap m.Block (ab 0 + 0x1368#64) pe]
      ir_exists capE; ir_exists restE; ir_pure_left hcapE; ir_pure_left hbackE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · exfalso; exact cmn_one_ofNat_false hcapE hbrE
      · ir_sep_rw [hbackE]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) + PolynomialEncoder.encodedLen pe := by
          simp only [l2, hpe, encodeOptMessage, PolynomialEncoder.encodedLen]
          exact encodeMessage_length PolynomialEncoder.encodeRaw 2#32 (by decide) pe
        ir_call (prostEncodedLenSpec (ab 0 + 0x1368#64) (PolynomialEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full pe)
          (PolynomialEncoder.encodedLen pe) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk480 wU (BitVec.ofNat 64 capE) hwU (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapE)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x1368#64, .full, pe, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk400
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x4a#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
            OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk400
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk400 vecNoneNicheWord (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      rw [huc] at hk400
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn] at hk400
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]
      ir_pure_left hbu
      ir_sep_rw [byteVec_peek_cap m.Block (ab 0 + 0x12e8#64) u.es]
      ir_exists capU; ir_exists restU; ir_pure_left hcapU; ir_pure_left hbackU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; exact cmn_one_ofNat_false hcapU hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x4a#8 hvf (by omega)]
        ir_sep_rw [hbackU]
        have hreU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ek ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64 + 0x48#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch) ⊢
            UnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) +
            V1State.Unchunked.Ct1SentEkReceived.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.Ct1SentEkReceived.encodedLen]
          exact encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
          (V1State.Unchunked.Ct1SentEkReceived.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl1_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hk400 (BitVec.ofNat 64 capU) (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapU)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩

/-! ## 3. `B210` Jump-Table Dispatch (`b210_encode_v1_inner_ok`) -/

local macro "step_b210_switch" tagWord:term "," idxWord:term "," key:term : tactic =>
  `(tactic| (
    have hidx : (if ConditionHolds CondCode.CC (AtomSep.subPState ($tagWord ^^^ 0x8000000000000000#64) 0xb#64) = true
        then $tagWord ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) = $idxWord := by decide
    ir_enter; ir_steps
    simp only [hidx]
    rw [cliSpqrSendCallees_symAddr_62, BitVec.add_assoc]
    ir_step_slice; ir_steps; ir_switch $key
  ))

/-- `B210..B502`: dispatches `JT2` on `v1Word0` and appends `V1State.InnerState.encode v` into
`ab 0 + 0x590`, joining `B186` with `V1StatePBOwn` intact. -/
theorem b210_encode_v1_inner_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp) (dqJt : Dfrac)
    (v : V1State.InnerState) (v1Word0 : BitVec 64) (hw : V1InnerWord0 v v1Word0)
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode v).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode v) ∗
       V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some v⟩ ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 210
      [.i64 v1Word0, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some v⟩ ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  have hjt_len : spqrSendCoinsJtAtom.bytes.length = 64 := by decide
  have hadd8 : ab 0 + 0x12e0#64 + 8#64 = ab 0 + 0x12e8#64 := by bv_omega
  cases v with
  | keysUnsampled c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000000#64, 0#64, 0x0#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_keysUnsampled pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000000#64 ∗
        ChunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0x40#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.keysUnsampled c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | keysSampled c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000001#64, 1#64, 0x1ef#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_keysSampled pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000001#64 ∗
        ChunkedKeysSampledPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0xa8#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.keysSampled c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | headerSent c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000002#64, 2#64, 0x156#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_headerSent pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000002#64 ∗
        ChunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0xb8#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.headerSent c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | ct1Received c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000003#64, 3#64, 0x1b3#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_ct1Received pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000003#64 ∗
        ChunkedCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0xa8#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.ct1Received c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | ekSentCt1Received c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000004#64, 4#64, 0x120#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_ekSentCt1Received pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000004#64 ∗
        ChunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0x98#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.ekSentCt1Received c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | noHeaderReceived c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000005#64, 5#64, 0x20b#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_noHeaderReceived pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000005#64 ∗
        ChunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0x68#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.noHeaderReceived c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | headerReceived c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000006#64, 6#64, 0x21b#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_headerReceived pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000006#64 ∗
        ChunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0x80#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.headerReceived c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | ct1Sampled c =>
    dsimp only [V1StatePBOwn] at hk ⊢
    have hidx : (if ConditionHolds CondCode.CC (AtomSep.subPState (v1Word0 ^^^ 0x8000000000000000#64) 0xb#64) = true
        then v1Word0 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) = 7#64 := by
      dsimp only [V1InnerWord0] at hw
      cases huc : c.uc with
      | none => rw [huc] at hw; rw [hw]; decide
      | some _ => rw [huc] at hw; obtain ⟨cap0, hcap0, hw_eq⟩ := hw; rw [hw_eq, cc_xor_msb_false cap0 hcap0]; simp
    ir_enter
    simp only [hidx]
    rw [cliSpqrSendCallees_symAddr_62, BitVec.add_assoc]
    ir_step_slice; ir_steps; ir_switch 0x1ce#64
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_ct1Sampled pl m F K B abortPre callocStack ab retQ c v1Word0 hw bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _
        (VDec.IR.IRReaches.conseq (by sep_perm) hk))
  | ekReceivedCt1Sampled c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000008#64, 8#64, 0x246#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_ekReceivedCt1Sampled pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000008#64 ∗
        ChunkedEkReceivedCt1SampledPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0xc0#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.ekReceivedCt1Sampled c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | ct1Acknowledged c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x8000000000000009#64, 9#64, 0x13b#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_ct1Acknowledged pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000009#64 ∗
        ChunkedCt1AcknowledgedPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0xb0#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.ct1Acknowledged c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk
  | ct2Sampled c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    step_b210_switch 0x800000000000000a#64, 10#64, 0x236#64
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_ct2Sampled pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x800000000000000a#64 ∗
        ChunkedCt2SampledPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0x78#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.ct2Sampled c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode3
