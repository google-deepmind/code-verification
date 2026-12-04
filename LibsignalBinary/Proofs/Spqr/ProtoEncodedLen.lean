/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.High.Fuse
import GeneratedLean.VDec.SpqrV1StateEncLenDecomp

/-!
# Top-Level `prost::Message::encoded_len` Proofs (`LibsignalBinary.Proofs.Spqr.ProtoEncodedLen`)

Proves `0-sorry` `AbiCallOk` (`prostEncodedLenSpec`) for `V1State::encoded_len` (`stackNeed = 80`)
in `GeneratedLean.SpqrAtoms` (`LibsignalBinary`) via `ProofLib.VDec`
(`GeneratedLean.VDec.SpqrV1StateEncLenDecomp`), and re-exports the remaining 15
`Message::encoded_len` contracts from `ProtoEncodedLenLeaf`, `ProtoEncodedLenTop`, and
`ProtoEncodedLenV1Base`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodedLen

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails addPState subPState ptsTo
  ptsToU64 Reaches pers_dup pure_sepConj_intro_left sepConj_elim_left sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_sepConj_left)
open Carbon.ObjLink (AtomId LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded TargetRef)
open VDec.IR (IRFn IRReaches IRCallSpec CalleeEnv wpOps_call1 wpOps_load8_u32_byte wpSwitch
  sepPure_intro)
open VDec.Lift (calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi_atom calleeEntryOk_data
  abiCallSpec abiCallPost irFnOk_abi1 irReaches_noAllocas liftFnAtom_abi_sound_withMaxCalleeStack)
open VDec.High (fuse_add_EQ fuse_add_NE fuse_add_CS fuse_add_CC fuse_sub_CC fuse_sub_HI fuse_sub_LS)
open GeneratedLean.VDec.SpqrV1StateEncLenDecomp (spqrV1StateEncLenMachCFG spqrV1StateEncLenHints
  spqrV1StateEncLenIR spqrV1StateEncLen_decompiled spqrV1StateEncLen_all64)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeOptMessage)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn
  OptUnchunkedHeaderSentPBOwn UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  OptUnchunkedHeaderReceivedPBOwn UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn UnchunkedCt2SentPBOwn
  OptUnchunkedCt2SentPBOwn ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodePlacement ProtoEncodedLenCodeCtx
  encLenV1StateAtom encLenV1StateJtAtom encLenV1StateOffs veneer_none_of_all roData_ptsTo_full
  encodeMessage_length encodeOptMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (hw_clz_lsr6_eq_varintLen msg_wrap_eq
  ofNat_add_comm_eq enc_len_poly_encoder_ok enc_len_poly_decoder_ok enc_len_uc_keys_unsampled_ok
  enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok enc_len_uc_header_recv_ok
  enc_len_uc_header_sent_ok enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok
  enc_len_uc_ct1_sent_ek_recv_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (SepElim peek_byteVec peek_polyEncoder
  peek_polyDecoder)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base (enc_len_ch_header_sent_ok
  enc_len_ch_ct1_sampled_ok)

public section
export LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  enc_len_poly_encoder_ok enc_len_poly_decoder_ok enc_len_uc_keys_unsampled_ok enc_len_uc_no_header_recv_ok)
export LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  enc_len_uc_ct2_sent_ok enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok)
export LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok enc_len_uc_ct1_sent_ek_recv_ok)
export LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (enc_len_epoch_ok enc_len_chain_ok)
export LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base (enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok)
end

/-! ## 1. VDec Callee Environment, Arithmetic, & IR Stepping Helpers -/

private theorem abiCallOk_with_roData {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : ObjDataAtom} {spec : AbiSpec}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hok : AbiCallOk onExit addr ctx { spec with
      pre := fun rb => spec.pre rb ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes })
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    AbiCallOk onExit addr ctx spec := fun rb cap hsp hcap => by
  refine Reaches.mono_pre ?_ (hok rb cap hsp hcap)
  have hdup := Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  dsimp only; exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

private def encLenSpec {α : Type} (own : BitVec 64 → α → SepProp) (len : α → Nat) (stack : Nat) :
    IRCallSpec → Prop :=
  fun s => ∃ p v, s = abiCallSpec 1 1 (prostEncodedLenSpec p (own p v) (len v) stack)

private def v1EncLenCallees (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) : CalleeEnv :=
  calleeEnvOfList pl spqrV1StateEncLenMachCFG.symSigs [
    encLenSpec (UnchunkedCt1SentEkReceivedPBOwn block · dq) V1State.Unchunked.Ct1SentEkReceived.encodedLen 16,
    encLenSpec (UnchunkedCt2SentPBOwn block · dq) V1State.Unchunked.Ct2Sent.encodedLen 16,
    encLenSpec (UnchunkedKeysUnsampledPBOwn block · dq) V1State.Unchunked.KeysUnsampled.encodedLen 16,
    encLenSpec (PolynomialEncoderPBOwn block · dq) PolynomialEncoder.encodedLen 16,
    encLenSpec (UnchunkedHeaderReceivedPBOwn block · dq) V1State.Unchunked.HeaderReceived.encodedLen 16,
    encLenSpec (ChunkedCt1SampledPBOwn block · dq) V1State.Chunked.Ct1Sampled.encodedLen 48,
    encLenSpec (UnchunkedCt1SentPBOwn block · dq) V1State.Unchunked.Ct1Sent.encodedLen 16,
    encLenSpec (UnchunkedHeaderSentPBOwn block · dq) V1State.Unchunked.HeaderSent.encodedLen 16,
    encLenSpec (PolynomialDecoderPBOwn block · dq) PolynomialDecoder.encodedLen 16,
    encLenSpec (ChunkedHeaderSentPBOwn block · dq) V1State.Chunked.HeaderSent.encodedLen 48,
    encLenSpec (UnchunkedEkSentCt1ReceivedPBOwn block · dq) V1State.Unchunked.EkSentCt1Received.encodedLen 16,
    encLenSpec (UnchunkedNoHeaderReceivedPBOwn block · dq) V1State.Unchunked.NoHeaderReceived.encodedLen 16,
    fun _ => False]

private theorem v1_callee_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {α : Type} {calleeId : AtomId} {own : BitVec 64 → α → SepProp}
    {len : α → Nat} {stack : Nat} {i : VDec.IR.SymId} (hpl : ProtoEncodePlacement pl)
    (hok : ∀ p v, AbiCallOk onExit (pl.atomAddr calleeId) ctx (prostEncodedLenSpec p (own p v) (len v) stack))
    (hget : spqrV1StateEncLenMachCFG.symSigs[i]? = some (TargetRef.atom calleeId 0, 1, 1) := by rfl)
    (hst : stack ≤ 48 := by decide)
    (hmem : encLenV1StateAtom.relocs.all
      (fun r => !(r.target == TargetRef.atom calleeId 0) || encLenV1StateOffs.contains r.offset) = true := by decide) :
    VDec.Lift.CalleeEntryOk onExit encLenV1StateAtom pl ctx 48 spqrV1StateEncLenMachCFG.symSigs i
      (encLenSpec own len stack) :=
  calleeEntryOk_abi_atom (hnotSret := rfl) hget (fun _ hr _ ht => by
    have hall := List.all_eq_true.mp hmem _ hr
    simp only [ht, beq_self_eq_true, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hall
    exact veneer_none_of_all hpl.ven_enc_len_v1 hall)
    fun _ ⟨p, v, hs⟩ => ⟨_, hs, {}, hst, hok p v⟩

private theorem v1_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    VDec.Lift.CalleeAbiEnv onExit encLenV1StateAtom pl ctx 48
      spqrV1StateEncLenMachCFG.symSigs (v1EncLenCallees pl block dq) := by
  refine calleeAbiEnv_ofList fun i P h => ?_
  match i with
  | 0 => cases h; exact v1_callee_ok hpl (enc_len_uc_ct1_sent_ek_recv_ok block · dq · hctx)
  | 1 => cases h; exact v1_callee_ok hpl (enc_len_uc_ct2_sent_ok block · dq · hctx)
  | 2 => cases h; exact v1_callee_ok hpl (enc_len_uc_keys_unsampled_ok block · dq · hctx)
  | 3 => cases h; exact v1_callee_ok hpl (enc_len_poly_encoder_ok block · dq · hctx)
  | 4 => cases h; exact v1_callee_ok hpl (enc_len_uc_header_recv_ok block · dq · hctx)
  | 5 => cases h; exact v1_callee_ok hpl (enc_len_ch_ct1_sampled_ok block · dq · hpl hctx)
  | 6 => cases h; exact v1_callee_ok hpl (enc_len_uc_ct1_sent_ok block · dq · hctx)
  | 7 => cases h; exact v1_callee_ok hpl (enc_len_uc_header_sent_ok block · dq · hctx)
  | 8 => cases h; exact v1_callee_ok hpl (enc_len_poly_decoder_ok block · dq · hctx)
  | 9 => cases h; exact v1_callee_ok hpl (enc_len_ch_header_sent_ok block · dq · hpl hctx)
  | 10 => cases h; exact v1_callee_ok hpl (enc_len_uc_ek_sent_ct1_recv_ok block · dq · hctx)
  | 11 => cases h; exact v1_callee_ok hpl (enc_len_uc_no_header_recv_ok block · dq · hctx)
  | 12 => cases h; exact calleeEntryOk_data
  | _ + 13 => cases h

private theorem hw_varint_vdec (n : Nat) :
    (((BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) := hw_clz_lsr6_eq_varintLen (BitVec.ofNat 64 n)
private theorem hi_msg_wrap {n : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    ConditionHolds .HI (subPState (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64)
      (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)))) = true := by
  rw [fuse_sub_HI, msg_wrap_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2; exact decide_eq_true (by omega)
private theorem ls_msg_wrap {n : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    ConditionHolds .LS (subPState (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64)
      (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)))) = false := by
  rw [fuse_sub_LS, msg_wrap_eq]; simp only [BitVec.le_def, BitVec.toNat_ofNat]
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2; exact decide_eq_false (by omega)
private theorem ofNat_add_ne_zero {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 2) :
    BitVec.ofNat 64 cap + BitVec.ofNat 64 k ≠ 0#64 := fun h => by
  have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
private theorem eq_cap_add1 {cap : Nat} (hcap : cap < 2 ^ 63) :
    ConditionHolds .EQ (addPState (BitVec.ofNat 64 cap) 1#64) = false := by
  rw [fuse_add_EQ, beq_eq_false_iff_ne]; exact ofNat_add_ne_zero hcap ⟨by decide, by decide⟩
private theorem ne_cap_add1 {cap : Nat} (hcap : cap < 2 ^ 63) :
    ConditionHolds .NE (addPState (BitVec.ofNat 64 cap) 1#64) = true := by
  rw [fuse_add_NE, bne_iff_ne]; exact ofNat_add_ne_zero hcap ⟨by decide, by decide⟩
private theorem ne_cap_add2 {cap : Nat} (hcap : cap < 2 ^ 63) :
    ConditionHolds .NE (addPState (BitVec.ofNat 64 cap) 2#64) = true := by
  rw [fuse_add_NE, bne_iff_ne]; exact ofNat_add_ne_zero hcap ⟨by decide, by decide⟩
private theorem cc_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    ConditionHolds .CC (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true := by
  rw [fuse_add_CC]; simp only [BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
private theorem cs_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    ConditionHolds .CS (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_add_CS]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
private theorem cc_xor_sign_11_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    ConditionHolds .CC (subPState (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) 0xb#64) = false := by
  rw [fuse_sub_CC, decide_eq_false_iff_not]; intro hlt
  have h63 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hcap]
  have h11 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat < 11 := by simpa [BitVec.lt_def] using hlt
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (i := 63) (by omega)).symm.trans h63)

private theorem pack_ex_pure {α : Type} {P : α → Prop} {Q : α → SepProp} {A : SepProp}
    (x : α) (hp : P x) (h : A ⊢ Q x) : A ⊢ ∃ₛ y, ⌜P y⌝ ∗ Q y :=
  Entails.trans (pure_sepConj_intro_left hp h) (sepExists_intro (fun y => ⌜P y⌝ ∗ Q y) x)

section IRHelpers
variable {fn : IRFn} {callees : CalleeEnv} {ab : Nat → BitVec 64}
  {post : List VDec.IR.Val → SepProp} {bid : Nat} {args : List VDec.IR.Val}

private theorem ir_sepElim : SepElim (IRReaches fn callees ab post bid args) :=
  ⟨IRReaches.conseq, IRReaches.exists_left, IRReaches.pure_left⟩
private theorem ir_pull_ex {α : Type} {Φ : α → SepProp} {R : SepProp}
    (hk : ∀ x, IRReaches fn callees ab post bid args (Φ x ∗ R)) :
    IRReaches fn callees ab post bid args ((∃ₛ x, Φ x) ∗ R) :=
  IRReaches.conseq (Entails.of_eq (sepExists_sepConj_left Φ R)) (IRReaches.exists_left hk)
private theorem ir_pull_pure {φ : Prop} {P R : SepProp}
    (hk : φ → IRReaches fn callees ab post bid args (P ∗ R)) :
    IRReaches fn callees ab post bid args ((⌜φ⌝ ∗ P) ∗ R) :=
  IRReaches.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (IRReaches.pure_left hk)
private theorem ir_pull_pure_mid {φ : Prop} {A B C : SepProp}
    (hk : φ → IRReaches fn callees ab post bid args (A ∗ B ∗ C)) :
    IRReaches fn callees ab post bid args (A ∗ (⌜φ⌝ ∗ B) ∗ C) :=
  IRReaches.conseq (by sep_perm) (IRReaches.pure_left fun h => IRReaches.conseq (by sep_perm) (hk h))
private theorem ir_pull_ex_mid {α : Type} {Φ : α → SepProp} {A C : SepProp}
    (hk : ∀ x, IRReaches fn callees ab post bid args (A ∗ Φ x ∗ C)) :
    IRReaches fn callees ab post bid args (A ∗ (∃ₛ x, Φ x) ∗ C) :=
  IRReaches.conseq (by sep_perm) (IRReaches.conseq (Entails.of_eq (sepExists_sepConj_left Φ (A ∗ C)))
    (IRReaches.exists_left fun x => IRReaches.conseq (by sep_perm) (hk x)))
private theorem ir_repack1 {P A B R : SepProp} (hperm : P ⊢ A ∗ R) (hrep : A ⊢ B)
    (hk : IRReaches fn callees ab post bid args (B ∗ R)) : IRReaches fn callees ab post bid args P :=
  IRReaches.conseq (Entails.trans hperm (sepConj_mono_left R hrep)) hk
private theorem ir_repack2 {P A A' B B' R : SepProp} (hperm : P ⊢ A ∗ B ∗ R) (hA : A ⊢ A') (hB : B ⊢ B')
    (hk : IRReaches fn callees ab post bid args (A' ∗ B' ∗ R)) : IRReaches fn callees ab post bid args P :=
  IRReaches.conseq (Entails.trans hperm (Entails.trans (sepConj_mono_left _ hA)
    (sepConj_mono_right _ (sepConj_mono_left _ hB)))) hk

private theorem ir_peek_optAuth {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp} (p : BitVec 64)
    (dq : Dfrac) (opt : Option ProtoAuthenticator) (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), ConditionHolds .NE (addPState w 2#64) = true →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      IRReaches fn callees ab post bid args (ptsToU64 p dq w ∗ rest ∗ Frame)) :
    IRReaches fn callees ab post bid args P := by
  refine IRReaches.conseq hperm ?_; dsimp only [OptProtoAuthenticatorOwn]; cases opt with
  | none =>
    refine ir_pull_ex fun tail => ir_pull_pure fun hp => IRReaches.conseq (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide) (pack_ex_pure tail hp Entails.rfl))
  | some a =>
    dsimp only [ProtoAuthenticatorOwn]; refine ir_pull_pure fun hp => ?_
    refine peek_byteVec ir_sepElim p dq a.rootKey (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
    let rest : SepProp := vrest ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey
    refine IRReaches.conseq (by dsimp only [rest]; sep_perm) (hk (BitVec.ofNat 64 cap) rest (ne_cap_add2 hcap) ?_)
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, rest]
    exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep))
end IRHelpers

private theorem ir_call1 {pl : LinkPlacement} {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {ab : Nat → BitVec 64} {sym argIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P Own R : SepProp} {ptr : BitVec 64} {n stack : Nat} {k : List VDec.IR.Val → SepProp → Prop}
    (hsym : (v1EncLenCallees pl block dq).hasCall sym (abiCallSpec 1 1 (prostEncodedLenSpec ptr Own n stack)))
    (harg : VDec.IR.envGet env argIdx = .i64 ptr) (hfit : n < 2 ^ 63) (hP : P ⊢ Own ∗ R)
    (hk : VDec.IR.wpOps (v1EncLenCallees pl block dq) ab rest (.i64 (BitVec.ofNat 64 n) :: env) (Own ∗ R) k) :
    VDec.IR.wpOps (v1EncLenCallees pl block dq) ab (.call sym [argIdx] 1 :: rest) env P k :=
  wpOps_call1 (spec := abiCallSpec 1 1 (prostEncodedLenSpec ptr Own n stack)) (R := R) hsym
    (by ir_abi_simp; rw [harg]; dsimp only [prostEncodedLenSpec]
        exact Entails.trans hP (sepConj_mono_left R (sepPure_intro ⟨rfl, hfit⟩ Entails.rfl)))
    fun rv => by ir_abi_simp; dsimp only [prostEncodedLenSpec]; ir_pure_left hrv; subst hrv; exact hk

/-! ## 2. Shared VDec Dispatch, Epilogue, & Arm Combinators -/

private def v1SwitchTgt : Nat → Nat
  | 0 => 3 | 1 => 24 | 2 => 15 | 3 => 16 | 4 => 5 | 5 => 29 | 6 => 31 | 7 => 21 | 8 => 38 | 9 => 10 | _ => 36

private theorem symAddr_jt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    (v1EncLenCallees pl block dq).symAddr 12 = pl.atomAddr encLenV1StateJtAtom.id := by
  simp only [v1EncLenCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrV1StateEncLenMachCFG,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Carbon.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
  rfl

private theorem ir_v1_sw_step {onJ : Nat → List VDec.IR.Val → SepProp → Prop} {env : List VDec.IR.Val}
    {v k : BitVec 64} {P : SepProp} {tgt : Nat} {args : List Nat} {rest : List (BitVec 64 × Nat × List Nat)}
    (hne : v ≠ k) (hrest : wpSwitch onJ env v P rest) : wpSwitch onJ env v P ((k, tgt, args) :: rest) :=
  ⟨fun h => False.elim (hne h), fun _ => hrest⟩
private theorem ir_v1_sw_hit {onJ : Nat → List VDec.IR.Val → SepProp → Prop} {env : List VDec.IR.Val}
    {v k : BitVec 64} {P : SepProp} {tgt : Nat} {args : List Nat} {a : List VDec.IR.Val}
    {rest : List (BitVec 64 × Nat × List Nat)}
    (heq : v = k) (hargs : VDec.IR.envGetList env args = a) (h : onJ tgt a P) :
    wpSwitch onJ env v P ((k, tgt, args) :: rest) := ⟨fun _ => hargs ▸ h, fun hne => False.elim (hne heq)⟩

private theorem v1_jt_byte_val (idx : Nat) (h : idx < encLenV1StateJtAtom.bytes.length) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 encLenV1StateJtAtom.bytes[idx]) =
      ([0#64, 124#64, 73#64, 76#64, 5#64, 158#64, 163#64, 110#64, 202#64, 39#64, 197#64].getD idx 0#64) := by
  have h11 : idx < 11 := by
    have : encLenV1StateJtAtom.bytes.length = 11 := by decide
    omega
  have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

section V1Blocks
variable {pl : LinkPlacement} {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : Nat → BitVec 64}

private theorem ir_v1_dispatch {post : List VDec.IR.Val → SepProp} {selfPtr w0 : BitVec 64} {R : SepProp} (idx : Nat)
    (hk : IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab post (v1SwitchTgt idx) [.i64 selfPtr]
      (ptsToU64 selfPtr dq w0 ∗ R))
    (hidx_lt : idx < 11 := by decide)
    (hne : ConditionHolds .NE (addPState w0 2#64) = true := by decide)
    (hidx : (if ConditionHolds .CC (subPState (w0 ^^^ 0x8000000000000000#64) 0xb#64) = true
             then w0 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 0x7#32) = BitVec.ofNat 64 idx := by decide) :
    IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab post 0 [.i64 selfPtr]
      ((ptsToU64 selfPtr dq w0 ∗ R) ∗
        ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes) := by
  have hlt_bs : idx < encLenV1StateJtAtom.bytes.length := by
    have : encLenV1StateJtAtom.bytes.length = 11 := by decide
    omega
  ir_enter
  refine VDec.IR.wpOps_load64_dq_at (addr := selfPtr) (dq := dq) (v := w0)
    (R := R ∗ ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes) rfl (by sep_perm) ?_
  ir_steps; rw [hne]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
  ir_enter; rw [hidx, symAddr_jt pl block dq]
  refine wpOps_load8_u32_byte (base := pl.atomAddr encLenV1StateJtAtom.id) (dq := .discarded)
    (fullBs := encLenV1StateJtAtom.bytes) (off := idx) (R := ptsToU64 selfPtr dq w0 ∗ R) (by sep_perm) rfl hlt_bs ?_
  ir_steps
  refine VDec.IR.wpSwitch_map (P1 := ptsToU64 selfPtr dq w0 ∗ R)
    (P2 := ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes ∗ ptsToU64 selfPtr dq w0 ∗ R)
    (fun _ _ h => IRReaches.conseq
      (by sep_perm : _ ⊢ (ptsToU64 selfPtr dq w0 ∗ R) ∗ ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes)
      (IRReaches.conseq (sepConj_elim_left _ _) h)) ?_
  rw [v1_jt_byte_val idx hlt_bs]
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [v1SwitchTgt] at hk; repeat first | exact ir_v1_sw_hit rfl rfl hk | refine ir_v1_sw_step (by decide) ?_

private theorem ir_v1_blk82 {selfPtr : BitVec 64} {pb : V1State} {P : SepProp}
    {v1Post : List VDec.IR.Val → SepProp} {innerLen : Nat}
    (hpost : ∀ rv, v1Post rv = abiCallPost (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb) (V1State.encodedLen pb) 80) [.i64 selfPtr] 1 rv)
    (henc : V1State.encodedLen pb = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen)
    (hfit : V1State.encodedLen pb < 2 ^ 63) (hpack : P ⊢ V1StatePBOwn block selfPtr dq pb) :
    IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab v1Post 82 [.i64 (BitVec.ofNat 64 innerLen)] P := by
  ir_enter; rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
  rw [msg_wrap_eq, ← henc]; ir_enter; rw [hpost]; ir_abi_simp; exact sepPure_intro rfl hpack

private theorem ir_v1_blk22 {selfPtr : BitVec 64} {pb : V1State} {P : SepProp}
    {v1Post : List VDec.IR.Val → SepProp} {innerLen : Nat}
    (hpost : ∀ rv, v1Post rv = abiCallPost (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb) (V1State.encodedLen pb) 80) [.i64 selfPtr] 1 rv)
    (henc : V1State.encodedLen pb = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen)
    (hfit : V1State.encodedLen pb < 2 ^ 63) (hpack : P ⊢ V1StatePBOwn block selfPtr dq pb) :
    IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab v1Post 22 [.i64 (BitVec.ofNat 64 innerLen)] P := by
  ir_enter; rw [hw_varint_vdec, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
  rw [msg_wrap_eq, ← henc]; ir_enter; rw [hpost]; ir_abi_simp; exact sepPure_intro rfl hpack
end V1Blocks

set_option hygiene false in
local macro "ir_v1_2field_setup" tagIdx:num "," tagWord:term "," tailOff:term ","
    innerCtor:ident "," outerTag:term "," bAdd:num "," isCsAdd:ident ","
    ChOwn:ident "," ChEncRaw:ident "," F1Own:ident "," F2Own:ident ","
    ucEncRaw:ident "," f2EncRaw:ident "," f2Tag:term ","
    off1:term "," off2:term "," relOff:term "," totOff:term : tactic => `(tactic| (
  rcases v with ⟨uc, f2⟩
  let f1Len := (encodeOptMessage $ucEncRaw 1#32 uc).length
  let f2Len := (encodeOptMessage $f2EncRaw $f2Tag f2).length
  have henc_eq : V1State.encodedLen ⟨some ($innerCtor ⟨uc, f2⟩)⟩ =
      1 + varintLen (BitVec.ofNat 64 (f1Len + f2Len)) + (f1Len + f2Len) := by
    unfold V1State.encodedLen V1State.encodeRaw V1State.InnerState.encode
    rw [encodeMessage_length $ChEncRaw $outerTag ⟨uc, f2⟩ ⟨by decide, by decide⟩]; unfold $ChEncRaw; simp only [List.length_append]; rfl
  have hb_in := (varintLen_bounds (BitVec.ofNat 64 (f1Len + f2Len))).1
  have hptr2 : (selfPtr + 8#64) + $relOff = selfPtr + $totOff := by rw [BitVec.add_assoc]; rfl
  dsimp only [V1StatePBOwn]
  refine ir_pull_ex fun tail => ir_pull_pure fun hp => ir_v1_dispatch $tagIdx ?_
  dsimp only [v1SwitchTgt, $ChOwn:ident]; refine ir_pull_pure_mid fun hch_sz => ?_; rw [hptr2]
  let restTail : SepProp := ptsToU64 selfPtr dq $tagWord ∗ ptsTo (selfPtr + $tailOff) dq tail
  let P0 : SepProp := $F1Own block (selfPtr + $off1) dq uc ∗ $F2Own block (selfPtr + $off2) dq f2 ∗ restTail
  have hpack : P0 ⊢ V1StatePBOwn block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩ := by
    dsimp only [P0, restTail, V1StatePBOwn, $ChOwn:ident]; refine pack_ex_pure tail hp ?_; rw [hptr2]
    exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 selfPtr dq $tagWord ∗ ($F1Own block (selfPtr + $off1) dq uc ∗ $F2Own block (selfPtr + $off2) dq f2) ∗ ptsTo (selfPtr + $tailOff) dq tail)
      (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hch_sz (by sep_perm))))
  have hAdd : IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab v1Post $bAdd
      [.i64 (BitVec.ofNat 64 f2Len), .i64 (BitVec.ofNat 64 f1Len)] P0 := by
    ir_enter; rw [$isCsAdd (by omega)]
    first
      | (refine ⟨fun _ => ?_, Bool.noConfusion⟩; rw [ofNat_add_comm_eq]; exact ir_v1_blk82 hpost henc_eq hfit hpack)
      | (refine ⟨Bool.noConfusion, fun _ => ?_⟩; rw [ofNat_add_comm_eq]; exact ir_v1_blk82 hpost henc_eq hfit hpack)))

set_option hygiene false in
local macro "ir_call_wrap" ptr:term "," val:term "," hpre:term "," wrapThm:ident "," hlen:ident : tactic => `(tactic| (
  ir_enter; refine ir_call1 ⟨$ptr, $val, rfl⟩ rfl (by omega) $hpre ?_; ir_steps
  rw [hw_varint_vdec, $wrapThm (by omega)]
  first | refine ⟨fun _ => ?_, Bool.noConfusion⟩ | refine ⟨Bool.noConfusion, fun _ => ?_⟩
  rw [msg_wrap_eq, ← $hlen]))

set_option hygiene false in
local macro "ir_v1_std_f2" cond:ident "," cval:ident "," capThm:ident ","
    f2TotOff:term "," OptF2Own:ident "," peekF2:ident ","
    rwNone:tactic "," onNone:term "," onSome:term : tactic => `(tactic| (
  cases f2 with
  | none =>
    have hf2_0 : f2Len = 0 := rfl; dsimp only [$OptF2Own:ident]
    refine ir_pull_ex_mid fun tail_f2 => ir_pull_pure_mid fun hf2_p => ?_
    ir_enter; ir_steps; rw [show ConditionHolds .$cond (addPState vecNoneNicheWord 1#64) = $cval by decide]
    first | refine ⟨fun _ => ?_, Bool.noConfusion⟩ | refine ⟨Bool.noConfusion, fun _ => ?_⟩
    ir_enter; $rwNone; exact $onNone
  | some p2 =>
    dsimp only [$OptF2Own:ident]
    refine $peekF2 ir_sepElim (selfPtr + $f2TotOff) dq p2 (by sep_frame; exact Entails.rfl) fun cap2 rest2 hcap2 hrep2 => ?_
    ir_enter; ir_steps; rw [$capThm hcap2]
    first | refine ⟨fun _ => ?_, Bool.noConfusion⟩ | refine ⟨Bool.noConfusion, fun _ => ?_⟩
    exact $onSome))

set_option hygiene false in
local macro "ir_v1_std_2field" tagIdx:num "," tagWord:term "," tailOff:term ","
    innerCtor:ident "," outerTag:term "," bCall2:num "," bAdd:num ","
    ChOwn:ident "," ChEncRaw:ident "," OptUcOwn:ident "," UcOwn:ident "," ucVec:ident ","
    ucEncRaw:ident "," ucEncLen:ident "," f2RelOff:term "," f2TotOff:term ","
    OptF2Own:ident "," F2Own:ident "," F2Ty:ident "," peekF2:ident ","
    f2EncRaw:ident "," f2EncLen:ident "," f2Tag:term : tactic => `(tactic| {
  ir_v1_2field_setup $tagIdx, $tagWord, $tailOff, $innerCtor, $outerTag, $bAdd, cc_add_ofNat,
    $ChOwn, $ChEncRaw, $OptUcOwn, $OptF2Own, $ucEncRaw, $f2EncRaw, $f2Tag, 8#64, $f2TotOff, $f2RelOff, $f2TotOff
  have hCall2 : ∀ (p2 : $F2Ty), f2 = some p2 →
      IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab v1Post $bCall2
        [.i64 (selfPtr + $f2TotOff), .i64 (BitVec.ofNat 64 f1Len)]
        ($F2Own block (selfPtr + $f2TotOff) dq p2 ∗ $OptUcOwn block (selfPtr + 8#64) dq uc ∗ restTail) := by
    intro p2 hf2
    have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 ($f2EncLen p2)) + $f2EncLen p2 := by
      dsimp only [f2Len]; rw [hf2, encodeOptMessage_length $f2EncRaw $f2Tag (some p2) ⟨by decide, by decide⟩]; rfl
    have hb_p2 := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1
    ir_call_wrap (selfPtr + $f2TotOff), p2, Entails.rfl, hi_msg_wrap, hf2_eq
    exact IRReaches.conseq (by dsimp only [P0]; rw [hf2]; dsimp only [$OptF2Own:ident]; sep_perm) hAdd
  refine IRReaches.conseq (P' := P0) (by dsimp only [P0, restTail]; sep_perm) ?_; dsimp only [P0]
  cases uc with
  | none =>
    have hf1_0 : f1Len = 0 := rfl; dsimp only [$OptUcOwn:ident]
    refine ir_pull_ex fun tail_uc => ir_pull_pure fun huc_p => ?_
    ir_enter; ir_steps; rw [show ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true by decide]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    have hpack_uc : (ptsToU64 (selfPtr + 8#64) dq vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq tail_uc) ⊢ $OptUcOwn block (selfPtr + 8#64) dq none :=
      pack_ex_pure tail_uc huc_p Entails.rfl
    refine IRReaches.conseq (P' := (ptsToU64 (selfPtr + 8#64) dq vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq tail_uc) ∗ $OptF2Own block (selfPtr + $f2TotOff) dq f2 ∗ restTail) (by sep_perm) ?_
    ir_v1_std_f2 NE, false, ne_cap_add1, $f2TotOff, $OptF2Own, $peekF2,
      (rw [show ([VDec.IR.Val.i64 0#64, .i64 0#64] : List VDec.IR.Val) = [.i64 (BitVec.ofNat 64 f2Len), .i64 (BitVec.ofNat 64 f1Len)] by rw [hf1_0, hf2_0]]),
      (ir_repack2 (B' := $OptF2Own block (selfPtr + $f2TotOff) dq none) (by sep_perm) hpack_uc (pack_ex_pure tail_f2 hf2_p Entails.rfl) hAdd),
      (by rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f1Len by rw [hf1_0]]; exact ir_repack2 (by sep_perm) hrep2 hpack_uc (hCall2 p2 rfl))
  | some u =>
    have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
      dsimp only [f1Len]; rw [encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
    have hb_u := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1
    dsimp only [$OptUcOwn:ident, $UcOwn:ident]; refine ir_pull_pure fun huc_sz => ?_
    refine peek_byteVec ir_sepElim (selfPtr + 8#64) dq u.$ucVec (by sep_frame; exact Entails.rfl) fun cap1 rest1 hcap1 hrep1 => ?_
    ir_enter; ir_steps; rw [eq_cap_add1 hcap1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    ir_call_wrap (selfPtr + 8#64), u,
      (by dsimp only [$UcOwn:ident]
          exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 8#64) dq (BitVec.ofNat 64 cap1) ∗ rest1) ∗ _)
            (Entails.trans (sepConj_mono_left _ hrep1) (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl))))),
      ls_msg_wrap, hf1_eq
    ir_v1_std_f2 EQ, true, eq_cap_add1, $f2TotOff, $OptF2Own, $peekF2,
      (rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f2Len by rw [hf2_0]]),
      (ir_repack1 (B := $OptF2Own block (selfPtr + $f2TotOff) dq none) (by sep_perm) (pack_ex_pure tail_f2 hf2_p Entails.rfl)
        (IRReaches.conseq (by dsimp only [P0, $OptUcOwn:ident]; sep_perm) hAdd)),
      (ir_repack1 (by sep_perm) hrep2 (IRReaches.conseq (by dsimp only [$OptUcOwn:ident]; sep_perm) (hCall2 p2 rfl))) })

set_option hygiene false in
local macro "ir_v1_reord_2field" tagIdx:num "," tagWord:term "," tailOff:term ","
    innerCtor:ident "," outerTag:term "," bCheck2:num "," bAdd:num "," isCsAdd:ident ","
    ChOwn:ident "," ChEncRaw:ident "," OptUcOwn:ident "," UcOwn:ident "," ucEncRaw:ident ","
    ucEncLen:ident "," ucRelOff:term "," ucTotOff:term "," backOff:term ","
    OptF2Own:ident "," peekF2:ident "," f2EncRaw:ident "," f2EncLen:ident : tactic => `(tactic| {
  ir_v1_2field_setup $tagIdx, $tagWord, $tailOff, $innerCtor, $outerTag, $bAdd, $isCsAdd,
    $ChOwn, $ChEncRaw, $OptUcOwn, $OptF2Own, $ucEncRaw, $f2EncRaw, 2#32, $ucTotOff, 8#64, $ucRelOff, $ucTotOff
  have hptr_back : (selfPtr + $ucTotOff) + $backOff = selfPtr + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hCheck2 : IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab v1Post $bCheck2
      [.i64 (selfPtr + $ucTotOff), .i64 (BitVec.ofNat 64 f1Len)] P0 := by
    refine IRReaches.conseq (by dsimp only [P0]; sep_perm : P0 ⊢ $OptF2Own block (selfPtr + 8#64) dq f2 ∗ $OptUcOwn block (selfPtr + $ucTotOff) dq uc ∗ restTail) ?_
    cases f2 with
    | none =>
      have hf2_0 : f2Len = 0 := rfl; dsimp only [$OptF2Own:ident]
      refine ir_pull_ex fun tail_f2 => ir_pull_pure fun hf2_p => ?_
      ir_enter; rw [hptr_back]; ir_steps; rw [show ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true by decide]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f2Len by rw [hf2_0]]
      exact ir_repack1 (B := $OptF2Own block (selfPtr + 8#64) dq none) (by sep_perm) (pack_ex_pure tail_f2 hf2_p Entails.rfl)
        (IRReaches.conseq (by dsimp only [P0]; sep_perm) hAdd)
    | some p2 =>
      have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 ($f2EncLen p2)) + $f2EncLen p2 := by
        dsimp only [f2Len]; rw [encodeOptMessage_length $f2EncRaw 2#32 (some p2) ⟨by decide, by decide⟩]; rfl
      have hb_p2 := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; dsimp only [$OptF2Own:ident]
      refine $peekF2 ir_sepElim (selfPtr + 8#64) dq p2 (by sep_frame; exact Entails.rfl) fun cap2 rest2 hcap2 hrep2 => ?_
      ir_enter; rw [hptr_back]; ir_steps; rw [eq_cap_add1 hcap2]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_call_wrap (selfPtr + 8#64), p2,
        (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 8#64) dq (BitVec.ofNat 64 cap2) ∗ rest2) ∗ _) (sepConj_mono_left _ hrep2)),
        hi_msg_wrap, hf2_eq
      exact IRReaches.conseq (by dsimp only [P0, $OptF2Own:ident]; sep_perm) hAdd
  refine IRReaches.conseq (P' := P0) (by dsimp only [P0, restTail]; sep_perm) ?_; dsimp only [P0]
  cases uc with
  | none =>
    have hf1_0 : f1Len = 0 := rfl; dsimp only [$OptUcOwn:ident]
    refine ir_pull_ex fun tail_uc => ir_pull_pure fun huc_p => ?_
    ir_enter; ir_steps; rw [show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    ir_enter; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f1Len by rw [hf1_0]]
    exact ir_repack1 (B := $OptUcOwn block (selfPtr + $ucTotOff) dq none) (by sep_perm) (pack_ex_pure tail_uc huc_p Entails.rfl) hCheck2
  | some u =>
    have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
      dsimp only [f1Len]; rw [encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
    have hb_u := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1
    dsimp only [$OptUcOwn:ident, $UcOwn:ident]; refine ir_pull_pure fun huc_sz => ?_
    refine ir_peek_optAuth (selfPtr + $ucTotOff) dq u.auth (by sep_frame; exact Entails.rfl) fun w rest_a hw hrep_a => ?_
    ir_enter; ir_steps; rw [hw]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    ir_call_wrap (selfPtr + $ucTotOff), u,
      (by dsimp only [$UcOwn:ident]
          exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + $ucTotOff) dq w ∗ rest_a) ∗ _)
            (Entails.trans (sepConj_mono_left _ hrep_a) (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl))))),
      ls_msg_wrap, hf1_eq
    exact IRReaches.conseq (by dsimp only [P0, $OptUcOwn:ident]; sep_perm) hCheck2 })

/-! ## 3. Top-Level `V1State::encoded_len` (`encLenV1StateAtom`, `stackNeed = 80`) -/

public theorem enc_len_v1_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (pb : V1State) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenV1StateAtom.id) ctx
      (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb)
        (V1State.encodedLen pb) 80) := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenV1StateAtom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded encLenV1StateJtAtom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  let baseSpec := prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb) (V1State.encodedLen pb) 80
  let jtSpec : AbiSpec := { baseSpec with pre := fun rb => baseSpec.pre rb ∗ ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes }
  refine abiCallOk_with_roData hro ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack encLenV1StateAtom spqrV1StateEncLenMachCFG
    spqrV1StateEncLenHints spqrV1StateEncLenIR (v1EncLenCallees pl block dq) jtSpec
    1 1 48 hcode spqrV1StateEncLen_decompiled spqrV1StateEncLen_all64 rfl rfl rfl rfl {}
    (v1_callees_ok block dq hpl hctx) (irFnOk_abi1 fun ab a0 => irReaches_noAllocas rfl ?_)
  refine IRReaches.conseq (P' := ⌜a0 = selfPtr ∧ V1State.encodedLen pb < 2 ^ 63⌝ ∗
    (V1StatePBOwn block selfPtr dq pb ∗ ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes))
    (by dsimp only [jtSpec, baseSpec, prostEncodedLenSpec]; sep_perm) (IRReaches.pure_left fun ⟨ha0, hfit⟩ => ?_)
  subst a0
  let v1Post0 : List VDec.IR.Val → SepProp := abiCallPost jtSpec [.i64 selfPtr] 1
  have hpost : ∀ rv, v1Post0 rv = abiCallPost baseSpec [.i64 selfPtr] 1 rv := fun _ => rfl
  change IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab v1Post0 0 [.i64 selfPtr] _
  generalize hv1p : v1Post0 = v1Post at hpost ⊢; clear hv1p v1Post0
  rcases pb with ⟨innerState⟩
  cases innerState with
  | none =>
    dsimp only [V1StatePBOwn]; refine ir_pull_ex fun tail => ir_pull_pure fun hp => ?_
    ir_enter; refine VDec.IR.wpOps_load64_dq_at (addr := selfPtr) (dq := dq) (v := nicheMinus2Word)
      (R := ptsTo (selfPtr + 8#64) dq tail ∗ ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes) rfl (by sep_perm) ?_
    ir_steps; rw [show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    ir_enter; rw [hpost]; ir_abi_simp; dsimp only [baseSpec, prostEncodedLenSpec, V1StatePBOwn]
    exact sepPure_intro rfl (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 selfPtr dq nicheMinus2Word ∗ ptsTo (selfPtr + 8#64) dq tail) ∗ _)
      (sepConj_elim_left _ _ |>.trans (pack_ex_pure tail hp Entails.rfl)))
  | some inner =>
    cases inner with
    | keysUnsampled v =>
      rcases v with ⟨uc⟩
      let innerLen := (encodeOptMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 uc).length
      have henc_eq : V1State.encodedLen ⟨some (.keysUnsampled ⟨uc⟩)⟩ = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen := by
        unfold V1State.encodedLen V1State.encodeRaw V1State.InnerState.encode
        exact encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 ⟨uc⟩ ⟨by decide, by decide⟩
      have hb_in := (varintLen_bounds (BitVec.ofNat 64 innerLen)).1
      dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn]
      refine ir_pull_ex fun tail => ir_pull_pure fun hp => ir_v1_dispatch 0 ?_; dsimp only [v1SwitchTgt]
      cases uc with
      | none =>
        have hin0 : innerLen = 0 := rfl; dsimp only [OptUnchunkedKeysUnsampledPBOwn]
        refine ir_pull_ex_mid fun tail_uc => ir_pull_pure_mid fun huc_p => ?_
        ir_enter; ir_steps; rw [show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
        refine ⟨Bool.noConfusion, fun _ => ?_⟩
        ir_enter; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 innerLen by rw [hin0]]
        refine ir_v1_blk82 hpost henc_eq hfit ?_
        dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]
        exact pack_ex_pure tail hp (Entails.trans (by sep_perm : _ ⊢ ptsToU64 selfPtr dq _ ∗ (ptsToU64 (selfPtr + 8#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 8#64 + 8#64) dq tail_uc) ∗ ptsTo (selfPtr + 0x40#64) dq tail)
          (sepConj_mono_right _ (sepConj_mono_left _ (pack_ex_pure tail_uc huc_p Entails.rfl))))
      | some u =>
        have hin_eq : innerLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) + V1State.Unchunked.KeysUnsampled.encodedLen u := by
          dsimp only [innerLen]; rw [encodeOptMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
        have hb_u := (varintLen_bounds (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))).1
        dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]; refine ir_pull_pure_mid fun huc_sz => ?_
        refine ir_peek_optAuth (selfPtr + 8#64) dq u.auth (by sep_frame; exact Entails.rfl) fun w rest_a hw hrep_a => ?_
        ir_enter; ir_steps; rw [hw]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        ir_call_wrap (selfPtr + 8#64), u,
          (by dsimp only [UnchunkedKeysUnsampledPBOwn]
              exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 8#64) dq w ∗ rest_a) ∗ _)
                (Entails.trans (sepConj_mono_left _ hrep_a) (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl))))),
          hi_msg_wrap, hin_eq
        exact ir_v1_blk82 hpost henc_eq hfit (by dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; exact pack_ex_pure tail hp (by sep_perm))
    | keysSampled v =>
      ir_v1_std_2field 1, 0x8000000000000001#64, 0xa8#64, V1State.InnerState.keysSampled, 2#32, 27, 67,
        ChunkedKeysSampledPBOwn, V1State.Chunked.KeysSampled.encodeRaw, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn, ek,
        V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen, 0x68#64, 0x70#64,
        OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, PolynomialEncoder, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32
    | headerSent v =>
      have henc_eq : V1State.encodedLen ⟨some (.headerSent v)⟩ = 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)) + V1State.Chunked.HeaderSent.encodedLen v := by
        unfold V1State.encodedLen V1State.encodeRaw V1State.InnerState.encode
        exact encodeMessage_length V1State.Chunked.HeaderSent.encodeRaw 3#32 v ⟨by decide, by decide⟩
      have hb_in := (varintLen_bounds (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v))).1
      dsimp only [V1StatePBOwn]
      refine ir_pull_ex fun tail => ir_pull_pure fun hp => ir_v1_dispatch 2 ?_; dsimp only [v1SwitchTgt]
      ir_enter; refine ir_call1 ⟨selfPtr + 8#64, v, rfl⟩ rfl (by omega) (by sep_perm) ?_; ir_steps
      exact ir_v1_blk22 hpost henc_eq hfit (by dsimp only [V1StatePBOwn]; exact pack_ex_pure tail hp (by sep_perm))
    | ct1Received v =>
      ir_v1_std_2field 3, 0x8000000000000003#64, 0xa8#64, V1State.InnerState.ct1Received, 4#32, 19, 63,
        ChunkedCt1ReceivedPBOwn, V1State.Chunked.Ct1Received.encodeRaw, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, dk,
        V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen, 0x68#64, 0x70#64,
        OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, PolynomialEncoder, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32
    | ekSentCt1Received v =>
      ir_v1_std_2field 4, 0x8000000000000004#64, 0x98#64, V1State.InnerState.ekSentCt1Received, 5#32, 8, 55,
        ChunkedEkSentCt1ReceivedPBOwn, V1State.Chunked.EkSentCt1Received.encodeRaw, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, dk,
        V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen, 0x68#64, 0x70#64,
        OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, PolynomialDecoder, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 3#32
    | noHeaderReceived v =>
      ir_v1_reord_2field 5, 0x8000000000000005#64, 0x68#64, V1State.InnerState.noHeaderReceived, 6#32, 46, 78, cc_add_ofNat,
        ChunkedNoHeaderReceivedPBOwn, V1State.Chunked.NoHeaderReceived.encodeRaw, OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn,
        V1State.Unchunked.NoHeaderReceived.encodeRaw, V1State.Unchunked.NoHeaderReceived.encodedLen, 0x28#64, 0x30#64, 0xffffffffffffffd8#64,
        OptPolyDecoderPBOwn, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen
    | headerReceived v =>
      ir_v1_std_2field 6, 0x8000000000000006#64, 0x80#64, V1State.InnerState.headerReceived, 7#32, 34, 71,
        ChunkedHeaderReceivedPBOwn, V1State.Chunked.HeaderReceived.encodeRaw, OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn, hdr,
        V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen, 0x50#64, 0x58#64,
        OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, PolynomialDecoder, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 2#32
    | ct1Sampled v =>
      have henc_eq : V1State.encodedLen ⟨some (.ct1Sampled v)⟩ = 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)) + V1State.Chunked.Ct1Sampled.encodedLen v := by
        unfold V1State.encodedLen V1State.encodeRaw V1State.InnerState.encode
        exact encodeMessage_length V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v ⟨by decide, by decide⟩
      have hb_in := (varintLen_bounds (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v))).1
      have h21 : IRReaches spqrV1StateEncLenIR (v1EncLenCallees pl block dq) ab v1Post 21 [.i64 selfPtr] (ChunkedCt1SampledPBOwn block selfPtr dq v) := by
        ir_enter; refine ir_call1 ⟨selfPtr, v, rfl⟩ rfl (by omega) (by sep_perm) ?_; ir_steps
        exact ir_v1_blk22 hpost henc_eq hfit (by dsimp only [V1StatePBOwn]; sep_perm)
      rcases v with ⟨uc, sendingCt1, receivingEk⟩
      dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]
      refine ir_pull_pure fun hch_sz => IRReaches.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) ?_
      cases uc with
      | none =>
        dsimp only [OptUnchunkedCt1SentPBOwn]; refine ir_pull_ex fun tail_uc => ir_pull_pure fun huc_p => ?_
        refine IRReaches.conseq (P' := (ptsToU64 selfPtr dq vecNoneNicheWord ∗ (ptsTo (selfPtr + 8#64) dq tail_uc ∗ OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq sendingCt1 ∗ OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq receivingEk)) ∗ ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes) (by sep_perm) (ir_v1_dispatch 7 ?_)
        dsimp only [v1SwitchTgt]
        exact ir_repack1 (B := OptUnchunkedCt1SentPBOwn block selfPtr dq none) (by sep_perm) (pack_ex_pure tail_uc huc_p Entails.rfl)
          (IRReaches.conseq (by dsimp only [ChunkedCt1SampledPBOwn]; exact pure_sepConj_intro_left hch_sz (by sep_perm)) h21)
      | some u =>
        dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]; refine ir_pull_pure fun huc_sz => ?_
        refine peek_byteVec ir_sepElim selfPtr dq u.hdr (by sep_frame; exact Entails.rfl) fun cap0 rest0 hcap0 hrep0 => ?_
        refine IRReaches.conseq (P' := (ptsToU64 selfPtr dq (BitVec.ofNat 64 cap0) ∗ (rest0 ∗ SpqrByteVecOwn block (selfPtr + 24#64) dq u.es ∗ SpqrByteVecOwn block (selfPtr + 48#64) dq u.ct1 ∗ OptProtoAuthenticatorOwn block (selfPtr + 72#64) dq u.auth ∗ ptsToU64 (selfPtr + 120#64) dq u.epoch ∗ OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq sendingCt1 ∗ OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq receivingEk)) ∗ ptsTo (pl.atomAddr encLenV1StateJtAtom.id) .discarded encLenV1StateJtAtom.bytes) (by sep_perm)
          (ir_v1_dispatch 7 ?_ (hne := ne_cap_add2 hcap0) (hidx := by rw [cc_xor_sign_11_false hcap0]; rfl))
        dsimp only [v1SwitchTgt]
        exact ir_repack1 (by sep_perm) hrep0 (IRReaches.conseq (by
          dsimp only [ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
          exact pure_sepConj_intro_left hch_sz (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl)))) h21)
    | ekReceivedCt1Sampled v =>
      ir_v1_std_2field 8, 0x8000000000000008#64, 0xc0#64, V1State.InnerState.ekReceivedCt1Sampled, 9#32, 41, 75,
        ChunkedEkReceivedCt1SampledPBOwn, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn, es,
        V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen, 0x80#64, 0x88#64,
        OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, PolynomialEncoder, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32
    | ct1Acknowledged v =>
      ir_v1_std_2field 9, 0x8000000000000009#64, 0xb0#64, V1State.InnerState.ct1Acknowledged, 10#32, 13, 59,
        ChunkedCt1AcknowledgedPBOwn, V1State.Chunked.Ct1Acknowledged.encodeRaw, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, hdr,
        V1State.Unchunked.Ct1Sent.encodeRaw, V1State.Unchunked.Ct1Sent.encodedLen, 0x80#64, 0x88#64,
        OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, PolynomialDecoder, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 2#32
    | ct2Sampled v =>
      ir_v1_reord_2field 10, 0x800000000000000a#64, 0x78#64, V1State.InnerState.ct2Sampled, 11#32, 50, 81, cs_add_ofNat,
        ChunkedCt2SampledPBOwn, V1State.Chunked.Ct2Sampled.encodeRaw, OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn,
        V1State.Unchunked.Ct2Sent.encodeRaw, V1State.Unchunked.Ct2Sent.encodedLen, 0x38#64, 0x40#64, 0xffffffffffffffc8#64,
        OptPolyEncoderPBOwn, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLen
