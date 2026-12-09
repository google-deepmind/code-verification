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
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import ProofLib.VDec.High.Fuse
import GeneratedLean.VDec.SpqrV1StateEncLenDecomp

/-!
# Top-Level `prost::Message::encoded_len` Proofs (`LibsignalBinary.Proofs.Spqr.ProtoEncodedLen`)

Proves `0-sorry` `AbiCallOk` (`prostEncodedLenSpec`) for `V1State::encoded_len` (`stackNeed = 80`)
in `GeneratedLean.SpqrAtoms` (`LibsignalBinary`) via `ProofLib.VDec.V2`
(`GeneratedLean.VDec.SpqrV1StateEncLenDecomp`), and re-exports the remaining 15
`Message::encoded_len` contracts from `ProtoEncodedLenLeaf`, `ProtoEncodedLenTop`, and
`ProtoEncodedLenV1Base`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodedLen

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails addPState subPState
  ptsTo ptsToU64 Reaches pers_dup pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_elim_left sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_elim sepExists_sepConj_left sepForall_intro
  sepImp_intro sepImp_mp ptsTo_focus_ro)
open AtomSep.ObjLink (AtomId LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSpec FnSpecAt fnSpecAt_of_abiCallOk)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  v2CalleeEnv_liveVen encLenV2Spec
  v2_wpBlock_enter v2_wpOps_pure v2_wpOps_load64 v2_wpOps_load8_u32
  v2_wpOps_nil_jump v2_wpOps_nil_condBr v2_wpOps_nil_ret v2_wpOps_call_encLen
)
open VDec.IR (IRFn BlockId Op Val IRCallSpec envGet envGetList allocasUninit)
open VDec.Lift (FnHints FnBlockInHint FnAbiBridgeSp CalleeAbiEnvTailSpOn
  valsMatchEntryLocs valsMatchRetLocs valsMatchRetRegs
  checkFnDecompiled checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
  liftFnAtom_sound_tail_gotAt_sp_on)
open VDec.V2 (CallCfg wpBlock wpBlock_step wpBlock_sound wpOps wpOps_pure wpOps_load
  wpOps_call_1 wpOps_nil wpTerm wpTerm_jump wpTerm_condBr wpTerm_ret wpTerm_switch
  wpSwitch wpSwitch_cons v2CalleeEnv v2CalleeEnv_calleeAddrOk
  allSigsStrong_ok checkFnDecompiledGotAt_of_checkFnDecompiled abiValsOfVals abiValOfVal)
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

/-! ## 1. Arithmetic, Pure Helpers, & V2 Stepping Combinators -/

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

private theorem v2_sepElim {G : SepProp} : SepElim (fun P => P ⊢ G) :=
  ⟨Entails.trans, sepExists_elim, pure_sepConj_elim_left⟩

private theorem v2_pull_ex {G : SepProp} {α : Type} {Φ : α → SepProp} {R : SepProp}
    (hk : ∀ x, (Φ x ∗ R) ⊢ G) : ((∃ₛ x, Φ x) ∗ R) ⊢ G :=
  Entails.trans (Entails.of_eq (sepExists_sepConj_left Φ R)) (sepExists_elim hk)

private theorem v2_pull_pure {G : SepProp} {φ : Prop} {P R : SepProp}
    (hk : φ → (P ∗ R) ⊢ G) : ((⌜φ⌝ ∗ P) ∗ R) ⊢ G :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left hk)

private theorem v2_pull_pure_mid {G : SepProp} {φ : Prop} {A B C : SepProp}
    (hk : φ → (A ∗ B ∗ C) ⊢ G) : (A ∗ (⌜φ⌝ ∗ B) ∗ C) ⊢ G :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left fun h => Entails.trans (by sep_perm) (hk h))

private theorem v2_pull_ex_mid {G : SepProp} {α : Type} {Φ : α → SepProp} {A C : SepProp}
    (hk : ∀ x, (A ∗ Φ x ∗ C) ⊢ G) : (A ∗ (∃ₛ x, Φ x) ∗ C) ⊢ G :=
  Entails.trans (by sep_perm) (Entails.trans (Entails.of_eq (sepExists_sepConj_left Φ (A ∗ C)))
    (sepExists_elim fun x => Entails.trans (by sep_perm) (hk x)))

private theorem v2_repack1 {G P A B R : SepProp} (hperm : P ⊢ A ∗ R) (hrep : A ⊢ B)
    (hk : (B ∗ R) ⊢ G) : P ⊢ G :=
  Entails.trans (Entails.trans hperm (sepConj_mono_left R hrep)) hk

private theorem v2_repack2 {G P A A' B B' R : SepProp} (hperm : P ⊢ A ∗ B ∗ R)
    (hA : A ⊢ A') (hB : B ⊢ B') (hk : (A' ∗ B' ∗ R) ⊢ G) : P ⊢ G :=
  Entails.trans (Entails.trans hperm (Entails.trans (sepConj_mono_left _ hA)
    (sepConj_mono_right _ (sepConj_mono_left _ hB)))) hk

private theorem v2_peek_optAuth {G : SepProp} {block : BitVec 64 → Nat → SepProp}
    {P Frame : SepProp} (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator)
    (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), ConditionHolds .NE (addPState w 2#64) = true →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ G) : P ⊢ G := by
  refine Entails.trans hperm ?_; dsimp only [OptProtoAuthenticatorOwn]; cases opt with
  | none =>
    refine v2_pull_ex fun tail => v2_pull_pure fun hp => Entails.trans (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide) (pack_ex_pure tail hp Entails.rfl))
  | some a =>
    dsimp only [ProtoAuthenticatorOwn]; refine v2_pull_pure fun hp => ?_
    refine peek_byteVec v2_sepElim p dq a.rootKey (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
    let rest : SepProp := vrest ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey
    refine Entails.trans (by dsimp only [rest]; sep_perm) (hk (BitVec.ofNat 64 cap) rest (ne_cap_add2 hcap) ?_)
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, rest]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep))

private abbrev v1EncLenCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl spqrV1StateEncLenMachCFG spqrV1StateEncLenHints 48

private def dummyV1Cfg : CallCfg where
  symAddr := fun _ => 0#64
  symSig? := VDec.V2.symSigOfSigs spqrV1StateEncLenMachCFG.symSigs
  maxCalleeStack := 48
  maxTailStack := 80
  sretSyms := spqrV1StateEncLenMachCFG.sretSyms
  flavor := .sysv
  retCount := 1
  symSimdSig := VDec.Lift.symSimdSigOf spqrV1StateEncLenMachCFG.symSimdSigs
  vretCount := 0

private theorem v1_checkCall {pl : LinkPlacement} {sym stack : Nat}
    (h0 : dummyV1Cfg.checkCall (some sym) 1 1 (.c 1 1 stack) false 0 0 = true := by decide) :
    (v1EncLenCfg pl).checkCall (some sym) 1 1 (.c 1 1 stack) false ((v1EncLenCfg pl).symSimdSig sym).1 0 = true := by
  have hsimd : ((v1EncLenCfg pl).symSimdSig sym).1 = 0 := by
    simp [v1EncLenCfg, CallCfg.ofFn, spqrV1StateEncLenMachCFG, VDec.Lift.symSimdSigOf]
  rw [hsimd]; exact h0

private theorem v2_call_encLen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ab : Nat → BitVec 64}
    {sym argIdx : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {P Own R : SepProp} {calleeId : AtomId} {ptr : BitVec 64} {n stack : Nat}
    (hchk : (v1EncLenCfg pl).checkCall (some sym) 1 1 (.c 1 1 stack) false ((v1EncLenCfg pl).symSimdSig sym).1 0 = true)
    (hsym : (v1EncLenCfg pl).symAddr sym = pl.atomAddr calleeId)
    (hok : AbiCallOk onExit (pl.atomAddr calleeId) ctx (prostEncodedLenSpec ptr Own n stack))
    (harg : envGet env argIdx = .i64 ptr) (hfit : n < 2 ^ 63)
    (hP : P ⊢ Own ∗ R)
    (hk : (Own ∗ R) ⊢ ctx -∗ wpOps onExit (v1EncLenCfg pl) ab rest (.i64 (BitVec.ofNat 64 n) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit (v1EncLenCfg pl) ab (.call sym [argIdx] 1 0 :: rest) env K := by
  have hfn : ctx ⊢ FnSpecAt onExit ((v1EncLenCfg pl).symAddr sym) (encLenV2Spec ptr Own n stack) := by
    rw [hsym]
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok)
  exact v2_wpOps_call_encLen hchk hfn harg hfit hP hk

local macro "v2_pure_steps" : tactic => `(tactic| (
  repeat (
    apply v2_wpOps_pure
    simp only [VDec.IR.evalPureOp, VDec.IR.envGet, VDec.IR.envGetList,
      VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.asFlags,
      VDec.V2.bv_ofInt_zero, BitVec.zero_or, BitVec.or_zero, BitVec.add_zero])
  try (
    (first | apply v2_wpOps_nil_jump | apply v2_wpOps_nil_condBr | apply v2_wpOps_nil_ret)
    simp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
      VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.asFlags])))

local macro "v2_enter" : tactic => `(tactic| (
  refine v2_wpBlock_enter (by rfl) ?_
  dsimp only [VDec.IR.BasicBlock.ops, VDec.IR.BasicBlock.term, List.reverse, List.reverseAux, List.append]
  v2_pure_steps))

/-! ## 2. Shared V2 Dispatch, Epilogue, & 2-Field Combinators -/

private def v1SwitchTgt : Nat → Nat
  | 0 => 3 | 1 => 24 | 2 => 15 | 3 => 16 | 4 => 5 | 5 => 29 | 6 => 31 | 7 => 21 | 8 => 38 | 9 => 10 | _ => 36

private theorem symAddr_jt (pl : LinkPlacement) :
    (v1EncLenCfg pl).symAddr 12 = pl.atomAddr encLenV1StateJtAtom.id := by
  simp only [v1EncLenCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, spqrV1StateEncLenMachCFG,
    List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
    BitVec.add_zero]
  rfl

private theorem v1_jt_byte_val (idx : Nat) (h : idx < encLenV1StateJtAtom.bytes.length) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 encLenV1StateJtAtom.bytes[idx]) =
      ([0#64, 124#64, 73#64, 76#64, 5#64, 158#64, 163#64, 110#64, 202#64, 39#64, 197#64].getD idx 0#64) := by
  have h11 : idx < 11 := by
    have : encLenV1StateJtAtom.bytes.length = 11 := by decide
    omega
  have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem v2_sw_step {onJ : BlockId → List Val → SepProp} {env : List Val}
    {v k : BitVec 64} {P : SepProp} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)}
    (hne : v ≠ k) (hrest : P ⊢ wpSwitch onJ env v rest) :
    P ⊢ wpSwitch onJ env v ((k, tgt, args) :: rest) :=
  wpSwitch_cons (fun h => False.elim (hne h)) (fun _ => hrest)

private theorem v2_sw_hit {onJ : BlockId → List Val → SepProp} {env : List Val}
    {v k : BitVec 64} {P : SepProp} {tgt : BlockId} {args : List Nat} {a : List Val}
    {rest : List (BitVec 64 × BlockId × List Nat)}
    (heq : v = k) (hargs : envGetList env args = a) (h : P ⊢ onJ tgt a) :
    P ⊢ wpSwitch onJ env v ((k, tgt, args) :: rest) :=
  wpSwitch_cons (fun _ => hargs ▸ h) (fun hne => False.elim (hne heq))

private def v1PostOf (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (dq : Dfrac) (pb : V1State) : List Val → SepProp :=
  fun rv =>
    match rv with
    | [.i64 r0] => ⌜r0 = BitVec.ofNat 64 (V1State.encodedLen pb)⌝ ∗ V1StatePBOwn block selfPtr dq pb
    | _ => ⌜False⌝

section V1Blocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : Nat → BitVec 64}

private theorem v2_v1_dispatch {post : List Val → SepProp} {selfPtr w0 : BitVec 64} {R : SepProp}
    (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) (idx : Nat)
    (hk : (ptsToU64 selfPtr dq w0 ∗ R) ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab post (v1SwitchTgt idx) [.i64 selfPtr] post)
    (hidx_lt : idx < 11 := by decide)
    (hne : ConditionHolds .NE (addPState w0 2#64) = true := by decide)
    (hidx : (if ConditionHolds .CC (subPState (w0 ^^^ 0x8000000000000000#64) 0xb#64) = true
             then w0 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 0x7#32) = BitVec.ofNat 64 idx := by decide) :
    (ptsToU64 selfPtr dq w0 ∗ R) ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab post 0 [.i64 selfPtr] post := by
  have hro : ctx ⊢ RODataAtomLoaded encLenV1StateJtAtom pl :=
    Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have hlt_bs : idx < encLenV1StateJtAtom.bytes.length := by
    have : encLenV1StateJtAtom.bytes.length = 11 := by decide
    omega
  v2_enter
  refine v2_wpOps_load64 dq w0 rfl Entails.rfl ?_
  v2_pure_steps; rw [hne]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
  v2_enter; rw [hidx, symAddr_jt pl]
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx
    (Entails.trans hro (roData_ptsTo_full (atom := encLenV1StateJtAtom) rfl rfl)))) ?_
  have hfocus := ptsTo_focus_ro (base := pl.atomAddr encLenV1StateJtAtom.id)
    (addr := pl.atomAddr encLenV1StateJtAtom.id + BitVec.ofNat 64 idx)
    (dq := .discarded) (fullBs := encLenV1StateJtAtom.bytes) (off := idx) (len := 1) rfl (by omega)
  have hslice : AtomSep.Pure.readSlice encLenV1StateJtAtom.bytes idx 1 = [encLenV1StateJtAtom.bytes[idx]] := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hlt_bs]; rfl
  rw [hslice] at hfocus
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx
    (Entails.trans hfocus (sepConj_elim_left _ _)))) ?_
  refine v2_wpOps_load8_u32 (a := pl.atomAddr encLenV1StateJtAtom.id + BitVec.ofNat 64 idx)
    (dq := .discarded) (b := encLenV1StateJtAtom.bytes[idx]) rfl
    (by sep_perm :
      (ptsToU64 selfPtr dq w0 ∗ R) ∗
        (ptsTo (pl.atomAddr encLenV1StateJtAtom.id + BitVec.ofNat 64 idx) .discarded [encLenV1StateJtAtom.bytes[idx]] ∗ ctx) ⊢
      ptsTo (pl.atomAddr encLenV1StateJtAtom.id + BitVec.ofNat 64 idx) .discarded [encLenV1StateJtAtom.bytes[idx]] ∗
        ((ptsToU64 selfPtr dq w0 ∗ R) ∗ ctx)) ?_
  refine Entails.trans ?_ wpOps_pure
  simp only [VDec.IR.evalPureOp, VDec.IR.Val.as32]
  refine Entails.trans ?_ (wpOps_nil (K := _))
  refine wpTerm_switch ?_
  dsimp only [envGet, VDec.IR.Val.as64]
  rw [v1_jt_byte_val idx hlt_bs]
  have hbody : ((ptsToU64 selfPtr dq w0 ∗ R) ∗ ctx) ⊢
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab post (v1SwitchTgt idx) [.i64 selfPtr] post :=
    Entails.trans (sepConj_mono_left ctx hk) (sepImp_mp _ _)
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [v1SwitchTgt] at hbody
    repeat first | exact v2_sw_hit rfl rfl hbody | refine v2_sw_step (by decide) ?_

omit [SepPersistent ctx] in
private theorem v2_v1_blk82 {selfPtr : BitVec 64} {pb : V1State} {P : SepProp} {innerLen : Nat}
    (henc : V1State.encodedLen pb = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen)
    (hfit : V1State.encodedLen pb < 2 ^ 63) (hpack : P ⊢ V1StatePBOwn block selfPtr dq pb) :
    P ⊢ ctx -∗ wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab (v1PostOf block selfPtr dq pb)
      82 [.i64 (BitVec.ofNat 64 innerLen)] (v1PostOf block selfPtr dq pb) := by
  v2_enter; rw [hw_varint_vdec, hi_msg_wrap (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
  rw [msg_wrap_eq, ← henc]; v2_enter; dsimp only [v1PostOf]
  exact pure_sepConj_intro_left rfl hpack

omit [SepPersistent ctx] in
private theorem v2_v1_blk22 {selfPtr : BitVec 64} {pb : V1State} {P : SepProp} {innerLen : Nat}
    (henc : V1State.encodedLen pb = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen)
    (hfit : V1State.encodedLen pb < 2 ^ 63) (hpack : P ⊢ V1StatePBOwn block selfPtr dq pb) :
    P ⊢ ctx -∗ wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab (v1PostOf block selfPtr dq pb)
      22 [.i64 (BitVec.ofNat 64 innerLen)] (v1PostOf block selfPtr dq pb) := by
  v2_enter; rw [hw_varint_vdec, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
  rw [msg_wrap_eq, ← henc]; v2_enter; dsimp only [v1PostOf]
  exact pure_sepConj_intro_left rfl hpack

set_option hygiene false in
local macro "v2_v1_2field_setup" tagIdx:num "," tagWord:term "," tailOff:term ","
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
  refine sepExists_elim fun tail => pure_sepConj_elim_left fun hp => v2_v1_dispatch hctx $tagIdx ?_
  dsimp only [v1SwitchTgt, $ChOwn:ident]; refine v2_pull_pure_mid fun hch_sz => ?_; rw [hptr2]
  let restTail : SepProp := ptsToU64 selfPtr dq $tagWord ∗ ptsTo (selfPtr + $tailOff) dq tail
  let P0 : SepProp := $F1Own block (selfPtr + $off1) dq uc ∗ $F2Own block (selfPtr + $off2) dq f2 ∗ restTail
  have hpack : P0 ⊢ V1StatePBOwn block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩ := by
    dsimp only [P0, restTail, V1StatePBOwn, $ChOwn:ident]; refine pack_ex_pure tail hp ?_; rw [hptr2]
    exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 selfPtr dq $tagWord ∗ ($F1Own block (selfPtr + $off1) dq uc ∗ $F2Own block (selfPtr + $off2) dq f2) ∗ ptsTo (selfPtr + $tailOff) dq tail)
      (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hch_sz (by sep_perm))))
  have hAdd : P0 ⊢ ctx -∗ wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
      (v1PostOf block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩) $bAdd
      [.i64 (BitVec.ofNat 64 f2Len), .i64 (BitVec.ofNat 64 f1Len)]
      (v1PostOf block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩) := by
    v2_enter; rw [$isCsAdd (by omega)]
    first
      | (refine ⟨fun _ => ?_, Bool.noConfusion⟩; rw [ofNat_add_comm_eq]; exact v2_v1_blk82 henc_eq hfit hpack)
      | (refine ⟨Bool.noConfusion, fun _ => ?_⟩; rw [ofNat_add_comm_eq]; exact v2_v1_blk82 henc_eq hfit hpack)))

set_option hygiene false in
local macro "v2_call_wrap" hok:term "," hpre:term "," wrapThm:ident "," hlen:ident : tactic => `(tactic| (
  v2_enter
  refine v2_call_encLen (v1_checkCall) (by
      simp only [v1EncLenCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, spqrV1StateEncLenMachCFG,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
        BitVec.add_zero]; rfl)
    $hok rfl (by omega) $hpre ?_
  v2_pure_steps
  rw [hw_varint_vdec, $wrapThm (by omega)]
  first | refine ⟨fun _ => ?_, Bool.noConfusion⟩ | refine ⟨Bool.noConfusion, fun _ => ?_⟩
  rw [msg_wrap_eq, ← $hlen]))

set_option hygiene false in
local macro "v2_v1_std_f2" cond:ident "," cval:ident "," capThm:ident ","
    f2TotOff:term "," OptF2Own:ident "," peekF2:ident ","
    rwNone:tactic "," onNone:term "," onSome:term : tactic => `(tactic| (
  cases f2 with
  | none =>
    have hf2_0 : f2Len = 0 := rfl; dsimp only [$OptF2Own:ident]
    refine v2_pull_ex_mid fun tail_f2 => v2_pull_pure_mid fun hf2_p => ?_
    v2_enter; refine v2_wpOps_load64 dq vecNoneNicheWord rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [show ConditionHolds .$cond (addPState vecNoneNicheWord 1#64) = $cval by decide]
    first | refine ⟨fun _ => ?_, Bool.noConfusion⟩ | refine ⟨Bool.noConfusion, fun _ => ?_⟩
    v2_enter; $rwNone; exact $onNone
  | some p2 =>
    dsimp only [$OptF2Own:ident]
    refine $peekF2 v2_sepElim (selfPtr + $f2TotOff) dq p2 (by sep_frame; exact Entails.rfl) fun cap2 rest2 hcap2 hrep2 => ?_
    v2_enter; refine v2_wpOps_load64 dq (BitVec.ofNat 64 cap2) rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [$capThm hcap2]
    first | refine ⟨fun _ => ?_, Bool.noConfusion⟩ | refine ⟨Bool.noConfusion, fun _ => ?_⟩
    exact $onSome))

set_option hygiene false in
local macro "v2_v1_std_2field" tagIdx:num "," tagWord:term "," tailOff:term ","
    innerCtor:ident "," outerTag:term "," bCall2:num "," bAdd:num ","
    ChOwn:ident "," ChEncRaw:ident "," OptUcOwn:ident "," UcOwn:ident "," ucVec:ident ","
    ucEncRaw:ident "," ucEncLen:ident "," ucCallOk:ident "," f2RelOff:term "," f2TotOff:term ","
    OptF2Own:ident "," F2Own:ident "," F2Ty:ident "," peekF2:ident ","
    f2EncRaw:ident "," f2EncLen:ident "," f2CallOk:ident "," f2Tag:term : tactic => `(tactic| {
  v2_v1_2field_setup $tagIdx, $tagWord, $tailOff, $innerCtor, $outerTag, $bAdd, cc_add_ofNat,
    $ChOwn, $ChEncRaw, $OptUcOwn, $OptF2Own, $ucEncRaw, $f2EncRaw, $f2Tag, 8#64, $f2TotOff, $f2RelOff, $f2TotOff
  have hCall2 : ∀ (p2 : $F2Ty), f2 = some p2 →
      ($F2Own block (selfPtr + $f2TotOff) dq p2 ∗ $OptUcOwn block (selfPtr + 8#64) dq uc ∗ restTail) ⊢
      ctx -∗ wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩) $bCall2
        [.i64 (selfPtr + $f2TotOff), .i64 (BitVec.ofNat 64 f1Len)]
        (v1PostOf block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩) := by
    intro p2 hf2
    have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 ($f2EncLen p2)) + $f2EncLen p2 := by
      dsimp only [f2Len]; rw [hf2, encodeOptMessage_length $f2EncRaw $f2Tag (some p2) ⟨by decide, by decide⟩]; rfl
    have hb_p2 := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1
    v2_call_wrap ($f2CallOk block (selfPtr + $f2TotOff) dq p2 hctx), Entails.rfl, hi_msg_wrap, hf2_eq
    exact Entails.trans (by dsimp only [P0]; rw [hf2]; dsimp only [$OptF2Own:ident]; sep_perm) hAdd
  refine Entails.trans (Q := P0) (by dsimp only [P0, restTail]; sep_perm) ?_; dsimp only [P0]
  cases uc with
  | none =>
    have hf1_0 : f1Len = 0 := rfl; dsimp only [$OptUcOwn:ident]
    refine v2_pull_ex fun tail_uc => v2_pull_pure fun huc_p => ?_
    v2_enter; refine v2_wpOps_load64 dq vecNoneNicheWord rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [show ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true by decide]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    have hpack_uc : (ptsToU64 (selfPtr + 8#64) dq vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq tail_uc) ⊢ $OptUcOwn block (selfPtr + 8#64) dq none :=
      pack_ex_pure tail_uc huc_p Entails.rfl
    refine Entails.trans (Q := (ptsToU64 (selfPtr + 8#64) dq vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq tail_uc) ∗ $OptF2Own block (selfPtr + $f2TotOff) dq f2 ∗ restTail) (by sep_perm) ?_
    v2_v1_std_f2 NE, false, ne_cap_add1, $f2TotOff, $OptF2Own, $peekF2,
      (rw [show ([Val.i64 0#64, .i64 0#64] : List Val) = [.i64 (BitVec.ofNat 64 f2Len), .i64 (BitVec.ofNat 64 f1Len)] by rw [hf1_0, hf2_0]]),
      (v2_repack2 (B' := $OptF2Own block (selfPtr + $f2TotOff) dq none) (by sep_perm) hpack_uc (pack_ex_pure tail_f2 hf2_p Entails.rfl) hAdd),
      (by rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f1Len by rw [hf1_0]]; exact v2_repack2 (by sep_perm) hrep2 hpack_uc (hCall2 p2 rfl))
  | some u =>
    have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
      dsimp only [f1Len]; rw [encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
    have hb_u := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1
    dsimp only [$OptUcOwn:ident, $UcOwn:ident]; refine v2_pull_pure fun huc_sz => ?_
    refine peek_byteVec v2_sepElim (selfPtr + 8#64) dq u.$ucVec (by sep_frame; exact Entails.rfl) fun cap1 rest1 hcap1 hrep1 => ?_
    v2_enter; refine v2_wpOps_load64 dq (BitVec.ofNat 64 cap1) rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [eq_cap_add1 hcap1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    v2_call_wrap ($ucCallOk block (selfPtr + 8#64) dq u hctx),
      (by dsimp only [$UcOwn:ident]
          exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 8#64) dq (BitVec.ofNat 64 cap1) ∗ rest1) ∗ _)
            (Entails.trans (sepConj_mono_left _ hrep1) (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl))))),
      ls_msg_wrap, hf1_eq
    v2_v1_std_f2 EQ, true, eq_cap_add1, $f2TotOff, $OptF2Own, $peekF2,
      (rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f2Len by rw [hf2_0]]),
      (v2_repack1 (B := $OptF2Own block (selfPtr + $f2TotOff) dq none) (by sep_perm) (pack_ex_pure tail_f2 hf2_p Entails.rfl)
        (Entails.trans (by dsimp only [P0, $OptUcOwn:ident]; sep_perm) hAdd)),
      (v2_repack1 (by sep_perm) hrep2 (Entails.trans (by dsimp only [$OptUcOwn:ident]; sep_perm) (hCall2 p2 rfl))) })

set_option hygiene false in
local macro "v2_v1_reord_2field" tagIdx:num "," tagWord:term "," tailOff:term ","
    innerCtor:ident "," outerTag:term "," bCheck2:num "," bAdd:num "," isCsAdd:ident ","
    ChOwn:ident "," ChEncRaw:ident "," OptUcOwn:ident "," UcOwn:ident "," ucEncRaw:ident ","
    ucEncLen:ident "," ucCallOk:ident "," ucRelOff:term "," ucTotOff:term "," backOff:term ","
    OptF2Own:ident "," peekF2:ident "," f2EncRaw:ident "," f2EncLen:ident "," f2CallOk:ident : tactic => `(tactic| {
  v2_v1_2field_setup $tagIdx, $tagWord, $tailOff, $innerCtor, $outerTag, $bAdd, $isCsAdd,
    $ChOwn, $ChEncRaw, $OptUcOwn, $OptF2Own, $ucEncRaw, $f2EncRaw, 2#32, $ucTotOff, 8#64, $ucRelOff, $ucTotOff
  have hptr_back : (selfPtr + $ucTotOff) + $backOff = selfPtr + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hCheck2 : P0 ⊢ ctx -∗ wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
      (v1PostOf block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩) $bCheck2
      [.i64 (selfPtr + $ucTotOff), .i64 (BitVec.ofNat 64 f1Len)]
      (v1PostOf block selfPtr dq ⟨some ($innerCtor ⟨uc, f2⟩)⟩) := by
    refine Entails.trans (by dsimp only [P0]; sep_perm : P0 ⊢ $OptF2Own block (selfPtr + 8#64) dq f2 ∗ $OptUcOwn block (selfPtr + $ucTotOff) dq uc ∗ restTail) ?_
    cases f2 with
    | none =>
      have hf2_0 : f2Len = 0 := rfl; dsimp only [$OptF2Own:ident]
      refine v2_pull_ex fun tail_f2 => v2_pull_pure fun hf2_p => ?_
      v2_enter; rw [hptr_back]
      refine v2_wpOps_load64 dq vecNoneNicheWord rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
      v2_pure_steps; rw [show ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true by decide]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩
      v2_enter; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f2Len by rw [hf2_0]]
      exact v2_repack1 (B := $OptF2Own block (selfPtr + 8#64) dq none) (by sep_perm) (pack_ex_pure tail_f2 hf2_p Entails.rfl)
        (Entails.trans (by dsimp only [P0]; sep_perm) hAdd)
    | some p2 =>
      have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 ($f2EncLen p2)) + $f2EncLen p2 := by
        dsimp only [f2Len]; rw [encodeOptMessage_length $f2EncRaw 2#32 (some p2) ⟨by decide, by decide⟩]; rfl
      have hb_p2 := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; dsimp only [$OptF2Own:ident]
      refine $peekF2 v2_sepElim (selfPtr + 8#64) dq p2 (by sep_frame; exact Entails.rfl) fun cap2 rest2 hcap2 hrep2 => ?_
      v2_enter; rw [hptr_back]
      refine v2_wpOps_load64 dq (BitVec.ofNat 64 cap2) rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
      v2_pure_steps; rw [eq_cap_add1 hcap2]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      v2_call_wrap ($f2CallOk block (selfPtr + 8#64) dq p2 hctx),
        (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 8#64) dq (BitVec.ofNat 64 cap2) ∗ rest2) ∗ _) (sepConj_mono_left _ hrep2)),
        hi_msg_wrap, hf2_eq
      exact Entails.trans (by dsimp only [P0, $OptF2Own:ident]; sep_perm) hAdd
  refine Entails.trans (Q := P0) (by dsimp only [P0, restTail]; sep_perm) ?_; dsimp only [P0]
  cases uc with
  | none =>
    have hf1_0 : f1Len = 0 := rfl; dsimp only [$OptUcOwn:ident]
    refine v2_pull_ex fun tail_uc => v2_pull_pure fun huc_p => ?_
    v2_enter; refine v2_wpOps_load64 dq nicheMinus2Word rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    v2_enter; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 f1Len by rw [hf1_0]]
    exact v2_repack1 (B := $OptUcOwn block (selfPtr + $ucTotOff) dq none) (by sep_perm) (pack_ex_pure tail_uc huc_p Entails.rfl) hCheck2
  | some u =>
    have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
      dsimp only [f1Len]; rw [encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
    have hb_u := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1
    dsimp only [$OptUcOwn:ident, $UcOwn:ident]; refine v2_pull_pure fun huc_sz => ?_
    refine v2_peek_optAuth (selfPtr + $ucTotOff) dq u.auth (by sep_frame; exact Entails.rfl) fun w rest_a hw hrep_a => ?_
    v2_enter; refine v2_wpOps_load64 dq w rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [hw]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    v2_call_wrap ($ucCallOk block (selfPtr + $ucTotOff) dq u hctx),
      (by dsimp only [$UcOwn:ident]
          exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + $ucTotOff) dq w ∗ rest_a) ∗ _)
            (Entails.trans (sepConj_mono_left _ hrep_a) (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl))))),
      ls_msg_wrap, hf1_eq
    exact Entails.trans (by dsimp only [P0, $OptUcOwn:ident]; sep_perm) hCheck2 })

/-! ## 3. Per-Variant V2 Proofs -/

omit [SepPersistent ctx] in
private theorem arm_none_ok (selfPtr : BitVec 64) :
    V1StatePBOwn block selfPtr dq ⟨none⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab (v1PostOf block selfPtr dq ⟨none⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨none⟩) := by
  dsimp only [V1StatePBOwn]; refine sepExists_elim fun tail => pure_sepConj_elim_left fun hp => ?_
  v2_enter; refine v2_wpOps_load64 dq nicheMinus2Word rfl Entails.rfl ?_
  v2_pure_steps; rw [show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
  refine ⟨Bool.noConfusion, fun _ => ?_⟩
  v2_enter; dsimp only [v1PostOf, V1StatePBOwn]
  exact pure_sepConj_intro_left rfl (pack_ex_pure tail hp Entails.rfl)

private theorem arm_keysUnsampled_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.KeysUnsampled) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.keysUnsampled v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.keysUnsampled v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.keysUnsampled v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.keysUnsampled v)⟩) := by
  rcases v with ⟨uc⟩
  let innerLen := (encodeOptMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 uc).length
  have henc_eq : V1State.encodedLen ⟨some (.keysUnsampled ⟨uc⟩)⟩ = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen := by
    unfold V1State.encodedLen V1State.encodeRaw V1State.InnerState.encode
    exact encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 ⟨uc⟩ ⟨by decide, by decide⟩
  have hb_in := (varintLen_bounds (BitVec.ofNat 64 innerLen)).1
  dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn]
  refine sepExists_elim fun tail => pure_sepConj_elim_left fun hp => v2_v1_dispatch hctx 0 ?_; dsimp only [v1SwitchTgt]
  cases uc with
  | none =>
    have hin0 : innerLen = 0 := rfl; dsimp only [OptUnchunkedKeysUnsampledPBOwn]
    refine v2_pull_ex_mid fun tail_uc => v2_pull_pure_mid fun huc_p => ?_
    v2_enter; refine v2_wpOps_load64 dq nicheMinus2Word rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    v2_enter; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 innerLen by rw [hin0]]
    refine v2_v1_blk82 henc_eq hfit ?_
    dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]
    exact pack_ex_pure tail hp (Entails.trans (by sep_perm : _ ⊢ ptsToU64 selfPtr dq _ ∗ (ptsToU64 (selfPtr + 8#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 8#64 + 8#64) dq tail_uc) ∗ ptsTo (selfPtr + 0x40#64) dq tail)
      (sepConj_mono_right _ (sepConj_mono_left _ (pack_ex_pure tail_uc huc_p Entails.rfl))))
  | some u =>
    have hin_eq : innerLen = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) + V1State.Unchunked.KeysUnsampled.encodedLen u := by
      dsimp only [innerLen]; rw [encodeOptMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
    have hb_u := (varintLen_bounds (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))).1
    dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]; refine v2_pull_pure_mid fun huc_sz => ?_
    refine v2_peek_optAuth (selfPtr + 8#64) dq u.auth (by sep_frame; exact Entails.rfl) fun w rest_a hw hrep_a => ?_
    v2_enter; refine v2_wpOps_load64 dq w rfl (by dsimp only [envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl) ?_
    v2_pure_steps; rw [hw]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    v2_call_wrap (enc_len_uc_keys_unsampled_ok block (selfPtr + 8#64) dq u hctx),
      (by dsimp only [UnchunkedKeysUnsampledPBOwn]
          exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (selfPtr + 8#64) dq w ∗ rest_a) ∗ _)
            (Entails.trans (sepConj_mono_left _ hrep_a) (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl))))),
      hi_msg_wrap, hin_eq
    exact v2_v1_blk82 henc_eq hfit (by dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; exact pack_ex_pure tail hp (by sep_perm))

private theorem arm_keysSampled_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.KeysSampled) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.keysSampled v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.keysSampled v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.keysSampled v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.keysSampled v)⟩) := by
  v2_v1_std_2field 1, 0x8000000000000001#64, 0xa8#64, V1State.InnerState.keysSampled, 2#32, 27, 67,
    ChunkedKeysSampledPBOwn, V1State.Chunked.KeysSampled.encodeRaw, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn, ek,
    V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen, enc_len_uc_header_sent_ok, 0x68#64, 0x70#64,
    OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, PolynomialEncoder, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, enc_len_poly_encoder_ok, 2#32

private theorem arm_headerSent_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.HeaderSent) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.headerSent v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.headerSent v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.headerSent v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.headerSent v)⟩) := by
  have henc_eq : V1State.encodedLen ⟨some (.headerSent v)⟩ = 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)) + V1State.Chunked.HeaderSent.encodedLen v := by
    unfold V1State.encodedLen V1State.encodeRaw V1State.InnerState.encode
    exact encodeMessage_length V1State.Chunked.HeaderSent.encodeRaw 3#32 v ⟨by decide, by decide⟩
  have hb_in := (varintLen_bounds (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v))).1
  dsimp only [V1StatePBOwn]
  refine sepExists_elim fun tail => pure_sepConj_elim_left fun hp => v2_v1_dispatch hctx 2 ?_; dsimp only [v1SwitchTgt]
  v2_enter
  refine v2_call_encLen (v1_checkCall) (by
      simp only [v1EncLenCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, spqrV1StateEncLenMachCFG,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
        BitVec.add_zero]; rfl)
    (enc_len_ch_header_sent_ok block (selfPtr + 8#64) dq v hpl hctx) rfl (by omega) (by sep_perm) ?_
  v2_pure_steps
  exact v2_v1_blk22 henc_eq hfit (by dsimp only [V1StatePBOwn]; exact pack_ex_pure tail hp (by sep_perm))

private theorem arm_ct1Received_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.Ct1Received) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.ct1Received v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.ct1Received v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.ct1Received v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.ct1Received v)⟩) := by
  v2_v1_std_2field 3, 0x8000000000000003#64, 0xa8#64, V1State.InnerState.ct1Received, 4#32, 19, 63,
    ChunkedCt1ReceivedPBOwn, V1State.Chunked.Ct1Received.encodeRaw, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, dk,
    V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen, enc_len_uc_ek_sent_ct1_recv_ok, 0x68#64, 0x70#64,
    OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, PolynomialEncoder, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, enc_len_poly_encoder_ok, 2#32

private theorem arm_ekSentCt1Received_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.EkSentCt1Received) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.ekSentCt1Received v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.ekSentCt1Received v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.ekSentCt1Received v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.ekSentCt1Received v)⟩) := by
  v2_v1_std_2field 4, 0x8000000000000004#64, 0x98#64, V1State.InnerState.ekSentCt1Received, 5#32, 8, 55,
    ChunkedEkSentCt1ReceivedPBOwn, V1State.Chunked.EkSentCt1Received.encodeRaw, OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, dk,
    V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen, enc_len_uc_ek_sent_ct1_recv_ok, 0x68#64, 0x70#64,
    OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, PolynomialDecoder, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, enc_len_poly_decoder_ok, 3#32

private theorem arm_noHeaderReceived_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.NoHeaderReceived) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.noHeaderReceived v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.noHeaderReceived v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.noHeaderReceived v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.noHeaderReceived v)⟩) := by
  v2_v1_reord_2field 5, 0x8000000000000005#64, 0x68#64, V1State.InnerState.noHeaderReceived, 6#32, 46, 78, cc_add_ofNat,
    ChunkedNoHeaderReceivedPBOwn, V1State.Chunked.NoHeaderReceived.encodeRaw, OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn,
    V1State.Unchunked.NoHeaderReceived.encodeRaw, V1State.Unchunked.NoHeaderReceived.encodedLen, enc_len_uc_no_header_recv_ok, 0x28#64, 0x30#64, 0xffffffffffffffd8#64,
    OptPolyDecoderPBOwn, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, enc_len_poly_decoder_ok

private theorem arm_headerReceived_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.HeaderReceived) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.headerReceived v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.headerReceived v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.headerReceived v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.headerReceived v)⟩) := by
  v2_v1_std_2field 6, 0x8000000000000006#64, 0x80#64, V1State.InnerState.headerReceived, 7#32, 34, 71,
    ChunkedHeaderReceivedPBOwn, V1State.Chunked.HeaderReceived.encodeRaw, OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn, hdr,
    V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen, enc_len_uc_header_recv_ok, 0x50#64, 0x58#64,
    OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, PolynomialDecoder, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, enc_len_poly_decoder_ok, 2#32

private theorem arm_ct1Sampled_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.Ct1Sampled) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.ct1Sampled v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.ct1Sampled v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.ct1Sampled v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.ct1Sampled v)⟩) := by
  have henc_eq : V1State.encodedLen ⟨some (.ct1Sampled v)⟩ = 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)) + V1State.Chunked.Ct1Sampled.encodedLen v := by
    unfold V1State.encodedLen V1State.encodeRaw V1State.InnerState.encode
    exact encodeMessage_length V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v ⟨by decide, by decide⟩
  have hb_in := (varintLen_bounds (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v))).1
  have h21 : ChunkedCt1SampledPBOwn block selfPtr dq v ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.ct1Sampled v)⟩) 21 [.i64 selfPtr]
        (v1PostOf block selfPtr dq ⟨some (.ct1Sampled v)⟩) := by
    v2_enter
    refine v2_call_encLen (v1_checkCall) (by
        simp only [v1EncLenCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, spqrV1StateEncLenMachCFG,
          List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
          BitVec.add_zero]; rfl)
      (enc_len_ch_ct1_sampled_ok block selfPtr dq v hpl hctx) rfl (by omega) (by sep_perm) ?_
    v2_pure_steps
    exact v2_v1_blk22 henc_eq hfit (by dsimp only [V1StatePBOwn]; sep_perm)
  rcases v with ⟨uc, sendingCt1, receivingEk⟩
  dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]
  refine pure_sepConj_elim_left fun hch_sz => ?_
  cases uc with
  | none =>
    dsimp only [OptUnchunkedCt1SentPBOwn]; refine v2_pull_ex fun tail_uc => v2_pull_pure fun huc_p => ?_
    refine Entails.trans (Q := ptsToU64 selfPtr dq vecNoneNicheWord ∗ (ptsTo (selfPtr + 8#64) dq tail_uc ∗ OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq sendingCt1 ∗ OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq receivingEk)) (by sep_perm) (v2_v1_dispatch hctx 7 ?_)
    dsimp only [v1SwitchTgt]
    exact v2_repack1 (B := OptUnchunkedCt1SentPBOwn block selfPtr dq none) (by sep_perm) (pack_ex_pure tail_uc huc_p Entails.rfl)
      (Entails.trans (by dsimp only [ChunkedCt1SampledPBOwn]; exact pure_sepConj_intro_left hch_sz (by sep_perm)) h21)
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]; refine v2_pull_pure fun huc_sz => ?_
    refine peek_byteVec v2_sepElim selfPtr dq u.hdr (by sep_frame; exact Entails.rfl) fun cap0 rest0 hcap0 hrep0 => ?_
    refine Entails.trans (Q := ptsToU64 selfPtr dq (BitVec.ofNat 64 cap0) ∗ (rest0 ∗ SpqrByteVecOwn block (selfPtr + 24#64) dq u.es ∗ SpqrByteVecOwn block (selfPtr + 48#64) dq u.ct1 ∗ OptProtoAuthenticatorOwn block (selfPtr + 72#64) dq u.auth ∗ ptsToU64 (selfPtr + 120#64) dq u.epoch ∗ OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq sendingCt1 ∗ OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq receivingEk)) (by sep_perm)
      (v2_v1_dispatch hctx 7 ?_ (hne := ne_cap_add2 hcap0) (hidx := by rw [cc_xor_sign_11_false hcap0]; rfl))
    dsimp only [v1SwitchTgt]
    exact v2_repack1 (by sep_perm) hrep0 (Entails.trans (by
      dsimp only [ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
      exact pure_sepConj_intro_left hch_sz (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left huc_sz Entails.rfl)))) h21)

private theorem arm_ekReceivedCt1Sampled_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.EkReceivedCt1Sampled) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.ekReceivedCt1Sampled v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩) := by
  v2_v1_std_2field 8, 0x8000000000000008#64, 0xc0#64, V1State.InnerState.ekReceivedCt1Sampled, 9#32, 41, 75,
    ChunkedEkReceivedCt1SampledPBOwn, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn, es,
    V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen, enc_len_uc_ct1_sent_ek_recv_ok, 0x80#64, 0x88#64,
    OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, PolynomialEncoder, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, enc_len_poly_encoder_ok, 2#32

private theorem arm_ct1Acknowledged_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.Ct1Acknowledged) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.ct1Acknowledged v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.ct1Acknowledged v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.ct1Acknowledged v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.ct1Acknowledged v)⟩) := by
  v2_v1_std_2field 9, 0x8000000000000009#64, 0xb0#64, V1State.InnerState.ct1Acknowledged, 10#32, 13, 59,
    ChunkedCt1AcknowledgedPBOwn, V1State.Chunked.Ct1Acknowledged.encodeRaw, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, hdr,
    V1State.Unchunked.Ct1Sent.encodeRaw, V1State.Unchunked.Ct1Sent.encodedLen, enc_len_uc_ct1_sent_ok, 0x80#64, 0x88#64,
    OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, PolynomialDecoder, peek_polyDecoder, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, enc_len_poly_decoder_ok, 2#32

private theorem arm_ct2Sampled_ok (selfPtr : BitVec 64)
    (v : V1State.Chunked.Ct2Sampled) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (hfit : V1State.encodedLen ⟨some (.ct2Sampled v)⟩ < 2 ^ 63) :
    V1StatePBOwn block selfPtr dq ⟨some (.ct2Sampled v)⟩ ⊢ ctx -∗
      wpBlock onExit (v1EncLenCfg pl) spqrV1StateEncLenIR ab
        (v1PostOf block selfPtr dq ⟨some (.ct2Sampled v)⟩)
        0 [.i64 selfPtr] (v1PostOf block selfPtr dq ⟨some (.ct2Sampled v)⟩) := by
  v2_v1_reord_2field 10, 0x800000000000000a#64, 0x78#64, V1State.InnerState.ct2Sampled, 11#32, 50, 81, cs_add_ofNat,
    ChunkedCt2SampledPBOwn, V1State.Chunked.Ct2Sampled.encodeRaw, OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn,
    V1State.Unchunked.Ct2Sent.encodeRaw, V1State.Unchunked.Ct2Sent.encodedLen, enc_len_uc_ct2_sent_ok, 0x38#64, 0x40#64, 0xffffffffffffffc8#64,
    OptPolyEncoderPBOwn, peek_polyEncoder, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, enc_len_poly_encoder_ok

end V1Blocks

/-! ## 4. V2 Soundness Bridge & Top-Level `V1State::encoded_len` (`stackNeed = 80`) -/

private theorem v1_callees_liveVen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : ProtoEncodePlacement pl) :
    ∀ sp0 : BitVec 64,
      CalleeAbiEnvTailSpOn onExit encLenV1StateAtom pl ctx 48 80
        (sp0 - 32#64) sp0 spqrV1StateEncLenMachCFG.symSigs
        (v2CalleeEnv onExit (v1EncLenCfg pl))
        (· ∈ spqrV1StateEncLenMachCFG.liveCallOffsets)
        spqrV1StateEncLenMachCFG.sretSyms .sysv spqrV1StateEncLenMachCFG.symSimdSigs :=
  v2CalleeEnv_liveVen (hints := spqrV1StateEncLenHints)
    (fun off hoff => veneer_none_of_all hpl.ven_enc_len_v1
      ((by decide : ∀ o ∈ spqrV1StateEncLenMachCFG.liveCallOffsets, o ∈ encLenV1StateOffs) off hoff))
    (allSigsStrong_ok (by decide))

public theorem enc_len_v1_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (pb : V1State) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenV1StateAtom.id) ctx
      (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb)
        (V1State.encodedLen pb) 80) := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenV1StateAtom pl :=
    Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  let hints' : FnHints :=
    { spqrV1StateEncLenHints with layout := { spqrV1StateEncLenHints.layout with maxCalleeStack := 48 } }
  let cfg := v1EncLenCfg pl
  let callees := v2CalleeEnv onExit cfg
  let abiSpec := prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb) (V1State.encodedLen pb) 80
  let irSpec : BitVec 64 → IRCallSpec := fun _ =>
    { pre := fun args =>
        match args with
        | [.i64 a0] => ctx ∗ ⌜a0 = selfPtr ∧ V1State.encodedLen pb < 2 ^ 63⌝ ∗ V1StatePBOwn block selfPtr dq pb
        | _ => ⌜False⌝
      post := fun _ rv =>
        if cfg.validRets rv then v1PostOf block selfPtr dq pb rv else ∃ₛ R : SepProp, R }
  let bridgeAbi : AbiSpec :=
    { stackNeed := 80
      pre := fun rb => ctx ∗ abiSpec.pre rb
      post := abiSpec.post }
  have hdec' : checkFnDecompiled encLenV1StateAtom spqrV1StateEncLenMachCFG hints' spqrV1StateEncLenIR .sysv = true :=
    checkFnDecompiled_withMaxCalleeStack 48 spqrV1StateEncLen_decompiled
  have hdecGotAt := checkFnDecompiledGotAt_of_checkFnDecompiled hdec' (by decide)
  have hall64' : hints'.allBlockIn64 = true := allBlockIn64_withMaxCalleeStack 48 spqrV1StateEncLen_all64
  let entryBin : FnBlockInHint := GeneratedLean.VDec.SpqrV1StateEncLenDecomp.spqrV1StateEncLen_blockIns_c0[0]
  have hbridge : FnAbiBridgeSp hints' entryBin irSpec bridgeAbi .sysv := by
    refine { stackEq := rfl, pre_ok := ?_, post_ok := ?_ }
    · intro rb0
      refine Entails.trans ?_
        (sepExists_intro (fun a => ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a) [.i64 rb0.x0])
      refine pure_sepConj_intro_left ⟨rfl, trivial⟩ ?_
      dsimp only [bridgeAbi, abiSpec, irSpec, prostEncodedLenSpec]; exact Entails.rfl
    · intro rb0 rb' args retVals _ hvm hret
      rcases retVals with _ | ⟨r0, _ | _⟩
      · simp [valsMatchRetLocs, valsMatchRetRegs, hints', spqrV1StateEncLenHints] at hret
      · cases r0 with
        | i64 v0 =>
          have hv : cfg.validRets [.i64 v0] = true := rfl
          have hr0 : rb'.readReg64 (Reg.gpr 0#5) = v0 := by
            simpa [valsMatchRetLocs, valsMatchRetRegs, hints', spqrV1StateEncLenHints] using hret
          dsimp only [irSpec, bridgeAbi, abiSpec, prostEncodedLenSpec, v1PostOf]
          simp only [hv, ↓reduceIte]
          have hxr : rb'.readReg64 (Reg.gpr 0#5) = rb'.x0 := rfl
          rw [← hr0, hxr]; exact Entails.rfl
        | _ => simp [valsMatchRetLocs, valsMatchRetRegs, hints', spqrV1StateEncLenHints] at hret
      · cases r0 <;> simp [valsMatchRetLocs, valsMatchRetRegs, hints', spqrV1StateEncLenHints] at hret
  have habi := liftFnAtom_sound_tail_gotAt_sp_on (fun _ _ => True)
    encLenV1StateAtom spqrV1StateEncLenMachCFG hints' spqrV1StateEncLenIR
    (fun _ => callees) irSpec bridgeAbi entryBin
    hcode (fun t ht => by cases ht) hdecGotAt hall64' rfl (v1_callees_liveVen hpl) hbridge
    (fun _ _ _ _ _ => trivial)
    (fun _ ab args _ => by
      have hall : spqrV1StateEncLenIR.allocas = [] := rfl
      rw [hall]
      rcases args with _ | ⟨v0, _ | _⟩
      · simp only [irSpec]; exact VDec.IR.IRReaches.pure_left False.elim
      · cases v0 with
        | i64 a0 =>
          simp only [irSpec]
          refine VDec.IR.IRReaches.conseq (P' := ⌜a0 = selfPtr ∧ V1State.encodedLen pb < 2 ^ 63⌝ ∗
              (V1StatePBOwn block selfPtr dq pb ∗ ctx))
            (by dsimp only [allocasUninit]; sep_perm)
            (VDec.IR.IRReaches.pure_left fun ⟨ha0, hfit⟩ => ?_)
          subst a0
          have hwp : (V1StatePBOwn block selfPtr dq pb ∗ ctx) ⊢
              wpBlock onExit cfg spqrV1StateEncLenIR ab (v1PostOf block selfPtr dq pb)
                0 [.i64 selfPtr] (v1PostOf block selfPtr dq pb) := by
            refine Entails.trans (sepConj_mono_left ctx ?_) (sepImp_mp _ _)
            rcases pb with ⟨innerState⟩
            cases innerState with
            | none => exact arm_none_ok selfPtr
            | some inner =>
              cases inner with
              | keysUnsampled v => exact arm_keysUnsampled_ok selfPtr v hctx hfit
              | keysSampled v => exact arm_keysSampled_ok selfPtr v hctx hfit
              | headerSent v => exact arm_headerSent_ok selfPtr v hpl hctx hfit
              | ct1Received v => exact arm_ct1Received_ok selfPtr v hctx hfit
              | ekSentCt1Received v => exact arm_ekSentCt1Received_ok selfPtr v hctx hfit
              | noHeaderReceived v => exact arm_noHeaderReceived_ok selfPtr v hctx hfit
              | headerReceived v => exact arm_headerReceived_ok selfPtr v hctx hfit
              | ct1Sampled v => exact arm_ct1Sampled_ok selfPtr v hpl hctx hfit
              | ekReceivedCt1Sampled v => exact arm_ekReceivedCt1Sampled_ok selfPtr v hctx hfit
              | ct1Acknowledged v => exact arm_ct1Acknowledged_ok selfPtr v hctx hfit
              | ct2Sampled v => exact arm_ct2Sampled_ok selfPtr v hctx hfit
          have hir := wpBlock_sound hwp
          rw [hall, List.isEmpty_nil] at hir
          refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
          · simp only [↓reduceIte, allocasUninit, AtomSep.sepConj_emp]; exact Entails.rfl
          · simp only [allocasUninit, AtomSep.sepConj_emp]; exact Entails.rfl
        | _ => simp only [irSpec]; exact VDec.IR.IRReaches.pure_left False.elim
      · simp only [irSpec]; exact VDec.IR.IRReaches.pure_left False.elim)
    (fun _ => v2CalleeEnv_calleeAddrOk)
  rw [show (BitVec.ofNat 64 spqrV1StateEncLenMachCFG.entryOff) = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  dsimp only [bridgeAbi]; sep_perm

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLen
