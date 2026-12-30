/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase
public import LibsignalBinary.Proofs.Spqr.ProtoDropPb -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `pqrpb::chunked::*` & `Option<InnerState>` Drop Glues (`ProtoDropInner`)

Proves `0-sorry` `AbiCallOk` (`StatesDefs.dropGlueSpec`) contracts in `LibsignalBinary`
for 6 protobuf `drop_glue` atoms:
`pqrpb::chunked::{Ct1Received, KeysSampled, HeaderSent, HeaderReceived, NoHeaderReceived, EkSentCt1Received}`
(5 atoms) and `Option<pqrpb::v1_state::InnerState>` (`V1StatePBOwn`, `0xe0 = 224` B).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDropInner
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Entails MachineRegs Dfrac CalleeSavedPreserved emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt emp_sepConj
  sepConj_assoc sepConj_mono_left pure_sepConj_intro_left sepExists_intro sepExists_sepConj_left
  bupd_frame_r pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder V1State
  pbToProtoPolyEncoder pbToProtoPolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  OptUnchunkedHeaderReceivedPBOwn UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn UnchunkedCt2SentPBOwn
  OptUnchunkedCt2SentPBOwn ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (dropGluePbChunkedHeaderSentAtom dropGluePbChunkedCt1ReceivedAtom
  dropGluePbChunkedHeaderReceivedAtom dropGluePbChunkedNoHeaderReceivedAtom dropGluePbChunkedEkSentCt1ReceivedAtom
  dropGluePbInnerStateAtom dropGluePbInnerStateJtAtom ProtoDropPlacement ProtoDropCodeCtx
  dealloc_no_refund_ok dropGlueFixedSpec dropGlue_of_fixed fixed_of_dropGlue reaches_with_roData
  cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero callee_saved_regs_eq)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (DeallocOk CsAboveX22 cs22_step cs22_call cs22_of_cs
  patchCsRegs cs_patched cs_step1 cs_call0 cs_call1 join_cs reaches_join_pc addr_add_nat_add
  uninit_split2 uninit_split3 regs_with_sp_x19 regs_with_sp_x19_x20 regs_with_sp_x19_x20_x21_x22 ofNat64_eq_one_iff
  ofNat64_sub_one add_ofNat_bound reaches_bind_ctx reaches_open_niche reaches_open_byteVec
  reaches_open_nestedVec reaches_unpeek reaches_peek_protoPolyEncoder reaches_forget_ptsTo
  reaches_merge_uninit reaches_forget_u64 reaches_forget_vecHdr24 reaches_forget_niche_tail
  drop_glue_proto_poly_encoder_fixed_ok drop_glue_pb_unchunked_5vec_fixed_ok)

/-! ## 1. Peek/Unpeek, BitVec Branch Lemmas, & Shared `pqrpb::chunked` Macros -/

theorem regs_with_sp_x0 {rb : MachineRegs} {sp x0 : BitVec 64} (hsp : rb.sp = sp) (hx0 : rb.x0 = x0) :
    rb = { rb with sp := sp, x0 := x0 } := by cases rb; subst hsp hx0; rfl
theorem reaches_congr_pc {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} (hpc : pc = pc') (h : Reaches onExit pc' P post) : Reaches onExit pc P post := hpc ▸ h
theorem emp_right_elim (A : SepProp) : A ∗ emp ⊢ A :=
  Entails.trans (by sep_perm : A ∗ emp ⊢ emp ∗ A) (Entails.of_eq (emp_sepConj A))
theorem discard_ptsTo_elim (roAddr : BitVec 64) (roBytes : List (BitVec 8)) :
    ptsTo roAddr .discarded roBytes ⊢ emp :=
  Entails.trans (Entails.of_eq (emp_sepConj _).symm) (AtomSep.sepConj_elim_left emp _)

syntax "kill_ro_entails " term ", " term : tactic
macro_rules
  | `(tactic| kill_ro_entails $a, $b) => `(tactic|
      first
      | exact discard_ptsTo_elim $a $b
      | refine Entails.trans (sepConj_mono_left _ (by kill_ro_entails $a, $b))
          (by first | exact Entails.of_eq (emp_sepConj _) | exact Entails.rfl)
      | refine Entails.trans (AtomSep.sepConj_mono_right _ (by kill_ro_entails $a, $b))
          (by first | exact emp_right_elim _ | exact Entails.rfl))
theorem reaches_join_x0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (joinPc sp0 x0 : BitVec 64) (rb0 : MachineRegs) {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hstep : (∀ rb, rb.sp = sp0 → rb.x0 = x0 → CsAboveX22 rb0 rb →
        Reaches onExit joinPc (regsOwn rb ∗ Q) post) → Reaches onExit pc P post)
    (hcont : ∀ rb, rb.sp = sp0 → rb.x0 = x0 → CsAboveX22 rb0 rb →
      Reaches onExit joinPc (regsOwn rb ∗ Q) post) : Reaches onExit pc P post := hstep hcont
theorem reaches_join_x19 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (joinPc sp0 x19 : BitVec 64) (rb0 : MachineRegs) {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hstep : (∀ rb, rb.sp = sp0 → rb.x19 = x19 → CsAboveX22 rb0 rb →
        Reaches onExit joinPc (regsOwn rb ∗ Q) post) → Reaches onExit pc P post)
    (hcont : ∀ rb, rb.sp = sp0 → rb.x19 = x19 → CsAboveX22 rb0 rb →
      Reaches onExit joinPc (regsOwn rb ∗ Q) post) : Reaches onExit pc P post := hstep hcont
theorem decide_xor_sign_lt_11_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    decide (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64 < 11#64) = false := by
  rw [decide_eq_false_iff_not, BitVec.lt_def]
  have h63 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hcap]
  intro hlt; change _ < 11 at hlt
  have hf := Nat.testBit_lt_two_pow (x := (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat) (i := 63) (by omega)
  exact Bool.false_ne_true (hf.symm.trans h63)
theorem slt_pos_cap_one_false {cap : Nat} (hpos : 0 < cap) (hcap : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
  rw [BitVec.slt, decide_eq_false_iff_not]; change ¬ ((BitVec.ofNat 64 cap).toInt < 1)
  simp only [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
  split_ifs <;> omega
theorem reaches_peek_byteVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrByteVecOwn block p .full bs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrByteVecOwn block p .full bs) →
      Reaches onExit pc (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrByteVecOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hpure => ?_
  let tailOwn : SepProp := ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ (if (Dfrac.full : Dfrac) = .full then
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))
  have hrepack : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ tailOwn) ⊢ SpqrByteVecOwn block p .full bs := by
    dsimp only [SpqrByteVecOwn, tailOwn]; refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr); exact pure_sepConj_intro_left hpure (by sep_perm)
  exact Reaches.mono_pre (by dsimp only [tailOwn]; sep_perm) (hk cap tailOwn (by omega) hrepack)
theorem reaches_forget_polyDecoderPb_shell {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) (pn ps : BitVec 32) (ic : BitVec 8)
    {pad : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 0x18#64) .full pn ∗ ptsToU32 (p + 0x1c#64) .full ps ∗ ptsToU8 (p + 0x20#64) .full ic ∗
      ptsTo (p + 0x21#64) .full pad) ∗ R) (hpad : pad.length = 7)
    (hk : Reaches onExit pc (ptsToUninit p 40 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; refine reaches_forget_vecHdr24 p w0 w1 w2 (by sep_frame; exact Entails.rfl) ?_
  forget_pts (p + 0x18#64), 4, (by simp); forget_pts (p + 0x1c#64), 4, (by simp)
  forget_pts (p + 0x20#64), 1, (by simp); forget_pts (p + 0x21#64), 7, hpad
  merge_uninit p, 24, 4; merge_uninit p, 28, 4; merge_uninit p, 32, 1; merge_uninit p, 33, 7
  exact Reaches.mono_pre (by sep_frame) hk

set_option hygiene false in
local macro "step_opt_poly_enc_mid" callerAtom:term "," rbFrame:ident "," encPtr:term "," optEnc:term ","
    cmnOff:num "," callOff:num "," nextOff:num : tactic =>
  `(tactic| join_at $callerAtom, $nextOff, $rbFrame =>
    cases _henc : $optEnc with
    | none =>
      dsimp only [OptPolyEncoderPBOwn]; open_niche $encPtr, vecNoneNicheWord, 48
      sym_steps to $nextOff; forget_niche $encPtr, vecNoneNicheWord, 56; close_join_nocall $rbFrame, _hnext
    | some pb =>
      dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn]
      refine reaches_peek_protoPolyEncoder $encPtr (pbToProtoPolyEncoder pb)
        (by sep_frame; exact Entails.rfl) fun cap encRest hcap63 hrepack => ?_
      sym_steps to $cmnOff; sym_branch hcmn_e
      · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn_e; exact Bool.false_ne_true hcmn_e
      · sym_steps to $callOff; unpeek hrepack
        sym_call (drop_glue_proto_poly_encoder_fixed_ok m $encPtr (pbToProtoPolyEncoder pb) physAvail slotsAvail deallocSN hpl hctx hdealloc)
        (try sym_steps to $nextOff); close_join_call $rbFrame, hcs, _hnext)
set_option hygiene false in
local macro "step_opt_poly_enc_tail_fixed" encPtr:term "," callArgPtr:term ","
    optEnc:term "," cmnOff:num "," callOff:num "," retOff:num : tactic =>
  `(tactic| (
    cases _henc : $optEnc with
    | none =>
      dsimp only [OptPolyEncoderPBOwn]; open_niche $encPtr, vecNoneNicheWord, 48
      sym_steps to $retOff; sym_stack_free; forget_niche $encPtr, vecNoneNicheWord, 56; sym_ret
    | some pb =>
      dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn]
      refine reaches_peek_protoPolyEncoder $encPtr (pbToProtoPolyEncoder pb)
        (by sep_frame; exact Entails.rfl) fun cap _ hcap63 hrepack => ?_
      sym_steps to $cmnOff; sym_branch hcmn_e
      · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn_e; exact Bool.false_ne_true hcmn_e
      · sym_steps to $callOff; sym_stack_free; unpeek hrepack
        have _ha : $callArgPtr = $encPtr := by (try rw [BitVec.add_assoc]); rfl
        sym_call (_ha ▸ drop_glue_proto_poly_encoder_fixed_ok m $encPtr
          (pbToProtoPolyEncoder pb) physAvail slotsAvail deallocSN hpl hctx hdealloc)))
set_option hygiene false in
local macro "step_niche2_auth56" callerAtom:term "," rbFrame:ident "," ucPtr:term "," optAuth:term ","
    epVal:term "," cmn2Off:num "," cmn1Off:num "," cbzRkOff:num "," callRkOff:num ","
    cbzMkOff:num "," callMkOff:num "," doneOff:num : tactic =>
  `(tactic| join_at $callerAtom, $doneOff, $rbFrame =>
    forget_u64 ($ucPtr + 0x30#64), $epVal
    cases _hua : $optAuth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]; open_niche $ucPtr, vecNoneNicheWord, 40; sym_steps to $doneOff
      forget_niche $ucPtr, vecNoneNicheWord, 48; merge_uninit $ucPtr, 48, 8; close_join_nocall $rbFrame, _hnext
    | some auth =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; sym_open_inv
      refine reaches_open_byteVec $ucPtr auth.rootKey (by sep_frame; exact Entails.rfl) fun cap_rk buf_rk hlen_rk hcap_rk _ _ => ?_
      sym_steps to $cmn2Off; sym_branch hcmn2
      · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 2) (by decide) (by decide)] at hcmn2; exact Bool.false_ne_true hcmn2
      · sym_steps to $cmn1Off; sym_branch hcmn1
        · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)] at hcmn1; exact Bool.false_ne_true hcmn1
        · sym_steps to $cbzRkOff
          step_vec_after_cap $callerAtom, $rbFrame, $ucPtr, auth.rootKey, cap_rk, buf_rk, hlen_rk, hcap_rk, $callRkOff
          step_inline_vec $callerAtom, $rbFrame, ($ucPtr + 24#64), auth.macKey, $cbzMkOff, $callMkOff, $doneOff
          merge_uninit $ucPtr, 24, 24; merge_uninit $ucPtr, 48, 8; close_join_nocall $rbFrame, _hnext)
set_option hygiene false in
local macro "finish_opt_poly_decoder_pb" totSN:term "," callerAtom:term "," decPtr:term "," optDec:term ","
    cmnBeqOff:num "," cbzLenOff:num "," latchOff:num "," latchBeqOff:num ","
    bodyOff:num "," callOff:num "," outerFreeOff:num "," tailCallOff:num "," retOff:num : tactic =>
  `(tactic| (
    cases _hdec : $optDec with
    | none =>
      dsimp only [OptPolyDecoderPBOwn]; open_niche $decPtr, vecNoneNicheWord, 32
      sym_steps to $retOff; sym_stack_free; forget_niche $decPtr, vecNoneNicheWord, 40; sym_ret
    | some dec =>
      dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn]
      generalize pbToProtoPolyDecoder dec = pdec; dsimp only [ProtoPolyDecoderOwn]; sym_open_inv
      have hpad_len : pad.length = 7 := by assumption
      refine reaches_open_nestedVec $decPtr pdec.pts (by sep_frame; exact Entails.rfl) fun cap bufPtr hlen_pts hc24 _ _ _ => ?_
      have hcap63 : cap < 2 ^ 63 := by omega
      sym_steps to $cmnBeqOff; sym_branch hcmn_dec
      · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn_dec; exact Bool.false_ne_true hcmn_dec
      · cases hpts : pdec.pts with
        | nil =>
          simp only [hpts, List.length_nil] at hlen_pts ⊢; sym_steps to $outerFreeOff; sym_branch hcbz_cap
          · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz_cap with rfl; simp only [ite_true]; sym_steps to $retOff
            sym_stack_free; refine reaches_forget_polyDecoderPb_shell $decPtr _ _ _ _ _ _ (by sep_frame; exact Entails.rfl) hpad_len ?_; sym_ret
          · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_cap
            simp only [hc_ne, ite_false, SpqrByteVecSliceOwn, emp_sepConj, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero]
            sym_steps to $tailCallOff; sym_stack_free
            refine reaches_forget_polyDecoderPb_shell $decPtr _ _ _ _ _ _ (by sep_frame; exact Entails.rfl) hpad_len ?_
            sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
        | cons v rest =>
          rw [hpts] at hlen_pts; have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hlen_pts; omega
          simp only [hc_ne, ite_false]; sym_steps to $cbzLenOff; sym_branch hcbz_len
          · exfalso; simp only [List.length_cons] at hlen_pts hcbz_len; have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz_len; omega
          · sym_steps to $bodyOff; dsimp only [SpqrByteVecSliceOwn]; sym_bind_regs rbLoop0
            run_vec_slice_loop (rb0.sp - 48#64), ($totSN - 48), $callerAtom, bufPtr, (BitVec.ofNat 64 cap),
              v, rest, bufPtr, rbLoop0,
              (by first | exact {} | exact cs22_step ‹CsAboveX22 rb0 _› {} | exact cs22_step (cs22_of_cs {} ‹CalleeSavedPreserved _ _›) {}),
              $bodyOff, $latchOff, $latchBeqOff, $callOff, $outerFreeOff
            sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; unfold CsAboveX22 at hcs'
            (conv in regsOwn rb' => rw [regs_with_sp_x19_x20 hsp' hx19' hx20']); sym_branch hcbz_cap
            · exfalso; exact hc_ne ((cap_ofNat64_eq_zero_iff hcap63).mp hcbz_cap)
            · merge_uninit bufPtr, ((v :: rest).length * 24), ((cap - (v :: rest).length) * 24)
              rw [show (v :: rest).length * 24 + (cap - (v :: rest).length) * 24 = cap * 24 by
                have := Nat.add_sub_of_le hlen_pts; rw [← Nat.add_mul, this]]
              sym_steps to $tailCallOff; sym_stack_free
              refine reaches_forget_polyDecoderPb_shell $decPtr _ _ _ _ _ _ (by sep_frame; exact Entails.rfl) hpad_len ?_
              sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)))

set_option hygiene false in
local macro "join_x19_at" callerAtom:term "," nextOff:term "," hcs22Out:ident "," hcsRawOut:ident " => " stepTac:tacticSeq : tactic =>
  `(tactic| (
    refine reaches_join_x19 (pl.atomAddr ($callerAtom).id + BitVec.ofNat 64 ($nextOff))
      (rb0.sp - 48#64) rb0.x0 rb0 (fun _hnx => by $stepTac) (fun _rbJ _hspJ _hx19J $hcs22Out => ?_)
    have $hcsRawOut : CalleeSavedPreserved
      { rb0 with x19 := _rbJ.x19, x20 := _rbJ.x20, x21 := _rbJ.x21, x22 := _rbJ.x22,
                 x29 := _rbJ.x29, sp := _rbJ.sp } _rbJ := $hcs22Out
    (conv in regsOwn _rbJ => rw [regs_with_sp_x19 _hspJ _hx19J])))
set_option hygiene false in
local macro "step_uc_1vec_auth" callerAtom:term "," rbFrame:ident "," ptr:term "," v0Val:term ","
    optAuth:term "," epVal:term : tactic =>
  `(tactic| (
    refine reaches_open_byteVec $ptr ($v0Val) (by sep_frame; exact Entails.rfl) fun cap_u0 buf_u0 hlen_u0 hcap_u0 _ _ => ?_
    let rbFrameU : MachineRegs := { $rbFrame with x20 := BitVec.ofNat 64 cap_u0 }
    sym_steps to 0x1c; sym_branch hcmn_u
    { exfalso; rw [ofNat64_add_k_ne_zero hcap_u0 (k := 1) (by decide) (by decide)] at hcmn_u; exact Bool.false_ne_true hcmn_u }
    step_inline_opt_auth $callerAtom, rbFrameU, ($ptr + 0x18#64), $optAuth, 0x28, 0x2c, 0x38, 0x40, 0x4c, 0x50
    step_vec_after_cap $callerAtom, rbFrameU, $ptr, $v0Val, cap_u0, buf_u0, hlen_u0, hcap_u0, 0x60
    forget_u64 ($ptr + 0x48#64), $epVal; merge_uninit $ptr, 24, 48; merge_uninit $ptr, 72, 8))
set_option hygiene false in
local macro "step_uc_2vec_auth" callerAtom:term "," rbFrame:ident "," ptr:term "," v0Val:term ","
    v1Val:term "," optAuth:term "," epVal:term "," cmnUOff:num "," cmnAOff:num "," cbzA1:num ","
    callA1:num "," cbzA2:num "," callA2:num "," cbzU0:num "," callU0:num "," cbzU1:num ","
    callU1:num "," doneOff:num : tactic =>
  `(tactic| (
    refine reaches_open_byteVec $ptr ($v0Val) (by sep_frame; exact Entails.rfl) fun cap_u0 buf_u0 hlen_u0 hcap_u0 _ _ => ?_
    let rbFrameU : MachineRegs := { $rbFrame with x20 := BitVec.ofNat 64 cap_u0 }
    sym_steps to $cmnUOff; sym_branch hcmn_u
    { exfalso; rw [ofNat64_add_k_ne_zero hcap_u0 (k := 1) (by decide) (by decide)] at hcmn_u; exact Bool.false_ne_true hcmn_u }
    step_inline_opt_auth $callerAtom, rbFrameU, ($ptr + 0x30#64), $optAuth, $cmnAOff, $cbzA1, $callA1, $cbzA2, $callA2, $cbzU0
    step_vec_after_cap $callerAtom, rbFrameU, $ptr, $v0Val, cap_u0, buf_u0, hlen_u0, hcap_u0, $callU0
    step_inline_vec $callerAtom, rbFrameU, ($ptr + 0x18#64), $v1Val, $cbzU1, $callU1, $doneOff
    forget_u64 ($ptr + 0x60#64), $epVal; merge_uninit $ptr, 24, 24; merge_uninit $ptr, 48, 48; merge_uninit $ptr, 96, 8))

/-! ## 2. Protobuf `pqrpb::chunked::*` Drop Glues (5 Atoms) -/

section PbChunked
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

theorem drop_glue_pb_chunked_2vec_enc_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (ucOwn : SepProp) (huc_cases :
      (ucOwn = (∃ₛ tail, ⌜ptr.toNat + 0x68 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
        ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail)) ∨
      (∃ (v0 v1 : List (BitVec 8)) (optAuth : Option ProtoAuthenticator) (ep : BitVec 64),
        ucOwn = (⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block ptr .full v0 ∗
          SpqrByteVecOwn m.Block (ptr + 0x18#64) .full v1 ∗
          OptProtoAuthenticatorOwn m.Block (ptr + 0x30#64) .full optAuth ∗ ptsToU64 (ptr + 0x60#64) .full ep)))
    (optEnc : Option PolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbChunkedCt1ReceivedAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0xa0
        (⌜ptr.toNat + 0xa0 ≤ 2 ^ 64⌝ ∗ ucOwn ∗ OptPolyEncoderPBOwn m.Block (ptr + 0x68#64) .full optEnc)
        physAvail slotsAvail (48 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbChunkedCt1ReceivedAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_pb_ch_ct1_recv 0x34 (by simp); have hv2 := hpl.ven_pb_ch_ct1_recv 0x48 (by simp)
  have hv3 := hpl.ven_pb_ch_ct1_recv 0x5c (by simp); have hv4 := hpl.ven_pb_ch_ct1_recv 0x70 (by simp); have hv5 := hpl.ven_pb_ch_ct1_recv 0x8c (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; rw [show (0xa0 : Nat) = 104 + 0x38 from rfl, uninit_split2 rb0.x0 104 0x38]; sym_stack_alloc 32
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  rcases huc_cases with rfl | ⟨v0, v1, optAuth, ep, rfl⟩
  · sym_open_inv; sym_steps to 0x74; forget_niche rb0.x0, vecNoneNicheWord, 104
    step_opt_poly_enc_tail_fixed (rb0.x0 + 0x68#64), (rb0.x0 + 0x68#64), optEnc, 0x7c, 0x8c, 0x98
  · sym_open_inv
    step_uc_2vec_auth dropGluePbChunkedCt1ReceivedAtom, rbFrame, rb0.x0, v0, v1, optAuth, ep,
      0x18, 0x24, 0x28, 0x34, 0x3c, 0x48, 0x4c, 0x5c, 0x64, 0x70, 0x74
    step_opt_poly_enc_tail_fixed (rb0.x0 + 0x68#64), (rb0.x0 + 0x68#64), optEnc, 0x7c, 0x8c, 0x98

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::chunked::Ct1Received` (`0xa0 = 160` B). -/
theorem drop_glue_pb_chunked_ct1_received_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.Ct1Received) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbChunkedCt1ReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xa0 (ChunkedCt1ReceivedPBOwn m.Block ptr .full v) physAvail slotsAvail (48 + deallocSN)) := by
  apply dropGlue_of_fixed; refine drop_glue_pb_chunked_2vec_enc_fixed_ok m ptr _ ?_ v.sendingEk physAvail slotsAvail deallocSN hpl hctx hdealloc
  cases v.uc with | none => exact Or.inl rfl | some u => exact Or.inr ⟨u.dk, u.ct1, u.auth, u.epoch, rfl⟩
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::chunked::KeysSampled` (`0xa0 = 160` B). -/
theorem drop_glue_pb_chunked_keys_sampled_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.KeysSampled) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbChunkedCt1ReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xa0 (ChunkedKeysSampledPBOwn m.Block ptr .full v) physAvail slotsAvail (48 + deallocSN)) := by
  apply dropGlue_of_fixed; refine drop_glue_pb_chunked_2vec_enc_fixed_ok m ptr _ ?_ v.sendingHdr physAvail slotsAvail deallocSN hpl hctx hdealloc
  cases v.uc with | none => exact Or.inl rfl | some u => exact Or.inr ⟨u.ek, u.dk, u.auth, u.epoch, rfl⟩

set_option maxHeartbeats 350000 in
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::chunked::HeaderSent` (`0xb0 = 176` B). -/
theorem drop_glue_pb_chunked_header_sent_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.HeaderSent) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbChunkedHeaderSentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xb0 (ChunkedHeaderSentPBOwn m.Block ptr .full v) physAvail slotsAvail (96 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbChunkedHeaderSentAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_pb_ch_hdr_sent 0x38 (by simp); have hv2 := hpl.ven_pb_ch_hdr_sent 0x4c (by simp); have hv3 := hpl.ven_pb_ch_hdr_sent 0x60 (by simp)
  have hv4 := hpl.ven_pb_ch_hdr_sent 0x74 (by simp); have hv5 := hpl.ven_pb_ch_hdr_sent 0xb0 (by simp); have hv6 := hpl.ven_pb_ch_hdr_sent 0xd8 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedHeaderSentPBOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; rw [show (0xb0 : Nat) = 80 + 56 + 40 from rfl, uninit_split3 rb0.x0 80 56 40]
  sym_stack_alloc 48; sym_steps to 0x10
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 }
  join_x19_at dropGluePbChunkedHeaderSentAtom, 0x64, hcsU, _hcsURaw =>
    cases v.uc with
    | none =>
      dsimp only [OptUnchunkedEkSentPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 72; sym_steps to 0x64
      forget_niche rb0.x0, vecNoneNicheWord, 80; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
    | some u =>
      dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; sym_open_inv
      step_uc_1vec_auth dropGluePbChunkedHeaderSentAtom, rbFrame, rb0.x0, u.dk, u.auth, u.epoch
      sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_of_cs {} _hcsP))
  sym_bind_regs rbMid
  step_opt_poly_enc_mid dropGluePbChunkedHeaderSentAtom, rbMid, (rb0.x0 + 0x50#64), v.sendingEk, 0x70, 0x74, 0x78
  have _ : CsAboveX22 rb0 (patchCsRegs rbMid _rbJoin) := cs22_call (cs22_step hcsU {}) _hcsP
  finish_opt_poly_decoder_pb (96 + deallocSN), dropGluePbChunkedHeaderSentAtom, (rb0.x0 + 0x88#64),
    v.receivingCt1, 0x80, 0x88, 0x94, 0x9c, 0xa0, 0xb0, 0xb8, 0xd8, 0xe8

set_option maxHeartbeats 350000 in
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::chunked::HeaderReceived` (`0x78 = 120` B). -/
theorem drop_glue_pb_chunked_header_received_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.HeaderReceived) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbChunkedHeaderReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x78 (ChunkedHeaderReceivedPBOwn m.Block ptr .full v) physAvail slotsAvail (48 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbChunkedHeaderReceivedAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_pb_ch_hdr_recv 0x38 (by simp); have hv2 := hpl.ven_pb_ch_hdr_recv 0x4c (by simp)
  have hv3 := hpl.ven_pb_ch_hdr_recv 0x60 (by simp); have hv4 := hpl.ven_pb_ch_hdr_recv 0x9c (by simp); have hv5 := hpl.ven_pb_ch_hdr_recv 0xc4 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedHeaderReceivedPBOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; rw [show (0x78 : Nat) = 80 + 40 from rfl, uninit_split2 rb0.x0 80 40]
  sym_stack_alloc 48; sym_steps to 0x10
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 }
  join_x19_at dropGluePbChunkedHeaderReceivedAtom, 0x64, _hcsU, _hcsURaw =>
    cases v.uc with
    | none =>
      dsimp only [OptUnchunkedHeaderReceivedPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 72; sym_steps to 0x64
      forget_niche rb0.x0, vecNoneNicheWord, 80; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
    | some u =>
      dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]; sym_open_inv
      step_uc_1vec_auth dropGluePbChunkedHeaderReceivedAtom, rbFrame, rb0.x0, u.hdr, u.auth, u.epoch
      sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_of_cs {} _hcsP))
  finish_opt_poly_decoder_pb (48 + deallocSN), dropGluePbChunkedHeaderReceivedAtom, (rb0.x0 + 0x50#64),
    v.receivingEk, 0x6c, 0x74, 0x80, 0x88, 0x8c, 0x9c, 0xa4, 0xc4, 0xd4

set_option maxHeartbeats 350000 in
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::chunked::NoHeaderReceived` (`0x60 = 96` B). -/
theorem drop_glue_pb_chunked_no_header_received_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.NoHeaderReceived) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbChunkedNoHeaderReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x60 (ChunkedNoHeaderReceivedPBOwn m.Block ptr .full v) physAvail slotsAvail (48 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbChunkedNoHeaderReceivedAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_pb_ch_no_hdr 0x34 (by simp); have hv2 := hpl.ven_pb_ch_no_hdr 0x48 (by simp)
  have hv3 := hpl.ven_pb_ch_no_hdr 0x84 (by simp); have hv4 := hpl.ven_pb_ch_no_hdr 0xac (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedNoHeaderReceivedPBOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; rw [show (0x60 : Nat) = 40 + 56 from rfl, uninit_split2 rb0.x0 40 56]
  sym_stack_alloc 48; sym_steps to 0x10
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 }
  join_x19_at dropGluePbChunkedNoHeaderReceivedAtom, 0x4c, _hcsU, _hcsURaw =>
    cases v.uc with
    | none =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]; open_niche (rb0.x0 + 0x28#64), nicheMinus2Word, 48
      sym_steps to 0x4c; forget_niche (rb0.x0 + 0x28#64), nicheMinus2Word, 56; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
    | some u =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]; sym_open_inv
      step_niche2_auth56 dropGluePbChunkedNoHeaderReceivedAtom, rbFrame, (rb0.x0 + 0x28#64), u.auth, u.epoch,
        0x1c, 0x24, 0x28, 0x34, 0x3c, 0x48, 0x4c
      sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_of_cs {} _hcsP))
  finish_opt_poly_decoder_pb (48 + deallocSN), dropGluePbChunkedNoHeaderReceivedAtom, rb0.x0,
    v.receivingHdr, 0x54, 0x5c, 0x68, 0x70, 0x74, 0x84, 0x8c, 0xac, 0xbc

set_option maxHeartbeats 350000 in
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::chunked::EkSentCt1Received` (`0x90 = 144` B). -/
theorem drop_glue_pb_chunked_ek_sent_ct1_received_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.EkSentCt1Received) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbChunkedEkSentCt1ReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x90 (ChunkedEkSentCt1ReceivedPBOwn m.Block ptr .full v) physAvail slotsAvail (48 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbChunkedEkSentCt1ReceivedAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_pb_ch_ek_ct1 0x38 (by simp); have hv2 := hpl.ven_pb_ch_ek_ct1 0x4c (by simp); have hv3 := hpl.ven_pb_ch_ek_ct1 0x60 (by simp)
  have hv4 := hpl.ven_pb_ch_ek_ct1 0x74 (by simp); have hv5 := hpl.ven_pb_ch_ek_ct1 0xb0 (by simp); have hv6 := hpl.ven_pb_ch_ek_ct1 0xd8 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedEkSentCt1ReceivedPBOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; rw [show (0x90 : Nat) = 104 + 40 from rfl, uninit_split2 rb0.x0 104 40]
  sym_stack_alloc 48; sym_steps to 0x10
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 }
  join_x19_at dropGluePbChunkedEkSentCt1ReceivedAtom, 0x78, _hcsU, _hcsURaw =>
    cases v.uc with
    | none =>
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 96; sym_steps to 0x78
      forget_niche rb0.x0, vecNoneNicheWord, 104; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
    | some u =>
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]; sym_open_inv
      step_uc_2vec_auth dropGluePbChunkedEkSentCt1ReceivedAtom, rbFrame, rb0.x0, u.dk, u.ct1, u.auth, u.epoch,
        0x1c, 0x28, 0x2c, 0x38, 0x40, 0x4c, 0x50, 0x60, 0x68, 0x74, 0x78
      sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_of_cs {} _hcsP))
  finish_opt_poly_decoder_pb (48 + deallocSN), dropGluePbChunkedEkSentCt1ReceivedAtom, (rb0.x0 + 0x68#64),
    v.receivingCt2, 0x80, 0x88, 0x94, 0x9c, 0xa0, 0xb0, 0xb8, 0xd8, 0xe8
end PbChunked

/-! ## 3. `Option<pqrpb::v1_state::InnerState>` (`V1StatePBOwn`) Drop Glue (1 Atom) -/

set_option hygiene false in
local macro "join_x0_at" nextOff:term "," hcs22Out:ident "," hcsRawOut:ident " => " stepTac:tacticSeq : tactic =>
  `(tactic| (
    refine reaches_join_x0 (pl.atomAddr dropGluePbInnerStateAtom.id + BitVec.ofNat 64 ($nextOff))
      (rb0.sp - 48#64) rb0.x0 rb0 (fun _hnx => by $stepTac) (fun _rbJ _hspJ _hx0J $hcs22Out => ?_)
    have $hcsRawOut : CalleeSavedPreserved
      { rb0 with x19 := _rbJ.x19, x20 := _rbJ.x20, x21 := _rbJ.x21, x22 := _rbJ.x22,
                 x29 := _rbJ.x29, sp := _rbJ.sp } _rbJ := $hcs22Out
    (conv in regsOwn _rbJ => rw [regs_with_sp_x0 _hspJ _hx0J])))
set_option hygiene false in
local macro "step_inner_jt" nSteps:num "," armOff:num : tactic =>
  `(tactic| (
    refine reaches_with_roData (by rw [pers_dup ctx]; sep_perm) hcode hro (fun _hctx_sub _hcode_ro _hro_bnd => ?_)
    sym_steps $nSteps
    refine reaches_congr_pc (pc' := pl.atomAddr dropGluePbInnerStateAtom.id + BitVec.ofNat 64 $armOff)
      (by (try rw [BitVec.add_assoc]); rfl) ?_
    clear _hctx_sub _hcode_ro _hro_bnd
    refine Reaches.mono_pre (by kill_ro_entails (pl.atomAddr dropGluePbInnerStateJtAtom.id), dropGluePbInnerStateJtAtom.bytes) ?_))
set_option hygiene false in
local macro "tail_inner_arm" bodySz:num "," tailSz:num "," tagVal:term "," armOff:num "," callOff:num "," thmTerm:term : tactic =>
  `(tactic| (
    dsimp only [V1StatePBOwn]; sym_open_inv; rw [show (0xe0 : Nat) = 8 + $bodySz + $tailSz from rfl, uninit_split3 rb0.x0 8 $bodySz $tailSz]
    step_inner_jt 15, $armOff; forget_u64 rb0.x0, $tagVal
    forget_pts (rb0.x0 + BitVec.ofNat 64 (8 + $bodySz)), $tailSz, ‹tail.length = $tailSz›
    sym_steps to $callOff; sym_stack_free; sym_call ($thmTerm)))
set_option hygiene false in
local macro "step_x0_vec_after_cap" elemPtr:term "," vecVal:term "," capVar:ident "," bufVar:ident ","
    hlenVar:ident "," hcapVar:ident "," cbzOff:num "," callOff:num "," joinOff:num ","
    csPrev:term "," hcs22Out:ident "," hcsRawOut:ident : tactic =>
  `(tactic| join_x0_at $joinOff, $hcs22Out, $hcsRawOut =>
    sym_steps to $cbzOff; sym_branch hcbz_v
    · rcases (cap_ofNat64_eq_zero_iff $hcapVar).mp hcbz_v with rfl; simp only [ite_true]; forget_hdr24 $elemPtr
      sym_bind_regs rbCur; exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_step $csPrev {}))
    · have hc_ne : $capVar ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      have _ := $hlenVar; simp only [hc_ne, ite_false]; forget_pts $bufVar, ($vecVal).length, rfl
      merge_uninit $bufVar, ($vecVal).length, ($capVar - ($vecVal).length)
      rw [show ($vecVal).length + ($capVar - ($vecVal).length) = $capVar by omega]; sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m $bufVar $capVar physAvail slotsAvail deallocSN hdealloc)
      sym_steps to $joinOff; forget_hdr24 $elemPtr; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
        (_hnx rbCur rfl rfl (cs22_step (cs22_call (cs22_step $csPrev {}) (cs_patched hcs)) {})))
set_option hygiene false in
local macro "step_x0_vec_mid" elemPtr:term "," vecVal:term "," cbzOff:num "," callOff:num ","
    joinOff:num "," csPrev:term "," hcs22Out:ident "," hcsRawOut:ident : tactic =>
  `(tactic| join_x0_at $joinOff, $hcs22Out, $hcsRawOut =>
    refine reaches_open_byteVec $elemPtr ($vecVal) (by sep_frame; exact Entails.rfl) fun cap_v buf_v hlen_v hcap_v _ _ => ?_
    sym_steps to $cbzOff; sym_branch hcbz_v
    · rcases (cap_ofNat64_eq_zero_iff hcap_v).mp hcbz_v with rfl; simp only [ite_true]; forget_hdr24 $elemPtr
      sym_bind_regs rbCur; exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_step $csPrev {}))
    · have hc_ne : cap_v ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      simp only [hc_ne, ite_false]; forget_pts buf_v, ($vecVal).length, rfl
      merge_uninit buf_v, ($vecVal).length, (cap_v - ($vecVal).length)
      rw [show ($vecVal).length + (cap_v - ($vecVal).length) = cap_v by omega]; sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m buf_v cap_v physAvail slotsAvail deallocSN hdealloc)
      sym_steps to $joinOff; forget_hdr24 $elemPtr; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
        (_hnx rbCur rfl rfl (cs22_step (cs22_call (cs22_step $csPrev {}) (cs_patched hcs)) {})))
set_option hygiene false in
local macro "step_inner_uc5vec" optPred:ident "," somePred:ident "," ucExpr:term "," f0:ident "," f1:ident ","
    f2:ident "," cmnOff:num "," callOff:num "," joinOff:num "," hcs22Out:ident "," hcsRawOut:ident : tactic =>
  `(tactic| join_x0_at $joinOff, $hcs22Out, $hcsRawOut =>
    cases _huc : $ucExpr with
    | none =>
      dsimp only [$optPred:ident]; open_niche (rb0.x0 + 8#64), vecNoneNicheWord, 120
      sym_steps to $joinOff; forget_niche (rb0.x0 + 8#64), vecNoneNicheWord, 128; merge_uninit rb0.x0, 8, 128
      sym_bind_regs rbCur; exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
    | some u =>
      dsimp only [$optPred:ident, $somePred:ident]; sym_open_inv
      rw [addr_add_nat_add rb0.x0 8 24, addr_add_nat_add rb0.x0 8 48,
          addr_add_nat_add rb0.x0 8 72, addr_add_nat_add rb0.x0 8 120]
      refine reaches_peek_byteVec (rb0.x0 + 8#64) u.$f0 (by sep_frame; exact Entails.rfl) fun cap0 _ hcap0 hvrep0 => ?_
      sym_steps to $cmnOff; sym_branch hcmn1
      · exfalso; rw [ofNat64_add_k_ne_zero hcap0 (k := 1) (by decide) (by decide)] at hcmn1; exact Bool.false_ne_true hcmn1
      · sym_steps to $callOff; unpeek hvrep0
        sym_call (drop_glue_pb_unchunked_5vec_fixed_ok m (rb0.x0 + 8#64) u.$f0 u.$f1 u.$f2 u.auth u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc)
        sym_steps to $joinOff; merge_uninit rb0.x0, 8, 128; sym_bind_regs rbCur
        exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_step (cs22_call {} (cs_patched hcs)) {})))

section V1InnerArms
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem v1_keys_unsampled_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.KeysUnsampled) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full ⟨some (.keysUnsampled v)⟩) physAvail slotsAvail (96 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbInnerStateAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGluePbInnerStateJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv10c := hpl.ven_pb_inner 0x10c (by simp); have hv130 := hpl.ven_pb_inner 0x130 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec, dropGlueSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn]; sym_stack_alloc 48; sym_steps to 0x10; sym_open_inv
  rw [show (0xe0 : Nat) = 8 + 56 + 160 from rfl, uninit_split3 rb0.x0 8 56 160]
  step_inner_jt 15, 0xe4; forget_u64 rb0.x0, 0x8000000000000000#64; forget_pts (rb0.x0 + 0x40#64), 160, ‹tail.length = 160›
  cases v.uc with
  | none =>
    dsimp only [OptUnchunkedKeysUnsampledPBOwn]; open_niche (rb0.x0 + 8#64), nicheMinus2Word, 48
    sym_steps to 0x28; sym_stack_free; forget_niche (rb0.x0 + 8#64), nicheMinus2Word, 56; sym_ret
  | some u =>
    dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]; sym_open_inv
    forget_u64 ((rb0.x0 + 8#64) + 0x30#64), u.epoch
    cases u.auth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]; open_niche (rb0.x0 + 8#64), vecNoneNicheWord, 40
      sym_steps to 0x28; sym_stack_free; forget_niche (rb0.x0 + 8#64), vecNoneNicheWord, 48
      merge_uninit (rb0.x0 + 8#64), 48, 8; sym_ret
    | some auth =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; sym_open_inv
      refine reaches_open_byteVec (rb0.x0 + 8#64) auth.rootKey (by sep_frame; exact Entails.rfl)
        fun cap_rk buf_rk hlen_rk hcap_rk _ _ => ?_
      sym_steps to 0xec; sym_branch hcmn2
      · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 2) (by decide) (by decide)] at hcmn2; exact Bool.false_ne_true hcmn2
      · sym_steps to 0xf4; sym_branch hcmn1
        · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)] at hcmn1; exact Bool.false_ne_true hcmn1
        · step_x0_vec_after_cap (rb0.x0 + 8#64), auth.rootKey, cap_rk, buf_rk, hlen_rk, hcap_rk,
            0xf8, 0x10c, 0x114, ({} : CsAboveX22 rb0 rb0), _hcs22, _hcsRaw
          refine reaches_open_byteVec ((rb0.x0 + 8#64) + 24#64) auth.macKey (by sep_frame; exact Entails.rfl)
            fun cap_mk buf_mk hlen_mk hcap_mk _ _ => ?_
          sym_steps to 0x118; sym_branch hcbz_mk
          · rcases (cap_ofNat64_eq_zero_iff hcap_mk).mp hcbz_mk with rfl; simp only [ite_true]; sym_steps to 0x28; sym_stack_free
            forget_hdr24 ((rb0.x0 + 8#64) + 24#64); merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8; sym_ret
          · have hm_ne : cap_mk ≠ 0 := fun h0 => by subst h0; simp at hcbz_mk
            simp only [hm_ne, ite_false]; forget_pts buf_mk, auth.macKey.length, rfl
            merge_uninit buf_mk, auth.macKey.length, (cap_mk - auth.macKey.length)
            rw [show auth.macKey.length + (cap_mk - auth.macKey.length) = cap_mk by omega]
            sym_steps to 0x130; sym_stack_free
            forget_hdr24 ((rb0.x0 + 8#64) + 24#64); merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8
            sym_call (dealloc_no_refund_ok m buf_mk cap_mk physAvail slotsAvail deallocSN hdealloc)

set_option maxHeartbeats 350000 in
private theorem v1_ct1_sampled_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.Ct1Sampled) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full ⟨some (.ct1Sampled v)⟩) physAvail slotsAvail (96 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbInnerStateAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGluePbInnerStateJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv154 := hpl.ven_pb_inner 0x154 (by simp); have hv174 := hpl.ven_pb_inner 0x174 (by simp)
  have hv1b4 := hpl.ven_pb_inner 0x1b4 (by simp); have hv1dc := hpl.ven_pb_inner 0x1dc (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec, dropGlueSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]; sym_stack_alloc 48; sym_steps to 0x10; sym_open_inv
  rw [show (0xe0 : Nat) = 128 + 56 + 40 from rfl, uninit_split3 rb0.x0 128 56 40]
  join_x0_at 0x15c, hcs1, _hcs1Raw =>
    cases v.uc with
    | none =>
      dsimp only [OptUnchunkedCt1SentPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 120
      step_inner_jt 15, 0x148; sym_steps to 0x15c; forget_niche rb0.x0, vecNoneNicheWord, 128; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
    | some u =>
      dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]; sym_open_inv
      refine reaches_peek_byteVec rb0.x0 u.hdr (by sep_frame; exact Entails.rfl) fun cap0 _ hcap0 hvrep0 => ?_
      sym_steps to 0x18; sym_branch hcmn2
      · sym_steps to 0x3c; rw [decide_xor_sign_lt_11_false hcap0]; simp only [Bool.false_eq_true, ↓reduceIte]
        step_inner_jt 8, 0x148; sym_steps to 0x14c; sym_branch hcmn1
        · exfalso; rw [ofNat64_add_k_ne_zero hcap0 (k := 1) (by decide) (by decide)] at hcmn1; exact Bool.false_ne_true hcmn1
        · sym_steps to 0x154; unpeek hvrep0
          sym_call (drop_glue_pb_unchunked_5vec_fixed_ok m rb0.x0 u.hdr u.es u.ct1 u.auth u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc)
          sym_steps to 0x15c; sym_bind_regs rbCur
          exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_step (cs22_call {} (cs_patched hcs)) {}))
      · exfalso; rw [bne, ofNat64_add_k_ne_zero hcap0 (k := 2) (by decide) (by decide)] at hcmn2; exact Bool.false_ne_true hcmn2.symm
  join_x0_at 0x17c, _hcs2, _hcs2Raw =>
    cases v.sendingCt1 with
    | none =>
      dsimp only [OptPolyEncoderPBOwn]; open_niche (rb0.x0 + 0x80#64), vecNoneNicheWord, 48
      sym_steps to 0x17c; forget_niche (rb0.x0 + 0x80#64), vecNoneNicheWord, 56; sym_bind_regs rbCur
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_step hcs1 {}))
    | some pb =>
      dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn]
      refine reaches_peek_protoPolyEncoder (rb0.x0 + 0x80#64) (pbToProtoPolyEncoder pb)
        (by sep_frame; exact Entails.rfl) fun cap _ hcap63 hrepack => ?_
      sym_steps to 0x168; sym_branch hcmn_e
      · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn_e; exact Bool.false_ne_true hcmn_e
      · sym_steps to 0x174; unpeek hrepack
        sym_call (drop_glue_proto_poly_encoder_fixed_ok m (rb0.x0 + 0x80#64) (pbToProtoPolyEncoder pb) physAvail slotsAvail deallocSN hpl hctx hdealloc)
        sym_steps to 0x17c; sym_bind_regs rbCur
        exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
          (_hnx rbCur rfl rfl (cs22_step (cs22_call (cs22_step hcs1 {}) (cs_patched hcs)) {}))
  finish_opt_poly_decoder_pb (96 + deallocSN), dropGluePbInnerStateAtom, (rb0.x0 + 0xb8#64),
    v.receivingEk, 0x184, 0x18c, 0x198, 0x1a0, 0x1a4, 0x1b4, 0x1bc, 0x1dc, 0x28

private theorem v1_ct2_sampled_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v : V1State.Chunked.Ct2Sampled) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full ⟨some (.ct2Sampled v)⟩) physAvail slotsAvail (96 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbInnerStateAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv230 := hpl.ven_pb_inner 0x230 (by simp); have hv250 := hpl.ven_pb_inner 0x250 (by simp); have hv274 := hpl.ven_pb_inner 0x274 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec, dropGlueSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  dsimp only [V1StatePBOwn, ChunkedCt2SampledPBOwn]; sym_stack_alloc 48; sym_steps to 0x10; sym_open_inv
  rw [show (0xe0 : Nat) = 8 + 0x38 + 160 from rfl, uninit_split3 rb0.x0 8 0x38 160]
  sym_steps to 0x208; forget_u64 rb0.x0, 0x800000000000000a#64
  forget_pts (rb0.x0 + 0x78#64), 104, ‹tail.length = 104›; rw [addr_add_nat_add rb0.x0 8 0x38]
  join_x0_at 0x258, _hcsU22, _hcsURaw =>
    cases v.uc with
    | none =>
      dsimp only [OptUnchunkedCt2SentPBOwn]; open_niche (rb0.x0 + 0x40#64), nicheMinus2Word, 48
      sym_steps to 0x258; forget_niche (rb0.x0 + 0x40#64), nicheMinus2Word, 56; merge_uninit (rb0.x0 + 0x40#64), 56, 104
      sym_bind_regs rbCur; exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
    | some u =>
      dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; sym_open_inv
      forget_u64 ((rb0.x0 + 0x40#64) + 0x30#64), u.epoch
      cases u.auth with
      | none =>
        dsimp only [OptProtoAuthenticatorOwn]; open_niche (rb0.x0 + 0x40#64), vecNoneNicheWord, 40
        sym_steps to 0x258; forget_niche (rb0.x0 + 0x40#64), vecNoneNicheWord, 48
        merge_uninit (rb0.x0 + 0x40#64), 48, 8; merge_uninit (rb0.x0 + 0x40#64), 56, 104
        sym_bind_regs rbCur; exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl {})
      | some auth =>
        dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; sym_open_inv
        refine reaches_open_byteVec (rb0.x0 + 0x40#64) auth.rootKey (by sep_frame; exact Entails.rfl)
          fun cap_rk buf_rk hlen_rk hcap_rk _ _ => ?_
        sym_steps to 0x210; sym_branch hcmn2
        · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 2) (by decide) (by decide)] at hcmn2; exact Bool.false_ne_true hcmn2
        · sym_steps to 0x218; sym_branch hcmn1
          · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)] at hcmn1; exact Bool.false_ne_true hcmn1
          · step_x0_vec_after_cap (rb0.x0 + 0x40#64), auth.rootKey, cap_rk, buf_rk, hlen_rk, hcap_rk,
              0x21c, 0x230, 0x238, ({} : CsAboveX22 rb0 rb0), hcsRk, _hcsRkRaw
            step_x0_vec_mid ((rb0.x0 + 0x40#64) + 24#64), auth.macKey, 0x23c, 0x250, 0x258, hcsRk, hcsMk, _hcsMkRaw
            merge_uninit (rb0.x0 + 0x40#64), 24, 24; merge_uninit (rb0.x0 + 0x40#64), 48, 8
            merge_uninit (rb0.x0 + 0x40#64), 56, 104; sym_bind_regs rbCur
            exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (_hnx rbCur rfl rfl (cs22_step hcsMk {}))
  step_opt_poly_enc_tail_fixed (rb0.x0 + 8#64), (rb0.x0 + 8#64), v.sendingCt2, 0x260, 0x274, 0x28

set_option maxHeartbeats 350000 in
private theorem v1_ek_ack_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (inner : V1State.InnerState) (hcases : (∃ v, inner = .ekReceivedCt1Sampled v) ∨ (∃ v, inner = .ct1Acknowledged v))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full ⟨some inner⟩) physAvail slotsAvail (96 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbInnerStateAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGluePbInnerStateJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv9c := hpl.ven_pb_inner 0x9c (by simp); have hvdc := hpl.ven_pb_inner 0xdc (by simp)
  have hv1dc := hpl.ven_pb_inner 0x1dc (by simp); have hv290 := hpl.ven_pb_inner 0x290 (by simp); have hv2b0 := hpl.ven_pb_inner 0x2b0 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 48; sym_steps to 0x10
  rcases hcases with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · dsimp only [V1StatePBOwn, ChunkedEkReceivedCt1SampledPBOwn]; sym_open_inv
    rw [show (0xe0 : Nat) = 136 + 0x38 + 32 from rfl, uninit_split3 rb0.x0 136 0x38 32]
    step_inner_jt 15, 0x278; forget_u64 rb0.x0, 0x8000000000000008#64; forget_pts (rb0.x0 + 0xc0#64), 32, ‹tail.length = 32›
    step_inner_uc5vec OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn, v.uc, es, ek, ct1, 0x284, 0x290, 0x298, _hcs22, _hcsRaw
    rw [addr_add_nat_add rb0.x0 8 0x80]
    step_opt_poly_enc_tail_fixed (rb0.x0 + 0x88#64), (rb0.x0 + 0x88#64), v.sendingCt1, 0x2a0, 0x2b0, 0x28
  · dsimp only [V1StatePBOwn, ChunkedCt1AcknowledgedPBOwn]; sym_open_inv
    rw [show (0xe0 : Nat) = 136 + 40 + 48 from rfl, uninit_split3 rb0.x0 136 40 48]
    step_inner_jt 15, 0x84; forget_u64 rb0.x0, 0x8000000000000009#64
    forget_pts (rb0.x0 + 0xb0#64), 48, ‹tail.length = 48›; rw [addr_add_nat_add rb0.x0 8 0x80]
    step_inner_uc5vec OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, v.uc, hdr, es, ct1, 0x90, 0x9c, 0xa4, _hcs22, _hcsRaw
    finish_opt_poly_decoder_pb (96 + deallocSN), dropGluePbInnerStateAtom, (rb0.x0 + 0x88#64),
      v.receivingEk, 0xac, 0xb4, 0xc0, 0xc8, 0xcc, 0xdc, 0x1bc, 0x1dc, 0x28

private theorem v1_tail3_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (inner : V1State.InnerState)
    (hcases : (∃ v, inner = .keysSampled v) ∨ (∃ v, inner = .headerSent v) ∨ (∃ v, inner = .ct1Received v))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full ⟨some inner⟩) physAvail slotsAvail (96 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbInnerStateAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGluePbInnerStateJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv6c := hpl.ven_pb_inner 0x6c (by simp); have hv144 := hpl.ven_pb_inner 0x144 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 48; sym_steps to 0x10
  rcases hcases with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · tail_inner_arm 0xa0, 56, 0x8000000000000001#64, 0x5c, 0x6c,
      fixed_of_dropGlue m (drop_glue_pb_chunked_keys_sampled_ok m (rb0.x0 + 8#64) v physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · tail_inner_arm 0xb0, 40, 0x8000000000000002#64, 0x134, 0x144,
      fixed_of_dropGlue m (drop_glue_pb_chunked_header_sent_ok m (rb0.x0 + 8#64) v physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · tail_inner_arm 0xa0, 56, 0x8000000000000003#64, 0x5c, 0x6c,
      fixed_of_dropGlue m (drop_glue_pb_chunked_ct1_received_ok m (rb0.x0 + 8#64) v physAvail slotsAvail deallocSN hpl hctx hdealloc)
end V1InnerArms

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::V1State` (`Option<InnerState>`, `0xe0 = 224` B). -/
theorem drop_glue_v1_state_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full pb) physAvail slotsAvail (96 + deallocSN)) := by
  apply dropGlue_of_fixed; rcases pb with ⟨innerOpt⟩
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePbInnerStateAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGluePbInnerStateJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv80 := hpl.ven_pb_inner 0x80 (by simp); have hv1f0 := hpl.ven_pb_inner 0x1f0 (by simp); have hv204 := hpl.ven_pb_inner 0x204 (by simp)
  cases innerOpt with
  | none =>
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
    sym_open_inv as ⟨hx0⟩; subst hx0; dsimp only [V1StatePBOwn]; sym_stack_alloc 48; sym_steps to 0x10
    open_niche rb0.x0, nicheMinus2Word, 216; sym_steps to 0x28; sym_stack_free; forget_niche rb0.x0, nicheMinus2Word, 224; sym_ret
  | some inner =>
    cases inner with
    | keysUnsampled v => exact v1_keys_unsampled_fixed_ok m ptr v physAvail slotsAvail deallocSN hpl hctx hdealloc
    | keysSampled v => exact v1_tail3_fixed_ok m ptr _ (Or.inl ⟨v, rfl⟩) physAvail slotsAvail deallocSN hpl hctx hdealloc
    | headerSent v => exact v1_tail3_fixed_ok m ptr _ (Or.inr (Or.inl ⟨v, rfl⟩)) physAvail slotsAvail deallocSN hpl hctx hdealloc
    | ct1Received v => exact v1_tail3_fixed_ok m ptr _ (Or.inr (Or.inr ⟨v, rfl⟩)) physAvail slotsAvail deallocSN hpl hctx hdealloc
    | ct1Sampled v => exact v1_ct1_sampled_fixed_ok m ptr v physAvail slotsAvail deallocSN hpl hctx hdealloc
    | ekReceivedCt1Sampled v => exact v1_ek_ack_fixed_ok m ptr _ (Or.inl ⟨v, rfl⟩) physAvail slotsAvail deallocSN hpl hctx hdealloc
    | ct1Acknowledged v => exact v1_ek_ack_fixed_ok m ptr _ (Or.inr ⟨v, rfl⟩) physAvail slotsAvail deallocSN hpl hctx hdealloc
    | ct2Sampled v => exact v1_ct2_sampled_fixed_ok m ptr v physAvail slotsAvail deallocSN hpl hctx hdealloc
    | ekSentCt1Received v =>
      apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
      sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 48; sym_steps to 0x10
      tail_inner_arm 0x90, 72, 0x8000000000000004#64, 0x70, 0x80,
        fixed_of_dropGlue m (drop_glue_pb_chunked_ek_sent_ct1_received_ok m (rb0.x0 + 8#64) v physAvail slotsAvail deallocSN hpl hctx hdealloc)
    | noHeaderReceived v =>
      apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
      sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 48; sym_steps to 0x10
      tail_inner_arm 0x60, 120, 0x8000000000000005#64, 0x1e0, 0x1f0,
        fixed_of_dropGlue m (drop_glue_pb_chunked_no_header_received_ok m (rb0.x0 + 8#64) v physAvail slotsAvail deallocSN hpl hctx hdealloc)
    | headerReceived v =>
      apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
      sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 48; sym_steps to 0x10
      tail_inner_arm 0x78, 96, 0x8000000000000006#64, 0x1f4, 0x204,
        fixed_of_dropGlue m (drop_glue_pb_chunked_header_received_ok m (rb0.x0 + 8#64) v physAvail slotsAvail deallocSN hpl hctx hdealloc)

end LibsignalBinary.Proofs.Spqr.ProtoDropInner
