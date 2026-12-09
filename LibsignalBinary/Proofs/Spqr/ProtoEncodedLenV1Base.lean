/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop

/-!
# Chunked 3-Field `V1State` `encoded_len` Proofs (`ProtoEncodedLenV1Base`)

Proves `0-sorry` `AbiCallOk` contracts (`prostEncodedLenSpec`, `stackNeed = 48`) for
`v1_state::chunked::HeaderSent` and `v1_state::chunked::Ct1Sampled` in `GeneratedLean.SpqrAtoms`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs
  regsOwn StackBelow Reaches)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeOptMessage)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.Defs (reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  OptPolyDecoderPBOwn UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodePlacement ProtoEncodedLenCodeCtx
  encLenChHeaderSentAtom encLenChCt1SampledAtom veneer_none_of_all encodeOptMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (encLenRetPost ubfm_lsr6
  hw_clz_lsr6_eq_varintLen msg_wrap_eq ofNat_add_comm_eq cmn_one_ofNat_false
  adds_xzr_lo_false adds_xzr_hs_false adds_ofNat_hs_false adds_ofNat_lo_false msg_wrap_ls_false
  enc_len_poly_encoder_ok enc_len_poly_decoder_ok enc_len_uc_ek_sent_ok enc_len_uc_ct1_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (reaches_perm_rfl sp_sub_align16
  cmn_one_ne_false ldp_u64_fst ldp_u64_snd eq_or_ldp64 reaches_peek_byteVec reaches_peek_polyEncoder
  reaches_peek_polyDecoder)

/-! ## 1. `v1_state::chunked::{HeaderSent, Ct1Sampled}::encoded_len` (`stackNeed = 48`) -/

private theorem reaches_unpeek_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P ctx Whole Word Rest Frame : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hrepack : (Word ∗ Rest) ⊢ Whole) (hperm : P ⊢ ctx ∗ regsOwn r ∗ (Word ∗ Rest) ∗ Frame)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ Whole ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by sep_frame; exact hrepack)) hk

private abbrev CsFrom20 (rb r : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb with sp := r.sp, x19 := r.x19, x20 := r.x20, x29 := r.x29 } r

private theorem cs20_step {rb r1 r2 : MachineRegs} (h1 : CsFrom20 rb r1)
    (h2 : CsFrom20 r1 r2 := by exact {}) : CsFrom20 rb r2 := by
  cases h1; cases h2; constructor <;> simp_all

private theorem cs20_after_call {rb r1 rMid rRet r2 : MachineRegs} (h1 : CsFrom20 rb r1)
    (hcall : CalleeSavedPreserved rMid rRet) (hmid : CsFrom20 r1 rMid := by exact {})
    (h2 : CalleeSavedPreserved { r1 with sp := r2.sp, x19 := r2.x19, x20 := r2.x20, x29 := r2.x29, simd := rRet.simd } r2 := by exact {}) :
    CsFrom20 rb r2 := by cases h1; cases hmid; cases hcall; cases h2; constructor <;> simp_all

private theorem reaches_cs20_ret {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S ctx R : SepProp} {rb r1 r : MachineRegs} {post : BitVec 64 → SepProp} (hs1 : CsFrom20 rb r1)
    (h : CsFrom20 r1 r ∧ r.sp = rb.sp ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x29 = rb.x29)
    (hk : CalleeSavedPreserved rb r → Reaches onExit pc (S ∗ ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (S ∗ ctx ∗ regsOwn r ∗ R) post := by
  rcases h with ⟨hs2, hsp, h19, h20, h29⟩
  cases hs1; cases hs2; dsimp at *
  exact hk (by constructor <;> first | assumption | exact Eq.trans ‹_› ‹_›)

private theorem reaches_cs20_call_ret {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S ctx R : SepProp} {rb r1 rMid rRet r : MachineRegs} {post : BitVec 64 → SepProp}
    (hs1 : CsFrom20 rb r1) (hcall : CalleeSavedPreserved rMid rRet)
    (h : CsFrom20 r1 rMid ∧
      CalleeSavedPreserved { r1 with sp := r.sp, x19 := r.x19, x20 := r.x20, x29 := r.x29, simd := rRet.simd } r ∧
      r.sp = rb.sp ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x29 = rb.x29)
    (hk : CalleeSavedPreserved rb r → Reaches onExit pc (S ∗ ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (S ∗ ctx ∗ regsOwn r ∗ R) post := by
  rcases h with ⟨hmid, hs2, hsp, h19, h20, h29⟩
  cases hs1; cases hmid; cases hcall; cases hs2; dsimp at *
  exact hk (by constructor <;> first | assumption | exact Eq.trans ‹_› ‹_› | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))

set_option hygiene false in
local macro "prove_chunked_3field" atom:ident "," venField:ident "," OwnPred:ident ","
    OptUcOwn:ident "," UcOwn:ident "," ucVec:ident "," ucThm:ident "," ucEncRaw:ident ","
    ucEncLen:ident "," encLenId:ident "," encRawId:ident ","
    f2Off:term "," f3Off:term : term => `(by
  have hcode : ctx ⊢ CodeAtomLoaded $atom pl :=
    Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have hv20 := veneer_none_of_all hpl.$venField (off := 0x20)
  have hv5c := veneer_none_of_all hpl.$venField (off := 0x5c)
  have hvc0 := veneer_none_of_all hpl.$venField (off := 0xc0)
  rcases v with ⟨uc, f2, f3⟩
  let f1Len := (encodeOptMessage $ucEncRaw 1#32 uc).length
  let f2Len := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 f2).length
  let f3Len := (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 f3).length
  have henc_eq : $encLenId ⟨uc, f2, f3⟩ = f1Len + f2Len + f3Len := by
    unfold $encLenId $encRawId; simp only [List.length_append]; rfl
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc_eq] at hfit
  have _ : (rb.sp - 32#64).toNat % 16 = 0 := sp_sub_align16 hsp 2
  let retPost := encLenRetPost rb ($OwnPred block rb.x0 dq ⟨uc, f2, f3⟩) ($encLenId ⟨uc, f2, f3⟩) 48
  change Reaches onExit _ _ retPost
  sym_open_inv $OwnPred:ident; dsimp only; sym_stack_alloc 32; sym_steps to 0xc
  sym_frame_keep [StackBelow, $OptUcOwn:ident, OptPolyEncoderPBOwn, OptPolyDecoderPBOwn] as chStFrame
  generalize hcsf : chStFrame = csFr
  suffices hb0 : ∀ (r : MachineRegs), CsFrom20 rb r → r.sp = rb.sp - 32#64 →
      r.x19 = rb.x0 → r.x20 = BitVec.ofNat 64 (f1Len + f2Len) →
      Reaches onExit (pl.atomAddr ($atom).id + 0xb0#64)
        (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 32#64) 16 ∗
          $OptUcOwn block rb.x0 dq uc ∗
          OptPolyEncoderPBOwn block (rb.x0 + $f2Off) dq f2 ∗
          OptPolyDecoderPBOwn block (rb.x0 + $f3Off) dq f3 ∗ csFr) retPost by
    suffices h5c : ∀ (p2 : PolynomialEncoder), f2 = some p2 →
        ∀ (r : MachineRegs), CsFrom20 rb r → r.sp = rb.sp - 32#64 →
          r.x0 = rb.x0 + $f2Off → r.x19 = rb.x0 → r.x20 = BitVec.ofNat 64 f1Len →
          Reaches onExit (pl.atomAddr ($atom).id + 0x5c#64)
            (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 32#64) 16 ∗
              $OptUcOwn block rb.x0 dq uc ∗
              PolynomialEncoderPBOwn block (rb.x0 + $f2Off) dq p2 ∗
              OptPolyDecoderPBOwn block (rb.x0 + $f3Off) dq f3 ∗ csFr) retPost by
      cases uc with
      | none =>
        dsimp only [$OptUcOwn:ident]; sym_open_inv as ⟨tail_uc, huc_b, ht_uc⟩
        have hf1_0 : f1Len = 0 := rfl
        cases f2 with
        | none =>
          dsimp only [OptPolyEncoderPBOwn]; sym_open_inv as ⟨tail_f2, hf2_b, ht_f2⟩
          have hf2_0 : f2Len = 0 := rfl; sym_steps to 0xb0
          exact reaches_perm_rfl (hb0 _ (cs20_step {}) rfl rfl (by rw [hf1_0, hf2_0]))
            (by dsimp only [$OptUcOwn:ident, OptPolyEncoderPBOwn]; sym_pack_post [tail_uc, tail_f2])
        | some p2 =>
          dsimp only [OptPolyEncoderPBOwn]
          refine reaches_peek_polyEncoder (rb.x0 + $f2Off) dq p2 (by sep_frame; exact Entails.rfl) fun cap2 rest2 hcap2 hrep2 => ?_
          sym_steps; sym_branch hbr_a4
          · refine reaches_unpeek_ctx hrep2 (by sep_frame; exact Entails.rfl) ?_
            exact reaches_perm_rfl (h5c p2 rfl _ (cs20_step {}) rfl rfl rfl (by rw [hf1_0]))
              (by dsimp only [$OptUcOwn:ident]; sym_pack_post [tail_uc])
          · exact False.elim (cmn_one_ne_false hcap2 hbr_a4)
      | some u =>
        dsimp only [$OptUcOwn:ident, $UcOwn:ident]; sym_open_inv as ⟨huc_sz⟩
        refine reaches_peek_byteVec rb.x0 dq u.$ucVec (by sep_frame; exact Entails.rfl) fun cap1 rest1 hcap1 hrep1 => ?_
        have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
          dsimp only [f1Len]; rw [encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
        have hu_fit : $ucEncLen u < 2 ^ 63 := by omega
        have hb_u := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1
        sym_steps; sym_branch hbr_18
        · exact False.elim (cmn_one_ofNat_false hcap1 hbr_18)
        · sym_steps; refine reaches_unpeek_ctx hrep1 (by sep_frame; exact Entails.rfl) ?_
          refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow (rb.sp - 32#64) 16 ∗
            $UcOwn block rb.x0 dq u ∗ (OptPolyEncoderPBOwn block (rb.x0 + $f2Off) dq f2 ∗
              OptPolyDecoderPBOwn block (rb.x0 + $f3Off) dq f3 ∗ csFr))
            (by unfold $UcOwn; sym_pack_post []) ?_
          sym_call ($ucThm block rb.x0 dq u hctx)
          sym_open_inv as ⟨hx0_ret⟩; (conv in regsOwn _ => rw [hx0_ret])
          sym_steps; sym_branch hbr_48
          · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hbr_48
            exact False.elim (msg_wrap_ls_false (by omega) hbr_48)
          · (conv in regsOwn _ => rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf1_eq])
            cases f2 with
            | none =>
              dsimp only [OptPolyEncoderPBOwn]; sym_open_inv as ⟨tail_f2, hf2_b, ht_f2⟩
              have hf2_0 : f2Len = 0 := rfl
              sym_steps; sym_branch hbr_ac
              · exact False.elim (adds_xzr_hs_false hbr_ac)
              · exact reaches_perm_rfl
                  (hb0 _ (cs20_after_call (cs20_step {}) ‹CalleeSavedPreserved _ _›) rfl rfl
                    (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hf2_0]; omega))
                  (by dsimp only [$OptUcOwn:ident, OptPolyEncoderPBOwn]; sym_pack_post [tail_f2])
            | some p2 =>
              dsimp only [OptPolyEncoderPBOwn]
              refine reaches_peek_polyEncoder (rb.x0 + $f2Off) dq p2 (by sep_frame; exact Entails.rfl) fun cap2 rest2 hcap2 hrep2 => ?_
              sym_steps; sym_branch hbr_58
              · exact False.elim (cmn_one_ofNat_false hcap2 hbr_58)
              · refine reaches_unpeek_ctx hrep2 (by sep_frame; exact Entails.rfl) ?_
                exact reaches_perm_rfl
                  (h5c p2 rfl _ (cs20_after_call (cs20_step {}) ‹CalleeSavedPreserved _ _›) rfl rfl rfl rfl)
                  (by dsimp only [$OptUcOwn:ident]; sep_perm)
    intro p2 hf2 r5c hs5c hsp5c hx0_5c hx19_5c hx20_5c
    have hr5c : r5c = { r5c with sp := rb.sp - 32#64, x0 := rb.x0 + $f2Off, x19 := rb.x0, x20 := BitVec.ofNat 64 f1Len } := by
      cases r5c; dsimp at hsp5c hx0_5c hx19_5c hx20_5c; subst hsp5c hx0_5c hx19_5c hx20_5c; rfl
    (conv in regsOwn r5c => rw [hr5c])
    have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen p2)) + PolynomialEncoder.encodedLen p2 := by
      dsimp only [f2Len]; rw [hf2, encodeOptMessage_length PolynomialEncoder.encodeRaw 2#32 (some p2) ⟨by decide, by decide⟩]; rfl
    have hp2_fit : PolynomialEncoder.encodedLen p2 < 2 ^ 63 := by omega
    have hb_p2 := (varintLen_bounds (BitVec.ofNat 64 (PolynomialEncoder.encodedLen p2))).1
    sym_call (enc_len_poly_encoder_ok block (rb.x0 + $f2Off) dq p2 hctx)
    sym_open_inv as ⟨hx0_ret⟩; (conv in regsOwn _ => rw [hx0_ret])
    sym_steps; sym_branch hbr_84
    · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hbr_84
      exact False.elim (msg_wrap_ls_false (by omega) hbr_84)
    · (conv in regsOwn _ => rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf2_eq])
      sym_steps; sym_branch hbr_8c
      · exact reaches_perm_rfl
          (hb0 _ (cs20_after_call hs5c ‹CalleeSavedPreserved _ _›) rfl rfl (by rw [ofNat_add_comm_eq]))
          (by rw [hf2]; dsimp only [OptPolyEncoderPBOwn]; sep_perm)
      · exact False.elim (adds_ofNat_lo_false (by omega) hbr_8c)
  intro rb0 hsb0 hspb0 hx19b0 hx20b0
  have hrb0 : rb0 = { rb0 with sp := rb.sp - 32#64, x19 := rb.x0, x20 := BitVec.ofNat 64 (f1Len + f2Len) } := by
    cases rb0; dsimp at hspb0 hx19b0 hx20b0; subst hspb0 hx19b0 hx20b0; rfl
  (conv in regsOwn rb0 => rw [hrb0])
  cases f3 with
  | none =>
    dsimp only [OptPolyDecoderPBOwn]; sym_open_inv as ⟨tail_f3, hf3_b, ht_f3⟩
    have hf3_end : f1Len + f2Len = $encLenId ⟨uc, f2, none⟩ := by
      rw [henc_eq]; change f1Len + f2Len = f1Len + f2Len + 0; omega
    sym_steps; sym_branch hbr_104
    · (conv in regsOwn _ => rw [hf3_end])
      subst hcsf; dsimp only [chStFrame, retPost]; unfold encLenRetPost; sym_steps; sym_stack_free
      refine reaches_cs20_ret hsb0 ?_ fun _ => ?_
      · exact ⟨{}, rfl, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64⟩
      · sym_ret; dsimp only [$OwnPred:ident, OptPolyDecoderPBOwn]; sym_pack_post [tail_f3]
    · exact False.elim (adds_xzr_lo_false hbr_104)
  | some p3 =>
    dsimp only [OptPolyDecoderPBOwn]
    have hf3_eq : f3Len = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen p3)) + PolynomialDecoder.encodedLen p3 := by
      dsimp only [f3Len]; rw [encodeOptMessage_length PolynomialDecoder.encodeRaw 3#32 (some p3) ⟨by decide, by decide⟩]; rfl
    have hp3_fit : PolynomialDecoder.encodedLen p3 < 2 ^ 63 := by omega
    have hb_p3 := (varintLen_bounds (BitVec.ofNat 64 (PolynomialDecoder.encodedLen p3))).1
    refine reaches_peek_polyDecoder (rb.x0 + $f3Off) dq p3 (by sep_frame; exact Entails.rfl) fun cap3 rest3 hcap3 hrep3 => ?_
    sym_steps; sym_branch hbr_b8
    · exact False.elim (cmn_one_ofNat_false hcap3 hbr_b8)
    · sym_steps; refine reaches_unpeek_ctx hrep3 (by sep_frame; exact Entails.rfl) ?_
      sym_call (enc_len_poly_decoder_ok block (rb.x0 + $f3Off) dq p3 hctx)
      sym_open_inv as ⟨hx0_ret⟩; (conv in regsOwn _ => rw [hx0_ret])
      sym_steps; sym_branch hbr_e8
      · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hbr_e8
        exact False.elim (msg_wrap_ls_false (by omega) hbr_e8)
      · (conv in regsOwn _ => rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf3_eq])
        sym_steps; sym_branch hbr_f0
        · exact False.elim (adds_ofNat_hs_false (by omega) hbr_f0)
        · (conv in regsOwn _ => rw [ofNat_add_comm_eq, ← henc_eq])
          subst hcsf; dsimp only [chStFrame, retPost]; unfold encLenRetPost; sym_steps; sym_stack_free
          refine reaches_cs20_call_ret hsb0 ‹CalleeSavedPreserved _ _› ?_ fun _ => ?_
          · exact ⟨{}, {}, rfl, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64⟩
          · sym_ret; dsimp only [$OwnPred:ident, OptPolyDecoderPBOwn]; sym_pack_post [])

theorem enc_len_ch_header_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderSent)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChHeaderSentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedHeaderSentPBOwn block selfPtr dq v)
        (V1State.Chunked.HeaderSent.encodedLen v) 48) :=
  prove_chunked_3field encLenChHeaderSentAtom, ven_enc_len_ch_hdr, ChunkedHeaderSentPBOwn,
    OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn, dk, enc_len_uc_ek_sent_ok,
    V1State.Unchunked.EkSent.encodeRaw, V1State.Unchunked.EkSent.encodedLen,
    V1State.Chunked.HeaderSent.encodedLen, V1State.Chunked.HeaderSent.encodeRaw,
    0x50#64, 0x88#64

theorem enc_len_ch_ct1_sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Sampled)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChCt1SampledAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedCt1SampledPBOwn block selfPtr dq v)
        (V1State.Chunked.Ct1Sampled.encodedLen v) 48) :=
  prove_chunked_3field encLenChCt1SampledAtom, ven_enc_len_ch_ct1, ChunkedCt1SampledPBOwn,
    OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, hdr, enc_len_uc_ct1_sent_ok,
    V1State.Unchunked.Ct1Sent.encodeRaw, V1State.Unchunked.Ct1Sent.encodedLen,
    V1State.Chunked.Ct1Sampled.encodedLen, V1State.Chunked.Ct1Sampled.encodeRaw,
    0x80#64, 0xb8#64

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base
