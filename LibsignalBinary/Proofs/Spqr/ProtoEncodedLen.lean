/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base -- proof-setup: allow-public-import

import GeneratedLean.SpqrAtoms
import GeneratedLean.VDec.SpqrV5V1StateEncLenDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.FastSep

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodedLen
open scoped LibsignalBinary.Proofs.Common.FastSep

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

open AtomSep (SepProp SepPersistent Entails sepConj sepExists emp ptsTo ptsToU64 Dfrac AbiCallOk
  sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_intro sepExists_elim pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AsmCore.Process (ProcessOutcome)
open CryptoVerification.LibsignalSpqrV1 (V1State PolynomialEncoder PolynomialDecoder ProtoAuthenticator)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen hwVarintLen_eq_ofNat_varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn ChunkedCt1ReceivedPBOwn
  ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn
  ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn ChunkedCt1AcknowledgedPBOwn
  ChunkedCt2SampledPBOwn
  OptUnchunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn
  OptUnchunkedHeaderSentPBOwn UnchunkedHeaderSentPBOwn
  OptUnchunkedEkSentCt1ReceivedPBOwn UnchunkedEkSentCt1ReceivedPBOwn
  OptUnchunkedNoHeaderReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn
  OptUnchunkedHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
  OptUnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentEkReceivedPBOwn
  OptUnchunkedCt2SentPBOwn UnchunkedCt2SentPBOwn
  OptPolyEncoderPBOwn PolynomialEncoderPBOwn OptPolyDecoderPBOwn PolynomialDecoderPBOwn
  OptProtoAuthenticatorOwn nicheMinus2Word)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodePlacement ProtoEncodedLenCodeCtx
  encLenV1StateAtom encLenV1StateJtAtom encLenV1StateOffs veneer_none_of_all
  encodeMessage_length encodeOptMessage_length
  encLenUcEkSentCt1RecvAtom encLenPolyDecoderAtom
  encLenUcCt1SentAtom encLenChHeaderSentAtom encLenPolyEncoderAtom encLenChCt1SampledAtom
  encLenUcHeaderSentAtom encLenUcHeaderRecvAtom encLenUcCt1SentEkRecvAtom
  encLenUcKeysUnsampledAtom encLenUcNoHeaderRecvAtom encLenUcCt2SentAtom)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (enc_len_poly_encoder_ok enc_len_poly_decoder_ok
  enc_len_uc_keys_unsampled_ok enc_len_uc_header_sent_ok enc_len_uc_ek_sent_ct1_recv_ok
  enc_len_uc_no_header_recv_ok enc_len_uc_header_recv_ok enc_len_uc_ct1_sent_ok
  enc_len_uc_ct1_sent_ek_recv_ok enc_len_uc_ct2_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (SepElim peek_byteVec peek_polyEncoder
  peek_polyDecoder)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base (enc_len_ch_header_sent_ok
  enc_len_ch_ct1_sampled_ok)
open GeneratedLean.VDec.SpqrV5V1StateEncLenDecomp (spqrV1StateEncLen_cc spqrV1StateEncLen_ccTable
  spqrV1StateEncLen_hints spqrV1StateEncLen_l1 spqrV1StateEncLen_l2)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec callConvToCallSig?_aapcs64C)
open ProofLib.Core.V5
open ProofLib.Arm64.V5

private def v1DeadBlks : List Nat := [56, 60, 64, 68, 72, 76, 79, 83, 84]

private def markDeadBlock (deadIds : List Nat) (i : Nat) (b : V4Block) : V4Block :=
  if deadIds.contains i then { b with ops := [], term := .unreachable } else b

private def markDeadBlocks (deadIds : List Nat) : Nat → List V4Block → List V4Block
  | _, [] => []
  | i, b :: bs => markDeadBlock deadIds i b :: markDeadBlocks deadIds (i + 1) bs

private def markDeadFn (deadIds : List Nat) (fn : V4Fn) : V4Fn :=
  { fn with blocks := markDeadBlocks deadIds 0 fn.blocks }

private def markDeadHintBlocks (deadIds : List Nat) :
    Nat → List Arm64AtomBlockHint → List Arm64AtomBlockHint
  | _, [] => []
  | i, b :: bs =>
      (if deadIds.contains i then { b with dead := true } else b) ::
        markDeadHintBlocks deadIds (i + 1) bs

private def v1HintsDead : Arm64AtomHints :=
  { spqrV1StateEncLen_hints with
    blocks := markDeadHintBlocks v1DeadBlks 0 spqrV1StateEncLen_hints.blocks
    callees := spqrV1StateEncLen_hints.callees.filter (·.sym != 15)
    syms := spqrV1StateEncLen_hints.syms.filter (·.sym == 0) }

private def v1L1Dead : V4Fn := markDeadFn v1DeadBlks spqrV1StateEncLen_l1
private def v1L2Dead : V4Fn := markDeadFn v1DeadBlks spqrV1StateEncLen_l2

private theorem v1L2Dead_raise_ok :
    ProofLib.V4.L2.checkRaise .erased v1L1Dead {} v1L2Dead = true := by
  decide +kernel

private theorem v1L1Dead_noTls : fnUsesTlsBase v1L1Dead = false := by
  decide +kernel

private theorem v1L1Dead_atom_ok :
    checkArm64Atom encLenV1StateAtom spqrV1StateEncLen_ccTable v1HintsDead v1L1Dead = true := by
  decide +kernel

private theorem v1HintsDead_liveVen {pl : LinkPlacement} (hpl : ProtoEncodePlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded encLenV1StateAtom v1HintsDead pl := by
  refine atomLiveVeneersLoaded_of_relocs ?_
  intro r hr hkind hlive
  have hchk : encLenV1StateAtom.relocs.all (fun r =>
    if r.kind == .call26 || r.kind == .jump26 then
      if v1HintsDead.blocks.any (fun b =>
          !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
      then encLenV1StateOffs.contains r.offset
      else true
    else true) = true := by decide +kernel
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with hk | hk <;> simp [hk]
  have hany : v1HintsDead.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hdead, hle, hlt⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hdead, hle, hlt]⟩
  simp only [hk, hany, ↓reduceIte] at hall
  exact veneer_none_of_all hpl.ven_enc_len_v1 (List.contains_iff_mem.mp hall)

private theorem ctx_entails_of_emp {ctx Q : SepProp} [SepPersistent ctx] (h : emp ⊢ Q) : ctx ⊢ Q :=
  Entails.trans (by sep_cancel) h

/-! ## V5 External Callees, `MidProg` Linking, and `MidBlockCtx` -/

private def v1SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr encLenV1StateJtAtom.id
  | 1  => pl.atomAddr encLenV1StateAtom.id
  | 2  => pl.atomAddr encLenUcEkSentCt1RecvAtom.id
  | 3  => pl.atomAddr encLenPolyDecoderAtom.id
  | 4  => pl.atomAddr encLenUcCt1SentAtom.id
  | 5  => pl.atomAddr encLenChHeaderSentAtom.id
  | 6  => pl.atomAddr encLenPolyEncoderAtom.id
  | 7  => pl.atomAddr encLenChCt1SampledAtom.id
  | 8  => pl.atomAddr encLenUcHeaderSentAtom.id
  | 9  => pl.atomAddr encLenUcHeaderRecvAtom.id
  | 10 => pl.atomAddr encLenUcCt1SentEkRecvAtom.id
  | 11 => pl.atomAddr encLenUcKeysUnsampledAtom.id
  | 12 => pl.atomAddr encLenUcNoHeaderRecvAtom.id
  | 13 => pl.atomAddr encLenUcCt2SentAtom.id
  | _  => 0#64

private def v1StackOf : SymId → Nat
  | 1  => 80
  | 5  => 48
  | 7  => 48
  | 2 | 3 | 4 | 6 | 8 | 9 | 10 | 11 | 12 | 13 => 16
  | _  => 0

private def encLenV4Spec (p : BitVec 64) (own : SepProp) (encLen : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun xs => match xs with
      | [x0] => ⌜x0 = p ∧ encLen < 2 ^ 63⌝ ∗ own
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 encLen⌝ ∗ own
      | _ => ⌜False⌝)

private theorem encLenV4Spec_sound {onExit : ProcessOutcome → Prop} {addr p : BitVec 64}
    {ctx own : SepProp} [SepPersistent ctx] {encLen stack : Nat}
    (hok : AbiCallOk onExit addr ctx (prostEncodedLenSpec p own encLen stack)) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 1 1 stack .sysv) (encLenV4Spec p own encLen)) := by
  refine FnSpecAt.ofAbiCallOk (nArgs := 1) (nRets := 1) (Nat.le_refl stack)
    (fun rb => by dsimp only [aapcs64GprVals, prostEncodedLenSpec]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [aapcs64GprVals, prostEncodedLenSpec]; exact Entails.rfl)
    hok (by omega) (by omega)

private def v1Calls (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sym : SymId) (ccId : CallConvId) (spec : V4CallSpec SepProp) : Prop :=
  ccId = 1 ∧
  match sym with
  | 2  => ∃ p m, spec = encLenV4Spec p (UnchunkedEkSentCt1ReceivedPBOwn block p dq m) (V1State.Unchunked.EkSentCt1Received.encodedLen m)
  | 3  => ∃ p m, spec = encLenV4Spec p (PolynomialDecoderPBOwn block p dq m) (PolynomialDecoder.encodedLen m)
  | 4  => ∃ p m, spec = encLenV4Spec p (UnchunkedCt1SentPBOwn block p dq m) (V1State.Unchunked.Ct1Sent.encodedLen m)
  | 5  => ∃ p m, spec = encLenV4Spec p (ChunkedHeaderSentPBOwn block p dq m) (V1State.Chunked.HeaderSent.encodedLen m)
  | 6  => ∃ p m, spec = encLenV4Spec p (PolynomialEncoderPBOwn block p dq m) (PolynomialEncoder.encodedLen m)
  | 7  => ∃ p m, spec = encLenV4Spec p (ChunkedCt1SampledPBOwn block p dq m) (V1State.Chunked.Ct1Sampled.encodedLen m)
  | 8  => ∃ p m, spec = encLenV4Spec p (UnchunkedHeaderSentPBOwn block p dq m) (V1State.Unchunked.HeaderSent.encodedLen m)
  | 9  => ∃ p m, spec = encLenV4Spec p (UnchunkedHeaderReceivedPBOwn block p dq m) (V1State.Unchunked.HeaderReceived.encodedLen m)
  | 10 => ∃ p m, spec = encLenV4Spec p (UnchunkedCt1SentEkReceivedPBOwn block p dq m) (V1State.Unchunked.Ct1SentEkReceived.encodedLen m)
  | 11 => ∃ p m, spec = encLenV4Spec p (UnchunkedKeysUnsampledPBOwn block p dq m) (V1State.Unchunked.KeysUnsampled.encodedLen m)
  | 12 => ∃ p m, spec = encLenV4Spec p (UnchunkedNoHeaderReceivedPBOwn block p dq m) (V1State.Unchunked.NoHeaderReceived.encodedLen m)
  | 13 => ∃ p m, spec = encLenV4Spec p (UnchunkedCt2SentPBOwn block p dq m) (V1State.Unchunked.Ct2Sent.encodedLen m)
  | _  => False

private def v1Ext (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    Arm64EnvCtx where
  symAddr := v1SymAddr pl
  callConvs := spqrV1StateEncLen_ccTable
  calls := v1Calls block dq
  callsInd := fun _ _ _ => False

private def v1Prog : MidProg :=
  MidProg.add MidProg.empty 1
    { fn := v1L2Dead, cc := 0,
      abPred := FrameChunksAbLayoutMin 80 v1HintsDead.frameSize v1HintsDead.chunks }

private theorem v1Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    Arm64ExtSound onExit ctx (v1Ext pl block dq) v1StackOf .sysv := by
  intro sym ccId cc sig spec hCall hLk hSig
  rcases hCall with ⟨rfl, hBody⟩
  have hCc : cc = aapcs64CallConv 1 1 0 0 false := by
    have : spqrV1StateEncLen_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
    rw [v1Ext] at hLk; simp only [this, Option.some.injEq] at hLk; exact hLk.symm
  subst hCc
  have hSigEq : sig = CallSig.c 1 1 (v1StackOf sym) .sysv := by
    rw [callConvToCallSig?_aapcs64C 1 1 (v1StackOf sym) .sysv (by omega) (by omega)] at hSig
    exact (Option.some.inj hSig).symm
  subst hSigEq
  match sym with
  | 2  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_ek_sent_ct1_recv_ok block p dq m hctx)
  | 3  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_poly_decoder_ok block p dq m hctx)
  | 4  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_ct1_sent_ok block p dq m hctx)
  | 5  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_ch_header_sent_ok block p dq m hpl hctx)
  | 6  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_poly_encoder_ok block p dq m hctx)
  | 7  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_ch_ct1_sampled_ok block p dq m hpl hctx)
  | 8  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_header_sent_ok block p dq m hctx)
  | 9  => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_header_recv_ok block p dq m hctx)
  | 10 => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_ct1_sent_ek_recv_ok block p dq m hctx)
  | 11 => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_keys_unsampled_ok block p dq m hctx)
  | 12 => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_no_header_recv_ok block p dq m hctx)
  | 13 => rcases hBody with ⟨p, m, rfl⟩; exact encLenV4Spec_sound (enc_len_uc_ct2_sent_ok block p dq m hctx)
  | 0 | 1 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | _ + 24 => cases hBody

private theorem v1Prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    Arm64ProgLinked onExit ctx v1Prog (v1Ext pl block dq) v1StackOf .sysv where
  extSound sym ccId cc sig spec _ hCall hLk hSig :=
    v1Ext_sound block dq hpl hctx sym ccId cc sig spec hCall hLk hSig
  fnLower sym mf cc envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : sym = 1
    · subst hEq
      unfold v1Prog at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      have hCc : cc = spqrV1StateEncLen_cc := by
        have : spqrV1StateEncLen_ccTable.lookup 0 = some spqrV1StateEncLen_cc := by decide
        dsimp only [v1Ext] at hC; rw [this] at hC; exact (Option.some.inj hC).symm
      subst hCc
      have hCode : ctx ⊢ CodeAtomLoaded encLenV1StateAtom pl :=
        Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
      have hVen : ctx ⊢ AtomLiveVeneersLoaded encLenV1StateAtom v1HintsDead pl :=
        ctx_entails_of_emp (v1HintsDead_liveVen hpl)
      have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers
        onExit encLenV1StateAtom pl ctx spqrV1StateEncLen_ccTable spqrV1StateEncLen_cc
        v1HintsDead v1L1Dead envCtx 48 (fun d => v1StackOf d.sym)
        (by decide)
        (by intro l hl; exact hl)
        v1L1Dead_noTls hCode hVen v1L1Dead_atom_ok
        (by intro d hd; revert d; decide)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          have hTarget : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
              pl.resolveTarget desc.target desc.addend = v1SymAddr pl desc.sym := by
            rcases List.mem_iff_getElem.mp hMem with ⟨i, hi, rfl⟩
            have hLen : v1HintsDead.callees.length = 12 := by decide
            rw [hLen] at hi
            interval_cases i <;>
              exact ⟨rfl, rfl, by
                dsimp only [v1HintsDead, spqrV1StateEncLen_hints, List.filter]
                simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, v1SymAddr]
                rfl⟩
          obtain ⟨hFl, hWeak, hAddr⟩ := hTarget
          rw [hFl] at hSig
          refine ⟨hWeak, ?_⟩
          rw [hAddr]
          exact hEnv desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
        (hDataRefs := by
          intro desc hMem
          have hEqD : desc = { sym := 1, target := .atom encLenV1StateAtom.id 0, addend := 0, symAddend := 0 } := by
            have : v1HintsDead.dataRefs = [{ sym := 1, target := .atom encLenV1StateAtom.id 0, addend := 0, symAddend := 0 }] := by decide
            rw [this, List.mem_singleton] at hMem; exact hMem
          subst hEqD
          rw [hSym]; simp [v1Ext, v1SymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget])
        (hSyms := by
          intro desc hMem
          have hEqS : desc = { sym := 0, target := .atom encLenV1StateJtAtom.id 0, addend := 0 } := by
            have : v1HintsDead.syms = [{ sym := 0, target := .atom encLenV1StateJtAtom.id 0, addend := 0 }] := by decide
            rw [this, List.mem_singleton] at hMem; exact hMem
          subst hEqS
          rw [hSym]; simp [v1Ext, v1SymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget])
      have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic) v1L2Dead v1L1Dead :=
        ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
          v1L1Dead v1L2Dead {}
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) v1L2Dead_raise_ok
      have hL2Min := hL1.of_refines (by decide) (by sep_cancel) hRef
      exact hL2Min.to_with (FrameChunksAbLayoutMin.nonempty _ _ _)
    · unfold v1Prog at hLookup
      rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

private def v1BlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased where
  prog := v1Prog
  ext := v1Ext pl block dq
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := v1L2Dead
  ab := ab
  post := post

/-! ## Arithmetic, Niche, and Ownership Peek Helpers -/

private theorem bvClz64_eq_clz (v : BitVec 64) :
    BitVec.ofNat 64 (bvClz v) = v.clz := by
  have haux : ∀ k, BitVec.ofNat 64 (bvClz.go v (k + 1)) = v.clzAuxRec k := by
    intro k
    induction k with
    | zero =>
        simp only [bvClz.go, BitVec.clzAuxRec_zero]
        split <;> rfl
    | succ k ih =>
        rw [BitVec.clzAuxRec_succ]
        unfold bvClz.go
        split
        · rfl
        · exact ih
  rw [BitVec.clz_eq_clzAuxRec]
  exact haux 63

private theorem v5_clz_varintLen (v : BitVec 64) :
    (((BitVec.ofNat 64 (bvClz (v ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3)) + 73#64) >>> 6 =
    BitVec.ofNat 64 (varintLen v) := by
  rw [bvClz64_eq_clz]
  exact hwVarintLen_eq_ofNat_varintLen v

private theorem v5_ovf_addU_ofNat_false {a b : Nat} (hfit : a + b < 2 ^ 64) :
    evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [evalOvfPred, W.bits, decide_eq_false_iff_not, not_le]
  have ha : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have hb : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt (by omega)
  omega

private theorem v5_msg_wrap_ult {n : Nat}
    (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n))).ult
      (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64) = true := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hv := varintLen_bounds (BitVec.ofNat 64 n)
  have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : varintLen (BitVec.ofNat 64 n) % 2 ^ 64 = varintLen (BitVec.ofNat 64 n) :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  have h3 : (n + varintLen (BitVec.ofNat 64 n)) % 2 ^ 64 = n + varintLen (BitVec.ofNat 64 n) :=
    Nat.mod_eq_of_lt (by omega)
  rw [h3]
  have h4 : (n + varintLen (BitVec.ofNat 64 n) + 1 % 2 ^ 64) % 2 ^ 64 =
      n + varintLen (BitVec.ofNat 64 n) + 1 := Nat.mod_eq_of_lt (by omega)
  rw [h4]; omega

private theorem v5_msg_wrap_ule {n : Nat}
    (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64).ule
      (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n))) = false := by
  have hlt := of_decide_eq_true (v5_msg_wrap_ult hfit)
  simp only [BitVec.ule, decide_eq_false_iff_not]
  omega

private theorem v5_msg_wrap_add_eq (n : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64 =
    BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem v5_niche_add_ne_zero {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 2) :
    BitVec.ofNat 64 cap + BitVec.ofNat 64 k ≠ 0#64 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  have h1 : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
  have h2 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at h
  have h3 : (cap + k) % 2 ^ 64 = cap + k := Nat.mod_eq_of_lt (by omega)
  omega

private theorem v5_cap_add1_eq_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
  beq_eq_false_iff_ne.mpr (v5_niche_add_ne_zero hcap ⟨by omega, by omega⟩)

private theorem v5_cap_add1_ne_true {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 != 0#64) = true :=
  bne_iff_ne.mpr (v5_niche_add_ne_zero hcap ⟨by omega, by omega⟩)

private theorem v5_cap_add2_ne_true {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 2#64 != 0#64) = true :=
  bne_iff_ne.mpr (v5_niche_add_ne_zero hcap ⟨by omega, by omega⟩)

private theorem v5_xor_sign_ult_11_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).ult 0xb#64 = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
  have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
    have h0 : Nat.testBit cap 63 = false := Nat.testBit_lt_two_pow (by omega)
    have h1 : Nat.testBit 0x8000000000000000 63 = true := by decide
    simp [h0, h1]
  have hdiv : Nat.testBit (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat 63 =
      decide ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat / 2 ^ 63 % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  change (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat.testBit 63 = true at hmsb
  rw [hmsb] at hdiv
  have hq : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat / 2 ^ 63 % 2 = 1 :=
    of_decide_eq_true hdiv.symm
  omega

private theorem ite_true_eq {α : Type _} {c : Prop} [hdec : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_false_eq {α : Type _} {c : Prop} [hdec : Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  cases hdec with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem v5_sepElim {G : SepProp} : SepElim (fun P => P ⊢ G) where
  mono hP hG := Entails.trans hP hG
  ex h := sepExists_elim h
  pure h := pure_sepConj_elim_left h

private theorem v5_pull_ex {G : SepProp} {α : Type} {Φ : α → SepProp} {R : SepProp}
    (hk : ∀ x, (Φ x ∗ R) ⊢ G) : ((∃ₛ x, Φ x) ∗ R) ⊢ G :=
  Entails.trans (sepConj_mono_left R (sepExists_elim fun x => AtomSep.sepImp_intro (hk x)))
    (AtomSep.sepImp_mp _ _)

private theorem v5_pull_ex_r {G : SepProp} {α : Type} {Φ : α → SepProp} {L : SepProp}
    (hk : ∀ x, (L ∗ Φ x) ⊢ G) : (L ∗ (∃ₛ x, Φ x)) ⊢ G :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_comm L _))
    (v5_pull_ex fun x => Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ L)) (hk x))

private theorem v5_pull_pure {G : SepProp} {φ : Prop} {P R : SepProp}
    (hk : φ → (P ∗ R) ⊢ G) : ((⌜φ⌝ ∗ P) ∗ R) ⊢ G :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left hk)

private theorem v5_pull_pure_r {G : SepProp} {φ : Prop} {L P : SepProp}
    (hk : φ → (L ∗ P) ⊢ G) : (L ∗ (⌜φ⌝ ∗ P)) ⊢ G :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left fun h => Entails.trans (by sep_perm) (hk h))

private theorem v5_repack1 {G P A B R : SepProp}
    (hperm : P ⊢ A ∗ R) (hrep : A ⊢ B) (hk : (B ∗ R) ⊢ G) : P ⊢ G :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left R hrep) hk)

private theorem v5_repack2 {G P A A' B B' R : SepProp}
    (hperm : P ⊢ A ∗ B ∗ R) (hA : A ⊢ A') (hB : B ⊢ B') (hk : (A' ∗ B' ∗ R) ⊢ G) : P ⊢ G :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left _ hA)
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hB)) hk))

private theorem v5_peek_optAuth {G : SepProp} {block : BitVec 64 → Nat → SepProp}
    {P Frame : SepProp} (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator)
    (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 2#64 != 0#64) = true →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ G) : P ⊢ G := by
  cases opt with
  | none =>
      refine Entails.trans hperm ?_
      dsimp only [OptProtoAuthenticatorOwn]
      refine v5_pull_ex fun tail => v5_pull_pure fun hbd => ?_
      refine Entails.trans (by sep_perm)
        (hk Defs.vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide) ?_)
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hbd (by sep_perm)
  | some a =>
      refine Entails.trans hperm ?_
      dsimp only [OptProtoAuthenticatorOwn, Defs.ProtoAuthenticatorOwn]
      refine v5_pull_pure fun hbd => ?_
      refine peek_byteVec v5_sepElim (block := block)
        (Frame := Defs.SpqrByteVecOwn block (p + 24#64) dq a.macKey ∗ Frame)
        p dq a.rootKey (by sep_perm) ?_
      intro cap rest hcap hrep
      refine Entails.trans (by sep_perm)
        (hk (BitVec.ofNat 64 cap) (rest ∗ Defs.SpqrByteVecOwn block (p + 0x18#64) dq a.macKey)
          (v5_cap_add2_ne_true hcap) ?_)
      dsimp only [OptProtoAuthenticatorOwn, Defs.ProtoAuthenticatorOwn]
      exact pure_sepConj_intro_left hbd (Entails.trans (by sep_perm) (sepConj_mono_left _ hrep))

/-! ## Generic External `encoded_len` Call Stepper -/

private theorem v5_call_encLen
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    {sym argIdx : Nat} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P Own R : SepProp} {ptr : BitVec 64} {n : Nat}
    (hNone : v1Prog.fns sym = none)
    (hExt : (v1Ext pl block dq).calls sym 1 (encLenV4Spec ptr Own n))
    (hArg : envGetList env [argIdx] = [.int .w64 ptr])
    (hFit : n < 2 ^ 63)
    (hPre : P ⊢ Own ∗ R)
    (hCont : (Own ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased v1Prog (v1Ext pl block dq)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (v1Ext pl block dq)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 (BitVec.ofNat 64 n) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased v1Prog (v1Ext pl block dq)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (v1Ext pl block dq)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call sym 1 [argIdx] :: rest) env k := by
  refine wpProgOps_call_ext_gpr1 (xs := [ptr]) (F := R) hNone hExt hArg rfl
    (Entails.trans hPre (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hFit⟩ Entails.rfl))) ?_
  intro r0
  dsimp only
  refine v5_pull_pure fun hr0 => ?_
  subst hr0
  exact hCont

local macro "v5_after_call" : tactic => `(tactic| (prog_term; prog_term))

/-! ## Shared Dispatch (B0 → B2 → Arm) and Shared Tail Wrapping (B82 / B22) -/

private def v1SwitchTgt : Nat → BlockId
  | 0 => 3 | 1 => 24 | 2 => 15 | 3 => 16 | 4 => 5 | 5 => 29
  | 6 => 31 | 7 => 21 | 8 => 38 | 9 => 10 | _ => 36

private theorem jt_byte_ptsTo {pl : LinkPlacement} (idx : Nat) (h : idx < 11) :
    RODataAtomLoaded encLenV1StateJtAtom pl ⊢
      ptsTo (pl.atomAddr encLenV1StateJtAtom.id + BitVec.ofNat 64 idx) .discarded
        [encLenV1StateJtAtom.bytes[idx]'(by
          have : encLenV1StateJtAtom.bytes.length = 11 := by decide
          omega)] := by
  have hsub : idx + 1 ≤ encLenV1StateJtAtom.size := by
    have : encLenV1StateJtAtom.size = 11 := by decide
    omega
  have hsl := RODataAtomLoaded.to_ptsTo_slice (atom := encLenV1StateJtAtom) (pl := pl)
    (off := idx) (len := 1) (by decide) (by decide) hsub
  have heq : (encLenV1StateJtAtom.bytes.drop idx).take 1 =
      [encLenV1StateJtAtom.bytes[idx]'(by
        have : encLenV1StateJtAtom.bytes.length = 11 := by decide
        omega)] := by
    interval_cases idx <;> rfl
  rwa [heq] at hsl

private theorem v5_mid_assert {callRec} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit} {cond : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hTrue : (envGet env cond).asBool = true)
    (hCont : P ⊢ wpOps (midArch arm64V4Arch callRec) .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps (midArch arm64V4Arch callRec) .erased envCtx cfg ab onExit (.assert cond :: rest) env k := by
  have h := ProofLib.V4.Tactics.wpOps_assert_erased (A := midArch arm64V4Arch callRec) hTrue
    ((ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mpr hCont)
  exact (ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mp h

private theorem v5_mid_nil {callRec} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ k env) :
    P ⊢ wpOps (midArch arm64V4Arch callRec) .erased envCtx cfg ab onExit [] env k := by
  have h' := ProofLib.V4.Tactics.wpOps_nil_erased (A := midArch arm64V4Arch callRec)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    ((ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mpr h)
  exact (ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mp h'

private theorem v5_mid_switch {callRec} {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {disc : VarId} {cases : List (BlockId × List VarId)} {dflt : Option (BlockId × List VarId)}
    {env : List Val} {P : SepProp} {idx : Nat} {tgt : BlockId} {argVars : List VarId} {vals : List Val}
    (hDisc : (envGet env disc).asNat = idx)
    (hCase : cases[idx]? = some (tgt, argVars))
    (hArgs : envGetList env argVars = vals)
    (hJump : P ⊢ jump tgt vals) :
    P ⊢ wpTerm (midArch arm64V4Arch callRec) .erased envCtx bid jump post tailPost
      (.switch disc cases dflt) env := by
  have h := ProofLib.Core.V5.wpTerm_switch_erased (A := midArch arm64V4Arch callRec)
    (envCtx := envCtx) (blkId := bid) (post := post) (tailPost := tailPost)
    (arms := cases) (defTgt := dflt)
    hDisc (by simp [hCase]) hArgs
    ((ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mpr hJump)
  exact (ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mp h

set_option maxRecDepth 8192 in
private theorem v5_v1_dispatch
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {selfPtr w0 : BitVec 64} {R : SepProp}
    (idx : Nat) (hidx : idx < 11)
    (hne : (w0 + 2#64 != 0#64) = true)
    (hidx_eq :
      (if (w0 ^^^ 0x8000000000000000#64).ult 0xb#64 = true
       then w0 ^^^ 0x8000000000000000#64 else 7#64) = BitVec.ofNat 64 idx)
    (hk : (ptsToU64 selfPtr dq w0 ∗ R) ⊢
      (v1BlkCtx onExit pl block dq ab post).wpBlk (v1SwitchTgt idx) [.int .w64 selfPtr]) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ ptsToU64 selfPtr dq w0 ∗ R) ⊢
      (v1BlkCtx onExit pl block dq ab post).wpBlk 0 [.int .w64 selfPtr] := by
  prog_enter
  prog_steps_block
  rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact hne)]
  prog_enter
  prog_steps_block
  have hsel :
      (if evalCmpPred (L2.cmpPredInvert CmpPred.uge) W.w64 (w0 ^^^ 0x8000000000000000#64) 11#64 = true
       then w0 ^^^ 0x8000000000000000#64
       else BitVec.zeroExtend W.w64.bits 7#32) = BitVec.ofNat 64 idx := by
    simpa [L2.cmpPredInvert, evalCmpPred, W.bits] using hidx_eq
  rw [hsel]
  dsimp only [progArch, v1BlkCtx, v1Ext, v1SymAddr]
  have hjt := jt_byte_ptsTo (pl := pl) idx hidx
  refine Entails.trans (sepConj_mono_left _ hjt) ?_
  prog_load
  repeat prog_pure
  refine v5_mid_assert ?_ ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, midArch, arm64V4Arch, v1SymAddr, BitVec.add_assoc]
    interval_cases idx <;>
      (simp only [beq_iff_eq, reduceIte]; congr 1)
  · refine Entails.trans (by sep_cancel :
      (ptsTo (pl.atomAddr encLenV1StateJtAtom.id + BitVec.ofNat 64 idx) .discarded _ ∗
        ptsToU64 selfPtr dq w0 ∗ R) ⊢ (ptsToU64 selfPtr dq w0 ∗ R)) ?_
    refine v5_mid_nil ?_
    refine v5_mid_switch (idx := idx) (tgt := v1SwitchTgt idx) (argVars := [57])
      (vals := [.int .w64 selfPtr]) ?_ ?_ rfl hk
    · change (Val.int W.w64 (BitVec.ofNat 64 idx)).asNat = idx
      dsimp only [Val.asNat, W.bits]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    · interval_cases idx <;> rfl

private def v1PostOf (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (pb : V1State) : List Val → SepProp :=
  fun rets => matchGprList 1 rets (fun rs => match rs with
    | [r0] => ⌜r0 = BitVec.ofNat 64 (V1State.encodedLen pb)⌝ ∗ V1StatePBOwn block selfPtr dq pb
    | _ => ⌜False⌝)

private theorem v5_v1_blk82
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    {selfPtr : BitVec 64} {pb : V1State} {P : SepProp} {innerLen : Nat} {u0 : Val}
    (henc : V1State.encodedLen pb = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen)
    (hfit : V1State.encodedLen pb < 2 ^ 63)
    (hpack : P ⊢ V1StatePBOwn block selfPtr dq pb) :
    P ⊢ (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq pb)).wpBlk 82
      [.int .w64 (BitVec.ofNat 64 innerLen), u0] := by
  prog_enter
  prog_steps_block
  rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
  prog_enter
  prog_steps_block
  rw [v5_msg_wrap_add_eq, ← henc]
  exact pure_sepConj_intro_left rfl hpack

private theorem v5_v1_blk22
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    {selfPtr : BitVec 64} {pb : V1State} {P : SepProp} {innerLen : Nat}
    (henc : V1State.encodedLen pb = 1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen)
    (hfit : V1State.encodedLen pb < 2 ^ 63)
    (hpack : P ⊢ V1StatePBOwn block selfPtr dq pb) :
    P ⊢ (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq pb)).wpBlk 22
      [.int .w64 (BitVec.ofNat 64 innerLen)] := by
  prog_enter
  prog_steps_block
  rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
  prog_enter
  prog_steps_block
  rw [v5_msg_wrap_add_eq, ← henc]
  exact pure_sepConj_intro_left rfl hpack

/-! ## Per-Arm Proofs -/

private theorem arm_none_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨none⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨none⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  refine Entails.trans (by sep_cancel :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨none⟩) ⊢
      V1StatePBOwn block selfPtr dq ⟨none⟩) ?_
  dsimp only [V1StatePBOwn]
  refine sepExists_elim fun tail => pure_sepConj_elim_left fun hbd => ?_
  prog_enter
  prog_steps_block
  rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, nicheMinus2Word]; decide)]
  prog_enter
  prog_steps_block
  refine pure_sepConj_intro_left rfl ?_
  dsimp only [V1StatePBOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left hbd (by sep_perm)

private theorem arm_headerSent_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.HeaderSent)
    (hfit : V1State.encodedLen ⟨some (.headerSent v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.headerSent v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.headerSent v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc : V1State.encodedLen ⟨some (.headerSent v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)) +
        V1State.Chunked.HeaderSent.encodedLen v :=
    encodeMessage_length _ 3#32 v (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 2 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt]
  prog_enter
  prog_steps_block
  refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, v, rfl⟩ rfl (by omega) (by sep_perm) ?_
  v5_after_call
  prog_enter
  v5_after_call
  refine v5_v1_blk22 henc hfit ?_
  dsimp only [V1StatePBOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left hbd (by sep_perm)

private theorem arm_ct1Sampled_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.Ct1Sampled)
    (hfit : V1State.encodedLen ⟨some (.ct1Sampled v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.ct1Sampled v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Sampled v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc : V1State.encodedLen ⟨some (.ct1Sampled v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)) +
        V1State.Chunked.Ct1Sampled.encodedLen v :=
    encodeMessage_length _ 8#32 v (by decide)
  have hB21 : (ChunkedCt1SampledPBOwn block selfPtr dq v) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Sampled v)⟩)).wpBlk 21 [.int .w64 selfPtr] := by
    prog_enter
    refine v5_call_encLen (by decide) ⟨rfl, selfPtr, v, rfl⟩ rfl (by omega) (by sep_perm) ?_
    v5_after_call
    exact v5_v1_blk22 henc hfit (by dsimp only [V1StatePBOwn]; sep_cancel)
  dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]
  refine v5_pull_pure_r fun hbd => ?_
  cases huc : v.uc with
  | none =>
      dsimp only [OptUnchunkedCt1SentPBOwn]
      refine Entails.trans (by sep_perm :
        (RODataAtomLoaded encLenV1StateJtAtom pl ∗
          (∃ₛ tail : List (BitVec 8), ⌜selfPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
            ptsToU64 selfPtr dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64) dq tail) ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk) ⊢
        ((∃ₛ tail : List (BitVec 8), ⌜selfPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
            ptsToU64 selfPtr dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64) dq tail) ∗
          (RODataAtomLoaded encLenV1StateJtAtom pl ∗
           OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
           OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk))) ?_
      refine v5_pull_ex fun tail => v5_pull_pure fun hbd' => ?_
      refine Entails.trans (by sep_perm :
        ((ptsToU64 selfPtr dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64) dq tail) ∗
          RODataAtomLoaded encLenV1StateJtAtom pl ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk) ⊢
        (RODataAtomLoaded encLenV1StateJtAtom pl ∗ ptsToU64 selfPtr dq Defs.vecNoneNicheWord ∗
          (ptsTo (selfPtr + 8#64) dq tail ∗
           OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
           OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk)))
        (v5_v1_dispatch (w0 := Defs.vecNoneNicheWord) 7 (by omega) (by decide) (by decide) ?_)
      dsimp only [v1SwitchTgt]
      refine Entails.trans ?_ hB21
      dsimp only [ChunkedCt1SampledPBOwn]; rw [huc]; dsimp only [OptUnchunkedCt1SentPBOwn]
      refine pure_sepConj_intro_left hbd ?_
      refine Entails.trans (by sep_perm :
        (ptsToU64 selfPtr dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64) dq tail ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk) ⊢
        ((ptsToU64 selfPtr dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64) dq tail) ∗
          (OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
           OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk)))
        (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hbd' Entails.rfl
  | some u =>
      dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
      refine Entails.trans (by sep_perm :
        (RODataAtomLoaded encLenV1StateJtAtom pl ∗
          (⌜selfPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ Defs.SpqrByteVecOwn block selfPtr dq u.hdr ∗
            Defs.SpqrByteVecOwn block (selfPtr + 0x18#64) dq u.es ∗
            Defs.SpqrByteVecOwn block (selfPtr + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (selfPtr + 0x48#64) dq u.auth ∗
            ptsToU64 (selfPtr + 0x78#64) dq u.epoch) ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk) ⊢
        (⌜selfPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
          (Defs.SpqrByteVecOwn block selfPtr dq u.hdr ∗
            (RODataAtomLoaded encLenV1StateJtAtom pl ∗
             Defs.SpqrByteVecOwn block (selfPtr + 0x18#64) dq u.es ∗
             Defs.SpqrByteVecOwn block (selfPtr + 0x30#64) dq u.ct1 ∗
             OptProtoAuthenticatorOwn block (selfPtr + 0x48#64) dq u.auth ∗
             ptsToU64 (selfPtr + 0x78#64) dq u.epoch ∗
             OptPolyEncoderPBOwn block (selfPtr + 0x80#64) dq v.sendingCt1 ∗
             OptPolyDecoderPBOwn block (selfPtr + 0xb8#64) dq v.receivingEk)))) ?_
      refine pure_sepConj_elim_left fun hbd' => ?_
      refine peek_byteVec v5_sepElim (block := block) selfPtr dq u.hdr Entails.rfl ?_
      intro cap rest hcap hrep
      refine Entails.trans (by sep_perm)
        (v5_v1_dispatch (w0 := BitVec.ofNat 64 cap) 7 (by omega) (v5_cap_add2_ne_true hcap)
          (by rw [v5_xor_sign_ult_11_false hcap]; rfl) ?_)
      dsimp only [v1SwitchTgt]
      refine Entails.trans ?_ hB21
      dsimp only [ChunkedCt1SampledPBOwn]; rw [huc]; dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
      refine pure_sepConj_intro_left hbd ?_
      refine v5_repack1 (by sep_perm) hrep ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hbd' Entails.rfl))
      sep_perm

private theorem bv_ofNat_add_comm (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem v5_peek_optPolyEnc {G : SepProp} {block : BitVec 64 → Nat → SepProp}
    {P Frame : SepProp} (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder)
    (hperm : P ⊢ OptPolyEncoderPBOwn block p dq opt ∗ Frame)
    (hNone : opt = none → ∀ (tail : List (BitVec 8)),
      ((ptsToU64 p dq Defs.vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢ OptPolyEncoderPBOwn block p dq opt) →
      (ptsToU64 p dq Defs.vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) ⊢ G)
    (hSome : ∀ pe, opt = some pe → ∀ (cap : Nat) (rest : SepProp),
      cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pe) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ G) : P ⊢ G := by
  refine Entails.trans hperm ?_
  cases h : opt with
  | none =>
      dsimp only [OptPolyEncoderPBOwn]
      refine v5_pull_ex fun tail => v5_pull_pure fun hbd => ?_
      refine Entails.trans (by sep_perm) (hNone h tail ?_)
      rw [h]; dsimp only [OptPolyEncoderPBOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hbd Entails.rfl
  | some pe =>
      dsimp only [OptPolyEncoderPBOwn]
      refine peek_polyEncoder v5_sepElim (block := block) (Frame := Frame) p dq pe Entails.rfl ?_
      intro cap rest hcap hrep
      exact hSome pe h cap rest hcap hrep

private theorem v5_peek_optPolyDec {G : SepProp} {block : BitVec 64 → Nat → SepProp}
    {P Frame : SepProp} (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder)
    (hperm : P ⊢ OptPolyDecoderPBOwn block p dq opt ∗ Frame)
    (hNone : opt = none → ∀ (tail : List (BitVec 8)),
      ((ptsToU64 p dq Defs.vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢ OptPolyDecoderPBOwn block p dq opt) →
      (ptsToU64 p dq Defs.vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) ⊢ G)
    (hSome : ∀ pd, opt = some pd → ∀ (cap : Nat) (rest : SepProp),
      cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pd) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ G) : P ⊢ G := by
  refine Entails.trans hperm ?_
  cases h : opt with
  | none =>
      dsimp only [OptPolyDecoderPBOwn]
      refine v5_pull_ex fun tail => v5_pull_pure fun hbd => ?_
      refine Entails.trans (by sep_perm) (hNone h tail ?_)
      rw [h]; dsimp only [OptPolyDecoderPBOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hbd Entails.rfl
  | some pd =>
      dsimp only [OptPolyDecoderPBOwn]
      refine peek_polyDecoder v5_sepElim (block := block) (Frame := Frame) p dq pd Entails.rfl ?_
      intro cap rest hcap hrep
      exact hSome pd h cap rest hcap hrep

private theorem arm_keysUnsampled_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.KeysUnsampled)
    (hfit : V1State.encodedLen ⟨some (.keysUnsampled v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.keysUnsampled v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.keysUnsampled v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.keysUnsampled v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) +
        (V1State.Chunked.KeysUnsampled.encodeRaw v).length :=
    encodeMessage_length _ 1#32 v (by decide)
  have hinner : (V1State.Chunked.KeysUnsampled.encodeRaw v).length =
      match v.uc with
      | none => 0
      | some u => 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
          V1State.Unchunked.KeysUnsampled.encodedLen u := by
    cases huc : v.uc <;>
      simpa [V1State.Chunked.KeysUnsampled.encodeRaw, V1State.Unchunked.KeysUnsampled.encodedLen, huc] using
        encodeOptMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 v.uc (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 0 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedKeysUnsampledPBOwn]
  cases huc : v.uc with
  | none =>
      rw [huc] at hinner; dsimp only at hinner; rw [hinner] at henc_outer
      dsimp only [OptUnchunkedKeysUnsampledPBOwn]
      refine Entails.trans (by sep_perm :
        (ptsToU64 selfPtr dq 0x8000000000000000#64 ∗
          (∃ₛ t2 : List (BitVec 8), ⌜(selfPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 ∧ t2.length = 48⌝ ∗
            ptsToU64 (selfPtr + 8#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t2) ∗
          ptsTo (selfPtr + 0x40#64) dq tail) ⊢
        ((∃ₛ t2 : List (BitVec 8), ⌜(selfPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 ∧ t2.length = 48⌝ ∗
            ptsToU64 (selfPtr + 8#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t2) ∗
          (ptsToU64 selfPtr dq 0x8000000000000000#64 ∗ ptsTo (selfPtr + 0x40#64) dq tail))) ?_
      refine v5_pull_ex fun t2 => v5_pull_pure fun hbd2 => ?_
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, nicheMinus2Word]; decide)]
      prog_enter
      prog_steps_block
      refine v5_v1_blk82 henc_outer hfit ?_
      dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn]; rw [huc]; dsimp only [OptUnchunkedKeysUnsampledPBOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left hbd ?_
      refine Entails.trans (by sep_perm :
        ((ptsToU64 (selfPtr + 8#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t2) ∗
          ptsToU64 selfPtr dq 0x8000000000000000#64 ∗ ptsTo (selfPtr + 0x40#64) dq tail) ⊢
        (ptsToU64 selfPtr dq 0x8000000000000000#64 ∗
          (ptsToU64 (selfPtr + 8#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t2) ∗
          ptsTo (selfPtr + 0x40#64) dq tail))
        (sepConj_mono_right _ (sepConj_mono_left _ ?_))
      refine Entails.trans ?_ (sepExists_intro _ t2)
      exact pure_sepConj_intro_left hbd2 Entails.rfl
  | some u =>
      rw [huc] at hinner; dsimp only at hinner; rw [hinner] at henc_outer
      set n1 := V1State.Unchunked.KeysUnsampled.encodedLen u
      set f1 := 1 + varintLen (BitVec.ofNat 64 n1) + n1
      dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]
      refine Entails.trans (by sep_perm :
        (ptsToU64 selfPtr dq 0x8000000000000000#64 ∗
          (⌜(selfPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
            OptProtoAuthenticatorOwn block (selfPtr + 8#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x30#64) dq u.epoch) ∗
          ptsTo (selfPtr + 0x40#64) dq tail) ⊢
        (⌜(selfPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
          (OptProtoAuthenticatorOwn block (selfPtr + 8#64) dq u.auth ∗
            (ptsToU64 selfPtr dq 0x8000000000000000#64 ∗
             ptsToU64 (selfPtr + 8#64 + 0x30#64) dq u.epoch ∗
             ptsTo (selfPtr + 0x40#64) dq tail)))) ?_
      refine pure_sepConj_elim_left fun hbd2 => ?_
      refine v5_peek_optAuth (selfPtr + 8#64) dq u.auth Entails.rfl ?_
      intro w rest hne hrep
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact hne)]
      refine v5_repack1 (by sep_perm) hrep ?_
      have hPackUc : (OptProtoAuthenticatorOwn block (selfPtr + 8#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x30#64) dq u.epoch) ⊢
          UnchunkedKeysUnsampledPBOwn block (selfPtr + 8#64) dq u :=
        pure_sepConj_intro_left hbd2 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      have hf1_lt : 1 + varintLen (BitVec.ofNat 64 u.encodedLen) + u.encodedLen < 2 ^ 64 := by
        have : f1 < 2 ^ 64 := by omega
        simpa [f1, n1] using this
      rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult hf1_lt)]
      rw [v5_msg_wrap_add_eq]
      refine v5_v1_blk82 henc_outer hfit ?_
      dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn]; rw [huc]; dsimp only [OptUnchunkedKeysUnsampledPBOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hbd (by sep_perm)

/-! ### Helper for 6 Standard 2-Field Arms -/

private theorem off8_add (p a b : BitVec 64) (h : 8#64 + a = b) : p + 8#64 + a = p + b := by
  rw [BitVec.add_assoc, h]

private theorem arm_keysSampled_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.KeysSampled)
    (hfit : V1State.encodedLen ⟨some (.keysSampled v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.keysSampled v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.keysSampled v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.keysSampled v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysSampled.encodeRaw v).length) +
        (V1State.Chunked.KeysSampled.encodeRaw v).length :=
    encodeMessage_length _ 2#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialEncoder.encodeRaw 2#32 v.sendingHdr).length
  have hsum_len : (V1State.Chunked.KeysSampled.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.KeysSampled.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialEncoder.encodeRaw 2#32 v.sendingHdr (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 1 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedKeysSampledPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x68#64 0x70#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x8000000000000001#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
        OptUnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq v.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 8#64 + 0x68#64) dq v.sendingHdr) ∗
      ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingHdr ∗
       ptsToU64 selfPtr dq 0x8000000000000001#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB67 : ∀ (u0 : Val),
      (OptUnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingHdr ∗
       ptsToU64 selfPtr dq 0x8000000000000001#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.keysSampled v)⟩)).wpBlk 67
        [.int .w64 (BitVec.ofNat 64 f2), .int .w64 (BitVec.ofNat 64 f1)] := by
    intro _
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedKeysSampledPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x68#64 0x70#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB27 : ∀ (pe : PolynomialEncoder), v.sendingHdr = some pe →
      (OptUnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       PolynomialEncoderPBOwn block (selfPtr + 0x70#64) dq pe ∗
       ptsToU64 selfPtr dq 0x8000000000000001#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.keysSampled v)⟩)).wpBlk 27
        [.int .w64 (selfPtr + 0x70#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    intro pe hpe
    have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) +
        PolynomialEncoder.encodedLen pe := by
      simpa [f2, hpe, PolynomialEncoder.encodedLen] using hf2_eq
    prog_enter
    refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x70#64, pe, rfl⟩ rfl (by omega) (by sep_perm) ?_
    v5_after_call
    prog_enter
    prog_steps_block
    rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
    rw [v5_msg_wrap_add_eq, ← hf2']
    refine Entails.trans ?_ (hB67 (.int .w64 0#64))
    rw [hpe]; dsimp only [OptPolyEncoderPBOwn]; sep_perm
  have hB66 : v.sendingHdr = none →
      (OptUnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingHdr ∗
       ptsToU64 selfPtr dq 0x8000000000000001#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.keysSampled v)⟩)).wpBlk 66
        [.int .w64 (BitVec.ofNat 64 f1)] := by
    intro hpe
    have hf2' : f2 = 0 := by simpa [f2, hpe] using hf2_eq
    have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
    prog_enter
    prog_steps_block
    have h67 := hB67 (.int .w64 0#64)
    rw [hf2_zero] at h67
    simpa only [BitVec.or_self] using h67
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedHeaderSentPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      have hRep1 : (ptsToU64 (selfPtr + 8#64) dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t1) ⊢
          OptUnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedHeaderSentPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyEnc (block := block) (selfPtr + 0x70#64) dq v.sendingHdr (by sep_perm)
        (fun hpe _ hrep2 => ?_) (fun pe hpe _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, Defs.vecNoneNicheWord]; decide)]
        have h66 := hB66 hpe; rw [hf1_zero] at h66
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h66)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact v5_cap_add1_ne_true hcap2)]
        have h27 := hB27 pe hpe; rw [hf1_zero] at h27
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h27)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) +
          V1State.Unchunked.HeaderSent.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.HeaderSent.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine peek_byteVec v5_sepElim (block := block)
        (Frame := Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.dk ∗
          OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x30#64) dq u.auth ∗
          ptsToU64 (selfPtr + 8#64 + 0x60#64) dq u.epoch ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingHdr ∗
          ptsToU64 selfPtr dq 0x8000000000000001#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail)
        (selfPtr + 8#64) dq u.ek (by sep_perm) ?_
      intro cap1 rest1 hcap1 hrep1
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap1]; decide)]
      refine v5_repack1 (by sep_perm) hrep1 ?_
      have hPackUc : (Defs.SpqrByteVecOwn block (selfPtr + 8#64) dq u.ek ∗
            Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.dk ∗
            OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x30#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x60#64) dq u.epoch) ⊢
          UnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq u ⊢
          OptUnchunkedHeaderSentPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyEnc (block := block) (selfPtr + 0x70#64) dq v.sendingHdr (by sep_perm)
        (fun hpe _ hrep2 => ?_) (fun pe hpe _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB66 hpe))
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB27 pe hpe))

private theorem arm_ct1Received_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.Ct1Received)
    (hfit : V1State.encodedLen ⟨some (.ct1Received v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.ct1Received v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Received v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.ct1Received v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw v).length) +
        (V1State.Chunked.Ct1Received.encodeRaw v).length :=
    encodeMessage_length _ 4#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length
  have hsum_len : (V1State.Chunked.Ct1Received.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.Ct1Received.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialEncoder.encodeRaw 2#32 v.sendingEk (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 3 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedCt1ReceivedPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x68#64 0x70#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x8000000000000003#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 8#64 + 0x68#64) dq v.sendingEk) ∗
      ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000003#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB63 :
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000003#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Received v)⟩)).wpBlk 63
        [.int .w64 (BitVec.ofNat 64 f2), .int .w64 (BitVec.ofNat 64 f1)] := by
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedCt1ReceivedPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x68#64 0x70#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB19 : ∀ (pe : PolynomialEncoder), v.sendingEk = some pe →
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       PolynomialEncoderPBOwn block (selfPtr + 0x70#64) dq pe ∗
       ptsToU64 selfPtr dq 0x8000000000000003#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Received v)⟩)).wpBlk 19
        [.int .w64 (selfPtr + 0x70#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    intro pe hpe
    have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) +
        PolynomialEncoder.encodedLen pe := by
      simpa [f2, hpe, PolynomialEncoder.encodedLen] using hf2_eq
    prog_enter
    refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x70#64, pe, rfl⟩ rfl (by omega) (by sep_perm) ?_
    v5_after_call
    prog_enter
    prog_steps_block
    rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
    rw [v5_msg_wrap_add_eq, ← hf2']
    refine Entails.trans ?_ hB63
    rw [hpe]; dsimp only [OptPolyEncoderPBOwn]; sep_perm
  have hB62 : v.sendingEk = none →
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000003#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Received v)⟩)).wpBlk 62
        [.int .w64 (BitVec.ofNat 64 f1)] := by
    intro hpe
    have hf2' : f2 = 0 := by simpa [f2, hpe] using hf2_eq
    have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
    prog_enter
    prog_steps_block
    have h63 := hB63; rw [hf2_zero] at h63
    simpa only [BitVec.or_self] using h63
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      have hRep1 : (ptsToU64 (selfPtr + 8#64) dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t1) ⊢
          OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyEnc (block := block) (selfPtr + 0x70#64) dq v.sendingEk (by sep_perm)
        (fun hpe _ hrep2 => ?_) (fun pe hpe _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, Defs.vecNoneNicheWord]; decide)]
        have h62 := hB62 hpe; rw [hf1_zero] at h62
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h62)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact v5_cap_add1_ne_true hcap2)]
        have h19 := hB19 pe hpe; rw [hf1_zero] at h19
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h19)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
          V1State.Unchunked.EkSentCt1Received.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.EkSentCt1Received.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine peek_byteVec v5_sepElim (block := block)
        (Frame := Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x30#64) dq u.auth ∗
          ptsToU64 (selfPtr + 8#64 + 0x60#64) dq u.epoch ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x70#64) dq v.sendingEk ∗
          ptsToU64 selfPtr dq 0x8000000000000003#64 ∗ ptsTo (selfPtr + 0xa8#64) dq tail)
        (selfPtr + 8#64) dq u.dk (by sep_perm) ?_
      intro cap1 rest1 hcap1 hrep1
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap1]; decide)]
      refine v5_repack1 (by sep_perm) hrep1 ?_
      have hPackUc : (Defs.SpqrByteVecOwn block (selfPtr + 8#64) dq u.dk ∗
            Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x30#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x60#64) dq u.epoch) ⊢
          UnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq u ⊢
          OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyEnc (block := block) (selfPtr + 0x70#64) dq v.sendingEk (by sep_perm)
        (fun hpe _ hrep2 => ?_) (fun pe hpe _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB62 hpe))
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB19 pe hpe))

private theorem arm_ekSentCt1Received_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.EkSentCt1Received)
    (hfit : V1State.encodedLen ⟨some (.ekSentCt1Received v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.ekSentCt1Received v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekSentCt1Received v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.ekSentCt1Received v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw v).length) +
        (V1State.Chunked.EkSentCt1Received.encodeRaw v).length :=
    encodeMessage_length _ 5#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialDecoder.encodeRaw 3#32 v.receivingCt2).length
  have hsum_len : (V1State.Chunked.EkSentCt1Received.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.EkSentCt1Received.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialDecoder.encodeRaw 3#32 v.receivingCt2 (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 4 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedEkSentCt1ReceivedPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x68#64 0x70#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x8000000000000004#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0x90 ≤ 2 ^ 64⌝ ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 8#64 + 0x68#64) dq v.receivingCt2) ∗
      ptsTo (selfPtr + 0x98#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0x90 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x70#64) dq v.receivingCt2 ∗
       ptsToU64 selfPtr dq 0x8000000000000004#64 ∗ ptsTo (selfPtr + 0x98#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB55 :
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x70#64) dq v.receivingCt2 ∗
       ptsToU64 selfPtr dq 0x8000000000000004#64 ∗ ptsTo (selfPtr + 0x98#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekSentCt1Received v)⟩)).wpBlk 55
        [.int .w64 (BitVec.ofNat 64 f2), .int .w64 (BitVec.ofNat 64 f1)] := by
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedEkSentCt1ReceivedPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x68#64 0x70#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB8 : ∀ (pd : PolynomialDecoder), v.receivingCt2 = some pd →
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       PolynomialDecoderPBOwn block (selfPtr + 0x70#64) dq pd ∗
       ptsToU64 selfPtr dq 0x8000000000000004#64 ∗ ptsTo (selfPtr + 0x98#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekSentCt1Received v)⟩)).wpBlk 8
        [.int .w64 (selfPtr + 0x70#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    intro pd hpd
    have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) +
        PolynomialDecoder.encodedLen pd := by
      simpa [f2, hpd, PolynomialDecoder.encodedLen] using hf2_eq
    prog_enter
    refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x70#64, pd, rfl⟩ rfl (by omega) (by sep_perm) ?_
    v5_after_call
    prog_enter
    prog_steps_block
    rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
    rw [v5_msg_wrap_add_eq, ← hf2']
    refine Entails.trans ?_ hB55
    rw [hpd]; dsimp only [OptPolyDecoderPBOwn]; sep_perm
  have hB54 : v.receivingCt2 = none →
      (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x70#64) dq v.receivingCt2 ∗
       ptsToU64 selfPtr dq 0x8000000000000004#64 ∗ ptsTo (selfPtr + 0x98#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekSentCt1Received v)⟩)).wpBlk 54
        [.int .w64 (BitVec.ofNat 64 f1)] := by
    intro hpd
    have hf2' : f2 = 0 := by simpa [f2, hpd] using hf2_eq
    have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
    prog_enter
    prog_steps_block
    have h55 := hB55; rw [hf2_zero] at h55
    simpa only [BitVec.or_self] using h55
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      have hRep1 : (ptsToU64 (selfPtr + 8#64) dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t1) ⊢
          OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyDec (block := block) (selfPtr + 0x70#64) dq v.receivingCt2 (by sep_perm)
        (fun hpd _ hrep2 => ?_) (fun pd hpd _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, Defs.vecNoneNicheWord]; decide)]
        have h54 := hB54 hpd; rw [hf1_zero] at h54
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h54)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact v5_cap_add1_ne_true hcap2)]
        have h8 := hB8 pd hpd; rw [hf1_zero] at h8
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h8)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
          V1State.Unchunked.EkSentCt1Received.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.EkSentCt1Received.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine peek_byteVec v5_sepElim (block := block)
        (Frame := Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x30#64) dq u.auth ∗
          ptsToU64 (selfPtr + 8#64 + 0x60#64) dq u.epoch ∗
          OptPolyDecoderPBOwn block (selfPtr + 0x70#64) dq v.receivingCt2 ∗
          ptsToU64 selfPtr dq 0x8000000000000004#64 ∗ ptsTo (selfPtr + 0x98#64) dq tail)
        (selfPtr + 8#64) dq u.dk (by sep_perm) ?_
      intro cap1 rest1 hcap1 hrep1
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap1]; decide)]
      refine v5_repack1 (by sep_perm) hrep1 ?_
      have hPackUc : (Defs.SpqrByteVecOwn block (selfPtr + 8#64) dq u.dk ∗
            Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x30#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x60#64) dq u.epoch) ⊢
          UnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq u ⊢
          OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyDec (block := block) (selfPtr + 0x70#64) dq v.receivingCt2 (by sep_perm)
        (fun hpd _ hrep2 => ?_) (fun pd hpd _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB54 hpd))
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB8 pd hpd))

private theorem arm_headerReceived_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.HeaderReceived)
    (hfit : V1State.encodedLen ⟨some (.headerReceived v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.headerReceived v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.headerReceived v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.headerReceived v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.HeaderReceived.encodeRaw v).length) +
        (V1State.Chunked.HeaderReceived.encodeRaw v).length :=
    encodeMessage_length _ 7#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hsum_len : (V1State.Chunked.HeaderReceived.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.HeaderReceived.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialDecoder.encodeRaw 2#32 v.receivingEk (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 6 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedHeaderReceivedPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x50#64 0x58#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x8000000000000006#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0x78 ≤ 2 ^ 64⌝ ∗
        OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 8#64 + 0x50#64) dq v.receivingEk) ∗
      ptsTo (selfPtr + 0x80#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0x78 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x58#64) dq v.receivingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000006#64 ∗ ptsTo (selfPtr + 0x80#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB71 :
      (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x58#64) dq v.receivingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000006#64 ∗ ptsTo (selfPtr + 0x80#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.headerReceived v)⟩)).wpBlk 71
        [.int .w64 (BitVec.ofNat 64 f2), .int .w64 (BitVec.ofNat 64 f1)] := by
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedHeaderReceivedPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x50#64 0x58#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB34 : ∀ (pd : PolynomialDecoder), v.receivingEk = some pd →
      (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       PolynomialDecoderPBOwn block (selfPtr + 0x58#64) dq pd ∗
       ptsToU64 selfPtr dq 0x8000000000000006#64 ∗ ptsTo (selfPtr + 0x80#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.headerReceived v)⟩)).wpBlk 34
        [.int .w64 (selfPtr + 0x58#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    intro pd hpd
    have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) +
        PolynomialDecoder.encodedLen pd := by
      simpa [f2, hpd, PolynomialDecoder.encodedLen] using hf2_eq
    prog_enter
    refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x58#64, pd, rfl⟩ rfl (by omega) (by sep_perm) ?_
    v5_after_call
    prog_enter
    prog_steps_block
    rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
    rw [v5_msg_wrap_add_eq, ← hf2']
    refine Entails.trans ?_ hB71
    rw [hpd]; dsimp only [OptPolyDecoderPBOwn]; sep_perm
  have hB70 : v.receivingEk = none →
      (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x58#64) dq v.receivingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000006#64 ∗ ptsTo (selfPtr + 0x80#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.headerReceived v)⟩)).wpBlk 70
        [.int .w64 (BitVec.ofNat 64 f1)] := by
    intro hpd
    have hf2' : f2 = 0 := by simpa [f2, hpd] using hf2_eq
    have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
    prog_enter
    prog_steps_block
    have h71 := hB71; rw [hf2_zero] at h71
    simpa only [BitVec.or_self] using h71
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedHeaderReceivedPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      have hRep1 : (ptsToU64 (selfPtr + 8#64) dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t1) ⊢
          OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedHeaderReceivedPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyDec (block := block) (selfPtr + 0x58#64) dq v.receivingEk (by sep_perm)
        (fun hpd _ hrep2 => ?_) (fun pd hpd _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, Defs.vecNoneNicheWord]; decide)]
        have h70 := hB70 hpd; rw [hf1_zero] at h70
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h70)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact v5_cap_add1_ne_true hcap2)]
        have h34 := hB34 pd hpd; rw [hf1_zero] at h34
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h34)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) +
          V1State.Unchunked.HeaderReceived.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.HeaderReceived.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine peek_byteVec v5_sepElim (block := block)
        (Frame := OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x18#64) dq u.auth ∗
          ptsToU64 (selfPtr + 8#64 + 0x48#64) dq u.epoch ∗
          OptPolyDecoderPBOwn block (selfPtr + 0x58#64) dq v.receivingEk ∗
          ptsToU64 selfPtr dq 0x8000000000000006#64 ∗ ptsTo (selfPtr + 0x80#64) dq tail)
        (selfPtr + 8#64) dq u.hdr (by sep_perm) ?_
      intro cap1 rest1 hcap1 hrep1
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap1]; decide)]
      refine v5_repack1 (by sep_perm) hrep1 ?_
      have hPackUc : (Defs.SpqrByteVecOwn block (selfPtr + 8#64) dq u.hdr ∗
            OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x18#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x48#64) dq u.epoch) ⊢
          UnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq u ⊢
          OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyDec (block := block) (selfPtr + 0x58#64) dq v.receivingEk (by sep_perm)
        (fun hpd _ hrep2 => ?_) (fun pd hpd _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB70 hpd))
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB34 pd hpd))

private theorem arm_ekReceivedCt1Sampled_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.EkReceivedCt1Sampled)
    (hfit : V1State.encodedLen ⟨some (.ekReceivedCt1Sampled v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.ekReceivedCt1Sampled v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length) +
        (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length :=
    encodeMessage_length _ 9#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialEncoder.encodeRaw 2#32 v.sendingCt1).length
  have hsum_len : (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 8 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedEkReceivedCt1SampledPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x80#64 0x88#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x8000000000000008#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0xb8 ≤ 2 ^ 64⌝ ∗
        OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 8#64 + 0x80#64) dq v.sendingCt1) ∗
      ptsTo (selfPtr + 0xc0#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0xb8 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq v.sendingCt1 ∗
       ptsToU64 selfPtr dq 0x8000000000000008#64 ∗ ptsTo (selfPtr + 0xc0#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB75 :
      (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq v.sendingCt1 ∗
       ptsToU64 selfPtr dq 0x8000000000000008#64 ∗ ptsTo (selfPtr + 0xc0#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩)).wpBlk 75
        [.int .w64 (BitVec.ofNat 64 f2), .int .w64 (BitVec.ofNat 64 f1)] := by
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedEkReceivedCt1SampledPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x80#64 0x88#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB41 : ∀ (pe : PolynomialEncoder), v.sendingCt1 = some pe →
      (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       PolynomialEncoderPBOwn block (selfPtr + 0x88#64) dq pe ∗
       ptsToU64 selfPtr dq 0x8000000000000008#64 ∗ ptsTo (selfPtr + 0xc0#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩)).wpBlk 41
        [.int .w64 (selfPtr + 0x88#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    intro pe hpe
    have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) +
        PolynomialEncoder.encodedLen pe := by
      simpa [f2, hpe, PolynomialEncoder.encodedLen] using hf2_eq
    prog_enter
    refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x88#64, pe, rfl⟩ rfl (by omega) (by sep_perm) ?_
    v5_after_call
    prog_enter
    prog_steps_block
    rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
    rw [v5_msg_wrap_add_eq, ← hf2']
    refine Entails.trans ?_ hB75
    rw [hpe]; dsimp only [OptPolyEncoderPBOwn]; sep_perm
  have hB74 : v.sendingCt1 = none →
      (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq v.sendingCt1 ∗
       ptsToU64 selfPtr dq 0x8000000000000008#64 ∗ ptsTo (selfPtr + 0xc0#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ekReceivedCt1Sampled v)⟩)).wpBlk 74
        [.int .w64 (BitVec.ofNat 64 f1)] := by
    intro hpe
    have hf2' : f2 = 0 := by simpa [f2, hpe] using hf2_eq
    have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
    prog_enter
    prog_steps_block
    have h75 := hB75; rw [hf2_zero] at h75
    simpa only [BitVec.or_self] using h75
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      have hRep1 : (ptsToU64 (selfPtr + 8#64) dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t1) ⊢
          OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyEnc (block := block) (selfPtr + 0x88#64) dq v.sendingCt1 (by sep_perm)
        (fun hpe _ hrep2 => ?_) (fun pe hpe _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, Defs.vecNoneNicheWord]; decide)]
        have h74 := hB74 hpe; rw [hf1_zero] at h74
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h74)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact v5_cap_add1_ne_true hcap2)]
        have h41 := hB41 pe hpe; rw [hf1_zero] at h41
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h41)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) +
          V1State.Unchunked.Ct1SentEkReceived.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.Ct1SentEkReceived.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine peek_byteVec v5_sepElim (block := block)
        (Frame := Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.ek ∗
          Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x48#64) dq u.auth ∗
          ptsToU64 (selfPtr + 8#64 + 0x78#64) dq u.epoch ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq v.sendingCt1 ∗
          ptsToU64 selfPtr dq 0x8000000000000008#64 ∗ ptsTo (selfPtr + 0xc0#64) dq tail)
        (selfPtr + 8#64) dq u.es (by sep_perm) ?_
      intro cap1 rest1 hcap1 hrep1
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap1]; decide)]
      refine v5_repack1 (by sep_perm) hrep1 ?_
      have hPackUc : (Defs.SpqrByteVecOwn block (selfPtr + 8#64) dq u.es ∗
            Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.ek ∗
            Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x48#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x78#64) dq u.epoch) ⊢
          UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq u ⊢
          OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyEnc (block := block) (selfPtr + 0x88#64) dq v.sendingCt1 (by sep_perm)
        (fun hpe _ hrep2 => ?_) (fun pe hpe _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB74 hpe))
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB41 pe hpe))

private theorem arm_ct1Acknowledged_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.Ct1Acknowledged)
    (hfit : V1State.encodedLen ⟨some (.ct1Acknowledged v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.ct1Acknowledged v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Acknowledged v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.ct1Acknowledged v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length) +
        (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length :=
    encodeMessage_length _ 10#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hsum_len : (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.Ct1Acknowledged.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialDecoder.encodeRaw 2#32 v.receivingEk (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 9 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedCt1AcknowledgedPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x80#64 0x88#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x8000000000000009#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0xa8 ≤ 2 ^ 64⌝ ∗
        OptUnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq v.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 8#64 + 0x80#64) dq v.receivingEk) ∗
      ptsTo (selfPtr + 0xb0#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0xa8 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq v.receivingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000009#64 ∗ ptsTo (selfPtr + 0xb0#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB59 :
      (OptUnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq v.receivingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000009#64 ∗ ptsTo (selfPtr + 0xb0#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Acknowledged v)⟩)).wpBlk 59
        [.int .w64 (BitVec.ofNat 64 f2), .int .w64 (BitVec.ofNat 64 f1)] := by
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedCt1AcknowledgedPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x80#64 0x88#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB13 : ∀ (pd : PolynomialDecoder), v.receivingEk = some pd →
      (OptUnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       PolynomialDecoderPBOwn block (selfPtr + 0x88#64) dq pd ∗
       ptsToU64 selfPtr dq 0x8000000000000009#64 ∗ ptsTo (selfPtr + 0xb0#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Acknowledged v)⟩)).wpBlk 13
        [.int .w64 (selfPtr + 0x88#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    intro pd hpd
    have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) +
        PolynomialDecoder.encodedLen pd := by
      simpa [f2, hpd, PolynomialDecoder.encodedLen] using hf2_eq
    prog_enter
    refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x88#64, pd, rfl⟩ rfl (by omega) (by sep_perm) ?_
    v5_after_call
    prog_enter
    prog_steps_block
    rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
    rw [v5_msg_wrap_add_eq, ← hf2']
    refine Entails.trans ?_ hB59
    rw [hpd]; dsimp only [OptPolyDecoderPBOwn]; sep_perm
  have hB58 : v.receivingEk = none →
      (OptUnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq v.receivingEk ∗
       ptsToU64 selfPtr dq 0x8000000000000009#64 ∗ ptsTo (selfPtr + 0xb0#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct1Acknowledged v)⟩)).wpBlk 58
        [.int .w64 (BitVec.ofNat 64 f1)] := by
    intro hpd
    have hf2' : f2 = 0 := by simpa [f2, hpd] using hf2_eq
    have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
    prog_enter
    prog_steps_block
    have h59 := hB59; rw [hf2_zero] at h59
    simpa only [BitVec.or_self] using h59
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedCt1SentPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      have hRep1 : (ptsToU64 (selfPtr + 8#64) dq Defs.vecNoneNicheWord ∗ ptsTo (selfPtr + 8#64 + 8#64) dq t1) ⊢
          OptUnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedCt1SentPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyDec (block := block) (selfPtr + 0x88#64) dq v.receivingEk (by sep_perm)
        (fun hpd _ hrep2 => ?_) (fun pd hpd _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, Defs.vecNoneNicheWord]; decide)]
        have h58 := hB58 hpd; rw [hf1_zero] at h58
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h58)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact v5_cap_add1_ne_true hcap2)]
        have h13 := hB13 pd hpd; rw [hf1_zero] at h13
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) h13)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) +
          V1State.Unchunked.Ct1Sent.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.Ct1Sent.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine peek_byteVec v5_sepElim (block := block)
        (Frame := Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.es ∗
          Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x48#64) dq u.auth ∗
          ptsToU64 (selfPtr + 8#64 + 0x78#64) dq u.epoch ∗
          OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq v.receivingEk ∗
          ptsToU64 selfPtr dq 0x8000000000000009#64 ∗ ptsTo (selfPtr + 0xb0#64) dq tail)
        (selfPtr + 8#64) dq u.hdr (by sep_perm) ?_
      intro cap1 rest1 hcap1 hrep1
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap1]; decide)]
      refine v5_repack1 (by sep_perm) hrep1 ?_
      have hPackUc : (Defs.SpqrByteVecOwn block (selfPtr + 8#64) dq u.hdr ∗
            Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x18#64) dq u.es ∗
            Defs.SpqrByteVecOwn block (selfPtr + 8#64 + 0x30#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (selfPtr + 8#64 + 0x48#64) dq u.auth ∗
            ptsToU64 (selfPtr + 8#64 + 0x78#64) dq u.epoch) ⊢
          UnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq u ⊢
          OptUnchunkedCt1SentPBOwn block (selfPtr + 8#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      refine v5_repack1 (by sep_perm) hRep1 ?_
      refine v5_peek_optPolyDec (block := block) (selfPtr + 0x88#64) dq v.receivingEk (by sep_perm)
        (fun hpd _ hrep2 => ?_) (fun pd hpd _ _ hcap2 hrep2 => ?_)
      · prog_enter
        prog_steps_block
        rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB58 hpd))
      · prog_enter
        prog_steps_block
        rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
        exact v5_repack1 (by sep_perm) hrep2 (Entails.trans (by sep_perm) (hB13 pd hpd))

/-! ### Two Reordered 2-Field Arms (`noHeaderReceived`, `ct2Sampled`) -/

private theorem arm_noHeaderReceived_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.NoHeaderReceived)
    (hfit : V1State.encodedLen ⟨some (.noHeaderReceived v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.noHeaderReceived v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.noHeaderReceived v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.noHeaderReceived v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw v).length) +
        (V1State.Chunked.NoHeaderReceived.encodeRaw v).length :=
    encodeMessage_length _ 6#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialDecoder.encodeRaw 2#32 v.receivingHdr).length
  have hsum_len : (V1State.Chunked.NoHeaderReceived.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.NoHeaderReceived.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialDecoder.encodeRaw 2#32 v.receivingHdr (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 5 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedNoHeaderReceivedPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x28#64 0x30#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x8000000000000005#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0x60 ≤ 2 ^ 64⌝ ∗
        OptPolyDecoderPBOwn block (selfPtr + 8#64) dq v.receivingHdr ∗
        OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 8#64 + 0x28#64) dq v.uc) ∗
      ptsTo (selfPtr + 0x68#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0x60 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0x30#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 8#64) dq v.receivingHdr ∗
       ptsToU64 selfPtr dq 0x8000000000000005#64 ∗ ptsTo (selfPtr + 0x68#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB78 : ∀ (u0 : Val),
      (OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0x30#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 8#64) dq v.receivingHdr ∗
       ptsToU64 selfPtr dq 0x8000000000000005#64 ∗ ptsTo (selfPtr + 0x68#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.noHeaderReceived v)⟩)).wpBlk 78
        [.int .w64 (BitVec.ofNat 64 f2), u0, .int .w64 (BitVec.ofNat 64 f1)] := by
    intro u0
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    change _ ⊢ (v1BlkCtx onExit pl block dq ab _).wpBlk 82
      [.int .w64 (BitVec.ofNat 64 f2 + BitVec.ofNat 64 f1), u0]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedNoHeaderReceivedPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x28#64 0x30#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB46 :
      (OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0x30#64) dq v.uc ∗
       OptPolyDecoderPBOwn block (selfPtr + 8#64) dq v.receivingHdr ∗
       ptsToU64 selfPtr dq 0x8000000000000005#64 ∗ ptsTo (selfPtr + 0x68#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.noHeaderReceived v)⟩)).wpBlk 46
        [.int .w64 (selfPtr + 0x30#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    refine v5_peek_optPolyDec (block := block) (selfPtr + 8#64) dq v.receivingHdr (by sep_perm)
      (fun hpd _ hrep2 => ?_) (fun pd hpd _ _ hcap2 hrep2 => ?_)
    · have hf2' : f2 = 0 := by simpa [f2, hpd] using hf2_eq
      have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      prog_enter
      prog_steps_block
      refine v5_repack1 (by sep_perm) hrep2 ?_
      have h78 := hB78; rw [hf2_zero] at h78
      exact Entails.trans (by sep_perm) (h78 _)
    · have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) +
          PolynomialDecoder.encodedLen pd := by
        simpa [f2, hpd, PolynomialDecoder.encodedLen] using hf2_eq
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
      refine v5_repack1 (by sep_perm) hrep2 ?_
      prog_enter
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, pd, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
      rw [v5_msg_wrap_add_eq, ← hf2']
      refine Entails.trans ?_ (hB78 _)
      rw [hpd]; dsimp only [OptPolyDecoderPBOwn]; sep_perm
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, nicheMinus2Word]; decide)]
      prog_enter
      prog_steps_block
      have hRep1 : (ptsToU64 (selfPtr + 0x30#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 0x30#64 + 8#64) dq t1) ⊢
          OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0x30#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      have h46 := hB46; rw [hf1_zero] at h46
      exact v5_repack1 (by sep_perm) hRep1 (Entails.trans (by sep_perm) h46)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u)) +
          V1State.Unchunked.NoHeaderReceived.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.NoHeaderReceived.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine v5_peek_optAuth (block := block) (selfPtr + 0x30#64) dq u.auth (by sep_perm) ?_
      intro w rest hne hrep
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact hne)]
      refine v5_repack1 (by sep_perm) hrep ?_
      have hPackUc : (OptProtoAuthenticatorOwn block (selfPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (selfPtr + 0x30#64 + 0x30#64) dq u.epoch) ⊢
          UnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0x30#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x30#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0x30#64) dq u ⊢
          OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0x30#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      exact v5_repack1 (by sep_perm) hRep1 (Entails.trans (by sep_perm) hB46)

private theorem arm_ct2Sampled_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    (selfPtr : BitVec 64) (v : V1State.Chunked.Ct2Sampled)
    (hfit : V1State.encodedLen ⟨some (.ct2Sampled v)⟩ < 2 ^ 63) :
    (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq ⟨some (.ct2Sampled v)⟩) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct2Sampled v)⟩)).wpBlk 0 [.int .w64 selfPtr] := by
  have henc_outer : V1State.encodedLen ⟨some (.ct2Sampled v)⟩ =
      1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw v).length) +
        (V1State.Chunked.Ct2Sampled.encodeRaw v).length :=
    encodeMessage_length _ 11#32 v (by decide)
  set f1 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc).length
  set f2 := (CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
    PolynomialEncoder.encodeRaw 2#32 v.sendingCt2).length
  have hsum_len : (V1State.Chunked.Ct2Sampled.encodeRaw v).length = f1 + f2 := by
    simp [V1State.Chunked.Ct2Sampled.encodeRaw, f1, f2]
  rw [hsum_len] at henc_outer
  have hf1_eq := encodeOptMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc (by decide)
  have hf2_eq := encodeOptMessage_length PolynomialEncoder.encodeRaw 2#32 v.sendingCt2 (by decide)
  dsimp only [V1StatePBOwn]
  refine v5_pull_ex_r fun tail => v5_pull_pure_r fun hbd => ?_
  refine v5_v1_dispatch 10 (by omega) (by decide) (by decide) ?_
  dsimp only [v1SwitchTgt, ChunkedCt2SampledPBOwn]
  refine Entails.trans (by
    rw [off8_add selfPtr 0x38#64 0x40#64 (by decide)]
    sep_perm :
    (ptsToU64 selfPtr dq 0x800000000000000a#64 ∗
      (⌜(selfPtr + 8#64).toNat + 0x70 ≤ 2 ^ 64⌝ ∗
        OptPolyEncoderPBOwn block (selfPtr + 8#64) dq v.sendingCt2 ∗
        OptUnchunkedCt2SentPBOwn block (selfPtr + 8#64 + 0x38#64) dq v.uc) ∗
      ptsTo (selfPtr + 0x78#64) dq tail) ⊢
    (⌜(selfPtr + 8#64).toNat + 0x70 ≤ 2 ^ 64⌝ ∗
      (OptUnchunkedCt2SentPBOwn block (selfPtr + 0x40#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 8#64) dq v.sendingCt2 ∗
       ptsToU64 selfPtr dq 0x800000000000000a#64 ∗ ptsTo (selfPtr + 0x78#64) dq tail))) ?_
  refine pure_sepConj_elim_left fun hbd_ch => ?_
  have hB81 : ∀ (u0 : Val),
      (OptUnchunkedCt2SentPBOwn block (selfPtr + 0x40#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 8#64) dq v.sendingCt2 ∗
       ptsToU64 selfPtr dq 0x800000000000000a#64 ∗ ptsTo (selfPtr + 0x78#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct2Sampled v)⟩)).wpBlk 81
        [.int .w64 (BitVec.ofNat 64 f2), u0, .int .w64 (BitVec.ofNat 64 f1)] := by
    intro u0
    prog_enter
    prog_steps_block
    rw [ite_false_eq (by rw [v5_ovf_addU_ofNat_false (by omega)]; decide)]
    change _ ⊢ (v1BlkCtx onExit pl block dq ab _).wpBlk 82
      [.int .w64 (BitVec.ofNat 64 f2 + BitVec.ofNat 64 f1), u0]
    rw [bv_ofNat_add_comm]
    refine v5_v1_blk82 henc_outer hfit ?_
    dsimp only [V1StatePBOwn, ChunkedCt2SampledPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left hbd ?_
    rw [off8_add selfPtr 0x38#64 0x40#64 (by decide)]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch Entails.rfl)))
  have hB50 :
      (OptUnchunkedCt2SentPBOwn block (selfPtr + 0x40#64) dq v.uc ∗
       OptPolyEncoderPBOwn block (selfPtr + 8#64) dq v.sendingCt2 ∗
       ptsToU64 selfPtr dq 0x800000000000000a#64 ∗ ptsTo (selfPtr + 0x78#64) dq tail) ⊢
      (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq ⟨some (.ct2Sampled v)⟩)).wpBlk 50
        [.int .w64 (selfPtr + 0x40#64), .int .w64 (BitVec.ofNat 64 f1)] := by
    refine v5_peek_optPolyEnc (block := block) (selfPtr + 8#64) dq v.sendingCt2 (by sep_perm)
      (fun hpe _ hrep2 => ?_) (fun pe hpe _ _ hcap2 hrep2 => ?_)
    · have hf2' : f2 = 0 := by simpa [f2, hpe] using hf2_eq
      have hf2_zero : BitVec.ofNat 64 f2 = 0#64 := by rw [hf2']
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [Defs.vecNoneNicheWord]; decide)]
      prog_enter
      prog_steps_block
      refine v5_repack1 (by sep_perm) hrep2 ?_
      have h81 := hB81; rw [hf2_zero] at h81
      exact Entails.trans (by sep_perm) (h81 _)
    · have hf2' : f2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) +
          PolynomialEncoder.encodedLen pe := by
        simpa [f2, hpe, PolynomialEncoder.encodedLen] using hf2_eq
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by rw [v5_cap_add1_eq_false hcap2]; decide)]
      refine v5_repack1 (by sep_perm) hrep2 ?_
      prog_enter
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 8#64, pe, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_true_eq (v5_msg_wrap_ult (by omega))]
      rw [v5_msg_wrap_add_eq, ← hf2']
      refine Entails.trans ?_ (hB81 _)
      rw [hpe]; dsimp only [OptPolyEncoderPBOwn]; sep_perm
  cases huc : v.uc with
  | none =>
      have hf1' : f1 = 0 := by simpa [f1, huc] using hf1_eq
      have hf1_zero : BitVec.ofNat 64 f1 = 0#64 := by rw [hf1']
      dsimp only [OptUnchunkedCt2SentPBOwn]
      refine v5_pull_ex fun t1 => v5_pull_pure fun hbd1 => ?_
      prog_enter
      prog_steps_block
      rw [ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred, nicheMinus2Word]; decide)]
      prog_enter
      prog_steps_block
      have hRep1 : (ptsToU64 (selfPtr + 0x40#64) dq nicheMinus2Word ∗ ptsTo (selfPtr + 0x40#64 + 8#64) dq t1) ⊢
          OptUnchunkedCt2SentPBOwn block (selfPtr + 0x40#64) dq v.uc := by
        rw [huc]; dsimp only [OptUnchunkedCt2SentPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left hbd1 Entails.rfl
      have h50 := hB50; rw [hf1_zero] at h50
      exact v5_repack1 (by sep_perm) hRep1 (Entails.trans (by sep_perm) h50)
  | some u =>
      have hf1' : f1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u)) +
          V1State.Unchunked.Ct2Sent.encodedLen u := by
        simpa [f1, huc, V1State.Unchunked.Ct2Sent.encodedLen] using hf1_eq
      dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]
      refine v5_pull_pure fun hbd1 => ?_
      refine v5_peek_optAuth (block := block) (selfPtr + 0x40#64) dq u.auth (by sep_perm) ?_
      intro w rest hne hrep
      prog_enter
      prog_steps_block
      rw [ite_true_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; exact hne)]
      refine v5_repack1 (by sep_perm) hrep ?_
      have hPackUc : (OptProtoAuthenticatorOwn block (selfPtr + 0x40#64) dq u.auth ∗
            ptsToU64 (selfPtr + 0x40#64 + 0x30#64) dq u.epoch) ⊢
          UnchunkedCt2SentPBOwn block (selfPtr + 0x40#64) dq u :=
        pure_sepConj_intro_left hbd1 Entails.rfl
      refine v5_repack1 (by sep_perm) hPackUc ?_
      prog_enter
      prog_steps_block
      refine v5_call_encLen (by decide) ⟨rfl, selfPtr + 0x40#64, u, rfl⟩ rfl (by omega) (by sep_perm) ?_
      v5_after_call
      prog_enter
      prog_steps_block
      rw [v5_clz_varintLen, ite_false_eq (by dsimp only [L2.cmpPredInvert, evalCmpPred]; rw [v5_msg_wrap_ule (by omega)]; decide)]
      rw [v5_msg_wrap_add_eq, ← hf1']
      have hRep1 : UnchunkedCt2SentPBOwn block (selfPtr + 0x40#64) dq u ⊢
          OptUnchunkedCt2SentPBOwn block (selfPtr + 0x40#64) dq v.uc := by
        rw [huc]; exact Entails.rfl
      exact v5_repack1 (by sep_perm) hRep1 (Entails.trans (by sep_perm) hB50)

public theorem enc_len_v1_state_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (pb : V1State)
    (hpl : ProtoEncodePlacement pl)
    (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenV1StateAtom.id) ctx
      (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb) (V1State.encodedLen pb) 80) := by
  have hLinked := v1Prog_linked (onExit := onExit) (pl := pl) (ctx := ctx) block dq hpl hctx
  have hJt : ctx ⊢ RODataAtomLoaded encLenV1StateJtAtom pl :=
    Entails.trans hctx (by dsimp only [ProtoEncodedLenCodeCtx]; sep_cancel)
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 1)
    (tp := 0#64) hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs = [selfPtr] ∧ V1State.encodedLen pb < 2 ^ 63⌝ ∗ V1StatePBOwn block selfPtr dq pb)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 (V1State.encodedLen pb)⌝ ∗ V1StatePBOwn block selfPtr dq pb
      | _ => ⌜False⌝)
    (fun rb => by
      dsimp only [prostEncodedLenSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hx0, hfit⟩ => ?_
      exact pure_sepConj_intro_left ⟨by simp [hx0], hfit⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp only [prostEncodedLenSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun hr0 => ?_
      exact pure_sepConj_intro_left hr0 Entails.rfl)
    (fun xs _ => by
      refine v5_pull_pure_r fun ⟨hxeq, hfit⟩ => ?_
      subst hxeq
      refine Entails.trans (sepConj_mono_left _ hJt) ?_
      refine (ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mp
        (wpProgCall_enter_noAllocas (mf := _) rfl rfl rfl fun ab _ =>
          (ProofLib.Arm64.V4.Bridges.arm64Ipm_entails _ _).mpr ?_)
      dsimp only [wpFnTerm, v1L2Dead, markDeadFn, spqrV1StateEncLen_l2]
      change (RODataAtomLoaded encLenV1StateJtAtom pl ∗ V1StatePBOwn block selfPtr dq pb) ⊢
        (v1BlkCtx onExit pl block dq ab (v1PostOf block selfPtr dq pb)).wpBlk 0 [.int .w64 selfPtr]
      rcases pb with ⟨inner⟩
      cases inner with
      | none => exact arm_none_ok selfPtr
      | some s =>
        cases s with
        | keysUnsampled v => exact arm_keysUnsampled_ok selfPtr v hfit
        | keysSampled v => exact arm_keysSampled_ok selfPtr v hfit
        | headerSent v => exact arm_headerSent_ok selfPtr v hfit
        | ct1Received v => exact arm_ct1Received_ok selfPtr v hfit
        | ekSentCt1Received v => exact arm_ekSentCt1Received_ok selfPtr v hfit
        | noHeaderReceived v => exact arm_noHeaderReceived_ok selfPtr v hfit
        | headerReceived v => exact arm_headerReceived_ok selfPtr v hfit
        | ct1Sampled v => exact arm_ct1Sampled_ok selfPtr v hfit
        | ekReceivedCt1Sampled v => exact arm_ekReceivedCt1Sampled_ok selfPtr v hfit
        | ct1Acknowledged v => exact arm_ct1Acknowledged_ok selfPtr v hfit
        | ct2Sampled v => exact arm_ct2Sampled_ok selfPtr v hfit)

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLen
