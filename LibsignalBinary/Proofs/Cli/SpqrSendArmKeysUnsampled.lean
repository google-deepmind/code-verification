/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers

/-!
# `States::KeysUnsampled` Arm Phase 2 & Exports (`Cli.SpqrSendArmKeysUnsampled`)

Proves Phase 2 (`0x0a20..0x0bfc -> 0x0c00`) of `spqrSendCoinsAtom` from `KeysUnsampledAt0a20`
to `SendChainAt0c00` and exports `send_arm_keys_unsampled_cps` and `send_arm_keys_unsampled_ok`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow ptsToUninit_add
  sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator PolyEncoder Chunk V1Send V1State
  PqRatchetState spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith pqRatchetStateToPb
  sendAfterStates send sendPanicsPureB MlKem)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF BOkTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement
  CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn PolyEncoderOwn ChunkOwn
  OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own UnchunkedHeaderSentOwn
  polyEncoderTag64Own_entails_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter CliSpqrSendBudgets
  NextChunkExtraPre NextChunkExtraPost CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn
  relocatable_unchunkedHeaderSentOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (CliSpqrSendArmsExtraDeps SimdCalleeSaved
  SavedCalleeRegsOwn MsgSlotAt0c00 OptEsSlotAt0c00 SendChainAt0c00 SendArmEntry
  PolyEncoderEncodeResTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_memcpy_ok
  ctx_dealloc_no_refund_ok reaches_forget_ptsTo reaches_materialize_pull reaches_reloc_unpack
  maxLogOff_ptsTo_with_bound leBytes128_word128_exact ptsToU64_pair_eq_ptsTo16
  chunkOwn_to_parts chunkOwn_of_parts AuthHdrChunks AuthHeapOwn authenticatorOwn_of_chunks)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys
  keysUnsampledArmSlots keysUnsampledArmStack simd_eq simd_call KeysUnsampledAt0a20
  keys_unsampled_phase1_to_0a20)

export LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (
  keysUnsampledArmPhys keysUnsampledArmSlots keysUnsampledArmStack keysUnsampled_send_unpack
)

attribute [local irreducible] CliSpqrSendLoadedCtx SpqrOnceStorageInv spqrHkdfWith
  send sendAfterStates sendPanicsPureB spqrSendTapeAfter spqrSendNextPtrAfter
set_option maxRecDepth 100000

/-! ## 1. `Vec` & `UnchunkedHeaderSent` Packing Helpers -/

private theorem pack_exact_vec (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (n : Nat) (bs : List (BitVec 8)) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n)
    (hn0 : n ≠ 0) (hlt : n < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗ ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn RustVecU8Own; simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ n); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hn0, ↓reduceIte, hlen, Nat.sub_self, Carbon.ptsToUninit_zero, Carbon.emp_sepConj]
  exact pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlt, hne, hbnd⟩ (by sep_perm)

private theorem pack_unchunked_header_sent {F : ShaCompress} (block : BitVec 64 → Nat → SepProp) (dst : BitVec 64)
    (auth : (spqrAuthApi F).Authenticator) (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (ekPtr dkPtr : BitVec 64) (ek dk : List (BitVec 8)) (epoch : BitVec 64) (hdst : dst.toNat + 0x68 ≤ 2 ^ 64)
    (hek_len : ek.length = 1152) (hek_ne : ekPtr ≠ 0#64) (hek_bnd : ekPtr.toNat + 1152 ≤ 2 ^ 64)
    (hdk_len : dk.length = 2400) (hdk_ne : dkPtr ≠ 0#64) (hdk_bnd : dkPtr.toNat + 2400 ≤ 2 ^ 64) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    (ptsTo dst .full a0 ∗ ptsTo (dst + 0x10#64) .full a1 ∗ ptsTo (dst + 0x20#64) .full a2 ∗
     ptsTo (dst + 0x30#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
     ptsTo (dst + 0x40#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
     ptsTo (dst + 0x50#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
     ptsToU64 (dst + 0x60#64) .full epoch ∗ AuthHeapOwn block auth cap0 ptr0 cap1 ptr1 ∗
     ptsTo ekPtr .full ek ∗ block ekPtr 1152 ∗ ptsTo dkPtr .full dk ∗ block dkPtr 2400) ⊢
      UnchunkedHeaderSentOwn block dst .full { epoch := epoch, auth := auth, ek := ek, dk := dk } := by
  dsimp only
  set a0 := (AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length).1
  set a1 := (AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length).2.1
  set a2 := (AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length).2.2
  rw [← ptsToU64_pair_eq_ptsTo16 (dst + 0x30#64), ← ptsToU64_pair_eq_ptsTo16 (dst + 0x40#64), ← ptsToU64_pair_eq_ptsTo16 (dst + 0x50#64)]
  have ha2 : dst + 0x40#64 = dst + 0x30#64 + 16#64 := by bv_omega
  have ha3 : dst + 0x40#64 + 8#64 = dst + 0x48#64 := by bv_omega
  have ha4 : dst + 0x50#64 = dst + 0x48#64 + 8#64 := by bv_omega
  have ha5 : dst + 0x50#64 + 8#64 = dst + 0x48#64 + 16#64 := by bv_omega
  rw [ha3, ha2, ha5, ha4]
  have hauth := authenticatorOwn_of_chunks block dst auth cap0 ptr0 cap1 ptr1 (by omega); dsimp only at hauth
  have hek_pack := pack_exact_vec block (dst + 0x30#64) ekPtr 1152 ek (by bv_omega) hek_len (by decide) (by decide) hek_ne hek_bnd
  have hdk_pack := pack_exact_vec block (dst + 0x48#64) dkPtr 2400 dk (by bv_omega) hdk_len (by decide) (by decide) hdk_ne hdk_bnd
  unfold UnchunkedHeaderSentOwn
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo dst .full a0 ∗ ptsTo (dst + 16#64) .full a1 ∗ ptsTo (dst + 32#64) .full a2 ∗
     AuthHeapOwn block auth cap0 ptr0 cap1 ptr1) ∗
    (ptsToU64 (dst + 0x30#64) .full 0x480#64 ∗ ptsToU64 (dst + 0x30#64 + 8#64) .full ekPtr ∗
     ptsToU64 (dst + 0x30#64 + 16#64) .full 0x480#64 ∗ ptsTo ekPtr .full ek ∗ block ekPtr 1152) ∗
    (ptsToU64 (dst + 0x48#64) .full 0x960#64 ∗ ptsToU64 (dst + 0x48#64 + 8#64) .full dkPtr ∗
     ptsToU64 (dst + 0x48#64 + 16#64) .full 0x960#64 ∗ ptsTo dkPtr .full dk ∗ block dkPtr 2400) ∗
    ptsToU64 (dst + 0x60#64) .full epoch) ?_
  refine Entails.trans (sepConj_mono hauth (sepConj_mono hek_pack (sepConj_mono hdk_pack Entails.rfl))) ?_
  exact pure_sepConj_intro_left hdst Entails.rfl

/-! ## 2. Phase 2 (`0x0a20..0x0bfc` -> `SendChainAt0c00`) & Exported Arm Theorems -/

set_option maxHeartbeats 400000 in
private theorem keys_unsampled_0a34_to_0a8c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (tag : BitVec 64) (paEnc saEnc calleeStack : Nat) (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (P_enc R_frame : SepProp) (rb0 rb_eb : MachineRegs)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hstack : keysUnsampledArmStack m B ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (htag_ne : tag ≠ 2#64)
    (hpack_enc : (ptsToU64 ((rb0.sp - 0x1f80#64) + 0x1be0#64) .full tag ∗ P_enc) ⊢ PolyEncoderOwn m.Block ((rb0.sp - 0x1f80#64) + 0x1be0#64) .full enc0)
    (hwf_enc0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0)
    (hnc_pa : B.nextChunkPhys ≤ paEnc) (hnc_sa : B.nextChunkSlots ≤ saEnc)
    (hnc : PolyEncoder.nextChunk enc0 = .ok (enc1, chunk))
    (hsp_eb : rb_eb.sp = rb0.sp - 0x1f80#64) (hsimd_eb : SimdCalleeSaved rb0 rb_eb) {post : BitVec 64 → SepProp}
    (hk : ∀ (rb_a8c : MachineRegs) (paAfter saAfter : Nat), let sp := rb0.sp - 0x1f80#64
      rb_a8c.sp = sp → SimdCalleeSaved rb0 rb_a8c → rb_a8c.x19 = rb_eb.x19 → rb_a8c.x20 = rb_eb.x20 →
      rb_a8c.x21 = rb_eb.x21 → rb_a8c.x22 = rb_eb.x22 → rb_a8c.x23 = rb_eb.x23 → rb_a8c.x24 = sp + 0x1458#64 →
      rb_a8c.x26 = rb_eb.x26 → rb_a8c.x28 = rb_eb.x28 → rb_a8c.x29 = rb_eb.x29 →
      paEnc - B.nextChunkPhys ≤ paAfter → saEnc - B.nextChunkSlots ≤ saAfter →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a8c#64)
        (ctx ∗ regsOwn rb_a8c ∗ StackBelow sp calleeStack ∗ PolyEncoderOwn m.Block (sp + 0x1060#64) .full enc1 ∗
         ChunkOwn (sp + 0x1458#64) .full chunk ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
         SpqrOnceStorageInv pl ∗ m.Heap paAfter saAfter ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a34#64)
      (ctx ∗ regsOwn rb_eb ∗ StackBelow sp calleeStack ∗ (ptsToU64 (sp + 0x1be0#64) .full tag ∗ P_enc) ∗
       ptsToUninit (sp + 0x1060#64) 0x190 ∗ ptsToUninit (sp + 0x1458#64) 0x22 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
       SpqrOnceStorageInv pl ∗ m.Heap paEnc saEnc ∗ R_frame) post := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by clear * - hsp_al hsp_cap; dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by clear * - hsp_cap; dsimp [sp]; bv_omega
  have hven_mc1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0a54; have hven_nc := hpl.no_veneers spqrSendCoinsAtom.id 0x0a70
  have hven_mc2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0a88
  unfold keysUnsampledArmStack at hstack; simp only [Nat.max_le] at hstack; have hsn_nc : B.nextChunkStack ≤ calleeStack := hstack.2.2.2.2.2.2.1
  have hrb_eb : rb_eb = { rb_eb with sp := sp } := by cases rb_eb; dsimp only [sp] at *; subst_vars; rfl
  nth_rw 1 [hrb_eb]; clear hrb_eb; sym_steps; sym_branch heq2
  · exfalso; simp only [beq_iff_eq] at heq2; exact htag_ne heq2
  · sep_rw [hpack_enc]
    refine reaches_reloc_unpack (src := sp + 0x1be0#64) (relocatable_polyEncoderOwn m.Block enc0)
      (by clear * - hsp_top; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc0 H_enc0 hlen_enc0 hpack_enc0 => ?_
    sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc0 hpl hctx); have hs_a := simd_call hsimd_eb hcs
    refine reaches_forget_ptsTo (sp + 0x1be0#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc0 ?_
    sep_rw [hpack_enc0 (sp + 0x1d70#64) (by clear * - hsp_top; bv_omega)]; sym_steps
    have hpre_nc : (SpqrOnceStorageInv pl ∗ m.Heap paEnc saEnc) ⊢ NextChunkExtraPre pl m.Heap B paEnc saEnc :=
      pure_sepConj_intro_left ⟨hnc_pa, hnc_sa⟩ Entails.rfl
    sep_rw [hpre_nc]
    sym_call (deps.poly_next_chunk_ok (sp + 0x1d70#64) (sp + 0x1458#64) enc0 enc1 chunk paEnc saEnc hwf_enc0 hnc); have hs_b := simd_call hs_a hcs
    dsimp only [NextChunkExtraPost]
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun paAfter => ?_
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun saAfter => ?_
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜paEnc - B.nextChunkPhys ≤ paAfter ∧ saEnc - B.nextChunkSlots ≤ saAfter⌝ ∗ _)
      (Reaches.pure_left fun ⟨hpa_nc, hsa_nc⟩ => ?_)
    refine reaches_reloc_unpack (src := sp + 0x1d70#64) (relocatable_polyEncoderOwn m.Block enc1)
      (by clear * - hsp_top; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc1 H_enc1 hlen_enc1 hpack_enc1 => ?_
    sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc1 hpl hctx); have hs_c := simd_call hs_b hcs
    refine reaches_forget_ptsTo (sp + 0x1d70#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc1 ?_
    have hm_1be0 : (ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) 0x190) = ptsToUninit (sp + 0x1be0#64) 0x320 := by
      generalize (sp : BitVec 64) = p; clear * -; symm; (conv => lhs; rw [show (0x320 : Nat) = 0x190 + 0x190 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hm_1be0]; sep_rw [hpack_enc1 (sp + 0x1060#64) (by clear * - hsp_top; bv_omega)]
    sym_bind_regs rb_a8c; sep_rw [(rfl : ctx = ctx)]
    exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
      (hk rb_a8c paAfter saAfter rfl (by dsimp [rb_a8c]; exact simd_eq hs_c) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa_nc hsa_nc)

set_option maxHeartbeats 400000 in
private theorem keys_unsampled_0a8c_to_0adc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (ekPtr dkPtr : BitVec 64) (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64) (calleeStack : Nat)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (ek dk : List (BitVec 8)) (enc1 : PolyEncoder) (R_frame : SepProp) (rb0 rb_a8c : MachineRegs)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hek_len : ek.length = 1152) (hdk_len : dk.length = 2400)
    (hek_ne : ekPtr ≠ 0#64) (hek_bnd : ekPtr.toNat + 1152 ≤ 2 ^ 64) (hdk_ne : dkPtr ≠ 0#64) (hdk_bnd : dkPtr.toNat + 2400 ≤ 2 ^ 64)
    (hsp_a8c : rb_a8c.sp = rb0.sp - 0x1f80#64) (hsimd_a8c : SimdCalleeSaved rb0 rb_a8c) {post : BitVec 64 → SepProp}
    (hk : ∀ (rb_adc : MachineRegs) (bs_ks : List (BitVec 8)) (H_ks : SepProp),
      let sp := rb0.sp - 0x1f80#64
      let uHs : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F) :=
        { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }
      let chs := AuthHdrChunks cap0 ptr0 s.uc.auth.rootKey.length cap1 ptr1 s.uc.auth.macKey.length
      rb_adc.sp = sp → SimdCalleeSaved rb0 rb_adc → rb_adc.x19 = rb_a8c.x19 → rb_adc.x20 = rb_a8c.x20 →
      rb_adc.x21 = rb_a8c.x21 → rb_adc.x22 = rb_a8c.x22 → rb_adc.x23 = rb_a8c.x23 → rb_adc.x24 = rb_a8c.x24 →
      rb_adc.x26 = rb_a8c.x26 → rb_adc.x28 = rb_a8c.x28 → rb_adc.x29 = rb_a8c.x29 → bs_ks.length = 0x1f8 →
      (∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 → (ptsTo dst .full bs_ks ∗ H_ks) ⊢
        PolyEncoderOwn m.Block dst .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full uHs) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0adc#64)
        (ctx ∗ regsOwn rb_adc ∗ StackBelow sp calleeStack ∗
         ptsTo (sp + 0xff0#64) .full chs.1 ∗ ptsTo (sp + 0x1000#64) .full chs.2.1 ∗ ptsTo (sp + 0x1010#64) .full chs.2.2 ∗
         ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
         ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
         ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
         ptsTo (sp + 0x1050#64) .full (leBytes64 s.uc.epoch) ∗
         ptsTo (sp + 0x1060#64) .full bs_ks ∗ ptsTo (sp + 0x1260#64) .full bs_ks ∗ H_ks ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    let chs := AuthHdrChunks cap0 ptr0 s.uc.auth.rootKey.length cap1 ptr1 s.uc.auth.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a8c#64)
      (ctx ∗ regsOwn rb_a8c ∗ StackBelow sp calleeStack ∗ PolyEncoderOwn m.Block (sp + 0x1060#64) .full enc1 ∗
       ptsTo (sp + 0xff0#64) .full chs.1 ∗ ptsTo (sp + 0x1000#64) .full chs.2.1 ∗ ptsTo (sp + 0x1010#64) .full chs.2.2 ∗
       ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
       ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
       ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
       ptsToU64 (sp + 0x1050#64) .full s.uc.epoch ∗
       ptsToUninit (sp + 0x11f0#64) 0x68 ∗ ptsToUninit (sp + 0x1260#64) 0x1f8 ∗
       AuthHeapOwn m.Block s.uc.auth cap0 ptr0 cap1 ptr1 ∗
       ptsTo ekPtr .full ek ∗ m.Block ekPtr 1152 ∗ ptsTo dkPtr .full dk ∗ m.Block dkPtr 2400 ∗ R_frame) post := by
  intro sp chs; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by clear * - hsp_al hsp_cap; dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by clear * - hsp_cap; dsimp [sp]; bv_omega
  have hven_mc3 := hpl.no_veneers spqrSendCoinsAtom.id 0x0ad8
  have ha0_len : chs.1.length = 16 := by simp [chs, AuthHdrChunks]
  have ha1_len : chs.2.1.length = 16 := by simp [chs, AuthHdrChunks]
  have ha2_len : chs.2.2.length = 16 := by simp [chs, AuthHdrChunks]
  have hc_11f0 : ptsToUninit (sp + 0x11f0#64) 0x68 =
      (ptsToUninit (sp + 0x11f0#64) 16 ∗ ptsToUninit (sp + 0x1200#64) 16 ∗ ptsToUninit (sp + 0x1210#64) 16 ∗
       ptsToUninit (sp + 0x1220#64) 16 ∗ ptsToUninit (sp + 0x1230#64) 16 ∗ ptsToUninit (sp + 0x1240#64) 16 ∗ ptsToUninit (sp + 0x1250#64) 8) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x68 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + 8))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hc_11f0]
  have hrb_a8c : rb_a8c = { rb_a8c with sp := sp } := by cases rb_a8c; dsimp only [sp] at *; subst_vars; rfl
  nth_rw 1 [hrb_a8c]; clear hrb_a8c
  refine reaches_materialize_pull (sp + 0x11f0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1200#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1210#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1220#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1230#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1240#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1250#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  sym_steps; rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  repeat rw [Carbon.Pure.leBytes128_append]
  have hp_uhs := pack_unchunked_header_sent m.Block (sp + 0x11f0#64) s.uc.auth cap0 ptr0 cap1 ptr1
    ekPtr dkPtr ek dk s.uc.epoch (by clear * - hsp_top; bv_omega) hek_len hek_ne hek_bnd hdk_len hdk_ne hdk_bnd
  rw [show sp + 0x11f0#64 + 0x10#64 = sp + 0x1200#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x11f0#64 + 0x20#64 = sp + 0x1210#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x11f0#64 + 0x30#64 = sp + 0x1220#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x11f0#64 + 0x40#64 = sp + 0x1230#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x11f0#64 + 0x50#64 = sp + 0x1240#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x11f0#64 + 0x60#64 = sp + 0x1250#64 by simp only [BitVec.add_assoc]; rfl] at hp_uhs
  dsimp only [ptsToU64] at hp_uhs; sep_rw [hp_uhs]
  let uHs : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F) :=
    { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }
  have hrel_1f8 : Relocatable 0x1f8 (fun p => PolyEncoderOwn m.Block p .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (p + 0x190#64) .full uHs) :=
    Relocatable.seq (relocatable_polyEncoderOwn m.Block enc1) (relocatable_unchunkedHeaderSentOwn m.Block uHs)
  rw [show sp + 0x11f0#64 = sp + 0x1060#64 + 0x190#64 by simp only [BitVec.add_assoc]; rfl]
  refine reaches_reloc_unpack (src := sp + 0x1060#64) hrel_1f8 (by clear * - hsp_top; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_ks H_ks hlen_ks hpack_ks => ?_
  sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_ks hpl hctx); have hs_d := simd_call hsimd_a8c hcs
  sym_bind_regs rb_adc; sep_rw [(rfl : ctx = ctx)]
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
    (hk rb_adc bs_ks H_ks rfl (by dsimp [rb_adc]; exact simd_eq hs_d) rfl rfl rfl rfl rfl rfl rfl rfl rfl hlen_ks hpack_ks)

set_option maxHeartbeats 400000 in
private theorem keys_unsampled_0adc_to_0b1c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr macPtr newHdrPtr ekPtr dkPtr : BitVec 64)
    (macCap cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (physAfter slotsAfter calleeStack : Nat)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (hdr ek dk mac bs_ks : List (BitVec 8)) (enc1 : PolyEncoder) (chunk : Chunk)
    (H_ks R_frame : SepProp) (rb0 rb_adc : MachineRegs)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hstack : keysUnsampledArmStack m B ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hhm_len : (hdr ++ mac).length = 96) (hmac_len : mac.length = 32)
    (hmac_ge32 : 32 ≤ macCap) (hmac_cap_lt : macCap < 2 ^ 63) (_hmac_ne : macPtr ≠ 0#64) (_hmac_bnd : macPtr.toNat + macCap ≤ 2 ^ 64)
    (_hnew_ne : newHdrPtr ≠ 0#64) (_hnew_bnd : newHdrPtr.toNat + 128 ≤ 2 ^ 64)
    (hlen_ks : bs_ks.length = 0x1f8)
    (hpack_ks : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 → (ptsTo dst .full bs_ks ∗ H_ks) ⊢
      PolyEncoderOwn m.Block dst .full enc1 ∗
      UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk })
    (hsp_adc : rb_adc.sp = rb0.sp - 0x1f80#64) (hsimd_adc : SimdCalleeSaved rb0 rb_adc)
    (hx19_adc : rb_adc.x19 = sretPtr) (hx20_adc : rb_adc.x20 = BitVec.ofNat 64 macCap) (hx21_adc : rb_adc.x21 = macPtr)
    (hx22_adc : rb_adc.x22 = s.uc.epoch) (hx23_adc : rb_adc.x23 = newHdrPtr) (hx24_adc : rb_adc.x24 = (rb0.sp - 0x1f80#64) + 0x1458#64)
    (hx26_adc : rb_adc.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28_adc : rb_adc.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx29_adc : rb_adc.x29 = rb0.sp - 0x60#64) {post : BitVec 64 → SepProp}
    (hk : ∀ (rb_b1c : MachineRegs) (bs_ks : List (BitVec 8)) (H_ks : SepProp),
      let sp := rb0.sp - 0x1f80#64
      let uHs : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F) :=
        { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }
      rb_b1c.sp = sp → SimdCalleeSaved rb0 rb_b1c → rb_b1c.x19 = sretPtr → rb_b1c.x22 = s.uc.epoch →
      rb_b1c.x24 = sp + 0x1458#64 → rb_b1c.x25 = sp + 0x550#64 → rb_b1c.x26 = sp + 0x1260#64 →
      rb_b1c.x28 = sp + 0x1060#64 → rb_b1c.x29 = rb0.sp - 0x60#64 → bs_ks.length = 0x1f8 →
      (∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 → (ptsTo dst .full bs_ks ∗ H_ks) ⊢
        PolyEncoderOwn m.Block dst .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full uHs) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0b1c#64)
        (ctx ∗ regsOwn rb_b1c ∗ StackBelow sp calleeStack ∗
         ptsTo (sp + 0xde0#64) .full bs_ks ∗ H_ks ∗
         ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1060#64) 0x1f8 ∗
         ptsToUninit (sp + 0x1260#64) 0x1f8 ∗ ChunkOwn (sp + 0x1458#64) .full chunk ∗
         ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
         m.Heap physAfter slotsAfter ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    let chs := AuthHdrChunks cap0 ptr0 s.uc.auth.rootKey.length cap1 ptr1 s.uc.auth.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0adc#64)
      (ctx ∗ regsOwn rb_adc ∗ StackBelow sp calleeStack ∗
       ptsToUninit (sp + 0xde0#64) 0x1f8 ∗
       ptsTo (sp + 0xff0#64) .full chs.1 ∗ ptsTo (sp + 0x1000#64) .full chs.2.1 ∗ ptsTo (sp + 0x1010#64) .full chs.2.2 ∗
       ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
       ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
       ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
       ptsTo (sp + 0x1050#64) .full (leBytes64 s.uc.epoch) ∗
       ptsTo (sp + 0x1060#64) .full bs_ks ∗ ptsTo (sp + 0x1260#64) .full bs_ks ∗ H_ks ∗
       ChunkOwn (sp + 0x1458#64) .full chunk ∗
       ptsToU64 (sp + 0x1bc0#64) .full 128#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full newHdrPtr ∗
       ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
       ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32) ∗ m.Block macPtr macCap ∗
       ptsTo newHdrPtr .full (hdr ++ mac) ∗ ptsToUninit (newHdrPtr + 96#64) 32 ∗ m.Block newHdrPtr 128 ∗
       m.Heap physAfter slotsAfter ∗ R_frame) post := by
  intro sp chs; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_da1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0af0; have hven_da2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0b04
  have hven_mc4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0b18
  unfold keysUnsampledArmStack at hstack; simp only [Nat.max_le] at hstack
  have hsn_fr : m.freeStackNeed ≤ calleeStack := hstack.2.2.2.2.2.2.2
  have ha0_len : chs.1.length = 16 := by simp [chs, AuthHdrChunks]
  have ha1_len : chs.2.1.length = 16 := by simp [chs, AuthHdrChunks]
  have ha2_len : chs.2.2.length = 16 := by simp [chs, AuthHdrChunks]
  have hrb_adc :
      rb_adc = { rb_adc with sp := sp, x19 := sretPtr, x20 := BitVec.ofNat 64 macCap, x21 := macPtr, x22 := s.uc.epoch, x23 := newHdrPtr, x24 := sp + 0x1458#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_adc; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_adc]; clear hrb_adc
  sym_steps; sym_branch hcbz_mac
  · exfalso; simp only [beq_iff_eq] at hcbz_mac; have ht := congrArg BitVec.toNat hcbz_mac
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : macCap < 2 ^ 64)] at ht; change macCap = 0 at ht; omega
  · sym_steps; refine reaches_forget_ptsTo macPtr 32 (by sep_cancel; exact Entails.rfl) hmac_len ?_
    have hm_mac : (ptsToUninit macPtr 32 ∗ ptsToUninit (macPtr + 32#64) (macCap - 32)) = ptsToUninit macPtr macCap := by
      rw [← ptsToUninit_add (by omega), show 32 + (macCap - 32) = macCap by omega]
    sep_rw [Entails.of_eq hm_mac]
    sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm macPtr macCap physAfter slotsAfter); have hs_e := simd_call hsimd_adc hcs
    sym_steps; refine reaches_forget_ptsTo newHdrPtr 96 (by sep_cancel; exact Entails.rfl) hhm_len ?_
    have hm_nhdr : (ptsToUninit newHdrPtr 96 ∗ ptsToUninit (newHdrPtr + 96#64) 32) = ptsToUninit newHdrPtr 128 := by rw [← ptsToUninit_add (by decide)]
    sep_rw [Entails.of_eq hm_nhdr]
    sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm newHdrPtr 128 physAfter slotsAfter); have hs_f := simd_call hs_e hcs
    sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_ks hpl hctx); have hs_g := simd_call hs_f hcs
    refine reaches_forget_ptsTo (sp + 0xff0#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_
    refine reaches_forget_ptsTo (sp + 0x1000#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
    refine reaches_forget_ptsTo (sp + 0x1010#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
    refine reaches_forget_ptsTo (sp + 0x1020#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1030#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1040#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1050#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1060#64) 0x1f8 (by sep_cancel; exact Entails.rfl) hlen_ks ?_
    refine reaches_forget_ptsTo (sp + 0x1260#64) 0x1f8 (by sep_cancel; exact Entails.rfl) hlen_ks ?_
    refine reaches_forget_ptsTo (sp + 0x1bc0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1bc8#64) 8 (by simp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1bd0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    have hm_ff0 : (ptsToUninit (sp + 0xff0#64) 16 ∗ ptsToUninit (sp + 0x1000#64) 16 ∗ ptsToUninit (sp + 0x1010#64) 16 ∗
         ptsToUninit (sp + 0x1020#64) 16 ∗ ptsToUninit (sp + 0x1030#64) 16 ∗ ptsToUninit (sp + 0x1040#64) 16 ∗
         ptsToUninit (sp + 0x1050#64) 8) = ptsToUninit (sp + 0xff0#64) 0x68 := by
      generalize (sp : BitVec 64) = p; clear * -; symm; (conv => lhs; rw [show (0x68 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + 8))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have hm_1bc0 : (ptsToUninit (sp + 0x1bc0#64) 8 ∗ ptsToUninit (sp + 0x1bc8#64) 8 ∗ ptsToUninit (sp + 0x1bd0#64) 8) = ptsToUninit (sp + 0x1bc0#64) 24 := by
      generalize (sp : BitVec 64) = p; clear * -; symm; (conv => lhs; rw [show (24 : Nat) = 8 + (8 + 8) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hm_ff0]; sep_rw [Entails.of_eq hm_1bc0]
    sym_bind_regs rb_b1c; sep_rw [(rfl : ctx = ctx)]
    exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
      (hk rb_b1c bs_ks H_ks rfl (by dsimp [rb_b1c]; exact simd_eq hs_g) rfl rfl rfl rfl rfl rfl rfl hlen_ks hpack_ks)

private theorem keys_unsampled_0a34_to_0b1c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr tag macPtr newHdrPtr ekPtr dkPtr : BitVec 64) (macCap cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (paEnc saEnc calleeStack : Nat) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (hdr ek dk mac : List (BitVec 8)) (enc0 enc1 : PolyEncoder) (chunk : Chunk) (P_enc R_frame : SepProp) (rb0 rb_eb : MachineRegs)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hstack : keysUnsampledArmStack m B ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (htag_ne : tag ≠ 2#64)
    (hpack_enc : (ptsToU64 ((rb0.sp - 0x1f80#64) + 0x1be0#64) .full tag ∗ P_enc) ⊢ PolyEncoderOwn m.Block ((rb0.sp - 0x1f80#64) + 0x1be0#64) .full enc0)
    (hwf_enc0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0)
    (hnc_pa : B.nextChunkPhys ≤ paEnc) (hnc_sa : B.nextChunkSlots ≤ saEnc)
    (hhm_len : (hdr ++ mac).length = 96) (hmac_len : mac.length = 32) (hek_len : ek.length = 1152) (hdk_len : dk.length = 2400)
    (hmac_ge32 : 32 ≤ macCap) (hmac_cap_lt : macCap < 2 ^ 63) (hmac_ne : macPtr ≠ 0#64) (hmac_bnd : macPtr.toNat + macCap ≤ 2 ^ 64)
    (hnew_ne : newHdrPtr ≠ 0#64) (hnew_bnd : newHdrPtr.toNat + 128 ≤ 2 ^ 64)
    (hek_ne : ekPtr ≠ 0#64) (hek_bnd : ekPtr.toNat + 1152 ≤ 2 ^ 64) (hdk_ne : dkPtr ≠ 0#64) (hdk_bnd : dkPtr.toNat + 2400 ≤ 2 ^ 64)
    (hnc : PolyEncoder.nextChunk enc0 = .ok (enc1, chunk))
    (hsp_eb : rb_eb.sp = rb0.sp - 0x1f80#64) (hsimd_eb : SimdCalleeSaved rb0 rb_eb)
    (hx19_eb : rb_eb.x19 = sretPtr) (hx20_eb : rb_eb.x20 = BitVec.ofNat 64 macCap) (hx21_eb : rb_eb.x21 = macPtr)
    (hx22_eb : rb_eb.x22 = s.uc.epoch) (hx23_eb : rb_eb.x23 = newHdrPtr)
    (hx26_eb : rb_eb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28_eb : rb_eb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx29_eb : rb_eb.x29 = rb0.sp - 0x60#64) {post : BitVec 64 → SepProp}
    (hk : ∀ (rb_b1c : MachineRegs) (paAfter saAfter : Nat) (bs_ks : List (BitVec 8)) (H_ks : SepProp),
      let sp := rb0.sp - 0x1f80#64
      let uHs : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F) :=
        { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }
      rb_b1c.sp = sp → SimdCalleeSaved rb0 rb_b1c → rb_b1c.x19 = sretPtr → rb_b1c.x22 = s.uc.epoch →
      rb_b1c.x24 = sp + 0x1458#64 → rb_b1c.x25 = sp + 0x550#64 → rb_b1c.x26 = sp + 0x1260#64 →
      rb_b1c.x28 = sp + 0x1060#64 → rb_b1c.x29 = rb0.sp - 0x60#64 → bs_ks.length = 0x1f8 →
      paEnc - B.nextChunkPhys ≤ paAfter → saEnc - B.nextChunkSlots ≤ saAfter →
      (∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 → (ptsTo dst .full bs_ks ∗ H_ks) ⊢
        PolyEncoderOwn m.Block dst .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full uHs) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0b1c#64)
        (ctx ∗ regsOwn rb_b1c ∗ StackBelow sp calleeStack ∗ ptsTo (sp + 0xde0#64) .full bs_ks ∗ H_ks ∗
         ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1060#64) 0x1f8 ∗ ptsToUninit (sp + 0x1260#64) 0x1f8 ∗
         ChunkOwn (sp + 0x1458#64) .full chunk ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
         SpqrOnceStorageInv pl ∗ m.Heap paAfter saAfter ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 s.uc.auth.rootKey.length cap1 ptr1 s.uc.auth.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a34#64)
      (ctx ∗ regsOwn rb_eb ∗ StackBelow sp calleeStack ∗ (ptsToU64 (sp + 0x1be0#64) .full tag ∗ P_enc) ∗
       ptsToUninit (sp + 0xde0#64) 0x1f8 ∗ ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗
       ptsTo (sp + 0x1010#64) .full a2 ∗ ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
       ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
       ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗ ptsToU64 (sp + 0x1050#64) .full s.uc.epoch ∗
       ptsToUninit (sp + 0x1060#64) 0x190 ∗ ptsToUninit (sp + 0x11f0#64) 0x68 ∗ ptsToUninit (sp + 0x1260#64) 0x1f8 ∗
       ptsToUninit (sp + 0x1458#64) 0x22 ∗ ptsToU64 (sp + 0x1bc0#64) .full 128#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full newHdrPtr ∗
       ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
       AuthHeapOwn m.Block s.uc.auth cap0 ptr0 cap1 ptr1 ∗
       ptsTo ekPtr .full ek ∗ m.Block ekPtr 1152 ∗ ptsTo dkPtr .full dk ∗ m.Block dkPtr 2400 ∗
       ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32) ∗ m.Block macPtr macCap ∗
       ptsTo newHdrPtr .full (hdr ++ mac) ∗ ptsToUninit (newHdrPtr + 96#64) 32 ∗ m.Block newHdrPtr 128 ∗
       SpqrOnceStorageInv pl ∗ m.Heap paEnc saEnc ∗ R_frame) post := by
  intro sp; dsimp only [AuthHdrChunks]; sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (keys_unsampled_0a34_to_0a8c F K m B tag paEnc saEnc calleeStack enc0 enc1 chunk P_enc _ rb0 rb_eb
      hpl hctx deps hstack hsp_al hsp_cap htag_ne hpack_enc hwf_enc0 hnc_pa hnc_sa hnc hsp_eb hsimd_eb
      fun rb_a8c paAfter saAfter hsp_8 hs_c hx19_8 hx20_8 hx21_8 hx22_8 hx23_8 hx24_8 hx26_8 hx28_8 hx29_8 hpa_nc hsa_nc => ?_)
  sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (keys_unsampled_0a8c_to_0adc F m ekPtr dkPtr cap0 ptr0 cap1 ptr1 calleeStack s ek dk enc1 _
      rb0 rb_a8c hpl hctx hsp_al hsp_cap hek_len hdk_len hek_ne hek_bnd hdk_ne hdk_bnd hsp_8 hs_c
      fun rb_adc bs_ks H_ks hsp_a hs_d hx19_a hx20_a hx21_a hx22_a hx23_a hx24_a hx26_a hx28_a hx29_a hlen_ks hpack_ks => ?_)
  sep_rw [(rfl : ctx = ctx)]
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
    (keys_unsampled_0adc_to_0b1c F K m B sretPtr macPtr newHdrPtr ekPtr dkPtr
      macCap cap0 ptr0 cap1 ptr1 paAfter saAfter calleeStack s hdr ek dk mac bs_ks enc1 chunk H_ks (SpqrOnceStorageInv pl ∗ R_frame)
      rb0 rb_adc hpl hctx hrt_ctx hm deps hstack hsp_al hsp_cap hhm_len hmac_len
      hmac_ge32 hmac_cap_lt hmac_ne hmac_bnd hnew_ne hnew_bnd hlen_ks hpack_ks
      hsp_a hs_d (hx19_a.trans (hx19_8.trans hx19_eb)) (hx20_a.trans (hx20_8.trans hx20_eb))
      (hx21_a.trans (hx21_8.trans hx21_eb)) (hx22_a.trans (hx22_8.trans hx22_eb))
      (hx23_a.trans (hx23_8.trans hx23_eb)) (hx24_a.trans hx24_8)
      (hx26_a.trans (hx26_8.trans hx26_eb)) (hx28_a.trans (hx28_8.trans hx28_eb))
      (hx29_a.trans (hx29_8.trans hx29_eb))
      fun rb_b1c bs_ks' H_ks' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
        Reaches.mono_pre (by sep_perm) (hk rb_b1c paAfter saAfter bs_ks' H_ks' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hpa_nc hsa_nc h11))

set_option maxHeartbeats 400000 in
private theorem keys_unsampled_phase2_from_0a20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (hdr ek dk mac : List (BitVec 8)) (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (_hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hstack : keysUnsampledArmStack m B ≤ calleeStack)
    (hsend_eq :
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }, sending_hdr := enc1 }
      let sOut : V1Send spqrPolyApi (spqrAuthApi F) :=
        { state := .keysSampled s', msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none }
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false)
    {post : BitVec 64 → SepProp}
    (hk : ∀ rbOut,
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }, sending_hdr := enc1 }
      let sOut : V1Send spqrPolyApi (spqrAuthApi F) :=
        { state := .keysSampled s', msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none }
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rbOut stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a20#64)
      (ctx ∗ KeysUnsampledAt0a20 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rb stPb s hdr ek dk mac enc0 enc1 chunk) post := by
  have hcode := ctx_send_code hctx; have hlog_pts := maxLogOff_ptsTo_with_bound deps.ctx_max_log
  have hlog_pure : ∀ R : SepProp, (ctx ∗ R) ⊢ ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ctx ∗ R) := by
    intro R
    have hp : (ctx ∗ (⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ emp)) ∗ R =
        ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ctx ∗ R) := by rw [Carbon.sepConj_emp]; sep_perm
    exact Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hlog_pts (by sep_cancel))))) (Entails.of_eq hp)
  refine Reaches.mono_pre (hlog_pure _) (Reaches.pure_left fun hlog_bnd => ?_); clear hlog_pure
  unfold KeysUnsampledAt0a20; dsimp only; rw [sepConj_comm]
  repeat (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  rename_i physCur slotsCur macCap macPtr newHdrPtr ekPtr dkPtr cap0 ptr0 cap1 ptr1
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp_al, hsp_cap, hsimd0, hx19, hx20, hx21, hx22, hx23,
    hx24, hx25, hx26, hx28, hx29, hsret_al, hsret_bnd, hhdr_len, hmac_len, hek_len, hdk_len,
    ha0_len, ha1_len, ha2_len, hmac_ge32, hmac_cap_lt, hmac_ne, hmac_bnd,
    hnew_ne, hnew_bnd, hek_ne, hek_bnd, hdk_ne, hdk_bnd, henc, hnc,
    hrem_p, hrem_s, hpa_cur, hsa_cur⟩ => ?_
  rw [sepConj_comm]; set sp := rb0.sp - 0x1f80#64
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_eb := hpl.no_veneers spqrSendCoinsAtom.id 0x0a30; have hven_mc5 := hpl.no_veneers spqrSendCoinsAtom.id 0x0bf0
  have hsn_eb : B.encodeBytesStack ≤ calleeStack := by
    have h := hstack; unfold keysUnsampledArmStack at h; simp only [Nat.max_le] at h; exact h.2.2.2.2.2.1
  have hrb_in :
      rb = { rb with sp := sp, x19 := sretPtr, x20 := BitVec.ofNat 64 macCap, x21 := macPtr, x22 := s.uc.epoch, x23 := newHdrPtr, x24 := 64#64, x25 := 32#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in
  have hhm_len : (hdr ++ mac).length = 96 := by rw [List.length_append, hhdr_len, hmac_len]
  have hcarve_hi : ptsToUninit (sp + 0x1bd8#64) (0x1f20 - 0x1bd8) =
      (ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗
       ptsToUninit (sp + 0x1d70#64) 0x190 ∗ ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00)) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x1f20 - 0x1bd8 : Nat) = 8 + (0x190 + (0x190 + (0x1f20 - 0x1f00))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hcarve_mid : ptsToUninit (sp + 0x1058#64) (0x1bc0 - 0x1058) =
      (ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 0x190 ∗
       ptsToUninit (sp + 0x11f0#64) 0x68 ∗ ptsToUninit (sp + 0x1258#64) 8 ∗
       ptsToUninit (sp + 0x1260#64) 0x1f8 ∗ ptsToUninit (sp + 0x1458#64) 0x22 ∗
       ptsToUninit (sp + 0x147a#64) (0x1bc0 - 0x147a)) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x1bc0 - 0x1058 : Nat) = 8 + (0x190 + (0x68 + (8 + (0x1f8 + (0x22 + (0x1bc0 - 0x147a)))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hcarve_lo : ptsToUninit (sp + 0xb0#64) (0xff0 - 0xb0) =
      (ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) ∗ ptsToUninit (sp + 0x550#64) 0x22 ∗
       ptsToUninit (sp + 0x572#64) 4 ∗ ptsToUninit (sp + 0x576#64) (0x580 - 0x576) ∗
       ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 0x1f8 ∗
       ptsToUninit (sp + 0x788#64) 416 ∗ ptsToUninit (sp + 0x928#64) (0xde0 - 0x928) ∗
       ptsToUninit (sp + 0xde0#64) 0x1f8 ∗ ptsToUninit (sp + 0xfd8#64) (0xff0 - 0xfd8)) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0xff0 - 0xb0 : Nat) = (0x550 - 0xb0) + (0x22 + (4 + ((0x580 - 0x576) + (16 + (0x1f8 + (416 + ((0xde0 - 0x928) + (0x1f8 + (0xff0 - 0xfd8))))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hcarve_hi, hcarve_mid, hcarve_lo]; sym_steps
  have _heb_x1 : BitVec.zeroExtend 64 (BitVec.truncate 32 96#64) = BitVec.ofNat 64 (hdr ++ mac).length := by rw [hhm_len]; rfl
  have _heb_x1' : (96#64 : BitVec 64) = BitVec.ofNat 64 (hdr ++ mac).length := by rw [hhm_len]
  have _heb_x1'' : (96#64 : BitVec 64) = BitVec.ofNat 64 (hdr.length + mac.length) := by rw [hhdr_len, hmac_len]
  have _heb_p : B.encodeBytesPhys 96 ≤ physCur := by clear * - hrem_p; omega
  have _heb_s : B.encodeBytesSlots 96 ≤ slotsCur := by clear * - hrem_s; omega
  have _heb_p' : B.encodeBytesPhys (hdr.length + mac.length) ≤ physCur := by rw [hhdr_len, hmac_len]; exact _heb_p
  have _heb_s' : B.encodeBytesSlots (hdr.length + mac.length) ≤ slotsCur := by rw [hhdr_len, hmac_len]; exact _heb_s
  have hcall_eb := extra.poly_encode_bytes_tag64_ok (sp + 0x1be0#64) newHdrPtr .full (hdr ++ mac) (.ok enc0) physCur slotsCur
  rw [hhm_len] at hcall_eb; sym_call hcall_eb; have hs1 := simd_call hsimd0 hcs
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun paEnc => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun saEnc => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜physCur - B.encodeBytesPhys 96 ≤ paEnc ∧ slotsCur - B.encodeBytesSlots 96 ≤ saEnc⌝ ∗ _)
    (Reaches.pure_left fun ⟨hpa_enc, hsa_enc⟩ => ?_)
  have hnc_pa : B.nextChunkPhys ≤ paEnc := by clear * - hrem_p hpa_enc; omega
  have hnc_sa : B.nextChunkSlots ≤ saEnc := by clear * - hrem_s hsa_enc; omega
  have hwf_enc0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0 :=
    encWF_of_encodeBytes_ok henc (by rw [hhm_len]) (by rw [hhm_len]; decide)
  dsimp only [PolyEncoderEncodeResTag64Own]
  let uHs : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F) :=
    { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }
  have hcont : ∀ (rb_b1c : MachineRegs) (physAfter slotsAfter : Nat) (bs_ks : List (BitVec 8)) (H_ks : SepProp),
      rb_b1c.sp = sp → SimdCalleeSaved rb0 rb_b1c → rb_b1c.x19 = sretPtr → rb_b1c.x22 = s.uc.epoch →
      rb_b1c.x24 = sp + 0x1458#64 → rb_b1c.x25 = sp + 0x550#64 → rb_b1c.x26 = sp + 0x1260#64 →
      rb_b1c.x28 = sp + 0x1060#64 → rb_b1c.x29 = rb0.sp - 0x60#64 → bs_ks.length = 0x1f8 →
      paEnc - B.nextChunkPhys ≤ physAfter → saEnc - B.nextChunkSlots ≤ slotsAfter →
      (∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 → (ptsTo dst .full bs_ks ∗ H_ks) ⊢
        PolyEncoderOwn m.Block dst .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full uHs) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0b1c#64)
        (ctx ∗ regsOwn rb_b1c ∗ StackBelow sp calleeStack ∗
         ptsTo (sp + 0xde0#64) .full bs_ks ∗ H_ks ∗
         ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1060#64) 0x1f8 ∗
         ptsToUninit (sp + 0x1260#64) 0x1f8 ∗ ChunkOwn (sp + 0x1458#64) .full chunk ∗
         ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
         SpqrOnceStorageInv pl ∗ m.Heap physAfter slotsAfter ∗
         (ptsToUninit sp 0x30 ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
          OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) ∗
          ptsToUninit (sp + 0x550#64) 0x22 ∗ ptsToUninit (sp + 0x572#64) 4 ∗ ptsToUninit (sp + 0x576#64) (0x580 - 0x576) ∗
          ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 0x1f8 ∗ ptsToUninit (sp + 0x788#64) 416 ∗
          ptsToUninit (sp + 0x928#64) (0xde0 - 0x928) ∗ ptsToUninit (sp + 0xfd8#64) (0xff0 - 0xfd8) ∗
          ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1258#64) 8 ∗ ptsToUninit (sp + 0x147a#64) (0x1bc0 - 0x147a) ∗
          ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00) ∗
          SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape))) post := by
    intro rb_b1c physAfter slotsAfter bs_ks H_ks hsp_b hs_g hx19_b hx22_b hx24_b hx25_b hx26_b hx28_b hx29_b hlen_ks hpa_nc hsa_nc hpack_ks
    have ⟨hbud1, hbud2, hbud3, hbud4⟩ :
        chainAndEncodePhys ≤ physAfter ∧ chainAndEncodeSlots ≤ slotsAfter ∧
        physAvail - physNeed ≤ physAfter - chainAndEncodePhys ∧
        slotsAvail - slotsNeed ≤ slotsAfter - chainAndEncodeSlots := by
      clear * - hrem_p hrem_s hpa_cur hsa_cur hpa_enc hsa_enc hpa_nc hsa_nc; omega
    have hrb_b :
        rb_b1c = { rb_b1c with sp := sp, x19 := sretPtr, x22 := s.uc.epoch, x24 := sp + 0x1458#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
      cases rb_b1c; dsimp only [sp] at *; subst_vars; rfl
    rw [hrb_b]; clear hrb_b
    have hcarve_1060_ch : ptsToUninit (sp + 0x1060#64) 0x1f8 =
        (ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 2 ∗ ptsToUninit (sp + 0x1082#64) (0x1f8 - 34)) := by
      generalize (sp : BitVec 64) = p; clear * -; (conv => lhs; rw [show (0x1f8 : Nat) = 16 + (16 + (2 + (0x1f8 - 34))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    rw [hcarve_1060_ch]
    refine reaches_materialize_pull (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine reaches_materialize_pull (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine reaches_materialize_pull (sp + 0x1080#64) 2 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    sep_rw [chunkOwn_to_parts (sp + 0x1458#64) chunk]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ c0 c1, _) ∗ _) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c1 => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hc0_len, hc1_len, hchunk_cat⟩ => ?_
    rw [show sp + 0x1458#64 + 16#64 = sp + 0x1468#64 by simp only [BitVec.add_assoc]; rfl,
        show sp + 0x1458#64 + 32#64 = sp + 0x1478#64 by simp only [BitVec.add_assoc]; rfl]
    have hrs32 : Carbon.Pure.readSlice (c0 ++ c1) 0 32 = c0 ++ c1 := by
      clear * - hc0_len hc1_len; simp [Carbon.Pure.readSlice, List.take_of_length_le (by simp [hc0_len, hc1_len] : (c0 ++ c1).length ≤ 32)]
    have hq0 : leBytes128 (word128OfBytesLE (c0 ++ c1) 0) = c0 := by
      clear * - hc0_len hc1_len; rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hc0_len, hc1_len])]; simp [hc0_len]
    have hq1 : leBytes128 (word128OfBytesLE (c0 ++ c1) 16) = c1 := by
      clear * - hc0_len hc1_len; rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hc0_len, hc1_len])]; simp [hc0_len, hc1_len]
    sym_steps; rw [hrs32, hq0, hq1]
    have hcarve_550 : ptsToUninit (sp + 0x550#64) 0x22 = (ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 2) := by
      generalize (sp : BitVec 64) = p; clear * -; (conv => lhs; rw [show (0x22 : Nat) = 16 + (16 + 2) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    rw [hcarve_550]
    apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans hlog_pts (Carbon.pure_sepConj_elim_left fun _ => Entails.rfl))
    sym_step; apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
    rw [leBytes128_word128_exact hc0_len, leBytes128_word128_exact hc1_len]
    sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_ks hpl hctx); have hs_h := simd_call hs_g hcs
    sym_steps to 0x0c00
    have hidx_eq : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.zeroExtend 64 chunk.index))) = chunk.index := by clear * -; bv_omega
    rw [hidx_eq]
    have hpack_chunk := chunkOwn_of_parts (sp + 0x550#64) chunk c0 c1 (by clear * - hsp_top; bv_omega) hc0_len hc1_len hchunk_cat
    rw [show sp + 0x550#64 + 16#64 = sp + 0x560#64 by simp only [BitVec.add_assoc]; rfl,
        show sp + 0x550#64 + 32#64 = sp + 0x570#64 by simp only [BitVec.add_assoc]; rfl] at hpack_chunk
    dsimp only [Carbon.ptsToU16] at hpack_chunk
    sep_rw [hpack_chunk]; sep_rw [hpack_ks (sp + 0x590#64) (by clear * - hsp_top; bv_omega)]
    refine reaches_materialize_pull (sp + 0x788#64) 416 (by sep_cancel; exact Entails.rfl) fun tail416 htail416 => ?_
    refine reaches_forget_ptsTo (sp + 0xde0#64) 0x1f8 (by sep_cancel; exact Entails.rfl) hlen_ks ?_
    refine reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) hc0_len ?_
    refine reaches_forget_ptsTo (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) hc1_len ?_
    refine reaches_forget_ptsTo (sp + 0x1080#64) 2 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1458#64) 16 (by sep_cancel; exact Entails.rfl) hc0_len ?_
    refine reaches_forget_ptsTo (sp + 0x1468#64) 16 (by sep_cancel; exact Entails.rfl) hc1_len ?_
    refine reaches_forget_ptsTo (sp + 0x1478#64) 2 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    have hm_928_1f20 :
        (ptsToUninit (sp + 0x928#64) (0xde0 - 0x928) ∗ ptsToUninit (sp + 0xde0#64) 0x1f8 ∗
         ptsToUninit (sp + 0xfd8#64) (0xff0 - 0xfd8) ∗ ptsToUninit (sp + 0xff0#64) 0x68 ∗
         ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗
         ptsToUninit (sp + 0x1080#64) 2 ∗ ptsToUninit (sp + 0x1082#64) (0x1f8 - 34) ∗
         ptsToUninit (sp + 0x1258#64) 8 ∗ ptsToUninit (sp + 0x1260#64) 0x1f8 ∗
         ptsToUninit (sp + 0x1458#64) 16 ∗ ptsToUninit (sp + 0x1468#64) 16 ∗ ptsToUninit (sp + 0x1478#64) 2 ∗
         ptsToUninit (sp + 0x147a#64) (0x1bc0 - 0x147a) ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗
         ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
         ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00)) = ptsToUninit (sp + 0x928#64) (0x1f20 - 0x928) := by
      generalize (sp : BitVec 64) = p; clear * -
      symm; (conv => lhs; rw [show (0x1f20 - 0x928 : Nat) = (0xde0 - 0x928) + (0x1f8 + ((0xff0 - 0xfd8) + (0x68 + (8 + (16 + (16 + (2 + ((0x1f8 - 34) + (8 + (0x1f8 + (16 + (16 + (2 + ((0x1bc0 - 0x147a) + (24 + (8 + (0x320 + (0x1f20 - 0x1f00)))))))))))))))))) by decide])
      (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hm_928_1f20]; sym_bind_regs rb_fin; refine Reaches.mono_pre ?_ (hk rb_fin)
    (conv => rhs; arg 2; rw [Carbon.sepConj_comm])
    simp only [SendChainAt0c00, MsgSlotAt0c00, OptEsSlotAt0c00, StatesBodyOwn, statesTagWord]
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ SpqrOnceStorageInv pl ∗ _)
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine Entails.trans ?_ (sepExists_intro _ physAfter); refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
    have hpack_sb : (PolyEncoderOwn m.Block (sp + 0x590#64) .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (sp + 0x590#64 + 0x190#64) .full uHs ∗
         ptsTo (sp + 0x788#64) .full tail416) ⊢
          ∃ₛ tail : List (BitVec 8), ⌜(sp + 0x590#64).toNat + 0x398 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
            PolyEncoderOwn m.Block (sp + 0x590#64) .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (sp + 0x590#64 + 0x190#64) .full uHs ∗
            ptsTo (sp + 0x590#64 + 0x1f8#64) .full tail := by
      rw [show sp + 0x590#64 + 0x1f8#64 = sp + 0x788#64 by simp only [BitVec.add_assoc]; rfl]
      refine Entails.trans ?_ (sepExists_intro _ tail416)
      exact pure_sepConj_intro_left ⟨by clear * - hsp_top; bv_omega, htail416⟩ (by sep_perm)
    refine pure_sepConj_intro_left ?_ ?_
    · exact ⟨rfl, hsp_al, hsp_cap, (by dsimp [rb_fin]; exact simd_eq hs_h), rfl, rfl, rfl, rfl, rfl, hsret_al, hsret_bnd, rfl,
        hsend_eq, hnp, hbud1, hbud2, hbud3, hbud4⟩
    · refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
        (PolyEncoderOwn m.Block (sp + 0x590#64) .full enc1 ∗ UnchunkedHeaderSentOwn m.Block (sp + 0x590#64 + 0x190#64) .full uHs ∗
         ptsTo (sp + 0x788#64) .full tail416) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hpack_sb) ?_
      have hmsg_ok : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
          ⌜rb_fin.x22 = s.uc.epoch⌝ ∗ ⌜rb_fin.x24.truncate 8 = 1#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4 :=
        pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
      have hes_ok : ptsToUninit (sp + 0x580#64) 16 ⊢ ⌜rb_fin.x21 = vecNoneNicheWord⌝ ∗ ptsToUninit (sp + 0x580#64) 16 :=
        pure_sepConj_intro_left rfl Entails.rfl
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
        (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ∗ ptsToUninit (sp + 0x580#64) 16 ∗ _) ?_
      exact Entails.trans (sepConj_mono hmsg_ok (sepConj_mono hes_ok Entails.rfl)) (by sep_perm)
  have hent := polyEncoderTag64Own_entails_polyEncoderOwn m.Block (sp + 0x1be0#64) .full enc0
  unfold PolyEncoderTag64Own at hent ⊢
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ pad1, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad1 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbnd_be0, hpad1⟩ => ?_
  sym_bind_regs rb_eb; sep_rw [(rfl : ctx = ctx)]
  cases hs0 : enc0.s with
  | points pts =>
    dsimp only
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pts.length = 16⌝ ∗ _) (Reaches.pure_left fun hpts16 => ?_)
    sep_rw [(rfl : ctx = ctx)]
    refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
      (keys_unsampled_0a34_to_0b1c F K m B sretPtr 0#64 macPtr newHdrPtr ekPtr dkPtr macCap cap0 ptr0 cap1 ptr1
        paEnc saEnc calleeStack s hdr ek dk mac enc0 enc1 chunk
        (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗ ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗
         LibsignalBinary.Proofs.Cli.SpqrSendDefs.PointSliceOwn m.Block (sp + 0x1be0#64 + 8#64) .full pts) _
        rb0 rb_eb hpl hctx hrt_ctx hm deps hstack hsp_al hsp_cap (by decide) ?_ hwf_enc0 hnc_pa hnc_sa
        hhm_len hmac_len hek_len hdk_len hmac_ge32 hmac_cap_lt hmac_ne hmac_bnd hnew_ne hnew_bnd
        hek_ne hek_bnd hdk_ne hdk_bnd hnc rfl (by dsimp [rb_eb]; exact simd_eq hs1)
        rfl rfl rfl rfl rfl rfl rfl rfl hcont)
    refine Entails.trans ?_ hent; refine Entails.trans ?_ (sepExists_intro _ pad1)
    rw [hs0]; dsimp only
    exact pure_sepConj_intro_left ⟨hbnd_be0, hpad1⟩
      (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left hpts16 Entails.rfl))))
  | polys polys =>
    dsimp only
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜polys.length = 16⌝ ∗ _) (Reaches.pure_left fun hpolys16 => ?_)
    sep_rw [(rfl : ctx = ctx)]
    refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
      (keys_unsampled_0a34_to_0b1c F K m B sretPtr 1#64 macPtr newHdrPtr ekPtr dkPtr macCap cap0 ptr0 cap1 ptr1
        paEnc saEnc calleeStack s hdr ek dk mac enc0 enc1 chunk
        (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗ ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗
         LibsignalBinary.Proofs.Cli.SpqrSendDefs.PolySliceOwn m.Block (sp + 0x1be0#64 + 8#64) .full polys) _
        rb0 rb_eb hpl hctx hrt_ctx hm deps hstack hsp_al hsp_cap (by decide) ?_ hwf_enc0 hnc_pa hnc_sa
        hhm_len hmac_len hek_len hdk_len hmac_ge32 hmac_cap_lt hmac_ne hmac_bnd hnew_ne hnew_bnd
        hek_ne hek_bnd hdk_ne hdk_bnd hnc rfl (by dsimp [rb_eb]; exact simd_eq hs1)
        rfl rfl rfl rfl rfl rfl rfl rfl hcont)
    refine Entails.trans ?_ hent; refine Entails.trans ?_ (sepExists_intro _ pad1)
    rw [hs0]; dsimp only
    exact pure_sepConj_intro_left ⟨hbnd_be0, hpad1⟩
      (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left hpolys16 Entails.rfl))))

/-- CPS arm transition for `States::KeysUnsampled` (`0x0178..0x0bfc -> 0x0c00`). -/
theorem send_arm_keys_unsampled_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hstack : keysUnsampledArmStack m B ≤ calleeStack)
    (hbok0 : BOkTight (.keysUnsampled s))
    {post : BitVec 64 → SepProp}
    (hk : ∀ rbOut sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rbOut stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0178#64)
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (keysUnsampledArmPhys B + chainAndEncodePhys)
        (keysUnsampledArmSlots B + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.keysUnsampled s) ∗ SpqrOnceStorageInv pl) post :=
  keys_unsampled_phase1_to_0a20 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape
    stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
    calleeStack rb0 rb stPb v1Pb s hpl hctx hrt_ctx hm deps extra hstack hbok0
    fun rbMid mac enc0 enc1 chunk hsend_eq hnp hbok_out =>
      keys_unsampled_phase2_from_0a20 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rbMid stPb s _ _ _ mac enc0 enc1 chunk
        hpl hctx hrt_ctx hm deps extra hlog_align hstack hsend_eq hnp
        fun rbOut => hk rbOut _ hbok_out

end LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled
