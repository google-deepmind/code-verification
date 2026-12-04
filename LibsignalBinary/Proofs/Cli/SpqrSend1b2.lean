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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendPanic
import LibsignalBinary.Proofs.Cli.SpqrSend1b

/-!
# `States::HeaderReceived` `WeakChainAt0c00` Closure (`0x0694..0x0c00`, `Cli.SpqrSend1b2`)

Completes `send_headerReceived_weak_ok` (`0x0524..0x0944 -> 0x0c00`) into `WeakChainAt0c00` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSend1b2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow
  ptsToUninit_add sepConj_assoc sepConj_mono sepConj_mono_right sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator PolyEncoder Chunk V1Send V1State
  PqRatchetState States sckaKeyInfoPrefix u64ToBeBytes spqrPolyApi spqrAuthApi
  spqrDecodeState spqrHkdfWith liftSpqrPanic MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement
  CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (AuthenticatorOwn PolyDecoderOwn
  ChunkOwn OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own UnchunkedCt1SentOwn StatesOwn
  SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight EncWF)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (NextChunkExtraPre NextChunkExtraPost CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (sampleNttTerminates_headerReceived
  encaps1_coinsTapePad_eq bokTight_auth_rootKey_len_headerReceived encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_authenticatorOwn
  relocatable_polyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn
  statesOwn_iff_tag_and_body relocatable_statesBodyOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (CliSpqrSendArmsExtraDeps
  simdCalleeSaved_refl OptEsSlotAt0c00 PolyEncoderEncodeResTag64Own
  relocatable_polyEncoderTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_memcpy_ok
  ctx_dealloc_no_refund_ok freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_forget_ptsTo reaches_materialize_pull reaches_reloc_unpack
  maxLogOff_ptsTo_with_bound leBytes128_word128_exact ptsToU64_pair_eq_ptsTo16 chunkOwn_to_parts
  AuthHdrChunks AuthHeapOwn authenticatorOwn_to_chunks authenticatorOwn_of_chunks
  headerReceived_hdr_length headerReceived_rootKey_add32_le_max)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedStuckPhys
  headerReceivedStuckSlots headerReceivedArmPhys headerReceivedArmSlots headerReceivedArmStack
  header_received_to_05d4)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (headerReceived_send_ok_of_encaps1_some)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps reaches_false_drop
  reaches_false_elim WeakChainAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSend1b (reaches_ctx_pure pack_unchunked_ct1_sent
  ct1Sampled_cmn1_false step_tag64_ne2_072c hr_05d4_to_061c_weak hr_061c_to_067c_weak
  hr_067c_to_0694_weak)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx spqrHkdfWith Authenticator.update
  mallocPhysCost mallocSlotsCost
set_option maxRecDepth 100000

set_option maxHeartbeats 350000 in
private theorem hr_0694_to_0738_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (epoch hdrPtr esPtr ssPtr ct1TmpPtr infoPtr secPtr : BitVec 64) (secCap physCur slotsCur calleeStack : Nat)
    (a0 a1 a2 ct1 ssBs infoBs : List (BitVec 8)) (enc0 : PolyEncoder) (rb0 rb : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_al : m.mallocStackNeed ≤ calleeStack) (hsn_eb : B.encodeBytesStack ≤ calleeStack) (hsn_fr : m.freeStackNeed ≤ calleeStack)
    (ha0_len : a0.length = 16) (ha1_len : a1.length = 16) (ha2_len : a2.length = 16)
    (hct1_len : ct1.length = 960) (_hct1_ne : ct1TmpPtr ≠ 0#64) (_hct1_bnd : ct1TmpPtr.toNat + 960 ≤ 2 ^ 64)
    (hss_len : ssBs.length = 32) (hss_ne : ssPtr ≠ 0#64) (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hinfo_len : infoBs.length = 41) (hinfo_ne : infoPtr ≠ 0#64) (hinfo_bnd : infoPtr.toNat + 41 ≤ 2 ^ 64)
    (henc : PolyEncoder.encodeBytes ct1 = .ok (.ok enc0))
    (hpa_req : mallocPhysCost 960 + B.encodeBytesPhys 960 ≤ physCur) (hsa_req : mallocSlotsCost 960 + B.encodeBytesSlots 960 ≤ slotsCur)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = ssPtr) (hx21 : rb.x21 = hdrPtr) (hx22 : rb.x22 = epoch)
    (hx24 : rb.x24 = esPtr) (hx25 : rb.x25 = ct1TmpPtr) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx27 : rb.x27 = 64#64) (hx28 : rb.x28 = infoPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb_738 : MachineRegs) (ct1KeepPtr : BitVec 64) (physAfter slotsAfter : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb_738.sp = sp → rb_738.x21 = hdrPtr → rb_738.x22 = epoch → rb_738.x24 = esPtr →
      rb_738.x25 = ct1TmpPtr → rb_738.x26 = sp + 0x1260#64 → rb_738.x27 = ct1KeepPtr → rb_738.x29 = rb0.sp - 0x60#64 →
      ct1KeepPtr ≠ 0#64 → ct1KeepPtr.toNat + 960 ≤ 2 ^ 64 →
      physCur - mallocPhysCost 960 - B.encodeBytesPhys 960 ≤ physAfter →
      slotsCur - mallocSlotsCost 960 - B.encodeBytesSlots 960 ≤ slotsAfter →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0738#64)
        (ctx ∗ regsOwn rb_738 ∗ StackBelow sp calleeStack ∗
         ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗
         ptsTo (sp + 0x1060#64) .full a0 ∗ ptsTo (sp + 0x1070#64) .full a1 ∗ ptsTo (sp + 0x1080#64) .full a2 ∗
         ptsTo (sp + 0x1260#64) .full a0 ∗ ptsTo (sp + 0x1270#64) .full a1 ∗ ptsTo (sp + 0x1280#64) .full a2 ∗
         ptsTo (sp + 0x1bc0#64) .full (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) ∗
         ptsTo (sp + 0x1bd0#64) .full (leBytes64 32#64) ∗
         PolyEncoderTag64Own m.Block (sp + 0x1be0#64) .full enc0 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
         ptsTo ct1TmpPtr .full ct1 ∗ ptsTo ct1KeepPtr .full ct1 ∗ m.Block ct1KeepPtr 960 ∗
         m.Heap physAfter slotsAfter ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0694#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit (sp + 0xff0#64) 48 ∗
       ptsTo (sp + 0x1060#64) .full a0 ∗ ptsTo (sp + 0x1070#64) .full a1 ∗ ptsTo (sp + 0x1080#64) .full a2 ∗
       ptsToUninit (sp + 0x1260#64) 48 ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗
       ptsToU64 (sp + 0x1d70#64) .full (BitVec.ofNat 64 secCap) ∗ ptsToU64 (sp + 0x1d78#64) .full secPtr ∗
       ptsToU64 (sp + 0x1d80#64) .full 32#64 ∗ ptsToUninit (sp + 0x1d88#64) (0x1f00 - 0x1d88) ∗
       ptsTo ssPtr .full ssBs ∗ m.Block ssPtr 32 ∗ ptsTo infoPtr .full infoBs ∗ m.Block infoPtr 41 ∗
       ptsTo ct1TmpPtr .full ct1 ∗ m.Heap physCur slotsCur ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_na := hpl.no_veneers spqrSendCoinsAtom.id 0x06ac; have hven_al := hpl.no_veneers spqrSendCoinsAtom.id 0x06b8
  have hven_mc0 := hpl.no_veneers spqrSendCoinsAtom.id 0x06cc; have hven_da1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0704
  have hven_da2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0714; have hven_eb := hpl.no_veneers spqrSendCoinsAtom.id 0x0728
  have hrb_in : rb = { rb with sp := sp, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := 64#64, x28 := infoPtr, x29 := rb0.sp - 0x60#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in
  have hp_1d70 := ptsToU64_pair_eq_ptsTo16 (sp + 0x1d70#64) (BitVec.ofNat 64 secCap) secPtr
  rw [show sp + 0x1d70#64 + 8#64 = sp + 0x1d78#64 by bv_omega] at hp_1d70; sep_rw [Entails.of_eq hp_1d70]
  have hc_ff0 : ptsToUninit (sp + 0xff0#64) 48 = (ptsToUninit (sp + 0xff0#64) 16 ∗ ptsToUninit (sp + 0x1000#64) 16 ∗ ptsToUninit (sp + 0x1010#64) 16) := by
    (conv => lhs; rw [show (48 : Nat) = 16 + (16 + 16) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1260 : ptsToUninit (sp + 0x1260#64) 48 = (ptsToUninit (sp + 0x1260#64) 16 ∗ ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) 16) := by
    (conv => lhs; rw [show (48 : Nat) = 16 + (16 + 16) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1bc0 : ptsToUninit (sp + 0x1bc0#64) 24 = (ptsToUninit (sp + 0x1bc0#64) 16 ∗ ptsToUninit (sp + 0x1bd0#64) 8) := by
    (conv => lhs; rw [show (24 : Nat) = 16 + 8 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  rw [hc_ff0, hc_1260, hc_1bc0]
  refine reaches_materialize_pull (sp + 0x1260#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1270#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1280#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0xff0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1000#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1010#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1bc0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1bd0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  sym_steps; rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  sym_call (deps.runtime.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx); sym_steps
  sym_call (deps.runtime.rust_alloc_ok m physCur slotsCur hrt_ctx hm); sym_branch hcbz_keep
  · simp only [beq_iff_eq] at hcbz_keep; simp only [hcbz_keep, ne_eq, not_true_eq_false, false_and]; exact reaches_false_elim
  · sym_bind_regs rb_al; generalize hkeep_ptr : rb_al.x0 = ct1KeepPtr; dsimp only [rb_al] at hkeep_ptr ⊢; clear rb_al; rw [hkeep_ptr]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜ct1KeepPtr ≠ 0#64 ∧ ct1KeepPtr.toNat % 16 = 0 ∧ ct1KeepPtr.toNat + 960 ≤ USER_VA_LIMIT ∧ ct1KeepPtr.toNat + 960 ≤ 2 ^ 64⌝ ∗ _)
      (Reaches.pure_left fun ⟨hkeep_ne, _, _, hkeep_bnd⟩ => ?_)
    let pa1 := physCur - mallocPhysCost 960; let sa1 := slotsCur - mallocSlotsCost 960
    sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full ct1 hpl hctx)
    sym_steps; rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len, Carbon.Pure.leBytes128_append]
    refine reaches_forget_ptsTo infoPtr 41 (by sep_cancel; exact Entails.rfl) hinfo_len ?_
    sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm infoPtr 41 pa1 sa1); sym_steps
    refine reaches_forget_ptsTo ssPtr 32 (by sep_cancel; exact Entails.rfl) hss_len ?_
    sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm ssPtr 32 pa1 sa1); sym_steps
    have _heb_x1 : BitVec.zeroExtend 64 (BitVec.truncate 32 960#64) = BitVec.ofNat 64 ct1.length := by rw [hct1_len]; rfl
    have _heb_x1' : (960#64 : BitVec 64) = BitVec.ofNat 64 ct1.length := by rw [hct1_len]
    have _heb_p : B.encodeBytesPhys 960 ≤ pa1 := by dsimp [pa1] at *; omega
    have _heb_s : B.encodeBytesSlots 960 ≤ sa1 := by dsimp [pa1, sa1] at *; omega
    have hcall_eb := extra.poly_encode_bytes_tag64_ok (sp + 0x1be0#64) ct1TmpPtr .full ct1 (.ok enc0) pa1 sa1
    rw [hct1_len] at hcall_eb; sym_call hcall_eb
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun physAfter => ?_
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun slotsAfter => ?_
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pa1 - B.encodeBytesPhys 960 ≤ physAfter ∧ sa1 - B.encodeBytesSlots 960 ≤ slotsAfter⌝ ∗ _)
      (Reaches.pure_left fun ⟨hpa_fin, hsa_fin⟩ => ?_)
    dsimp only [PolyEncoderEncodeResTag64Own]; sym_bind_regs rb_eb; sep_rw [(rfl : ctx = ctx)]
    refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (step_tag64_ne2_072c hctx hsp_al16 enc0 rb_eb rfl fun rb_738 hsp_738 hcs_738 => ?_)
    refine reaches_forget_ptsTo (sp + 0x1d70#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (sp + 0x1d80#64) 8 (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) rfl ?_
    have hm_1d70 : (ptsToUninit (sp + 0x1d70#64) 16 ∗ ptsToUninit (sp + 0x1d80#64) 8 ∗ ptsToUninit (sp + 0x1d88#64) (0x1f00 - 0x1d88)) = ptsToUninit (sp + 0x1d70#64) 0x190 := by
      symm; (conv => lhs; rw [show (0x190 : Nat) = 16 + (8 + (0x1f00 - 0x1d88)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hm_1d70]; sep_rw [(rfl : ctx = ctx)]
    exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
      (hk rb_738 ct1KeepPtr physAfter slotsAfter hsp_738
        (hcs_738.x21_eq.trans (by dsimp only [rb_eb])) (hcs_738.x22_eq.trans (by dsimp only [rb_eb]))
        (hcs_738.x24_eq.trans (by dsimp only [rb_eb])) (hcs_738.x25_eq.trans (by dsimp only [rb_eb]))
        (hcs_738.x26_eq.trans (by dsimp only [rb_eb])) (hcs_738.x27_eq.trans (by dsimp only [rb_eb]))
        (hcs_738.x29_eq.trans (by dsimp only [rb_eb])) hkeep_ne hkeep_bnd hpa_fin hsa_fin)

set_option maxHeartbeats 350000 in
private theorem hr_0738_to_07c4_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (hdrPtr esPtr ct1TmpPtr ct1KeepPtr : BitVec 64) (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (calleeStack pa sa : Nat) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (auth' : Authenticator) (enc0 enc1 : PolyEncoder) (chunk : Chunk) (rb0 rb_738 : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_nc : B.nextChunkStack ≤ calleeStack)
    (hwf0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0)
    (hnc_pa : B.nextChunkPhys ≤ pa) (hnc_sa : B.nextChunkSlots ≤ sa)
    (hnc : PolyEncoder.nextChunk enc0 = .ok (enc1, chunk))
    (hsp_738 : rb_738.sp = rb0.sp - 0x1f80#64) (hx21 : rb_738.x21 = hdrPtr) (hx22 : rb_738.x22 = s.uc.epoch)
    (hx24 : rb_738.x24 = esPtr) (hx25 : rb_738.x25 = ct1TmpPtr) (hx26 : rb_738.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx27 : rb_738.x27 = ct1KeepPtr) (hx29 : rb_738.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb_7c4 : MachineRegs) (paEnd saEnd : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb_7c4.sp = sp → rb_7c4.x21 = hdrPtr → rb_7c4.x22 = s.uc.epoch → rb_7c4.x24 = esPtr →
      rb_7c4.x25 = ct1TmpPtr → rb_7c4.x26 = sp + 0x1260#64 → rb_7c4.x27 = ct1KeepPtr →
      rb_7c4.x28 = sp + 0x1260#64 → rb_7c4.x29 = rb0.sp - 0x60#64 →
      pa - B.nextChunkPhys ≤ paEnd → sa - B.nextChunkSlots ≤ saEnd →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x07c4#64)
        (ctx ∗ regsOwn rb_7c4 ∗ StackBelow sp calleeStack ∗
         ptsToUninit (sp + 0x9a8#64) 0x190 ∗ ptsToUninit (sp + 0xff0#64) 48 ∗ ptsToUninit (sp + 0x1060#64) 0x1c0 ∗
         PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc1 ∗ AuthenticatorOwn m.Block (sp + 0x13f0#64) .full auth' ∗
         ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) ∗ PolyDecoderOwn m.Block (sp + 0x1470#64) .full s.receiving_ek ∗
         ChunkOwn (sp + 0x1600#64) .full chunk ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
         SpqrOnceStorageInv pl ∗ m.Heap paEnd saEnd ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    let ch := AuthHdrChunks cap0 ptr0 auth'.rootKey.length cap1 ptr1 auth'.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0738#64)
      (ctx ∗ regsOwn rb_738 ∗ StackBelow sp calleeStack ∗ PolyDecoderOwn m.Block (sp + 0x9a8#64) .full s.receiving_ek ∗
       ptsTo (sp + 0xff0#64) .full ch.1 ∗ ptsTo (sp + 0x1000#64) .full ch.2.1 ∗ ptsTo (sp + 0x1010#64) .full ch.2.2 ∗
       ptsTo (sp + 0x1060#64) .full ch.1 ∗ ptsTo (sp + 0x1070#64) .full ch.2.1 ∗ ptsTo (sp + 0x1080#64) .full ch.2.2 ∗
       ptsToUninit (sp + 0x1090#64) (0x1220 - 0x1090) ∗
       ptsTo (sp + 0x1260#64) .full ch.1 ∗ ptsTo (sp + 0x1270#64) .full ch.2.1 ∗ ptsTo (sp + 0x1280#64) .full ch.2.2 ∗
       ptsToUninit (sp + 0x1290#64) (0x1600 - 0x1290) ∗ ptsToUninit (sp + 0x1600#64) 0x22 ∗
       PolyEncoderTag64Own m.Block (sp + 0x1be0#64) .full enc0 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
       AuthHeapOwn m.Block auth' cap0 ptr0 cap1 ptr1 ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp ch; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_mc1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0750; have hven_nc := hpl.no_veneers spqrSendCoinsAtom.id 0x0768
  have hven_mc2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0780; have hven_mc3 := hpl.no_veneers spqrSendCoinsAtom.id 0x07a8
  have hven_mc4 := hpl.no_veneers spqrSendCoinsAtom.id 0x07c0
  have ha0_len : ch.1.length = 16 := by simp [ch, AuthHdrChunks]
  have ha1_len : ch.2.1.length = 16 := by simp [ch, AuthHdrChunks]
  have ha2_len : ch.2.2.length = 16 := by simp [ch, AuthHdrChunks]
  have hc_1090 : ptsToUninit (sp + 0x1090#64) (0x1220 - 0x1090) =
      (ptsToUninit (sp + 0x1090#64) (0x11f0 - 0x1090) ∗ ptsToUninit (sp + 0x11f0#64) 16 ∗ ptsToUninit (sp + 0x1200#64) 16 ∗ ptsToUninit (sp + 0x1210#64) 16) := by
    (conv => lhs; rw [show (0x1220 - 0x1090 : Nat) = (0x11f0 - 0x1090) + (16 + (16 + 16)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1290 : ptsToUninit (sp + 0x1290#64) (0x1600 - 0x1290) =
      (ptsToUninit (sp + 0x1290#64) (0x1420 - 0x1290) ∗ ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) ∗ ptsToUninit (sp + 0x1470#64) 0x190) := by
    (conv => lhs; rw [show (0x1600 - 0x1290 : Nat) = (0x1420 - 0x1290) + ((0x1470 - 0x1420) + 0x190) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hc_1090, hc_1290]
  have hrb_738 : rb_738 = { rb_738 with sp := sp, x21 := hdrPtr, x22 := s.uc.epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := ct1KeepPtr, x29 := rb0.sp - 0x60#64 } := by cases rb_738; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_738]; clear hrb_738
  refine reaches_reloc_unpack (src := sp + 0x1be0#64) (relocatable_polyEncoderTag64Own m.Block enc0)
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc0 H_enc0 hlen_enc0 hpack_enc0 => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc0 hpl hctx)
  refine reaches_forget_ptsTo (sp + 0x1be0#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc0 ?_
  sep_rw [hpack_enc0 (sp + 0x1d70#64) (by dsimp [sp]; bv_omega)]; sym_steps
  have hpre_nc : (SpqrOnceStorageInv pl ∗ m.Heap pa sa) ⊢ NextChunkExtraPre pl m.Heap B pa sa :=
    pure_sepConj_intro_left ⟨hnc_pa, hnc_sa⟩ Entails.rfl
  sep_rw [hpre_nc]
  sym_call (extra.poly_next_chunk_tag64_ok (sp + 0x1d70#64) (sp + 0x1600#64) enc0 enc1 chunk pa sa hwf0 hnc)
  dsimp only [NextChunkExtraPost]
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun paEnd => ?_
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun saEnd => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pa - B.nextChunkPhys ≤ paEnd ∧ sa - B.nextChunkSlots ≤ saEnd⌝ ∗ _)
    (Reaches.pure_left fun ⟨hpaEnd, hsaEnd⟩ => ?_)
  refine reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1080#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
  have hm_1060 : (ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 16 ∗ ptsToUninit (sp + 0x1090#64) (0x11f0 - 0x1090)) = ptsToUninit (sp + 0x1060#64) 0x190 := by
    symm; (conv => lhs; rw [show (0x190 : Nat) = 16 + (16 + (16 + (0x11f0 - 0x1090))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_1060]
  refine reaches_reloc_unpack (src := sp + 0x1d70#64) (relocatable_polyEncoderTag64Own m.Block enc1)
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc1 H_enc1 hlen_enc1 hpack_enc1 => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc1 hpl hctx)
  refine reaches_forget_ptsTo (sp + 0x1d70#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc1 ?_
  sep_rw [hpack_enc1 (sp + 0x1060#64) (by dsimp [sp]; bv_omega)]
  refine reaches_reloc_unpack (src := sp + 0x9a8#64) (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_dec H_dec hlen_dec hpack_dec => ?_
  sym_steps; rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_dec hpl hctx)
  refine reaches_forget_ptsTo (sp + 0x9a8#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_dec ?_
  sep_rw [hpack_dec (sp + 0x1470#64) (by dsimp [sp]; bv_omega)]
  have hauth_11f0 := authenticatorOwn_of_chunks m.Block (sp + 0x11f0#64) auth' cap0 ptr0 cap1 ptr1 (by dsimp [sp]; bv_omega); dsimp only at hauth_11f0
  rw [show sp + 0x11f0#64 + 16#64 = sp + 0x1200#64 by bv_omega, show sp + 0x11f0#64 + 32#64 = sp + 0x1210#64 by bv_omega] at hauth_11f0; sep_rw [hauth_11f0]
  refine reaches_forget_ptsTo (sp + 0x1260#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1270#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1280#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
  have hm_1260 : (ptsToUninit (sp + 0x1260#64) 16 ∗ ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) (0x1420 - 0x1290)) = ptsToUninit (sp + 0x1260#64) 0x1c0 := by
    symm; (conv => lhs; rw [show (0x1c0 : Nat) = 16 + (16 + (16 + (0x1420 - 0x1290))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_1260]
  have hrel_1c0 : Relocatable 0x1c0 (fun p => PolyEncoderTag64Own m.Block p .full enc1 ∗ AuthenticatorOwn m.Block (p + 0x190#64) .full auth') :=
    Relocatable.seq (relocatable_polyEncoderTag64Own m.Block enc1) (relocatable_authenticatorOwn m.Block auth')
  rw [show sp + 0x11f0#64 = sp + 0x1060#64 + 0x190#64 by bv_omega]
  refine reaches_reloc_unpack (src := sp + 0x1060#64) hrel_1c0 (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_1c0 H_1c0 hlen_1c0 hpack_1c0 => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_1c0 hpl hctx)
  refine reaches_forget_ptsTo (sp + 0x1060#64) 0x1c0 (by sep_cancel; exact Entails.rfl) hlen_1c0 ?_
  sep_rw [hpack_1c0 (sp + 0x1260#64) (by dsimp [sp]; bv_omega)]; rw [show sp + 0x1260#64 + 0x190#64 = sp + 0x13f0#64 by bv_omega]
  refine reaches_forget_ptsTo (sp + 0xff0#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1000#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1010#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
  have hm_ff0 : (ptsToUninit (sp + 0xff0#64) 16 ∗ ptsToUninit (sp + 0x1000#64) 16 ∗ ptsToUninit (sp + 0x1010#64) 16) = ptsToUninit (sp + 0xff0#64) 48 := by
    symm; (conv => lhs; rw [show (48 : Nat) = 16 + (16 + 16) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1be0 : (ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) 0x190) = ptsToUninit (sp + 0x1be0#64) 0x320 := by
    symm; (conv => lhs; rw [show (0x320 : Nat) = 0x190 + 0x190 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_ff0]; sep_rw [Entails.of_eq hm_1be0]
  sym_bind_regs rb_7c4; sep_rw [(rfl : ctx = ctx)]
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel)) (hk rb_7c4 paEnd saEnd rfl rfl rfl rfl rfl rfl rfl rfl rfl hpaEnd hsaEnd)

set_option maxHeartbeats 350000 in
private theorem hr_07c4_to_0834_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (hdrPtr esPtr ct1TmpPtr ct1KeepPtr secPtr : BitVec 64) (hdrCap secCap physAfter slotsAfter calleeStack : Nat)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (ct1 es : List (BitVec 8)) (auth' : Authenticator) (enc1 : PolyEncoder) (rb0 rb_7c4 : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_fr : m.freeStackNeed ≤ calleeStack)
    (hhdr_len : s.uc.hdr.length = 64) (hhdr_ge : 64 ≤ hdrCap) (hhdr_lt : hdrCap < 2 ^ 63) (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_len : es.length = 2080) (hes_ne : esPtr ≠ 0#64) (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hct1_len : ct1.length = 960) (_hct1_ne : ct1TmpPtr ≠ 0#64) (_hct1_bnd : ct1TmpPtr.toNat + 960 ≤ 2 ^ 64)
    (hkeep_ne : ct1KeepPtr ≠ 0#64) (hkeep_bnd : ct1KeepPtr.toNat + 960 ≤ 2 ^ 64)
    (hsp_7c4 : rb_7c4.sp = rb0.sp - 0x1f80#64) (hx21 : rb_7c4.x21 = hdrPtr) (hx22 : rb_7c4.x22 = s.uc.epoch)
    (hx24 : rb_7c4.x24 = esPtr) (hx25 : rb_7c4.x25 = ct1TmpPtr) (hx26 : rb_7c4.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx27 : rb_7c4.x27 = ct1KeepPtr) (hx28 : rb_7c4.x28 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx29 : rb_7c4.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb_834 : MachineRegs) (bs_sb : List (BitVec 8)) (H_sb : SepProp),
      let sp := rb0.sp - 0x1f80#64
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := es, ct1 := ct1 }, sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      rb_834.sp = sp → rb_834.x20 = statesTagWord (.ct1Sampled s') → rb_834.x22 = s.uc.epoch →
      rb_834.x26 = sp + 0x1260#64 → rb_834.x28 = sp + 0x1260#64 → rb_834.x29 = rb0.sp - 0x60#64 → bs_sb.length = 0x398 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0834#64)
        (ctx ∗ regsOwn rb_834 ∗ StackBelow sp calleeStack ∗ ptsToUninit (sp + 0x20#64) 16 ∗ ptsTo (sp + 0x190#64) .full bs_sb ∗ H_sb ∗
         ptsToUninit (sp + 0x1260#64) 0x3a0 ∗ ptsToU64 (sp + 0x1628#64) .full (BitVec.ofNat 64 secCap) ∗ ptsToU64 (sp + 0x1630#64) .full secPtr ∗
         ptsTo (sp + 0x1638#64) .full (leBytes64 32#64 ++ leBytes64 s.uc.epoch) ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗ m.Heap physAfter slotsAfter ∗ R_frame)
        (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x07c4#64)
      (ctx ∗ regsOwn rb_7c4 ∗ StackBelow sp calleeStack ∗
       ptsToU64 (sp + 0x20#64) .full 64#64 ∗ ptsToU64 (sp + 0x28#64) .full (BitVec.ofNat 64 hdrCap) ∗ ptsToUninit (sp + 0x190#64) 0x398 ∗
       PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc1 ∗ AuthenticatorOwn m.Block (sp + 0x13f0#64) .full auth' ∗
       ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) ∗ PolyDecoderOwn m.Block (sp + 0x1470#64) .full s.receiving_ek ∗ ptsToUninit (sp + 0x1628#64) 32 ∗
       ptsTo (sp + 0x1bc0#64) .full (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) ∗ ptsTo (sp + 0x1bd0#64) .full (leBytes64 32#64) ∗
       ptsTo hdrPtr .full s.uc.hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ m.Block hdrPtr hdrCap ∗
       ptsTo esPtr .full es ∗ m.Block esPtr 2080 ∗ ptsTo ct1KeepPtr .full ct1 ∗ m.Block ct1KeepPtr 960 ∗
       ptsTo ct1TmpPtr .full ct1 ∗ m.Block ct1TmpPtr 960 ∗ m.Heap physAfter slotsAfter ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_da3 := hpl.no_veneers spqrSendCoinsAtom.id 0x081c; have hven_mc5 := hpl.no_veneers spqrSendCoinsAtom.id 0x0830
  have hc_1420 : ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) =
      (ptsToUninit (sp + 0x1420#64) 8 ∗ ptsToUninit (sp + 0x1428#64) 8 ∗ ptsToUninit (sp + 0x1430#64) 8 ∗ ptsToUninit (sp + 0x1438#64) 8 ∗ ptsToUninit (sp + 0x1440#64) 8 ∗
       ptsToUninit (sp + 0x1448#64) 8 ∗ ptsToUninit (sp + 0x1450#64) 8 ∗ ptsToUninit (sp + 0x1458#64) 8 ∗ ptsToUninit (sp + 0x1460#64) 8 ∗ ptsToUninit (sp + 0x1468#64) 8) := by
    (conv => lhs; rw [show (0x1470 - 0x1420 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8)))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1628 : ptsToUninit (sp + 0x1628#64) 32 = (ptsToUninit (sp + 0x1628#64) 16 ∗ ptsToUninit (sp + 0x1638#64) 8 ∗ ptsToUninit (sp + 0x1640#64) 8) := by
    (conv => lhs; rw [show (32 : Nat) = 16 + (8 + 8) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hc_1420, hc_1628]
  have hrb_7c4 : rb_7c4 = { rb_7c4 with sp := sp, x21 := hdrPtr, x22 := s.uc.epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := ct1KeepPtr, x28 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by cases rb_7c4; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_7c4]; clear hrb_7c4; sym_steps; rw [Carbon.Pure.leBytes128_append]
  refine reaches_forget_ptsTo ct1TmpPtr 960 (by sep_cancel; exact Entails.rfl) hct1_len ?_
  sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm ct1TmpPtr 960 physAfter slotsAfter)
  have hpack_uc := pack_unchunked_ct1_sent (F := F) m.Block (sp + 0x13f0#64) auth' hdrCap hdrPtr esPtr ct1KeepPtr s.uc.hdr es ct1 s.uc.epoch
    (by dsimp [sp]; bv_omega) hhdr_len hhdr_ge hhdr_lt hhdr_ne hhdr_bnd hes_len hes_ne hes_bnd hct1_len hkeep_ne hkeep_bnd
  simp only [BitVec.add_assoc] at hpack_uc; dsimp only [ptsToU64] at hpack_uc; sep_rw [hpack_uc]
  let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
    { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := es, ct1 := ct1 }, sending_ct1 := enc1, receiving_ek := s.receiving_ek }
  have hpack_st : (PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc1 ∗ UnchunkedCt1SentOwn m.Block (sp + 0x13f0#64) .full s'.uc ∗
       PolyDecoderOwn m.Block (sp + 0x1470#64) .full s.receiving_ek) ⊢ StatesOwn m.Block (sp + 0x1260#64) .full (.ct1Sampled s') := by
    unfold StatesOwn; dsimp only [s']; rw [show sp + 0x1260#64 + 0x190#64 = sp + 0x13f0#64 by bv_omega, show sp + 0x1260#64 + 0x210#64 = sp + 0x1470#64 by bv_omega]
    exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
  have hsplit_st := Entails.trans hpack_st ((statesOwn_iff_tag_and_body m.Block (sp + 0x1260#64) .full (.ct1Sampled s') (by dsimp [sp]; bv_omega)).1)
  rw [show sp + 0x1260#64 + 8#64 = sp + 0x1268#64 by bv_omega] at hsplit_st; sep_rw [hsplit_st]
  refine reaches_reloc_unpack (src := sp + 0x1268#64) (relocatable_statesBodyOwn m.Block (.ct1Sampled s'))
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_sb H_sb hlen_sb _ => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_sb hpl hctx)
  have hp_1628 := (ptsToU64_pair_eq_ptsTo16 (sp + 0x1628#64) (BitVec.ofNat 64 secCap) secPtr).symm
  rw [show sp + 0x1628#64 + 8#64 = sp + 0x1630#64 by bv_omega] at hp_1628; sep_rw [Entails.of_eq hp_1628]
  have hp_1638 := ptsToU64_pair_eq_ptsTo16 (sp + 0x1638#64) 32#64 s.uc.epoch
  rw [show sp + 0x1638#64 + 8#64 = sp + 0x1640#64 by bv_omega] at hp_1638; dsimp only [ptsToU64] at hp_1638; sep_rw [Entails.of_eq hp_1638]
  dsimp only [ptsToU64]
  refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (sp + 0x28#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1260#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (sp + 0x1268#64) 0x398 (by sep_cancel; exact Entails.rfl) hlen_sb ?_
  refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x1bd0#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
  have hm_20 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit (sp + 0x28#64) 8) = ptsToUninit (sp + 0x20#64) 16 := by
    symm; (conv => lhs; rw [show (16 : Nat) = 8 + 8 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  have hm_1260_all : (ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 0x398) = ptsToUninit (sp + 0x1260#64) 0x3a0 := by
    symm; (conv => lhs; rw [show (0x3a0 : Nat) = 8 + 0x398 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  have hm_1bc0 : (ptsToUninit (sp + 0x1bc0#64) 16 ∗ ptsToUninit (sp + 0x1bd0#64) 8) = ptsToUninit (sp + 0x1bc0#64) 24 := by
    symm; (conv => lhs; rw [show (24 : Nat) = 16 + 8 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_20]; sep_rw [Entails.of_eq hm_1260_all]; sep_rw [Entails.of_eq hm_1bc0]
  sym_bind_regs rb_834; sep_rw [(rfl : ctx = ctx)]
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel)) (hk rb_834 bs_sb H_sb rfl rfl rfl rfl rfl rfl hlen_sb)

private theorem pack_optEsSlot_some (block : BitVec 64 → Nat → SepProp) (sp x21 x27 secPtr epoch : BitVec 64)
    (secCap : Nat) (secret : List (BitVec 8)) (hx21 : x21 = BitVec.ofNat 64 secCap) (hx27 : x27 = secPtr)
    (hsec_len : secret.length = 32) (hsec_ge : 32 ≤ secCap) (hsec_lt : secCap < 2 ^ 63)
    (hsec_ne : secPtr ≠ 0#64) (hsec_bnd : secPtr.toNat + secCap ≤ 2 ^ 64) :
    (ptsToU64 (sp + 0x580#64) .full 32#64 ∗ ptsToU64 (sp + 0x588#64) .full epoch ∗ ptsTo secPtr .full secret ∗
     ptsToUninit (secPtr + 32#64) (secCap - 32) ∗ block secPtr secCap) ⊢
      OptEsSlotAt0c00 block sp x21 x27 (some { epoch := epoch, secret := secret }) := by
  have hne0 : secCap ≠ 0 := by omega
  unfold OptEsSlotAt0c00; dsimp only; refine Entails.trans ?_ (sepExists_intro _ secCap)
  simp only [hne0, ↓reduceIte, hsec_len, hx21, hx27]
  exact pure_sepConj_intro_left ⟨trivial, hsec_ge, hsec_lt, hsec_ne, hsec_bnd⟩ Entails.rfl

private theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) {w : BitVec 64} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsToU64 addr .full w ∗ R) (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) :
    Reaches onExit pc P post := reaches_forget_ptsTo addr 8 hpull rfl hk

private theorem hm_b0_9a8_eq (sp : BitVec 64) :
    (ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗ ptsToUninit (sp + 0x950#64) 8 ∗ ptsToUninit (sp + 0x958#64) 16 ∗ ptsToUninit (sp + 0x968#64) 16 ∗ ptsToUninit (sp + 0x978#64) 16 ∗ ptsToUninit (sp + 0x988#64) 8 ∗ ptsToUninit (sp + 0x990#64) 8 ∗ ptsToUninit (sp + 0x998#64) 8 ∗ ptsToUninit (sp + 0x9a0#64) 8) = ptsToUninit (sp + 0xb0#64) (0x9a8 - 0xb0) := by
  symm; (conv => lhs; rw [show (0x9a8 - 0xb0 : Nat) = (0x950 - 0xb0) + (8 + (16 + (16 + (16 + (8 + (8 + (8 + 8))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hm_b38_fd8_eq (sp : BitVec 64) :
    (ptsToUninit (sp + 0xb38#64) 440 ∗ ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0)) = ptsToUninit (sp + 0xb38#64) (0xfd8 - 0xb38) := by
  symm; (conv => lhs; rw [show (0xfd8 - 0xb38 : Nat) = 440 + (0xfd8 - 0xcf0) by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl

private theorem hm_1090_1d70_eq (sp : BitVec 64) :
    (ptsToUninit (sp + 0x1090#64) (0x1260 - 0x1090) ∗ ptsToUninit (sp + 0x1260#64) 1 ∗ ptsToUninit (sp + 0x1261#64) 960 ∗ ptsToUninit (sp + 0x1621#64) (0x1be0 - 0x1621) ∗ ptsToUninit (sp + 0x1be0#64) 32 ∗ ptsToUninit (sp + 0x1c00#64) (0x1d70 - 0x1c00)) = ptsToUninit (sp + 0x1090#64) (0x1d70 - 0x1090) := by
  symm; (conv => lhs; rw [show (0x1d70 - 0x1090 : Nat) = (0x1260 - 0x1090) + (1 + (960 + ((0x1be0 - 0x1621) + (32 + (0x1d70 - 0x1c00))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hm_1d88_1f20_eq (sp : BitVec 64) :
    (ptsToUninit (sp + 0x1d88#64) 8 ∗ ptsToUninit (sp + 0x1d90#64) (0x1f20 - 0x1d90)) = ptsToUninit (sp + 0x1d88#64) (0x1f20 - 0x1d88) := by
  symm; (conv => lhs; rw [show (0x1f20 - 0x1d88 : Nat) = 8 + (0x1f20 - 0x1d90) by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl

private theorem hcarve_1060_ch_eq (sp : BitVec 64) :
    ptsToUninit (sp + 0x1060#64) 0x1c0 = (ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 2 ∗ ptsToUninit (sp + 0x1082#64) (0x1c0 - 34)) := by
  (conv => lhs; rw [show (0x1c0 : Nat) = 16 + (16 + (2 + (0x1c0 - 34))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hm_b0_580_eq (sp : BitVec 64) :
    (ptsToUninit (sp + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (sp + 0x190#64) 0x398 ∗ ptsToUninit (sp + 0x528#64) (0x550 - 0x528) ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 2 ∗ ptsToUninit (sp + 0x572#64) 4 ∗ ptsToUninit (sp + 0x576#64) (0x580 - 0x576)) = ptsToUninit (sp + 0xb0#64) (0x580 - 0xb0) := by
  symm; (conv => lhs; rw [show (0x580 - 0xb0 : Nat) = (0x190 - 0xb0) + (0x398 + ((0x550 - 0x528) + (16 + (16 + (2 + (4 + (0x580 - 0x576))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hm_590_1f20_eq (sp : BitVec 64) :
    (ptsToUninit (sp + 0x590#64) 0x398 ∗ ptsToUninit (sp + 0x928#64) (0x9a8 - 0x928) ∗ ptsToUninit (sp + 0x9a8#64) 0x190 ∗ ptsToUninit (sp + 0xb38#64) (0xfd8 - 0xb38) ∗ ptsToUninit (sp + 0xfd8#64) 8 ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 48 ∗ ptsToUninit (sp + 0x1020#64) (0x1060 - 0x1020) ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 2 ∗ ptsToUninit (sp + 0x1082#64) (0x1c0 - 34) ∗ ptsToUninit (sp + 0x1220#64) (0x1260 - 0x1220) ∗ ptsToUninit (sp + 0x1260#64) 0x3a0 ∗ ptsToUninit (sp + 0x1600#64) 16 ∗ ptsToUninit (sp + 0x1610#64) 16 ∗ ptsToUninit (sp + 0x1620#64) 2 ∗ ptsToUninit (sp + 0x1622#64) (0x1628 - 0x1622) ∗ ptsToUninit (sp + 0x1628#64) 8 ∗ ptsToUninit (sp + 0x1630#64) 8 ∗ ptsToUninit (sp + 0x1638#64) 16 ∗ ptsToUninit (sp + 0x1648#64) (0x1bc0 - 0x1648) ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗ ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00)) = ptsToUninit (sp + 0x590#64) (0x1f20 - 0x590) := by
  symm; (conv => lhs; rw [show (0x1f20 - 0x590 : Nat) = 0x398 + ((0x9a8 - 0x928) + (0x190 + ((0xfd8 - 0xb38) + (8 + (16 + (48 + ((0x1060 - 0x1020) + (16 + (16 + (2 + ((0x1c0 - 34) + ((0x1260 - 0x1220) + (0x3a0 + (16 + (16 + (2 + ((0x1628 - 0x1622) + (8 + (8 + (16 + ((0x1bc0 - 0x1648) + (24 + (8 + (0x320 + (0x1f20 - 0x1f00))))))))))))))))))))))))) by decide])
  (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hm_0_30_eq (sp : BitVec 64) :
    (ptsToUninit sp 0x20 ∗ ptsToUninit (sp + 0x20#64) 16) = ptsToUninit sp 0x30 :=
  (ptsToUninit_add (by decide)).symm

private theorem hcarve_lo_eq (sp : BitVec 64) :
    ptsToUninit (sp + 0xb0#64) (0x9a8 - 0xb0) = (ptsToUninit (sp + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (sp + 0x190#64) 0x398 ∗ ptsToUninit (sp + 0x528#64) (0x550 - 0x528) ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 2 ∗ ptsToUninit (sp + 0x572#64) 4 ∗ ptsToUninit (sp + 0x576#64) (0x580 - 0x576) ∗ ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 0x398 ∗ ptsToUninit (sp + 0x928#64) (0x9a8 - 0x928)) := by
  (conv => lhs; rw [show (0x9a8 - 0xb0 : Nat) = (0x190 - 0xb0) + (0x398 + ((0x550 - 0x528) + (16 + (16 + (2 + (4 + ((0x580 - 0x576) + (16 + (0x398 + (0x9a8 - 0x928)))))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hcarve_fe0_eq (sp : BitVec 64) :
    ptsToUninit (sp + 0xfe0#64) (0x1060 - 0xfe0) = (ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 48 ∗ ptsToUninit (sp + 0x1020#64) (0x1060 - 0x1020)) := by
  (conv => lhs; rw [show (0x1060 - 0xfe0 : Nat) = 16 + (48 + (0x1060 - 0x1020)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hcarve_mid_eq (sp : BitVec 64) :
    ptsToUninit (sp + 0x1090#64) (0x1d70 - 0x1090) = (ptsToUninit (sp + 0x1090#64) (0x1220 - 0x1090) ∗ ptsToUninit (sp + 0x1220#64) (0x1260 - 0x1220) ∗ ptsToUninit (sp + 0x1260#64) 48 ∗ ptsToUninit (sp + 0x1290#64) (0x1600 - 0x1290) ∗ ptsToUninit (sp + 0x1600#64) 0x22 ∗ ptsToUninit (sp + 0x1622#64) (0x1628 - 0x1622) ∗ ptsToUninit (sp + 0x1628#64) 32 ∗ ptsToUninit (sp + 0x1648#64) (0x1bc0 - 0x1648) ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x190) := by
  (conv => lhs; rw [show (0x1d70 - 0x1090 : Nat) = (0x1220 - 0x1090) + ((0x1260 - 0x1220) + (48 + ((0x1600 - 0x1290) + (0x22 + ((0x1628 - 0x1622) + (32 + ((0x1bc0 - 0x1648) + (24 + (8 + 0x190))))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem hcarve_hi_eq (sp : BitVec 64) :
    ptsToUninit (sp + 0x1d88#64) (0x1f20 - 0x1d88) = (ptsToUninit (sp + 0x1d88#64) (0x1f00 - 0x1d88) ∗ ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00)) := by
  (conv => lhs; rw [show (0x1f20 - 0x1d88 : Nat) = (0x1f00 - 0x1d88) + (0x1f20 - 0x1f00) by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl

set_option maxHeartbeats 400000 in
private theorem hr_0834_to_0c00_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (chainPhys chainSlots paEnd saEnd secCap calleeStack : Nat) (secPtr w_fd8 : BitVec 64)
    (rb0 rb_834 : MachineRegs) (stPb : PqRatchetState)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk) (secret bs_sb : List (BitVec 8)) (abortPre R_tail : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hpa_end : chainPhys ≤ paEnd) (hsa_end : chainSlots ≤ saEnd)
    (hsp_834 : rb_834.sp = rb0.sp - 0x1f80#64) (hx20_2 : rb_834.x20 = statesTagWord (.ct1Sampled s'))
    (hx22_2 : rb_834.x22 = s'.uc.epoch) (hx26_2 : rb_834.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28_2 : rb_834.x28 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx29_2 : rb_834.x29 = rb0.sp - 0x60#64)
    (hlen_sb : bs_sb.length = 0x398) (hsec_len : secret.length = 32)
    (hsec_ge : 32 ≤ secCap) (hsec_lt : secCap < 2 ^ 63) (hsec_ne : secPtr ≠ 0#64) (hsec_bnd : secPtr.toNat + secCap ≤ 2 ^ 64)
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb s'.uc.epoch
        (some { epoch := s'.uc.epoch, secret := secret }) (ptsToUninit (rb0.sp - 0x1f80#64) 0x30 ∗ abortPre)) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0834#64)
      (ctx ∗ regsOwn rb_834 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x20 ∗ ptsToUninit (sp + 0x20#64) 16 ∗
       OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
       ptsToUninit (sp + 0xb0#64) (0x190 - 0xb0) ∗ ptsTo (sp + 0x190#64) .full bs_sb ∗
       ptsToUninit (sp + 0x528#64) (0x550 - 0x528) ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗
       ptsToUninit (sp + 0x570#64) 2 ∗ ptsToUninit (sp + 0x572#64) 4 ∗ ptsToUninit (sp + 0x576#64) (0x580 - 0x576) ∗
       ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 0x398 ∗ ptsToUninit (sp + 0x928#64) (0x9a8 - 0x928) ∗
       ptsToUninit (sp + 0x9a8#64) 0x190 ∗ ptsToUninit (sp + 0xb38#64) (0xfd8 - 0xb38) ∗
       ptsToU64 (sp + 0xfd8#64) .full w_fd8 ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗
       ptsToUninit (sp + 0xff0#64) 48 ∗ ptsToUninit (sp + 0x1020#64) (0x1060 - 0x1020) ∗ ptsToUninit (sp + 0x1060#64) 0x1c0 ∗
       ptsToUninit (sp + 0x1220#64) (0x1260 - 0x1220) ∗ ptsToUninit (sp + 0x1260#64) 0x3a0 ∗
       ChunkOwn (sp + 0x1600#64) .full chunk ∗ ptsToUninit (sp + 0x1622#64) (0x1628 - 0x1622) ∗
       ptsToU64 (sp + 0x1628#64) .full (BitVec.ofNat 64 secCap) ∗ ptsToU64 (sp + 0x1630#64) .full secPtr ∗
       ptsTo (sp + 0x1638#64) .full (leBytes64 32#64 ++ leBytes64 s'.uc.epoch) ∗
       ptsToUninit (sp + 0x1648#64) (0x1bc0 - 0x1648) ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗
       ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗ ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00) ∗
       ptsTo secPtr .full secret ∗ ptsToUninit (secPtr + 32#64) (secCap - 32) ∗ m.Block secPtr secCap ∗
       m.Heap paEnd saEnd ∗ abortPre ∗ R_tail) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx; have hlog_pts := maxLogOff_ptsTo_with_bound deps.ctx_max_log
  refine reaches_ctx_pure (φ := (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) (Entails.trans hlog_pts (by sep_cancel)) fun _hlog_bnd => ?_
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_mc6 := hpl.no_veneers spqrSendCoinsAtom.id 0x0928
  have hrb_834 : rb_834 = { rb_834 with sp := sp, x20 := statesTagWord (.ct1Sampled s'), x22 := s'.uc.epoch, x26 := sp + 0x1260#64, x28 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_834; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_834]; clear hrb_834
  rw [hcarve_1060_ch_eq sp]; sep_rw [chunkOwn_to_parts (sp + 0x1600#64) chunk]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ c0 c1, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c1 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hc0_len, hc1_len, _⟩ => ?_
  rw [show sp + 0x1600#64 + 16#64 = sp + 0x1610#64 by bv_omega, show sp + 0x1600#64 + 32#64 = sp + 0x1620#64 by bv_omega]
  have h32_ep_len : (leBytes64 32#64 ++ leBytes64 s'.uc.epoch).length = 16 := by simp
  sym_steps; rw [leBytes128_word128_exact hc0_len, leBytes128_word128_exact hc1_len, Carbon.Pure.leBytes128_append]
  apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans hlog_pts (pure_sepConj_elim_left fun _ => Entails.rfl))
  sym_step; apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
  rw [leBytes128_word128_exact hc0_len, leBytes128_word128_exact hc1_len, Carbon.Pure.leBytes128_append]
  sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_sb hpl hctx)
  have _hcmn := ct1Sampled_cmn1_false s'; sym_steps to 0x0c00
  have hp_580 := (ptsToU64_pair_eq_ptsTo16 (sp + 0x580#64) 32#64 s'.uc.epoch).symm
  rw [show sp + 0x580#64 + 8#64 = sp + 0x588#64 by bv_omega] at hp_580; sep_rw [Entails.of_eq hp_580]
  dsimp only [ptsToU16]
  refine reaches_forget_ptsTo (sp + 0x190#64) 0x398 (by sep_cancel; exact Entails.rfl) hlen_sb ?_
  refine reaches_forget_ptsTo (sp + 0x550#64) 16 (by sep_cancel; exact Entails.rfl) hc0_len ?_
  refine reaches_forget_ptsTo (sp + 0x560#64) 16 (by sep_cancel; exact Entails.rfl) hc1_len ?_
  refine reaches_forget_ptsTo (sp + 0x570#64) 2 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x590#64) 0x398 (by sep_cancel; exact Entails.rfl) hlen_sb ?_
  refine reaches_forget_u64 (sp + 0xfd8#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0xfe0#64) 16 (by sep_cancel; exact Entails.rfl) h32_ep_len ?_
  refine reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) hc0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) hc1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1080#64) 2 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1600#64) 16 (by sep_cancel; exact Entails.rfl) hc0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1610#64) 16 (by sep_cancel; exact Entails.rfl) hc1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1620#64) 2 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1628#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1630#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1638#64) 16 (by sep_cancel; exact Entails.rfl) h32_ep_len ?_
  sep_rw [Entails.of_eq (hm_0_30_eq sp)]; sep_rw [Entails.of_eq (hm_b0_580_eq sp)]; sep_rw [Entails.of_eq (hm_590_1f20_eq sp)]; sym_bind_regs rb_fin
  have hes_ok := pack_optEsSlot_some m.Block sp rb_fin.x21 rb_fin.x27 secPtr s'.uc.epoch secCap secret rfl rfl hsec_len hsec_ge hsec_lt hsec_ne hsec_bnd
  sep_rw [hes_ok]
  refine reaches_false_drop (Keep := ctx ∗ regsOwn rb_fin ∗ StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x580 - 0xb0) ∗ OptEsSlotAt0c00 m.Block sp rb_fin.x21 rb_fin.x27 (some { epoch := s'.uc.epoch, secret := secret }) ∗ ptsToUninit (sp + 0x590#64) (0x1f20 - 0x590) ∗ m.Heap paEnd saEnd ∗ (ptsToUninit sp 0x30 ∗ abortPre)) (by sep_cancel; exact Entails.rfl) (Reaches.mono_pre ?_ (hk rb_fin))
  unfold WeakChainAt0c00; dsimp only; simp only [sepExists_sepConj_right]; sep_rw [(rfl : ctx = ctx)]
  refine Entails.trans ?_ (sepExists_intro _ paEnd); refine Entails.trans ?_ (sepExists_intro _ saEnd)
  exact sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨rfl, hsp0, hsp_cap, rfl, rfl, rfl, rfl, rfl, hpa_end, hsa_end⟩ (by sep_cancel))

set_option maxHeartbeats 400000 in
/-- Forwards `States::HeaderReceived` (`0x0524..0x0944 -> 0x0c00`) to `WeakChainAt0c00` when `send` succeeds. -/
theorem send_headerReceived_weak_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (callocStack hookStack chainPhys chainSlots pa0 sa0 calleeStack : Nat) (abortPre R_drop : SepProp)
    (nextPtr : BitVec 64) (dqTape : Dfrac) (stateBs tape tape' : List (BitVec 8))
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hpa_req : headerReceivedArmPhys B + chainPhys ≤ pa0) (hsa_req : headerReceivedArmSlots B + chainSlots ≤ sa0)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hlen : stateBs.length < 2 ^ 30) (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 v1Pb)) (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.headerReceived s))
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hbok0 : BOkTight (.headerReceived s))
    (hst : (States.headerReceived s).send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch sOut.key (ptsToUninit (rb0.sp - 0x1f80#64) 0x30 ∗ abortPre)) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0524#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
       OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗
       StatesOwn m.Block (sp + 0x950#64) .full (.headerReceived s) ∗ ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre ∗ R_drop) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx; have hlog_pts := maxLogOff_ptsTo_with_bound deps.ctx_max_log
  refine reaches_ctx_pure (φ := (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) (Entails.trans hlog_pts (by sep_cancel)) fun hlog_bnd => ?_
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hhdr_len := headerReceived_hdr_length hfpb; have hsterm' := sampleNttTerminates_headerReceived hterm hdec hinner hfpb
  have hrk_max := headerReceived_rootKey_add32_le_max hlen hdec hinner hfpb
  let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
  have hkem_ex : ∃ t, K.encaps1 s.uc.hdr rand = some t := by
    rcases hk0 : K.encaps1 s.uc.hdr rand with _ | t
    · dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1, spqrAuthApi,
        CryptoVerification.LibsignalSpqrV1.hkdfToVec, liftSpqrPanic, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Except.mapError, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic] at hst
      rw [encaps1_coinsTapePad_eq K s.uc.hdr tape, hk0] at hst; nomatch hst
    · exact ⟨t, rfl⟩
  rcases hkem_ex with ⟨⟨ct1Vec, esVec, ssVec⟩, hkem⟩
  obtain ⟨enc0, enc1, chunk, hsec_len, henc, hnc, hok⟩ := headerReceived_send_ok_of_encaps1_some (F := F) hkem
  rw [hok] at hst; simp only [Except.ok.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨hsOut, _⟩; subst hsOut
  unfold headerReceivedArmStack at hstack; simp only [Nat.max_le] at hstack
  have hsn_cz : Nat.max 48 callocStack ≤ calleeStack := Nat.max_le.mpr ⟨hstack.2.1.1, hstack.2.1.2⟩
  unfold headerReceivedArmPhys at hpa_req; unfold headerReceivedArmSlots at hsa_req
  let rb0' : MachineRegs := { rb with sp := rb0.sp }
  sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_to_05d4 F m nextPtr dqTape tape pa0 sa0 calleeStack CALLOC_ALLZEROP_ZERO_MAX callocStack rb0' rb s _
      hpl hctx hrt_ctx deps.runtime (by decide) pdeps.calloc_ok hsp_eq hsp0 hsp_cap
      (simdCalleeSaved_refl rb0' |> fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hx24 hx26 hx29 hhdr_len
      (by unfold headerReceivedStuckPhys; omega) (by unfold headerReceivedStuckSlots; omega) hstack.1 hsn_cz
      fun rb5d4 esPtr ssPtr hdrPtr hdrCap cap0 ptr0 cap1 ptr1 tail440
        hsp5 _ hx0_5 hx1_5 hx2_5 hx3_5 hx4_5 hx5_5 hx6_5 hx8_5 _ hx20_5 hx21_5 hx22_5 hx24_5 hx25_5 hx26_5 hx27_5 hx29_5
        ha0_len ha1_len ha2_len htail440 hhdr_ge hhdr_lt hhdr_ne hhdr_bnd hes_ne hes_bnd hss_ne hss_bnd => ?_)
  dsimp only [rb0'] at *; clear rb0'
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (hr_05d4_to_061c_weak F K m B hdrPtr esPtr ssPtr hdrCap (pa0 - mallocPhysCost 2080 - mallocPhysCost 32) (sa0 - mallocSlotsCost 2080 - mallocSlotsCost 32) calleeStack rb0 rb5d4 s.uc.hdr s.uc.epoch rand ct1Vec esVec ssVec _
      hpl hctx hrt_ctx hm deps hhdr_len hhdr_ne (by omega) hes_ne hes_bnd hss_ne hss_bnd hsterm' hkem
      (by omega) (by omega) hstack.1 hstack.2.2.1 hstack.2.2.2.1 hsp0 hsp_cap
      hsp5 hx0_5 hx1_5 hx2_5 hx3_5 hx4_5 hx5_5 hx6_5 hx8_5 hx20_5 hx21_5 hx22_5 hx24_5 hx25_5 hx26_5 hx27_5 hx29_5
      fun rb61c ct1TmpPtr hsp6 hx20_6 hx21_6 hx22_6 hx24_6 hx25_6 hx26_6 hx27_6 hx29_6 hct1_ne hct1_bnd => ?_)
  clear hsp5 hx0_5 hx1_5 hx2_5 hx3_5 hx4_5 hx5_5 hx6_5 hx8_5 hx20_5 hx21_5 hx22_5 hx24_5 hx25_5 hx26_5 hx27_5 hx29_5
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (hr_061c_to_067c_weak F K m B hdrPtr esPtr ssPtr ct1TmpPtr s.uc.epoch (pa0 - mallocPhysCost 2080 - mallocPhysCost 32 - mallocPhysCost 960) (sa0 - mallocSlotsCost 2080 - mallocSlotsCost 32 - mallocSlotsCost 960) calleeStack rb0 rb61c rand ssVec _
      hpl hctx hrt_ctx hm deps pdeps.arms_extra hss_bnd (by omega) (by omega)
      hstack.2.2.2.1 hstack.2.2.2.2.1 hsp0 hsp_cap hsp6 hx20_6 hx21_6 hx22_6 hx24_6 hx25_6 hx26_6 hx27_6 hx29_6
      fun rb67c infoPtr pa5 sa5 hsp7 hx20_7 hx21_7 hx22_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 hx29_7 hinfo_ne hinfo_bnd hinfo_len hpa5 hsa5 => ?_)
  clear hsp6 hx20_6 hx21_6 hx22_6 hx24_6 hx25_6 hx26_6 hx27_6 hx29_6
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
  let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
  let auth0 : Authenticator := s.uc.auth
  let auth' := auth0.update F s.uc.epoch secret
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (hr_067c_to_0694_weak F K m B hdrPtr esPtr ssPtr ct1TmpPtr infoPtr s.uc.epoch cap0 ptr0 cap1 ptr1 pa5 sa5 calleeStack rb0 rb67c auth0 secret _
      hpl hctx deps (bokTight_auth_rootKey_len_headerReceived hbok0) hsec_len hrk_max (by omega) (by omega) hstack.2.2.2.2.2.1
      hsp0 hsp_cap hsp7 hx20_7 hx21_7 hx22_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 hx29_7
      fun rb694 secCap secPtr pa6 sa6 hsp8 hx20_8 hx21_8 hx22_8 hx24_8 hx25_8 hx26_8 hx27_8 hx28_8 hx29_8 hsec_ge hsec_lt hsec_ne hsec_bnd hpa6 hsa6 => ?_)
  clear hsp7 hx20_7 hx21_7 hx22_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 hx29_7
  repeat rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  rw [show ptsTo (sp + 0x20#64) .full (leBytes64 64#64) = ptsToU64 (sp + 0x20#64) .full 64#64 from rfl,
      show ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 hdrCap)) = ptsToU64 (sp + 0x28#64) .full (BitVec.ofNat 64 hdrCap) from rfl]
  refine reaches_forget_u64 (sp + 0x950#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x958#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_; refine reaches_forget_ptsTo (sp + 0x968#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x978#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
  refine reaches_forget_u64 (sp + 0x988#64) (by sep_cancel; exact Entails.rfl) ?_; refine reaches_forget_u64 (sp + 0x990#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x998#64) (by sep_cancel; exact Entails.rfl) ?_; refine reaches_forget_u64 (sp + 0x9a0#64) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0xb38#64) 440 (by sep_cancel; exact Entails.rfl) htail440 ?_
  refine reaches_forget_ptsTo (sp + 0x1260#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (sp + 0x1261#64) 960 (by sep_cancel; exact Entails.rfl) ct1Vec.toList_length ?_
  sep_rw [Entails.of_eq (hm_b0_9a8_eq sp)]; sep_rw [Entails.of_eq (hm_b38_fd8_eq sp)]; sep_rw [Entails.of_eq (hm_1090_1d70_eq sp)]; sep_rw [Entails.of_eq (hm_1d88_1f20_eq sp)]
  sep_rw [authenticatorOwn_to_chunks m.Block (sp + 0x1060#64) auth']
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ c0p p0p c1p p1p, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c0p => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun p0p => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c1p => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun p1p => ?_
  dsimp only; rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, ha0p, ha1p, ha2p⟩ => ?_
  rw [show sp + 0x1060#64 + 16#64 = sp + 0x1070#64 by bv_omega, show sp + 0x1060#64 + 32#64 = sp + 0x1080#64 by bv_omega]
  rw [hcarve_lo_eq sp, hcarve_fe0_eq sp, hcarve_mid_eq sp, hcarve_hi_eq sp]; sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (hr_0694_to_0738_weak F K m B s.uc.epoch hdrPtr esPtr ssPtr ct1TmpPtr infoPtr secPtr secCap pa6 sa6 calleeStack _ _ _ ct1Vec.toList ssVec.toList info enc0 rb0 rb694 _
      hpl hctx hrt_ctx hm deps pdeps.arms_extra hsp0 hsp_cap hstack.2.2.2.1 hstack.2.2.2.2.2.2.1 hstack.2.2.2.2.2.2.2.2
      ha0p ha1p ha2p ct1Vec.toList_length hct1_ne hct1_bnd ssVec.toList_length hss_ne hss_bnd hinfo_len hinfo_ne hinfo_bnd henc
      (by omega) (by omega) hsp8 hx20_8 hx21_8 hx22_8 hx24_8 hx25_8 hx26_8 hx27_8 hx28_8 hx29_8
      fun rb_738 ct1KeepPtr physAfter slotsAfter hsp_738 hx21_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx29_1 hkeep_ne hkeep_bnd hpa_fin hsa_fin => ?_)
  clear hsp8 hx20_8 hx21_8 hx22_8 hx24_8 hx25_8 hx26_8 hx27_8 hx28_8 hx29_8
  have hnc_pa : B.nextChunkPhys ≤ physAfter := by omega
  have hnc_sa : B.nextChunkSlots ≤ slotsAfter := by omega
  have hwf0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0 :=
    encWF_of_encodeBytes_ok henc (by simp) (by simp)
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (hr_0738_to_07c4_weak F m B hdrPtr esPtr ct1TmpPtr ct1KeepPtr c0p p0p c1p p1p calleeStack physAfter slotsAfter s auth' enc0 enc1 chunk rb0 rb_738 _
      hpl hctx pdeps.arms_extra hsp0 hsp_cap hstack.2.2.2.2.2.2.2.1 hwf0 hnc_pa hnc_sa hnc hsp_738 hx21_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx29_1
      fun rb_7c4 paEnd saEnd hsp_7c4 hx21_c hx22_c hx24_c hx25_c hx26_c hx27_c hx28_c hx29_c hpaEnd hsaEnd => ?_)
  clear hsp_738 hx21_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx29_1
  have hpa_end : chainPhys ≤ paEnd := by omega
  have hsa_end : chainSlots ≤ saEnd := by omega
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (hr_07c4_to_0834_weak F K m B hdrPtr esPtr ct1TmpPtr ct1KeepPtr secPtr hdrCap secCap paEnd saEnd calleeStack s ct1Vec.toList esVec.toList auth' enc1 rb0 rb_7c4 _
      hpl hctx hrt_ctx hm deps hsp0 hsp_cap hstack.2.2.2.2.2.2.2.2
      hhdr_len hhdr_ge hhdr_lt hhdr_ne hhdr_bnd esVec.toList_length hes_ne hes_bnd ct1Vec.toList_length hct1_ne hct1_bnd hkeep_ne hkeep_bnd
      hsp_7c4 hx21_c hx22_c hx24_c hx25_c hx26_c hx27_c hx28_c hx29_c
      fun rb_834 bs_sb H_sb hsp_834 hx20_2 hx22_2 hx26_2 hx28_2 hx29_2 hlen_sb => ?_)
  clear hsp_7c4 hx21_c hx22_c hx24_c hx25_c hx26_c hx27_c hx28_c hx29_c
  repeat rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
    { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := esVec.toList, ct1 := ct1Vec.toList }, sending_ct1 := enc1, receiving_ek := s.receiving_ek }
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (hr_0834_to_0c00_weak F K m B chainPhys chainSlots paEnd saEnd secCap calleeStack secPtr _ rb0 rb_834 stPb s' chunk secret bs_sb abortPre _
      hpl hctx deps hsp0 hsp_cap hpa_end hsa_end hsp_834 hx20_2 hx22_2 hx26_2 hx28_2 hx29_2
      hlen_sb hsec_len hsec_ge hsec_lt hsec_ne hsec_bnd hk)

end LibsignalBinary.Proofs.Cli.SpqrSend1b2
