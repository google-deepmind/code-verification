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
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendRawVec
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple
import LibsignalBinary.Proofs.Cli.SpqrSendPanic
import LibsignalBinary.Proofs.Cli.SpqrSend1

/-!
# `States::KeysUnsampled` Forwarding to `WeakChainAt0c00` (`Cli.SpqrSend1k`)

Forwards `States::KeysUnsampled` (`0x0178..0x0bfc`) to `WeakChainAt0c00` (`optKey = none`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.SpqrSend1k

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved StackBelow emp regsOwn ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit Reaches pers_dup sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Authenticator Chunk PolyEncoder V1State PqRatchetState States spqrPolyApi spqrAuthApi spqrDecodeState spqrHkdfWith)
open LibsignalBinary.Generated.Cli (libsignal_cli_ratchet_cst16_off20Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn PolyEncoderOwn OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own UnchunkedKeysUnsampledOwn StatesOwn SpqrSendSampleNttTerminates polyEncoderTag64Own_entails_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (NextChunkExtraPre NextChunkExtraPost CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (sampleNttTerminates_keysUnsampled encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (PolyEncoderEncodeResTag64Own CliSpqrSendArmsExtraDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_cst16_off20 ctx_memcpy_ok ctx_coins_fill_drop_ok ctx_dealloc_no_refund_ok coinsFillDropSpec_frameX16 coinsFillDropSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_forget_ptsTo reaches_materialize_pull reaches_reloc_unpack roData_ptsTo_with_bounds maxLogOff_ptsTo_with_bound leBytes128_word128_exact ptsToU64_pair_eq_ptsTo16 chunkOwn_to_parts AuthHdrChunks AuthHeapOwn authenticatorOwn_to_chunks authenticatorOwn_half_split authenticatorOwn_half_rejoin)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (RustVecU8CapOwn rustVecU8Own_eq_exists_cap ratchetDoReserveGrowSpec_frameX16 ratchetDoReserveGrowSpec_frameX30 ratchet_do_reserve_grow_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple (arm_forget arm_merge arm_absorb)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys keysUnsampledArmSlots keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (keysUnsampled_send_ok_of_lt)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps reaches_false_drop reaches_false_elim WeakChainAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSend1 (pack_weak0c00)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 coinsFillDropSpec_frameX16 coinsFillDropSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 ratchetDoReserveGrowSpec_frameX16 ratchetDoReserveGrowSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx Mlkem768FromSeedTerminates SpqrSendSampleNttTerminates spqrHkdfWith mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
set_option maxRecDepth 100000

private theorem kp_split_parts_ex (K : MlKem) (seed : List.Vector (BitVec 8) 64) :
    ∃ kpLo kpHi : List (BitVec 8), kpLo.length = 1152 ∧ kpHi.length = 32 ∧ ∀ (p : BitVec 64),
      ptsTo p .full (K.keyPair seed).toList = (ptsTo p .full kpLo ∗ ptsTo (p + 0x480#64) .full (K.fromSeed seed).2.1.toList ∗ ptsTo (p + 0x900#64) .full (K.fromSeed seed).1.toList ∗ ptsTo (p + 0x940#64) .full kpHi) := by
  let kp := (K.keyPair seed).toList; have hkp : kp.length = 2400 := (K.keyPair seed).2; refine ⟨kp.take 1152, kp.drop 2368, by simp [hkp], by simp [hkp], fun p => ?_⟩
  have hek := MlKem.fromSeed_ek K seed; have hhdr := MlKem.fromSeed_hdr K seed
  have hcat_kp : kp = kp.take 1152 ++ ((K.fromSeed seed).2.1.toList ++ ((K.fromSeed seed).1.toList ++ kp.drop 2368)) := by
    have c1 := (List.take_append_drop 1152 kp).symm; have c2 := (List.take_append_drop 1152 (kp.drop 1152)).symm; have c3 := (List.take_append_drop 64 (kp.drop 2304)).symm
    rw [List.drop_drop] at c2 c3; rw [← hek] at c2; rw [← hhdr] at c3; exact c1.trans (congrArg (kp.take 1152 ++ ·) (c2.trans (congrArg (_ ++ ·) c3)))
  conv => lhs; change ptsTo p .full kp; rw [hcat_kp]
  have l0 : (kp.take 1152).length = 1152 := by simp [hkp]
  have l1 : (K.fromSeed seed).2.1.toList.length = 1152 := (K.fromSeed seed).2.1.2
  have lh : (K.fromSeed seed).1.toList.length = 64 := (K.fromSeed seed).1.2
  rw [ptsTo_append (by simp [l0, l1, lh, hkp]), l0, ptsTo_append (by simp [l1, lh, hkp]), l1, ptsTo_append (by simp [lh, hkp]), lh]; simp only [BitVec.add_assoc]; rfl

private theorem leBytes128_pair_32 {xs : List (BitVec 8)} (h : xs.length = 32) : leBytes128 (word128OfBytesLE xs 0) ++ leBytes128 (word128OfBytesLE xs 16) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, show (xs.drop 16).take 16 = xs.drop 16 by simp [h], List.take_append_drop]

private theorem extract_lo64 (hi lo : BitVec 64) : (hi ++ lo).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt; rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hlt]

theorem spqrByteVecOwn_unpack_pos (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) (hn : n ≠ 0) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢ ∃ₛ (cap : Nat) (bufPtr : BitVec 64), ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ n ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗ ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗ ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 n) (cap - n) ∗ block bufPtr cap := by
  subst hlen; change RustVecU8Own block hdrPtr .full bs ⊢ _; rw [rustVecU8Own_eq_exists_cap]; dsimp only [RustVecU8CapOwn]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr; apply pure_sepConj_elim_left; rintro ⟨hhdr, hle, hlt, hne, hbnd⟩
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr); exact pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl

private theorem ptsTo64_split_4x16 {xs : List (BitVec 8)} (h : xs.length = 64) :
    ∃ x0 x1 x2 x3 : List (BitVec 8), x0.length = 16 ∧ x1.length = 16 ∧ x2.length = 16 ∧ x3.length = 16 ∧ ∀ p : BitVec 64, ptsTo p .full xs = (ptsTo p .full x0 ∗ ptsTo (p + 16#64) .full x1 ∗ ptsTo (p + 32#64) .full x2 ∗ ptsTo (p + 48#64) .full x3) := by
  refine ⟨xs.take 16, (xs.drop 16).take 16, (xs.drop 32).take 16, xs.drop 48, by simp [h], by simp [h], by simp [h], by simp [h], fun p => ?_⟩
  have c1 := (List.take_append_drop 16 xs).symm; have c2 := (List.take_append_drop 16 (xs.drop 16)).symm; have c3 := (List.take_append_drop 16 (xs.drop 32)).symm; rw [List.drop_drop] at c2 c3
  conv => lhs; rw [c1.trans (congrArg (_ ++ ·) (c2.trans (congrArg (_ ++ ·) c3)))]
  rw [ptsTo_append (by simp [h]), show (xs.take 16).length = 16 by simp [h], ptsTo_append (by simp [h]), show ((xs.drop 16).take 16).length = 16 by simp [h], ptsTo_append (by simp [h]), show ((xs.drop 32).take 16).length = 16 by simp [h]]; simp only [BitVec.add_assoc]; rfl

set_option maxHeartbeats 350000 in
private theorem step_ku_tag64_0a34 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0) (enc0 : PolyEncoder) (rb : MachineRegs) (hsp : rb.sp = sp)
    (hk : ∀ rb' : MachineRegs, rb'.sp = sp → CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a40#64) (ctx ∗ regsOwn rb' ∗ PolyEncoderOwn block (sp + 0x1be0#64) .full enc0 ∗ R) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a34#64) (ctx ∗ regsOwn rb ∗ PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 ∗ R) (fun _ => ⌜False⌝) := by
  have hcode := ctx_send_code hctx; have hrb : rb = { rb with sp := sp } := by cases rb; subst hsp; rfl
  rw [hrb]; have hent := polyEncoderTag64Own_entails_polyEncoderOwn block (sp + 0x1be0#64) .full enc0; unfold PolyEncoderTag64Own at hent ⊢
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]; refine Reaches.exists_left fun pad1 => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 0x1be0#64).toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗ _) (Reaches.pure_left fun ⟨hbnd, hpad1⟩ => ?_)
  cases hs : enc0.s with
  | points pts =>
    dsimp only; refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜pts.length = 16⌝ ∗ _) (Reaches.pure_left fun h16 => ?_); sym_steps to 0x0a40; sym_bind_regs rb'; refine Reaches.mono_pre ?_ (hk rb' rfl (by dsimp [rb']; constructor <;> simp [hsp]))
    have hp : (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗ ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗ ptsToU64 (sp + 0x1be0#64) .full 0#64 ∗ LibsignalBinary.Proofs.Cli.SpqrSendDefs.PointSliceOwn block (sp + 0x1be0#64 + 8#64) .full pts) ⊢ PolyEncoderOwn block (sp + 0x1be0#64) .full enc0 := by
      refine Entails.trans ?_ hent; rw [hs]; dsimp only; refine Entails.trans ?_ (sepExists_intro _ pad1); exact pure_sepConj_intro_left ⟨hbnd, hpad1⟩ (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left h16 Entails.rfl))))
    dsimp only [ptsToU64] at hp ⊢; sep_rw [hp]; sep_perm
  | polys polys =>
    dsimp only; refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜polys.length = 16⌝ ∗ _) (Reaches.pure_left fun h16 => ?_); sym_steps to 0x0a40; sym_bind_regs rb'; refine Reaches.mono_pre ?_ (hk rb' rfl (by dsimp [rb']; constructor <;> simp [hsp]))
    have hp : (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗ ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗ ptsToU64 (sp + 0x1be0#64) .full 1#64 ∗ LibsignalBinary.Proofs.Cli.SpqrSendDefs.PolySliceOwn block (sp + 0x1be0#64 + 8#64) .full polys) ⊢ PolyEncoderOwn block (sp + 0x1be0#64) .full enc0 := by
      refine Entails.trans ?_ hent; rw [hs]; dsimp only; refine Entails.trans ?_ (sepExists_intro _ pad1); exact pure_sepConj_intro_left ⟨hbnd, hpad1⟩ (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left h16 Entails.rfl))))
    dsimp only [ptsToU64] at hp ⊢; sep_rw [hp]; sep_perm

set_option maxHeartbeats 400000 in
private theorem ku_0178_to_0294_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (epoch nextPtr : BitVec 64) (dqTape : Dfrac) (a0 a1 a2 tape : List (BitVec 8)) (pa0 sa0 calleeStack : Nat)
    (rb0 rb : MachineRegs) (R_frame : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B) (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_80 : 80 ≤ calleeStack) (hsn_fs : B.mlkemFromSeedStack ≤ calleeStack) (hsn_al : m.mallocStackNeed ≤ calleeStack)
    (hpa_req : mallocPhysCost 64 + mallocPhysCost 1152 + mallocPhysCost 2400 ≤ pa0) (hsa_req : mallocSlotsCost 64 + mallocSlotsCost 1152 + mallocSlotsCost 2400 ≤ sa0)
    (ha0_len : a0.length = 16) (ha1_len : a1.length = 16) (ha2_len : a2.length = 16) (hsterm : Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb294 : MachineRegs) (hdrPtr ekPtr dkPtr : BitVec 64) (R_drop1 : SepProp),
      let sp := rb0.sp - 0x1f80#64; let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
      rb294.sp = sp → rb294.x20 = hdrPtr → rb294.x21 = ekPtr → rb294.x22 = epoch → rb294.x23 = dkPtr → rb294.x24 = sp + 0x950#64 → rb294.x25 = 0x960#64 → rb294.x26 = sp + 0x1260#64 → rb294.x27 = sp + 0x1260#64 → rb294.x28 = sp + 0x1060#64 → rb294.x29 = rb0.sp - 0x60#64 → hdrPtr ≠ 0#64 → hdrPtr.toNat + 64 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0294#64) (ctx ∗ regsOwn rb294 ∗ StackBelow sp calleeStack ∗ ptsTo (sp + 0x958#64) .full a0 ∗ ptsTo (sp + 0x968#64) .full a1 ∗ ptsTo (sp + 0x978#64) .full a2 ∗ ptsToU64 (sp + 0x988#64) .full epoch ∗ ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗ ptsTo (sp + 0xfd8#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1058#64) (0x1260 - 0x1058) ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗ ptsToUninit (sp + 0x1bc0#64) 32 ∗ ptsTo (sp + 0x1be0#64) .full a0 ∗ ptsTo (sp + 0x1bf0#64) .full a1 ∗ ptsTo (sp + 0x1c00#64) .full a2 ∗ ptsTo (sp + 0x1c10#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1c18#64) (0x1f20 - 0x1c18) ∗ ptsTo hdrPtr .full (K.fromSeed seed).1.toList ∗ m.Block hdrPtr 64 ∗ m.Heap (pa0 - mallocPhysCost 64 - mallocPhysCost 1152 - mallocPhysCost 2400) (sa0 - mallocSlotsCost 64 - mallocSlotsCost 1152 - mallocSlotsCost 2400) ∗ R_drop1 ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0178#64) (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsTo (sp + 0x958#64) .full a0 ∗ ptsTo (sp + 0x968#64) .full a1 ∗ ptsTo (sp + 0x978#64) .full a2 ∗ ptsToU64 (sp + 0x988#64) .full epoch ∗ ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx; have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  have hcarve_cf0 : ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) = (ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗ ptsToUninit (sp + 0xfd8#64) 8 ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 64 ∗ ptsToUninit (sp + 0x10a0#64) (0x1260 - 0x10a0) ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗ ptsToUninit (sp + 0x1bc0#64) 32 ∗ ptsToUninit (sp + 0x1be0#64) 56 ∗ ptsToUninit (sp + 0x1c18#64) (0x1d70 - 0x1c18) ∗ ptsToUninit (sp + 0x1d70#64) 64 ∗ ptsToUninit (sp + 0x1db0#64) (0x1f20 - 0x1db0)) := by (conv => lhs; rw [show (0x1f20 - 0xcf0 : Nat) = (0xfd8 - 0xcf0) + (8 + (16 + (0x68 + (8 + (64 + ((0x1260 - 0x10a0) + (2400 + (32 + (56 + ((0x1d70 - 0x1c18) + (64 + (0x1f20 - 0x1db0)))))))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hcarve_cf0]
  refine reaches_materialize_pull (sp + 0xfd8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1be0#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1be0#64) (m := 16) (n := 40) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1bf0#64) 16 (by rw [show sp + 0x1be0#64 + 16#64 = sp + 0x1bf0#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1bf0#64) (m := 16) (n := 24) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1c00#64) 16 (by rw [show sp + 0x1bf0#64 + 16#64 = sp + 0x1c00#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1c00#64) (m := 16) (n := 8) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1c10#64) 8 (by rw [show sp + 0x1c00#64 + 16#64 = sp + 0x1c10#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1d70#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1d70#64) (m := 16) (n := 48) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1d80#64) 16 (by rw [show sp + 0x1d70#64 + 16#64 = sp + 0x1d80#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1d80#64) (m := 16) (n := 32) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1d90#64) 16 (by rw [show sp + 0x1d80#64 + 16#64 = sp + 0x1d90#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1d90#64) (m := 16) (n := 16) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1da0#64) 16 (by rw [show sp + 0x1d90#64 + 16#64 = sp + 0x1da0#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1060#64) 16 (by rw [ptsToUninit_add (addr := sp + 0x1060#64) (m := 16) (n := 48) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1070#64) 16 (by rw [show sp + 0x1060#64 + 16#64 = sp + 0x1070#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1070#64) (m := 16) (n := 32) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1080#64) 16 (by rw [show sp + 0x1070#64 + 16#64 = sp + 0x1080#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_add (addr := sp + 0x1080#64) (m := 16) (n := 16) (by decide)]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1090#64) 16 (by rw [show sp + 0x1080#64 + 16#64 = sp + 0x1090#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel; exact Entails.rfl) fun _ _ => ?_
  have hven_cf := hpl.no_veneers spqrSendCoinsAtom.id 0x01bc; have hven_fs := hpl.no_veneers spqrSendCoinsAtom.id 0x01f0; have hven_pk1 := hpl.no_veneers spqrSendCoinsAtom.id 0x01fc
  have hven_na1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0204; have hven_al1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0210; have hven_pk2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0234
  have hven_na2 := hpl.no_veneers spqrSendCoinsAtom.id 0x023c; have hven_al2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0248; have hven_mc2 := hpl.no_veneers spqrSendCoinsAtom.id 0x025c
  have hven_na3 := hpl.no_veneers spqrSendCoinsAtom.id 0x0260; have hven_al3 := hpl.no_veneers spqrSendCoinsAtom.id 0x026c; have hven_mc3 := hpl.no_veneers spqrSendCoinsAtom.id 0x0290
  have hrb_in : rb = { rb with sp := sp, x24 := sp + 0x950#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in; sym_steps; let z16 := leBytes128 0#128
  have hz64_join : (ptsTo (sp + 0x1d70#64) .full z16 ∗ ptsTo (sp + 0x1d80#64) .full z16 ∗ ptsTo (sp + 0x1d90#64) .full z16 ∗ ptsTo (sp + 0x1da0#64) .full z16) = ptsTo (sp + 0x1d70#64) .full (List.replicate 64 0#8) := by
    have hz_len : z16.length = 16 := Carbon.Pure.leBytes128_length 0#128
    have hz2_len : (z16 ++ z16).length = 32 := by rw [List.length_append, hz_len]
    have hz3_len : (z16 ++ z16 ++ z16).length = 48 := by rw [List.length_append, hz2_len, hz_len]
    rw [show List.replicate 64 (0#8 : BitVec 8) = z16 ++ z16 ++ z16 ++ z16 by decide, ptsTo_append (by rw [hz3_len, hz_len]; decide), hz3_len, ptsTo_append (by rw [hz2_len, hz_len]; decide), hz2_len, ptsTo_append (by rw [hz_len]; decide), hz_len]; simp only [BitVec.add_assoc, sepConj_assoc]; rfl
  sep_rw [Entails.of_eq hz64_join]; sym_call (ctx_coins_fill_drop_ok (onExit := onExit) dqTape (sp + 0x1d70#64) nextPtr (List.replicate 64 0#8) tape hpl hctx)
  obtain ⟨s0, s1, s2, s3, hls0, hls1, hls2, hls3, hseed_sp⟩ := ptsTo64_split_4x16 seed.toList_length
  have hs1d70 := hseed_sp (sp + 0x1d70#64); simp only [BitVec.add_assoc] at hs1d70; have hs1060 := (hseed_sp (sp + 0x1060#64)).symm; simp only [BitVec.add_assoc] at hs1060
  sep_rw [Entails.of_eq (show ptsTo (sp + 0x1d70#64) .full (coinsDraw tape 64).1 = _ from hs1d70)]; sym_steps to 0x01f0
  rw [leBytes128_word128_exact hls0, leBytes128_word128_exact hls1, leBytes128_word128_exact hls2, leBytes128_word128_exact hls3]
  sep_rw [Entails.of_eq hs1060]; sym_call (deps.mlkem_from_seed_ok (sp + 0x1060#64) (sp + 0x1260#64) .full seed)
  refine reaches_forget_ptsTo (sp + 0x1060#64) 64 (by sep_cancel; exact Entails.rfl) seed.toList_length ?_; refine reaches_forget_ptsTo (sp + 0x1d70#64) 16 (by sep_cancel; exact Entails.rfl) hls0 ?_; refine reaches_forget_ptsTo (sp + 0x1d80#64) 16 (by sep_cancel; exact Entails.rfl) hls1 ?_; refine reaches_forget_ptsTo (sp + 0x1d90#64) 16 (by sep_cancel; exact Entails.rfl) hls2 ?_; refine reaches_forget_ptsTo (sp + 0x1da0#64) 16 (by sep_cancel; exact Entails.rfl) hls3 ?_
  rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  have hm_1058 : (ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 64 ∗ ptsToUninit (sp + 0x10a0#64) (0x1260 - 0x10a0)) = ptsToUninit (sp + 0x1058#64) (0x1260 - 0x1058) := by symm; (conv => lhs; rw [show (0x1260 - 0x1058 : Nat) = 8 + (64 + (0x1260 - 0x10a0)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1c18 : (ptsToUninit (sp + 0x1c18#64) (0x1d70 - 0x1c18) ∗ ptsToUninit (sp + 0x1d70#64) 16 ∗ ptsToUninit (sp + 0x1d80#64) 16 ∗ ptsToUninit (sp + 0x1d90#64) 16 ∗ ptsToUninit (sp + 0x1da0#64) 16 ∗ ptsToUninit (sp + 0x1db0#64) (0x1f20 - 0x1db0)) = ptsToUninit (sp + 0x1c18#64) (0x1f20 - 0x1c18) := by symm; (conv => lhs; rw [show (0x1f20 - 0x1c18 : Nat) = (0x1d70 - 0x1c18) + (16 + (16 + (16 + (16 + (0x1f20 - 0x1db0))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_1058, Entails.of_eq hm_1c18]; obtain ⟨kpLo, kpHi, _, _, hkp_parts⟩ := kp_split_parts_ex K seed
  have hkp_split := hkp_parts (sp + 0x1260#64); simp only [BitVec.add_assoc] at hkp_split; sep_rw [Entails.of_eq hkp_split]
  sym_steps; sym_call extra.mlkem_pk1_ok; sym_bind_regs rb_pk1
  refine Reaches.mono_pre (by dsimp only [rb_pk1]; sep_frame; try exact Entails.rfl : _ ⊢ ⌜rb_pk1.x0 = sp + 0x1b60#64⌝ ∗ _) (Reaches.pure_left fun hpk1 => ?_)
  dsimp only [rb_pk1] at hpk1; clear rb_pk1; rw [hpk1]; sym_steps; have hcall_na := deps.runtime.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  sym_call hcall_na; sym_steps; sym_call (deps.runtime.rust_alloc_ok m pa0 sa0 hrt_ctx hm); sym_branch hcbz_hdr
  · simp only [beq_iff_eq] at hcbz_hdr; simp only [hcbz_hdr, ne_eq, not_true_eq_false, false_and]; exact reaches_false_elim
  · sym_bind_regs rb_al1; generalize hhdr_ptr : rb_al1.x0 = hdrPtr; dsimp only [rb_al1] at hhdr_ptr ⊢; clear rb_al1; rw [hhdr_ptr]
    refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜hdrPtr ≠ 0#64 ∧ hdrPtr.toNat % 16 = 0 ∧ hdrPtr.toNat + 64 ≤ USER_VA_LIMIT ∧ hdrPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨hhdr_ne, _, _, hhdr_bnd⟩ => ?_)
    refine reaches_materialize_pull hdrPtr 32 (by sep_rw [Entails.of_eq (ptsToUninit_add (addr := hdrPtr) (m := 32) (n := 32) (by decide))]; sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (hdrPtr + 32#64) 32 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    have hhdr_len : (K.fromSeed seed).1.toList.length = 64 := (K.fromSeed seed).1.2
    let lhLo := (K.fromSeed seed).1.toList.take 32; let lhHi := (K.fromSeed seed).1.toList.drop 32; have hhdr_eq : (K.fromSeed seed).1.toList = lhLo ++ lhHi := (List.take_append_drop 32 _).symm
    have hlhLo : lhLo.length = 32 := by simp [lhLo, hhdr_len]
    have hlhHi : lhHi.length = 32 := by simp [lhHi, hhdr_len]
    have hhdr_src : ptsTo (sp + 0x1b60#64) .full (K.fromSeed seed).1.toList = (ptsTo (sp + 0x1b60#64) .full lhLo ∗ ptsTo (sp + 0x1b80#64) .full lhHi) := by rw [hhdr_eq, ptsTo_append (by rw [hlhLo, hlhHi]; dsimp [sp]; bv_omega), hlhLo, BitVec.add_assoc]; rfl
    have hhdr_dst : ptsTo hdrPtr .full (K.fromSeed seed).1.toList = (ptsTo hdrPtr .full lhLo ∗ ptsTo (hdrPtr + 32#64) .full lhHi) := by rw [hhdr_eq, ptsTo_append (by rw [hlhLo, hlhHi]; omega), hlhLo]
    sep_rw [Entails.of_eq hhdr_src]; sym_steps; rw [leBytes128_pair_32 hlhLo, leBytes128_pair_32 hlhHi]; sep_rw [Entails.of_eq hhdr_src.symm, Entails.of_eq hhdr_dst.symm]
    sym_call extra.mlkem_pk2_ok; sym_bind_regs rb_pk2
    refine Reaches.mono_pre (by dsimp only [rb_pk2]; sep_frame; try exact Entails.rfl : _ ⊢ ⌜rb_pk2.x0 = sp + 0x16e0#64⌝ ∗ _) (Reaches.pure_left fun hpk2 => ?_)
    dsimp only [rb_pk2] at hpk2; clear rb_pk2; rw [hpk2]; sym_steps; sym_call hcall_na; sym_steps
    let pa1 := pa0 - mallocPhysCost 64; let sa1 := sa0 - mallocSlotsCost 64
    sym_call (deps.runtime.rust_alloc_ok m pa1 sa1 hrt_ctx hm); sym_branch hcbz_ek
    · simp only [beq_iff_eq] at hcbz_ek; simp only [hcbz_ek, ne_eq, not_true_eq_false, false_and]; exact reaches_false_elim
    · sym_bind_regs rb_al2; generalize hek_ptr : rb_al2.x0 = ekPtr; dsimp only [rb_al2] at hek_ptr ⊢; clear rb_al2; rw [hek_ptr]
      refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜ekPtr ≠ 0#64 ∧ ekPtr.toNat % 16 = 0 ∧ ekPtr.toNat + 1152 ≤ USER_VA_LIMIT ∧ ekPtr.toNat + 1152 ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨_, _, _, hek_bnd⟩ => ?_)
      sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full (K.fromSeed seed).2.1.toList hpl hctx); sym_call hcall_na; sym_steps
      let pa2 := pa1 - mallocPhysCost 1152; let sa2 := sa1 - mallocSlotsCost 1152
      sym_call (deps.runtime.rust_alloc_ok m pa2 sa2 hrt_ctx hm); sym_branch hcbz_dk
      · simp only [beq_iff_eq] at hcbz_dk; simp only [hcbz_dk, ne_eq, not_true_eq_false, false_and]; exact reaches_false_elim
      · sym_bind_regs rb_al3; generalize hdk_ptr : rb_al3.x0 = dkPtr; dsimp only [rb_al3] at hdk_ptr ⊢; clear rb_al3; rw [hdk_ptr]
        refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜dkPtr ≠ 0#64 ∧ dkPtr.toNat % 16 = 0 ∧ dkPtr.toNat + 2400 ≤ USER_VA_LIMIT ∧ dkPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨_, _, _, hdk_bnd⟩ => ?_)
        sep_rw [Entails.of_eq hkp_split.symm]; rw [← MlKem.fromSeed_dk K seed]; sym_steps
        sym_call (ctx_memcpy_ok (onExit := onExit) .full (K.fromSeed seed).2.2.toList hpl hctx)
        refine reaches_forget_ptsTo (sp + 0x1260#64) 2400 (by sep_cancel; exact Entails.rfl) (K.fromSeed seed).2.2.toList_length ?_; sym_bind_regs rb294
        exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (hk rb294 hdrPtr ekPtr dkPtr _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hhdr_ne hhdr_bnd)

set_option maxHeartbeats 400000 in
private theorem ku_0294_to_2e6c_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (epoch hdrPtr ekPtr dkPtr : BitVec 64) (auth : Authenticator) (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (a0 a1 a2 hdr mac : List (BitVec 8)) (pa3 sa3 calleeStack : Nat) (rb0 rb294 : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsn_mh : B.authMacHdrStack ≤ calleeStack)
    (hch : AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length = (a0, a1, a2))
    (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64) (hhdr_len : hdr.length = 64) (hmac : auth.macHdr F epoch hdr = .ok mac) (hmac_len : mac.length = 32)
    (hpa_req : B.authMacHdrPhys ≤ pa3) (hsa_req : B.authMacHdrSlots ≤ sa3)
    (hsp_294 : rb294.sp = rb0.sp - 0x1f80#64) (hx20 : rb294.x20 = hdrPtr) (hx21 : rb294.x21 = ekPtr) (hx22 : rb294.x22 = epoch) (hx23 : rb294.x23 = dkPtr) (hx24 : rb294.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb294.x25 = 0x960#64) (hx26 : rb294.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27 : rb294.x27 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb294.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb294.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb2e6c : MachineRegs) (pa4 sa4 macCap : Nat) (macPtr : BitVec 64),
      let sp := rb0.sp - 0x1f80#64
      rb2e6c.sp = sp → rb2e6c.x20 = BitVec.ofNat 64 macCap → rb2e6c.x21 = macPtr → rb2e6c.x22 = epoch → rb2e6c.x24 = 64#64 → rb2e6c.x25 = 32#64 → rb2e6c.x26 = sp + 0x1260#64 → rb2e6c.x28 = sp + 0x1060#64 → rb2e6c.x29 = rb0.sp - 0x60#64 →
      32 ≤ macCap → macCap < 2 ^ 63 → macPtr ≠ 0#64 → macPtr.toNat + macCap ≤ 2 ^ 64 → pa3 - B.authMacHdrPhys ≤ pa4 → sa3 - B.authMacHdrSlots ≤ sa4 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x2e6c#64) (ctx ∗ regsOwn rb2e6c ∗ StackBelow sp calleeStack ∗ ptsToUninit (sp + 0x958#64) 56 ∗ ptsToUninit (sp + 0xcf0#64) (0xff0 - 0xcf0) ∗ ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗ ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗ ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗ ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗ ptsTo (sp + 0x1050#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1058#64) (0x1bc0 - 0x1058) ∗ ptsToU64 (sp + 0x1bc0#64) .full 64#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full hdrPtr ∗ ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗ ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) (0x1f20 - 0x1d70) ∗ ptsTo hdrPtr .full hdr ∗ ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32) ∗ m.Block macPtr macCap ∗ m.Heap pa4 sa4 ∗ AuthHeapOwn m.Block auth cap0 ptr0 cap1 ptr1 ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0294#64) (ctx ∗ regsOwn rb294 ∗ StackBelow sp calleeStack ∗ ptsTo (sp + 0x958#64) .full a0 ∗ ptsTo (sp + 0x968#64) .full a1 ∗ ptsTo (sp + 0x978#64) .full a2 ∗ ptsToU64 (sp + 0x988#64) .full epoch ∗ ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗ ptsTo (sp + 0xfd8#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 0x68 ∗ ptsToUninit (sp + 0x1058#64) (0x1260 - 0x1058) ∗ ptsToUninit (sp + 0x1260#64) 2400 ∗ ptsToUninit (sp + 0x1bc0#64) 32 ∗ ptsTo (sp + 0x1be0#64) .full a0 ∗ ptsTo (sp + 0x1bf0#64) .full a1 ∗ ptsTo (sp + 0x1c00#64) .full a2 ∗ ptsTo (sp + 0x1c10#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1c18#64) (0x1f20 - 0x1c18) ∗ AuthHeapOwn m.Block auth cap0 ptr0 cap1 ptr1 ∗ ptsTo hdrPtr .full hdr ∗ m.Heap pa3 sa3 ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx; have _hro_cst16 := roData_ptsTo_with_bounds (ctx_cst16_off20 hctx)
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_mh := hpl.no_veneers spqrSendCoinsAtom.id 0x02b0
  have ha0_len : a0.length = 16 := by have := congrArg Prod.fst hch; subst this; simp [AuthHdrChunks]
  have ha1_len : a1.length = 16 := by have := congrArg (fun x => x.2.1) hch; subst this; simp [AuthHdrChunks]
  have ha2_len : a2.length = 16 := by have := congrArg (fun x => x.2.2) hch; subst this; simp [AuthHdrChunks]
  have hrb294 : rb294 = { rb294 with sp := sp, x20 := hdrPtr, x21 := ekPtr, x22 := epoch, x23 := dkPtr, x24 := sp + 0x950#64, x25 := 0x960#64, x26 := sp + 0x1260#64, x27 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by cases rb294; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb294]; clear hrb294
  have hc_1260 : ptsToUninit (sp + 0x1260#64) 2400 = (ptsToUninit (sp + 0x1260#64) 16 ∗ ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) 8 ∗ ptsToUninit (sp + 0x1298#64) 8 ∗ ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 8 ∗ ptsToUninit (sp + 0x12b8#64) 8 ∗ ptsToUninit (sp + 0x12c0#64) 8 ∗ ptsToUninit (sp + 0x12c8#64) 8 ∗ ptsToUninit (sp + 0x12d0#64) 8 ∗ ptsToUninit (sp + 0x12d8#64) 8 ∗ ptsToUninit (sp + 0x12e0#64) 24 ∗ ptsToUninit (sp + 0x12f8#64) (0x960 - 0x98)) := by (conv => lhs; rw [show (2400 : Nat) = 16 + (16 + (16 + (8 + (8 + (16 + (8 + (8 + (8 + (8 + (8 + (8 + (24 + (0x960 - 0x98))))))))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_ff0 : ptsToUninit (sp + 0xff0#64) 0x68 = (ptsToUninit (sp + 0xff0#64) 16 ∗ ptsToUninit (sp + 0x1000#64) 16 ∗ ptsToUninit (sp + 0x1010#64) 16 ∗ ptsToUninit (sp + 0x1020#64) 16 ∗ ptsToUninit (sp + 0x1030#64) 16 ∗ ptsToUninit (sp + 0x1040#64) 16 ∗ ptsToUninit (sp + 0x1050#64) 8) := by (conv => lhs; rw [show (0x68 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + 8))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1bc0 : ptsToUninit (sp + 0x1bc0#64) 32 = (ptsToUninit (sp + 0x1bc0#64) 16 ∗ ptsToUninit (sp + 0x1bd0#64) 8 ∗ ptsToUninit (sp + 0x1bd8#64) 8) := by (conv => lhs; rw [show (32 : Nat) = 16 + (8 + 8) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hc_1260, hc_ff0, hc_1bc0]
  have hauth_sp := authenticatorOwn_half_split m.Block (sp + 0x1be0#64) auth cap0 ptr0 cap1 ptr1 (by dsimp [sp]; bv_omega); rw [hch] at hauth_sp; dsimp only at hauth_sp
  rw [show sp + 0x1be0#64 + 16#64 = sp + 0x1bf0#64 by bv_omega, show sp + 0x1be0#64 + 32#64 = sp + 0x1c00#64 by bv_omega] at hauth_sp; sep_rw [hauth_sp]; sym_steps
  have _hmh_req : 41 + hdr.length ≤ MAX_MALLOC_REQ := by rw [hhdr_len]; decide
  have _hmh_len : BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = BitVec.ofNat 64 hdr.length := by rw [hhdr_len]; rfl
  sym_call (deps.auth_mac_hdr_ok (sp + 0x1be0#64) hdrPtr (sp + 0x12e0#64) (.own Qp.full.div2) .full auth epoch hdr mac pa3 sa3 hhdr_len)
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun pa4 => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun sa4 => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜pa3 - B.authMacHdrPhys ≤ pa4 ∧ sa3 - B.authMacHdrSlots ≤ sa4⌝ ∗ _) (Reaches.pure_left fun ⟨hpa4, hsa4⟩ => ?_)
  have hauth_rj := authenticatorOwn_half_rejoin m.Block (sp + 0x1be0#64) auth cap0 ptr0 cap1 ptr1; rw [hch] at hauth_rj; dsimp only at hauth_rj
  rw [show sp + 0x1be0#64 + 16#64 = sp + 0x1bf0#64 by bv_omega, show sp + 0x1be0#64 + 32#64 = sp + 0x1c00#64 by bv_omega] at hauth_rj; sep_rw [hauth_rj]
  refine reaches_forget_ptsTo (sp + 0x1be0#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_; refine reaches_forget_ptsTo (sp + 0x1bf0#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_; refine reaches_forget_ptsTo (sp + 0x1c00#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_; refine reaches_forget_ptsTo (sp + 0x1c10#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  sep_rw [spqrByteVecOwn_unpack_pos m.Block (sp + 0x12e0#64) hmac_len (by decide)]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun macCap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun macPtr => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 0x12e0#64).toNat + 24 ≤ 2 ^ 64 ∧ 32 ≤ macCap ∧ macCap < 2 ^ 63 ∧ macPtr ≠ 0#64 ∧ macPtr.toNat + macCap ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨_, hmac_cap_ge, hmac_cap_lt, hmac_ne, hmac_bnd⟩ => ?_)
  rw [show sp + 0x12e0#64 + 8#64 = sp + 0x12e8#64 by bv_omega, show sp + 0x12e0#64 + 16#64 = sp + 0x12f0#64 by bv_omega, show BitVec.ofNat 64 32 = 32#64 from rfl]
  refine reaches_materialize_pull (sp + 0x1260#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1270#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1280#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1290#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1298#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12a0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x12b0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12b8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12c0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12c8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12d0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x12d8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0xff0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1000#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1010#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1020#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1030#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1040#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1050#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1bc0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1bd0#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  let φ_c16 := (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id).toNat % Nat.max libsignal_cli_ratchet_cst16_off20Atom.align 1 = 0 ∧ (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id).toNat + libsignal_cli_ratchet_cst16_off20Atom.size ≤ 2 ^ 48
  sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans _hro_cst16 (by sep_cancel : (⌜φ_c16⌝ ∗ _) ⊢ ⌜φ_c16⌝ ∗ emp))))) (Entails.of_eq (by rw [sepConj_emp]; sep_perm : (ctx ∗ (⌜φ_c16⌝ ∗ emp)) ∗ _ = ⌜φ_c16⌝ ∗ (ctx ∗ _)))) (Reaches.pure_left fun ⟨hcst16_al, hcst16_48⟩ => ?_)
  sym_steps; apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans _hro_cst16 (pure_sepConj_elim_left fun _ => Entails.rfl)); sym_step; apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl, show BitVec.zeroExtend 64 (BitVec.truncate 32 1152#64) = 0x480#64 from rfl, extract_lo64, show libsignal_cli_ratchet_cst16_off20Atom.bytes = leBytes64 0x480#64 ++ leBytes64 0x960#64 by decide, leBytes128_word128_exact (by simp : (leBytes64 0x480#64 ++ leBytes64 0x960#64).length = 16)]; repeat rw [Carbon.Pure.leBytes128_append]
  have hp_1290 := ptsToU64_pair_eq_ptsTo16 (sp + 0x1290#64) 0x480#64 ekPtr; have hp_12b0 := ptsToU64_pair_eq_ptsTo16 (sp + 0x12b0#64) dkPtr 0x960#64; have hp_12c8 := ptsToU64_pair_eq_ptsTo16 (sp + 0x12c8#64) 64#64 hdrPtr; have hp_1bc0 := (ptsToU64_pair_eq_ptsTo16 (sp + 0x1bc0#64) 64#64 hdrPtr).symm
  dsimp only [ptsToU64] at hp_1290 hp_12b0 hp_12c8
  rw [show sp + 0x1290#64 + 8#64 = sp + 0x1298#64 by bv_omega] at hp_1290; rw [show sp + 0x12b0#64 + 8#64 = sp + 0x12b8#64 by bv_omega] at hp_12b0; rw [show sp + 0x12c8#64 + 8#64 = sp + 0x12d0#64 by bv_omega] at hp_12c8; rw [show sp + 0x1bc0#64 + 8#64 = sp + 0x1bc8#64 by bv_omega] at hp_1bc0
  sep_rw [Entails.of_eq hp_1290, Entails.of_eq hp_12b0, Entails.of_eq hp_12c8, Entails.of_eq hp_1bc0]
  rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  sym_branch hhi; dsimp only [ptsToU64]
  refine reaches_forget_ptsTo (sp + 0x958#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_; refine reaches_forget_ptsTo (sp + 0x968#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_; refine reaches_forget_ptsTo (sp + 0x978#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_; refine reaches_forget_ptsTo (sp + 0x988#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0xfd8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1260#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_; refine reaches_forget_ptsTo (sp + 0x1270#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_; refine reaches_forget_ptsTo (sp + 0x1280#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_; refine reaches_forget_ptsTo (sp + 0x1290#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12b0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x12c0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12c8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12d8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12e0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12e8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (sp + 0x12f0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hm_958 : (ptsToUninit (sp + 0x958#64) 16 ∗ ptsToUninit (sp + 0x968#64) 16 ∗ ptsToUninit (sp + 0x978#64) 16 ∗ ptsToUninit (sp + 0x988#64) 8) = ptsToUninit (sp + 0x958#64) 56 := by symm; (conv => lhs; rw [show (56 : Nat) = 16 + (16 + (16 + 8)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_cf0 : (ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗ ptsToUninit (sp + 0xfd8#64) 8 ∗ ptsToUninit (sp + 0xfe0#64) 16) = ptsToUninit (sp + 0xcf0#64) (0xff0 - 0xcf0) := by symm; (conv => lhs; rw [show (0xff0 - 0xcf0 : Nat) = (0xfd8 - 0xcf0) + (8 + 16) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1058 : (ptsToUninit (sp + 0x1058#64) (0x1260 - 0x1058) ∗ ptsToUninit (sp + 0x1260#64) 16 ∗ ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) 16 ∗ ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 16 ∗ ptsToUninit (sp + 0x12c0#64) 8 ∗ ptsToUninit (sp + 0x12c8#64) 16 ∗ ptsToUninit (sp + 0x12d8#64) 8 ∗ ptsToUninit (sp + 0x12e0#64) 8 ∗ ptsToUninit (sp + 0x12e8#64) 8 ∗ ptsToUninit (sp + 0x12f0#64) 8 ∗ ptsToUninit (sp + 0x12f8#64) (0x960 - 0x98)) = ptsToUninit (sp + 0x1058#64) (0x1bc0 - 0x1058) := by symm; (conv => lhs; rw [show (0x1bc0 - 0x1058 : Nat) = (0x1260 - 0x1058) + (16 + (16 + (16 + (16 + (16 + (16 + (8 + (16 + (8 + (8 + (8 + (8 + (0x960 - 0x98))))))))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1be0 : (ptsToUninit (sp + 0x1be0#64) 16 ∗ ptsToUninit (sp + 0x1bf0#64) 16 ∗ ptsToUninit (sp + 0x1c00#64) 16 ∗ ptsToUninit (sp + 0x1c10#64) 8 ∗ ptsToUninit (sp + 0x1c18#64) (0x1f20 - 0x1c18)) = (ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) (0x1f20 - 0x1d70)) := by
    have h1 : ptsToUninit (sp + 0x1be0#64) (0x1f20 - 0x1be0) = (ptsToUninit (sp + 0x1be0#64) 16 ∗ ptsToUninit (sp + 0x1bf0#64) 16 ∗ ptsToUninit (sp + 0x1c00#64) 16 ∗ ptsToUninit (sp + 0x1c10#64) 8 ∗ ptsToUninit (sp + 0x1c18#64) (0x1f20 - 0x1c18)) := by (conv => lhs; rw [show (0x1f20 - 0x1be0 : Nat) = 16 + (16 + (16 + (8 + (0x1f20 - 0x1c18)))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have h2 : ptsToUninit (sp + 0x1be0#64) (0x1f20 - 0x1be0) = (ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) (0x1f20 - 0x1d70)) := by (conv => lhs; rw [show (0x1f20 - 0x1be0 : Nat) = 0x190 + (0x1f20 - 0x1d70) by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
    exact h1.symm.trans h2
  sep_rw [Entails.of_eq hm_958, Entails.of_eq hm_cf0, Entails.of_eq hm_1058, Entails.of_eq hm_1be0]; sym_bind_regs rb2e6c
  exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel) (hk rb2e6c pa4 sa4 macCap macPtr rfl rfl rfl rfl rfl rfl rfl rfl rfl hmac_cap_ge hmac_cap_lt hmac_ne hmac_bnd hpa4 hsa4)
set_option maxHeartbeats 400000 in
private theorem ku_2e6c_to_0a34_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (epoch hdrPtr macPtr : BitVec 64) (macCap : Nat) (hdr mac : List (BitVec 8)) (enc0 : PolyEncoder) (pa4 sa4 calleeStack : Nat) (rb0 rb2e6c : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsn_dr : 96 + Nat.max 64 m.reallocStackNeed ≤ calleeStack) (hsn_eb : B.encodeBytesStack ≤ calleeStack)
    (hhdr_ne : hdrPtr ≠ 0#64) (_hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64) (hhdr_len : hdr.length = 64) (hmac_ne : macPtr ≠ 0#64) (hmac_bnd : macPtr.toNat + macCap ≤ 2 ^ 64) (hmac_ge : 32 ≤ macCap) (hmac_len : mac.length = 32) (henc : PolyEncoder.encodeBytes (hdr ++ mac) = .ok (.ok enc0))
    (hpa_req : reallocPhysCost 128 + B.encodeBytesPhys 96 ≤ pa4) (hsa_req : reallocSlotsCost 128 + B.encodeBytesSlots 96 ≤ sa4)
    (hsp_2e : rb2e6c.sp = rb0.sp - 0x1f80#64) (hx20 : rb2e6c.x20 = BitVec.ofNat 64 macCap) (hx21 : rb2e6c.x21 = macPtr) (hx22 : rb2e6c.x22 = epoch) (hx24 : rb2e6c.x24 = 64#64) (hx25 : rb2e6c.x25 = 32#64) (hx26 : rb2e6c.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb2e6c.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb2e6c.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb_eb : MachineRegs) (paAfter saAfter : Nat) (newHdrPtr : BitVec 64),
      let sp := rb0.sp - 0x1f80#64
      rb_eb.sp = sp → rb_eb.x20 = BitVec.ofNat 64 macCap → rb_eb.x21 = macPtr → rb_eb.x22 = epoch → rb_eb.x23 = newHdrPtr → rb_eb.x26 = sp + 0x1260#64 → rb_eb.x28 = sp + 0x1060#64 → rb_eb.x29 = rb0.sp - 0x60#64 →
      newHdrPtr ≠ 0#64 → newHdrPtr.toNat + 128 ≤ 2 ^ 64 → pa4 - reallocPhysCost 128 - B.encodeBytesPhys 96 ≤ paAfter → sa4 - reallocSlotsCost 128 - B.encodeBytesSlots 96 ≤ saAfter →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a34#64) (ctx ∗ regsOwn rb_eb ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x1bc0#64) .full 128#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full newHdrPtr ∗ ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗ PolyEncoderTag64Own m.Block (sp + 0x1be0#64) .full enc0 ∗ ptsTo macPtr .full mac ∗ ptsTo newHdrPtr .full (hdr ++ mac) ∗ ptsToUninit (newHdrPtr + 96#64) 32 ∗ m.Block newHdrPtr 128 ∗ m.Heap paAfter saAfter ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x2e6c#64) (ctx ∗ regsOwn rb2e6c ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x1bc0#64) .full 64#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full hdrPtr ∗ ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗ ptsTo macPtr .full mac ∗ m.Heap pa4 sa4 ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx; have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_dr := hpl.no_veneers spqrSendCoinsAtom.id 0x2e7c; have hven_mc4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0364; have hven_eb := hpl.no_veneers spqrSendCoinsAtom.id 0x0a30
  have hrb2e : rb2e6c = { rb2e6c with sp := sp, x20 := BitVec.ofNat 64 macCap, x21 := macPtr, x22 := epoch, x24 := 64#64, x25 := 32#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by cases rb2e6c; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb2e]; clear hrb2e; sym_steps
  have huninit0 : ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (64 - hdr.length) = emp := by rw [hhdr_len]; exact Carbon.ptsToUninit_zero _
  sep_rw [Entails.of_eq huninit0.symm]; have hgrow96 : rawVecGrowCap 64 96 = 128 := by decide
  have _hdr_p : reallocPhysCost (rawVecGrowCap 64 96) ≤ pa4 := by rw [hgrow96]; omega
  have _hdr_s : reallocSlotsCost (rawVecGrowCap 64 96) ≤ sa4 := by rw [hgrow96]; omega
  sym_call (ratchet_do_reserve_grow_ok m (sp + 0x1bc0#64) hdrPtr 64 hdr pa4 sa4 hpl hctx hrt_ctx hm deps.runtime)
  rw [hhdr_len, show rawVecGrowCap 64 (64 + 32) = 128 from hgrow96, sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun newHdrPtr => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜newHdrPtr ≠ 0#64 ∧ newHdrPtr.toNat % 16 = 0 ∧ newHdrPtr.toNat + 128 ≤ USER_VA_LIMIT ∧ newHdrPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_)
  have hsplit_new64 : ptsToUninit (newHdrPtr + 64#64) (128 - 64) = (ptsToUninit (newHdrPtr + 64#64) 32 ∗ ptsToUninit (newHdrPtr + 96#64) 32) := by (conv => lhs; rw [show (128 - 64 : Nat) = 32 + 32 by decide]); rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  have _hmac_b32 : macPtr.toNat + mac.length ≤ 2 ^ 64 := by rw [hmac_len]; omega
  rw [hsplit_new64]; sym_steps; have _hmc_len : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = BitVec.ofNat 64 mac.length := by rw [hmac_len]; rfl
  sym_call (ctx_memcpy_ok (onExit := onExit) .full mac hpl hctx); sym_steps
  have hjoin_hm : (ptsTo newHdrPtr .full hdr ∗ ptsTo (newHdrPtr + 64#64) .full mac) = ptsTo newHdrPtr .full (hdr ++ mac) := by rw [ptsTo_append (by rw [hhdr_len, hmac_len]; decide), hhdr_len]
  sep_rw [Entails.of_eq hjoin_hm]; have hhm_len : (hdr ++ mac).length = 96 := by rw [List.length_append, hhdr_len, hmac_len]
  have _heb_x1 : 96#64 = BitVec.ofNat 64 (hdr.length + mac.length) := by rw [hhdr_len, hmac_len]
  have _heb_p : B.encodeBytesPhys 96 ≤ pa4 - reallocPhysCost 128 + freePhysRefund 64 := by omega
  have _heb_s : B.encodeBytesSlots 96 ≤ sa4 - reallocSlotsCost 128 := by omega
  have hcall_eb := extra.poly_encode_bytes_tag64_ok (sp + 0x1be0#64) newHdrPtr .full (hdr ++ mac) (.ok enc0) (pa4 - reallocPhysCost 128 + freePhysRefund 64) (sa4 - reallocSlotsCost 128)
  rw [hhm_len] at hcall_eb; sym_call hcall_eb
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun paAfter => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun saAfter => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(pa4 - reallocPhysCost 128 + freePhysRefund 64) - B.encodeBytesPhys 96 ≤ paAfter ∧ (sa4 - reallocSlotsCost 128) - B.encodeBytesSlots 96 ≤ saAfter⌝ ∗ _) (Reaches.pure_left fun ⟨hpa_fin, hsa_fin⟩ => ?_)
  dsimp only [PolyEncoderEncodeResTag64Own]; sym_bind_regs rb_eb
  exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel) (hk rb_eb paAfter saAfter newHdrPtr rfl rfl rfl rfl rfl rfl rfl rfl hnew_ne hnew_bnd (by omega) (by omega))

private theorem reaches_false_drop_of {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Keep Drop : SepProp}
    (hk : Reaches onExit pc Keep (fun _ => ⌜False⌝)) (hsplit : P ⊢ Keep ∗ Drop) :
    Reaches onExit pc P (fun _ => ⌜False⌝) := reaches_false_drop hsplit hk

private theorem ku_join_ks (sp : BitVec 64) (_hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64)
    (bs_enc1 a0 a1 a2 p1 p2 p3 p4 : List (BitVec 8))
    (he : bs_enc1.length = 0x190) (h0 : a0.length = 16) (h1 : a1.length = 16) (h2 : a2.length = 16)
    (hp1 : p1.length = 16) (hp2 : p2.length = 16) (hp3 : p3.length = 16) (hp4 : p4.length = 8) :
    (ptsTo (sp + 0x1060#64) .full bs_enc1 ∗ ptsTo (sp + 0x11f0#64) .full a0 ∗ ptsTo (sp + 0x1200#64) .full a1 ∗
     ptsTo (sp + 0x1210#64) .full a2 ∗ ptsTo (sp + 0x1220#64) .full p1 ∗ ptsTo (sp + 0x1230#64) .full p2 ∗
     ptsTo (sp + 0x1240#64) .full p3 ∗ ptsTo (sp + 0x1250#64) .full p4) =
    ptsTo (sp + 0x1060#64) .full (bs_enc1 ++ (a0 ++ (a1 ++ (a2 ++ (p1 ++ (p2 ++ (p3 ++ p4))))))) := by
  symm
  rw [ptsTo_append (by simp [he, h0, h1, h2, hp1, hp2, hp3, hp4]), he, show sp + 0x1060#64 + BitVec.ofNat 64 0x190 = sp + 0x11f0#64 by bv_omega,
      ptsTo_append (by simp [h0, h1, h2, hp1, hp2, hp3, hp4]), h0, show sp + 0x11f0#64 + BitVec.ofNat 64 16 = sp + 0x1200#64 by bv_omega,
      ptsTo_append (by simp [h1, h2, hp1, hp2, hp3, hp4]), h1, show sp + 0x1200#64 + BitVec.ofNat 64 16 = sp + 0x1210#64 by bv_omega,
      ptsTo_append (by simp [h2, hp1, hp2, hp3, hp4]), h2, show sp + 0x1210#64 + BitVec.ofNat 64 16 = sp + 0x1220#64 by bv_omega,
      ptsTo_append (by simp [hp1, hp2, hp3, hp4]), hp1, show sp + 0x1220#64 + BitVec.ofNat 64 16 = sp + 0x1230#64 by bv_omega,
      ptsTo_append (by simp [hp2, hp3, hp4]), hp2, show sp + 0x1230#64 + BitVec.ofNat 64 16 = sp + 0x1240#64 by bv_omega,
      ptsTo_append (by simp [hp3, hp4]), hp3, show sp + 0x1240#64 + BitVec.ofNat 64 16 = sp + 0x1250#64 by bv_omega]

set_option maxHeartbeats 500000 in
private theorem ku_rejoin_0c00_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P : SepProp}
    {b550 b560 b570 b1060 b1070 b1080 b1478 : List (BitVec 8)}
    (m : MallocngIface onExit pl) (chainPhys chainSlots paAfter saAfter calleeStack : Nat)
    (abortPre R_drop : SepProp) (tag950 epoch ekPtr dkPtr newHdrPtr : BitVec 64)
    (bs_ks tail864 a0 a1 a2 c0 c1 : List (BitVec 8))
    (rb0 rbEnd : MachineRegs) (stPb : PqRatchetState) (sp : BitVec 64) (hsp_def : sp = rb0.sp - 0x1f80#64)
    (hpull : P ⊢ ctx ∗ regsOwn rbEnd ∗ StackBelow sp calleeStack ∗
      OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
      OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) ∗
      ptsTo (sp + 0x550#64) .full b550 ∗ ptsTo (sp + 0x560#64) .full b560 ∗ ptsTo (sp + 0x570#64) .full b570 ∗
      ptsToUninit (sp + 0x572#64) 14 ∗ ptsToUninit (sp + 0x580#64) 16 ∗ ptsTo (sp + 0x590#64) .full bs_ks ∗
      ptsToUninit (sp + 0x788#64) (0x950 - 0x788) ∗ ptsTo (sp + 0x950#64) .full (leBytes64 tag950) ∗
      ptsToUninit (sp + 0x958#64) 56 ∗ ptsTo (sp + 0x990#64) .full tail864 ∗
      ptsToUninit (sp + 0xcf0#64) (0xde0 - 0xcf0) ∗ ptsTo (sp + 0xde0#64) .full bs_ks ∗
      ptsToUninit (sp + 0xfd8#64) (0xff0 - 0xfd8) ∗ ptsTo (sp + 0xff0#64) .full a0 ∗
      ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗
      ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
      ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
      ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
      ptsTo (sp + 0x1050#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1058#64) 8 ∗
      ptsTo (sp + 0x1060#64) .full b1060 ∗ ptsTo (sp + 0x1070#64) .full b1070 ∗ ptsTo (sp + 0x1080#64) .full b1080 ∗
      ptsToUninit (sp + 0x1082#64) (0x1f8 - 34) ∗ ptsToUninit (sp + 0x1258#64) 8 ∗ ptsTo (sp + 0x1260#64) .full bs_ks ∗
      ptsTo (sp + 0x1458#64) .full c0 ∗ ptsTo (sp + 0x1468#64) .full c1 ∗ ptsTo (sp + 0x1478#64) .full b1478 ∗
      ptsToUninit (sp + 0x147a#64) (0x1bc0 - 0x147a) ∗ ptsTo (sp + 0x1bc0#64) .full (leBytes64 128#64) ∗
      ptsTo (sp + 0x1bc8#64) .full (leBytes64 newHdrPtr) ∗ ptsTo (sp + 0x1bd0#64) .full (leBytes64 64#64) ∗
      ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
      ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00) ∗ m.Heap paAfter saAfter ∗ abortPre ∗ R_drop)
    (hb550 : b550.length = 16) (hb560 : b560.length = 16) (hb570 : b570.length = 2)
    (hb1060 : b1060.length = 16) (hb1070 : b1070.length = 16) (hb1080 : b1080.length = 2) (hb1478 : b1478.length = 2)
    (hlen_ks : bs_ks.length = 0x1f8) (htail864 : tail864.length = 864)
    (ha0_len : a0.length = 16) (ha1_len : a1.length = 16) (ha2_len : a2.length = 16)
    (hc0_len : c0.length = 16) (hc1_len : c1.length = 16)
    (hsp : rbEnd.sp = rb0.sp - 0x1f80#64) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hx21 : rbEnd.x21 = Protocol.DefsLayout.vecNoneNicheWord) (hx22 : rbEnd.x22 = epoch)
    (hx25 : rbEnd.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rbEnd.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rbEnd.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rbEnd.x29 = rb0.sp - 0x60#64)
    (hpa_end : chainPhys ≤ paAfter) (hsa_end : chainSlots ≤ saAfter)
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb epoch none abortPre) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) P (fun _ => ⌜False⌝) := by
  subst hsp_def; refine Reaches.mono_pre hpull ?_; let sp := rb0.sp - 0x1f80#64
  refine arm_absorb (sp + 0xb0#64) (sp + 0x550#64) (0x550 - 0xb0) 16 hb550 (hk := ?_)
  refine arm_absorb (sp + 0xb0#64) (sp + 0x560#64) (0x560 - 0xb0) 16 hb560 (hk := ?_)
  refine arm_absorb (sp + 0xb0#64) (sp + 0x570#64) (0x570 - 0xb0) 2 hb570 (hk := ?_)
  refine arm_merge (sp + 0xb0#64) (sp + 0x572#64) (0x572 - 0xb0) 14 (hk := ?_)
  refine arm_forget (sp + 0x590#64) 0x1f8 hlen_ks (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x788#64) 0x1f8 (0x950 - 0x788) (hk := ?_)
  refine arm_absorb (bs := leBytes64 tag950) (sp + 0x590#64) (sp + 0x950#64) (0x950 - 0x590) 8 rfl (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x958#64) (0x958 - 0x590) 56 (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x990#64) (0x990 - 0x590) 864 htail864 (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0xcf0#64) (0xcf0 - 0x590) (0xde0 - 0xcf0) (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0xde0#64) (0xde0 - 0x590) 0x1f8 hlen_ks (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0xfd8#64) (0xfd8 - 0x590) (0xff0 - 0xfd8) (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0xff0#64) (0xff0 - 0x590) 16 ha0_len (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1000#64) (0x1000 - 0x590) 16 ha1_len (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1010#64) (0x1010 - 0x590) 16 ha2_len (hk := ?_)
  refine arm_absorb (bs := leBytes64 0x480#64 ++ leBytes64 ekPtr) (sp + 0x590#64) (sp + 0x1020#64) (0x1020 - 0x590) 16 rfl (hk := ?_)
  refine arm_absorb (bs := leBytes64 0x480#64 ++ leBytes64 0x960#64) (sp + 0x590#64) (sp + 0x1030#64) (0x1030 - 0x590) 16 rfl (hk := ?_)
  refine arm_absorb (bs := leBytes64 dkPtr ++ leBytes64 0x960#64) (sp + 0x590#64) (sp + 0x1040#64) (0x1040 - 0x590) 16 rfl (hk := ?_)
  refine arm_absorb (bs := leBytes64 epoch) (sp + 0x590#64) (sp + 0x1050#64) (0x1050 - 0x590) 8 rfl (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x1058#64) (0x1058 - 0x590) 8 (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1060#64) (0x1060 - 0x590) 16 hb1060 (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1070#64) (0x1070 - 0x590) 16 hb1070 (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1080#64) (0x1080 - 0x590) 2 hb1080 (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x1082#64) (0x1082 - 0x590) (0x1f8 - 34) (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x1258#64) (0x1258 - 0x590) 8 (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1260#64) (0x1260 - 0x590) 0x1f8 hlen_ks (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1458#64) (0x1458 - 0x590) 16 hc0_len (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1468#64) (0x1468 - 0x590) 16 hc1_len (hk := ?_)
  refine arm_absorb (sp + 0x590#64) (sp + 0x1478#64) (0x1478 - 0x590) 2 hb1478 (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x147a#64) (0x147a - 0x590) (0x1bc0 - 0x147a) (hk := ?_)
  refine arm_absorb (bs := leBytes64 128#64) (sp + 0x590#64) (sp + 0x1bc0#64) (0x1bc0 - 0x590) 8 rfl (hk := ?_)
  refine arm_absorb (bs := leBytes64 newHdrPtr) (sp + 0x590#64) (sp + 0x1bc8#64) (0x1bc8 - 0x590) 8 rfl (hk := ?_)
  refine arm_absorb (bs := leBytes64 64#64) (sp + 0x590#64) (sp + 0x1bd0#64) (0x1bd0 - 0x590) 8 rfl (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x1bd8#64) (0x1bd8 - 0x590) 8 (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x1be0#64) (0x1be0 - 0x590) 0x190 (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x1d70#64) (0x1d70 - 0x590) 0x190 (hk := ?_)
  refine arm_merge (sp + 0x590#64) (sp + 0x1f00#64) (0x1f00 - 0x590) (0x1f20 - 0x1f00) (hk := ?_)
  exact Reaches.mono_pre (by sep_perm) (pack_weak0c00 m chainPhys chainSlots calleeStack paAfter saAfter rb0 rbEnd stPb epoch abortPre R_drop hsp hsp0 hsp_cap hx21 hx22 hx25 hx26 hx28 hx29 hpa_end hsa_end hk)

set_option maxHeartbeats 450000 in
private theorem ku_0b1c_to_0c00_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (chainPhys chainSlots paAfter saAfter calleeStack : Nat) (abortPre R_drop : SepProp)
    (tag950 epoch ekPtr dkPtr newHdrPtr : BitVec 64) (bs_ks a0 a1 a2 tail864 : List (BitVec 8))
    (chunk : Chunk) (rb0 rb_b1c : MachineRegs) (stPb : PqRatchetState)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hpa_end : chainPhys ≤ paAfter) (hsa_end : chainSlots ≤ saAfter)
    (hlen_ks : bs_ks.length = 0x1f8) (ha0_len : a0.length = 16) (ha1_len : a1.length = 16) (ha2_len : a2.length = 16) (htail864 : tail864.length = 864)
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb epoch none abortPre) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0b1c#64)
      (ctx ∗ regsOwn { rb_b1c with sp := sp, x22 := epoch, x24 := sp + 0x1458#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } ∗
       StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗
       ptsToU64 (sp + 0x950#64) .full tag950 ∗ ptsToUninit (sp + 0x958#64) 56 ∗ ptsTo (sp + 0x990#64) .full tail864 ∗
       ptsToUninit (sp + 0xcf0#64) (0xde0 - 0xcf0) ∗ ptsTo (sp + 0xde0#64) .full bs_ks ∗ ptsToUninit (sp + 0xfd8#64) (0xff0 - 0xfd8) ∗
       ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗
       ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
       ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
       ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
       ptsTo (sp + 0x1050#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1058#64) 8 ∗
       ptsToUninit (sp + 0x1060#64) 0x1f8 ∗ ptsToUninit (sp + 0x1258#64) 8 ∗ ptsTo (sp + 0x1260#64) .full bs_ks ∗
       LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChunkOwn (sp + 0x1458#64) .full chunk ∗ ptsToUninit (sp + 0x147a#64) (0x1bc0 - 0x147a) ∗
       ptsToU64 (sp + 0x1bc0#64) .full 128#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full newHdrPtr ∗ ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗
       ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
       ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00) ∗ m.Heap paAfter saAfter ∗ abortPre ∗ R_drop) (fun _ => ⌜False⌝) := by
  intro sp; have _ := hlog_bnd; have hcode := ctx_send_code hctx; have hlog_pts := maxLogOff_ptsTo_with_bound deps.ctx_max_log
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_mc5 := hpl.no_veneers spqrSendCoinsAtom.id 0x0bf0
  have hc_lo : ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) = (ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 2 ∗ ptsToUninit (sp + 0x572#64) 14 ∗ ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 0x1f8 ∗ ptsToUninit (sp + 0x788#64) (0x950 - 0x788)) := by (conv => lhs; rw [show (0x950 - 0xb0 : Nat) = (0x550 - 0xb0) + (16 + (16 + (2 + (14 + (16 + (0x1f8 + (0x950 - 0x788))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hcarve_1060_ch : ptsToUninit (sp + 0x1060#64) 0x1f8 = (ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 2 ∗ ptsToUninit (sp + 0x1082#64) (0x1f8 - 34)) := by (conv => lhs; rw [show (0x1f8 : Nat) = 16 + (16 + (2 + (0x1f8 - 34))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hcarve_1060_ch, hc_lo]
  refine reaches_materialize_pull (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1080#64) 2 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x550#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x560#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x570#64) 2 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  sep_rw [chunkOwn_to_parts (sp + 0x1458#64) chunk]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun c0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c1 => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _) (Reaches.pure_left fun ⟨hc0_len, hc1_len, _⟩ => ?_)
  rw [show sp + 0x1458#64 + 16#64 = sp + 0x1468#64 by bv_omega, show sp + 0x1458#64 + 32#64 = sp + 0x1478#64 by bv_omega]; sym_steps
  apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans hlog_pts (pure_sepConj_elim_left fun _ => Entails.rfl)); sym_step; apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
  sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_ks hpl hctx); sym_steps to 0x0c00; sym_bind_regs rbEnd; dsimp only [ptsToU16, ptsToU64]
  exact ku_rejoin_0c00_weak m chainPhys chainSlots paAfter saAfter calleeStack abortPre R_drop
    tag950 epoch ekPtr dkPtr newHdrPtr bs_ks tail864 a0 a1 a2 c0 c1 rb0 rbEnd stPb sp rfl
    (by sep_cancel) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    hlen_ks htail864 ha0_len ha1_len ha2_len hc0_len hc1_len
    rfl hsp0 hsp_cap rfl rfl rfl rfl rfl rfl hpa_end hsa_end hk

set_option maxHeartbeats 750000 in
private theorem ku_0a40_to_0b1c_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (paAfter saAfter calleeStack macCap : Nat) (R_frame : SepProp)
    (epoch ekPtr dkPtr macPtr newHdrPtr : BitVec 64) (a0 a1 a2 hdr mac : List (BitVec 8))
    (enc0 enc1 : PolyEncoder) (chunk : Chunk) (rb0 rb_a40 : MachineRegs)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (_hsn_nc : B.nextChunkStack ≤ calleeStack) (_hsn_fr : m.freeStackNeed ≤ calleeStack)
    (ha0_len : a0.length = 16) (ha1_len : a1.length = 16) (ha2_len : a2.length = 16)
    (hhdr_len : hdr.length = 64) (hmac_len : mac.length = 32)
    (hmac_ge : 32 ≤ macCap) (hmac_lt : macCap < 2 ^ 63) (_hmac_ne : macPtr ≠ 0#64) (_hmac_bnd : macPtr.toNat + macCap ≤ 2 ^ 64)
    (_hnew_ne : newHdrPtr ≠ 0#64) (_hnew_bnd : newHdrPtr.toNat + 128 ≤ 2 ^ 64)
    (hwf0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0)
    (hnc_pa : B.nextChunkPhys ≤ paAfter) (hnc_sa : B.nextChunkSlots ≤ saAfter)
    (hnc : PolyEncoder.nextChunk enc0 = .ok (enc1, chunk))
    (hk : ∀ (rb_b1c : MachineRegs) (bs_ks : List (BitVec 8)) (H_drop : SepProp) (paEnd saEnd : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb_b1c.sp = sp → rb_b1c.x22 = epoch → rb_b1c.x24 = sp + 0x1458#64 → rb_b1c.x25 = sp + 0x550#64 →
      rb_b1c.x26 = sp + 0x1260#64 → rb_b1c.x28 = sp + 0x1060#64 → rb_b1c.x29 = rb0.sp - 0x60#64 → bs_ks.length = 0x1f8 →
      paAfter - B.nextChunkPhys ≤ paEnd → saAfter - B.nextChunkSlots ≤ saEnd →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0b1c#64)
        (ctx ∗ regsOwn rb_b1c ∗ StackBelow sp calleeStack ∗
         ptsToUninit (sp + 0xcf0#64) (0xde0 - 0xcf0) ∗ ptsTo (sp + 0xde0#64) .full bs_ks ∗ ptsToUninit (sp + 0xfd8#64) (0xff0 - 0xfd8) ∗
         ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗
         ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
         ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
         ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
         ptsTo (sp + 0x1050#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1058#64) 8 ∗
         ptsToUninit (sp + 0x1060#64) 0x1f8 ∗ ptsToUninit (sp + 0x1258#64) 8 ∗ ptsTo (sp + 0x1260#64) .full bs_ks ∗
         LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChunkOwn (sp + 0x1458#64) .full chunk ∗ ptsToUninit (sp + 0x147a#64) (0x1bc0 - 0x147a) ∗
         ptsToU64 (sp + 0x1bc0#64) .full 128#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full newHdrPtr ∗ ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗
         ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
         ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00) ∗ SpqrOnceStorageInv pl ∗ m.Heap paEnd saEnd ∗ H_drop ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0a40#64)
      (ctx ∗ regsOwn { rb_a40 with sp := sp, x20 := BitVec.ofNat 64 macCap, x21 := macPtr, x22 := epoch, x23 := newHdrPtr, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } ∗
       StackBelow sp calleeStack ∗
       ptsToUninit (sp + 0xcf0#64) (0xff0 - 0xcf0) ∗ ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗
       ptsTo (sp + 0x1010#64) .full a2 ∗ ptsTo (sp + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
       ptsTo (sp + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗ ptsTo (sp + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
       ptsTo (sp + 0x1050#64) .full (leBytes64 epoch) ∗ ptsToUninit (sp + 0x1058#64) (0x1bc0 - 0x1058) ∗
       ptsToU64 (sp + 0x1bc0#64) .full 128#64 ∗ ptsToU64 (sp + 0x1bc8#64) .full newHdrPtr ∗ ptsToU64 (sp + 0x1bd0#64) .full 64#64 ∗
       ptsToUninit (sp + 0x1bd8#64) 8 ∗ PolyEncoderOwn m.Block (sp + 0x1be0#64) .full enc0 ∗ ptsToUninit (sp + 0x1d70#64) (0x1f20 - 0x1d70) ∗
       ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32) ∗ m.Block macPtr macCap ∗
       ptsTo newHdrPtr .full (hdr ++ mac) ∗ ptsToUninit (newHdrPtr + 96#64) 32 ∗ m.Block newHdrPtr 128 ∗
       SpqrOnceStorageInv pl ∗ m.Heap paAfter saAfter ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_mc1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0a54; have hven_nc := hpl.no_veneers spqrSendCoinsAtom.id 0x0a70; have hven_mc2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0a88; have hven_mc3 := hpl.no_veneers spqrSendCoinsAtom.id 0x0ad8
  have hven_da1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0af0; have hven_da2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0b04; have hven_mc4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0b18
  have hc_cf0 : ptsToUninit (sp + 0xcf0#64) (0xff0 - 0xcf0) = (ptsToUninit (sp + 0xcf0#64) (0xde0 - 0xcf0) ∗ ptsToUninit (sp + 0xde0#64) 0x1f8 ∗ ptsToUninit (sp + 0xfd8#64) (0xff0 - 0xfd8)) := by (conv => lhs; rw [show (0xff0 - 0xcf0 : Nat) = (0xde0 - 0xcf0) + (0x1f8 + (0xff0 - 0xfd8)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1058 : ptsToUninit (sp + 0x1058#64) (0x1bc0 - 0x1058) = (ptsToUninit (sp + 0x1058#64) 8 ∗ ptsToUninit (sp + 0x1060#64) 0x190 ∗ ptsToUninit (sp + 0x11f0#64) 16 ∗ ptsToUninit (sp + 0x1200#64) 16 ∗ ptsToUninit (sp + 0x1210#64) 16 ∗ ptsToUninit (sp + 0x1220#64) 16 ∗ ptsToUninit (sp + 0x1230#64) 16 ∗ ptsToUninit (sp + 0x1240#64) 16 ∗ ptsToUninit (sp + 0x1250#64) 8 ∗ ptsToUninit (sp + 0x1258#64) 8 ∗ ptsToUninit (sp + 0x1260#64) 0x1f8 ∗ ptsToUninit (sp + 0x1458#64) 0x22 ∗ ptsToUninit (sp + 0x147a#64) (0x1bc0 - 0x147a)) := by (conv => lhs; rw [show (0x1bc0 - 0x1058 : Nat) = 8 + (0x190 + (16 + (16 + (16 + (16 + (16 + (16 + (8 + (8 + (0x1f8 + (0x22 + (0x1bc0 - 0x147a)))))))))))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1d70 : ptsToUninit (sp + 0x1d70#64) (0x1f20 - 0x1d70) = (ptsToUninit (sp + 0x1d70#64) 0x190 ∗ ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00)) := by (conv => lhs; rw [show (0x1f20 - 0x1d70 : Nat) = 0x190 + (0x1f20 - 0x1f00) by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  rw [hc_1058, hc_1d70]
  refine reaches_reloc_unpack (src := sp + 0x1be0#64) (relocatable_polyEncoderOwn m.Block enc0) (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc0 H_enc0 hlen_enc0 hpack_enc0 => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc0 hpl hctx); refine reaches_forget_ptsTo (sp + 0x1be0#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc0 ?_
  sep_rw [hpack_enc0 (sp + 0x1d70#64) (by dsimp [sp]; bv_omega)]; sym_steps
  have hpre_nc : (SpqrOnceStorageInv pl ∗ m.Heap paAfter saAfter) ⊢ NextChunkExtraPre pl m.Heap B paAfter saAfter :=
    pure_sepConj_intro_left ⟨hnc_pa, hnc_sa⟩ Entails.rfl
  sep_rw [hpre_nc]
  sym_call (deps.poly_next_chunk_ok (sp + 0x1d70#64) (sp + 0x1458#64) enc0 enc1 chunk paAfter saAfter hwf0 hnc)
  dsimp only [NextChunkExtraPost]
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun paEnd => ?_
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun saEnd => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜paAfter - B.nextChunkPhys ≤ paEnd ∧ saAfter - B.nextChunkSlots ≤ saEnd⌝ ∗ _)
    (Reaches.pure_left fun ⟨hpaEnd, hsaEnd⟩ => ?_)
  refine reaches_reloc_unpack (src := sp + 0x1d70#64) (relocatable_polyEncoderOwn m.Block enc1) (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc1 H_enc1 hlen_enc1 _ => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc1 hpl hctx); refine reaches_forget_ptsTo (sp + 0x1d70#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc1 ?_
  refine reaches_materialize_pull (sp + 0x11f0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1200#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1210#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1220#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1230#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1240#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_; refine reaches_materialize_pull (sp + 0x1250#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  sym_steps; let tail68 := a0 ++ (a1 ++ (a2 ++ ((leBytes64 0x480#64 ++ leBytes64 ekPtr) ++ ((leBytes64 0x480#64 ++ leBytes64 0x960#64) ++ ((leBytes64 dkPtr ++ leBytes64 0x960#64) ++ leBytes64 epoch)))))
  have ht68_len : tail68.length = 0x68 := by simp [tail68, ha0_len, ha1_len, ha2_len]
  rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]; repeat rw [Carbon.Pure.leBytes128_append]
  have hjoin_ks : (ptsTo (sp + 0x1060#64) .full bs_enc1 ∗ ptsTo (sp + 0x11f0#64) .full a0 ∗ ptsTo (sp + 0x1200#64) .full a1 ∗ ptsTo (sp + 0x1210#64) .full a2 ∗ ptsTo (sp + 0x1220#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗ ptsTo (sp + 0x1230#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗ ptsTo (sp + 0x1240#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗ ptsTo (sp + 0x1250#64) .full (leBytes64 epoch)) = ptsTo (sp + 0x1060#64) .full (bs_enc1 ++ tail68) :=
    ku_join_ks sp hsp_top bs_enc1 a0 a1 a2 (leBytes64 0x480#64 ++ leBytes64 ekPtr) (leBytes64 0x480#64 ++ leBytes64 0x960#64) (leBytes64 dkPtr ++ leBytes64 0x960#64) (leBytes64 epoch) hlen_enc1 ha0_len ha1_len ha2_len (by simp) (by simp) (by simp) (by simp)
  sep_rw [Entails.of_eq hjoin_ks]; let bs_ks := bs_enc1 ++ tail68; have hlen_ks : bs_ks.length = 0x1f8 := by simp [bs_ks, hlen_enc1, ht68_len]
  rw [hc_cf0]; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_ks hpl hctx); sym_steps; sym_branch hcbz_mac
  · exfalso; simp only [beq_iff_eq] at hcbz_mac; have hmac64 : macCap < 2 ^ 64 := Nat.lt_trans hmac_lt (by decide); have hz : (0#64 : BitVec 64).toNat = 0 := rfl; have ht := congrArg BitVec.toNat hcbz_mac; rw [BitVec.toNat_ofNat, hz, Nat.mod_eq_of_lt hmac64] at ht; omega
  · sym_steps; refine reaches_forget_ptsTo macPtr 32 (by sep_cancel; exact Entails.rfl) hmac_len ?_
    have hm_mac : (ptsToUninit macPtr 32 ∗ ptsToUninit (macPtr + 32#64) (macCap - 32)) = ptsToUninit macPtr macCap := by rw [← ptsToUninit_add (by omega), show 32 + (macCap - 32) = macCap by omega]
    sep_rw [Entails.of_eq hm_mac]; sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm macPtr macCap paEnd saEnd); sym_steps
    have hhm_len : (hdr ++ mac).length = 96 := by simp [hhdr_len, hmac_len]
    refine reaches_forget_ptsTo newHdrPtr 96 (by sep_cancel; exact Entails.rfl) hhm_len ?_
    have hm_nhdr : (ptsToUninit newHdrPtr 96 ∗ ptsToUninit (newHdrPtr + 96#64) 32) = ptsToUninit newHdrPtr 128 := by rw [← ptsToUninit_add (by decide)]
    sep_rw [Entails.of_eq hm_nhdr]; sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm newHdrPtr 128 paEnd saEnd); sym_steps
    sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_ks hpl hctx); refine reaches_forget_ptsTo (sp + 0x1060#64) 0x1f8 (by sep_cancel; exact Entails.rfl) hlen_ks ?_
    sym_bind_regs rb_b1c; sep_rw [(rfl : ctx = ctx)]
    exact Reaches.mono_pre (sepConj_mono_right ctx (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl))
      (hk rb_b1c bs_ks _ paEnd saEnd rfl rfl rfl rfl rfl rfl rfl hlen_ks hpaEnd hsaEnd)

set_option maxHeartbeats 350000 in
/-- Forwards `States::KeysUnsampled` (`0x0178..0x0bfc`) to `WeakChainAt0c00` (`optKey = none`). -/
theorem send_keysUnsampled_weak_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack hookStack chainPhys chainSlots pa0 sa0 calleeStack : Nat) (abortPre R_drop : SepProp) (nextPtr : BitVec 64) (dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : keysUnsampledArmStack m B ≤ calleeStack) (hpa_req : keysUnsampledArmPhys B + chainPhys ≤ pa0) (hsa_req : keysUnsampledArmSlots B + chainSlots ≤ sa0)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hlen : stateBs.length < 2 ^ 30) (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb)) (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.keysUnsampled s)) (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb s.uc.epoch none abortPre) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64; Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0178#64) (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗ StatesOwn m.Block (sp + 0x950#64) .full (.keysUnsampled s) ∗ ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre ∗ R_drop) (fun _ => ⌜False⌝) := by
  intro sp; have hlog_pts := maxLogOff_ptsTo_with_bound deps.ctx_max_log
  have hlog_pure : ∀ R : SepProp, (ctx ∗ R) ⊢ ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ctx ∗ R) := fun R => by
    have hp : (ctx ∗ (⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ emp)) ∗ R = ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ctx ∗ R) := by rw [sepConj_emp]; sep_perm
    exact Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hlog_pts (by sep_cancel))))) (Entails.of_eq hp)
  refine Reaches.mono_pre (hlog_pure _) (Reaches.pure_left fun hlog_bnd => ?_); clear hlog_pure
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsterm := sampleNttTerminates_keysUnsampled hterm hdec hinner hfpb
  obtain ⟨mac, enc0, enc1, chunk, hmac, hmac_len, henc, hnc, _⟩ := keysUnsampled_send_ok_of_lt (K := K) (tape := tape) hlen hdec hinner hfpb
  let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]; refine Reaches.exists_left fun tail864 => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail864.length = 864⌝ ∗ (⌜((sp + 0x950#64) + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _)) (Reaches.pure_left fun ⟨_, htail864⟩ => Reaches.pure_left fun _ => ?_)
  rw [show (sp + 0x950#64) + 8#64 = sp + 0x958#64 by bv_omega, show (sp + 0x958#64) + 0x30#64 = sp + 0x988#64 by bv_omega, show (sp + 0x950#64) + 0x40#64 = sp + 0x990#64 by bv_omega]
  sep_rw [authenticatorOwn_to_chunks m.Block (sp + 0x958#64) s.uc.auth]; simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap0 => Reaches.exists_left fun ptr0 => Reaches.exists_left fun cap1 => Reaches.exists_left fun ptr1 => ?_
  let chs := AuthHdrChunks cap0 ptr0 s.uc.auth.rootKey.length cap1 ptr1 s.uc.auth.macKey.length
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 0x958#64).toNat + 48 ≤ 2 ^ 64 ∧ chs.1.length = 16 ∧ chs.2.1.length = 16 ∧ chs.2.2.length = 16⌝ ∗ _) (Reaches.pure_left fun ⟨_, ha0_len, ha1_len, ha2_len⟩ => ?_)
  rw [show sp + 0x958#64 + 16#64 = sp + 0x968#64 by bv_omega, show sp + 0x958#64 + 32#64 = sp + 0x978#64 by bv_omega]
  unfold keysUnsampledArmStack at hstack; simp only [Nat.max_le] at hstack; unfold keysUnsampledArmPhys at hpa_req; unfold keysUnsampledArmSlots at hsa_req
  have hsn_dr : 96 + Nat.max 64 m.reallocStackNeed ≤ calleeStack := by have := hstack.2.2.2.2.1; simp only [Nat.max_def] at this ⊢; omega
  sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl)) (ku_0178_to_0294_weak F K m B s.uc.epoch nextPtr dqTape chs.1 chs.2.1 chs.2.2 tape pa0 sa0 calleeStack rb0 rb _ hpl hctx hrt_ctx hm deps pdeps.arms_extra hsp0 hsp_cap hstack.1 hstack.2.1 hstack.2.2.1 (by omega) (by omega) ha0_len ha1_len ha2_len hsterm hsp_eq hx24 hx25 hx26 hx28 hx29 fun rb294 hdrPtr ekPtr dkPtr R_drop1 hsp2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hhdr_ne hhdr_bnd => ?_)
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl)) (ku_0294_to_2e6c_weak F K m B s.uc.epoch hdrPtr ekPtr dkPtr s.uc.auth cap0 ptr0 cap1 ptr1 chs.1 chs.2.1 chs.2.2 (K.fromSeed seed).1.toList mac (pa0 - mallocPhysCost 64 - mallocPhysCost 1152 - mallocPhysCost 2400) (sa0 - mallocSlotsCost 64 - mallocSlotsCost 1152 - mallocSlotsCost 2400) calleeStack rb0 rb294 _ hpl hctx deps hsp0 hsp_cap hstack.2.2.2.1 rfl hhdr_ne hhdr_bnd (K.fromSeed seed).1.2 hmac hmac_len (by omega) (by omega) hsp2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 fun rb2e6c pa4 sa4 macCap macPtr hsp_2e hx20_m hx21_m hx22_m hx24_m hx25_m hx26_m hx28_m hx29_m hmac_ge hmac_lt hmac_ne hmac_bnd hpa4 hsa4 => ?_)
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl)) (ku_2e6c_to_0a34_weak F K m B s.uc.epoch hdrPtr macPtr macCap (K.fromSeed seed).1.toList mac enc0 pa4 sa4 calleeStack rb0 rb2e6c _ hpl hctx hrt_ctx hm deps pdeps.arms_extra hsp0 hsp_cap hsn_dr hstack.2.2.2.2.2.1 hhdr_ne hhdr_bnd (K.fromSeed seed).1.2 hmac_ne hmac_bnd hmac_ge hmac_len henc (by omega) (by omega) hsp_2e hx20_m hx21_m hx22_m hx24_m hx25_m hx26_m hx28_m hx29_m fun rb_eb paAfter saAfter newHdrPtr hsp_eb hx20_e hx21_e hx22_e hx23_e hx26_e hx28_e hx29_e hnew_ne hnew_bnd hpa_fin hsa_fin => ?_)
  have hnc_pa : B.nextChunkPhys ≤ paAfter := by omega
  have hnc_sa : B.nextChunkSlots ≤ saAfter := by omega
  have hwf0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0 :=
    encWF_of_encodeBytes_ok henc (by simp [hmac_len]) (by simp [hmac_len])
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl)) (step_ku_tag64_0a34 hctx hsp_al16 enc0 rb_eb hsp_eb fun rb_a40 hsp_a40 hcs_a40 => ?_)
  rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  have hrb_a40 : rb_a40 = { rb_a40 with sp := sp, x20 := BitVec.ofNat 64 macCap, x21 := macPtr, x22 := s.uc.epoch, x23 := newHdrPtr, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    have := hcs_a40.x20_eq.trans hx20_e; have := hcs_a40.x21_eq.trans hx21_e; have := hcs_a40.x22_eq.trans hx22_e; have := hcs_a40.x23_eq.trans hx23_e; have := hcs_a40.x26_eq.trans hx26_e; have := hcs_a40.x28_eq.trans hx28_e; have := hcs_a40.x29_eq.trans hx29_e
    cases rb_a40; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_a40]; clear hrb_a40
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (ku_0a40_to_0b1c_weak F K m B paAfter saAfter calleeStack macCap _
      s.uc.epoch ekPtr dkPtr macPtr newHdrPtr chs.1 chs.2.1 chs.2.2 (K.fromSeed seed).1.toList mac
      enc0 enc1 chunk rb0 rb_a40 hpl hctx hrt_ctx hm deps hsp0 hsp_cap
      hstack.2.2.2.2.2.2.1 hstack.2.2.2.2.2.2.2 ha0_len ha1_len ha2_len
      (K.fromSeed seed).1.2 hmac_len hmac_ge hmac_lt hmac_ne hmac_bnd hnew_ne hnew_bnd hwf0 hnc_pa hnc_sa hnc
      fun rb_b1c bs_ks _H_drop paEnd saEnd hsp_b hx22_b hx24_b hx25_b hx26_b hx28_b hx29_b hlen_ks hpaEnd hsaEnd => ?_)
  have hpa_end : chainPhys ≤ paEnd := by omega
  have hsa_end : chainSlots ≤ saEnd := by omega
  rw [show rb0.sp - 0x1f80#64 = sp from rfl] at hsp_b hx24_b hx25_b hx26_b hx28_b ⊢
  have hrb_b1c : rb_b1c = { rb_b1c with sp := sp, x22 := s.uc.epoch, x24 := sp + 0x1458#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_b1c; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_b1c]; clear hrb_b1c
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (ku_0b1c_to_0c00_weak F K m B chainPhys chainSlots paEnd saEnd calleeStack abortPre _
      _ s.uc.epoch ekPtr dkPtr newHdrPtr bs_ks chs.1 chs.2.1 chs.2.2 tail864 chunk rb0 rb_b1c stPb
      hpl hctx deps hlog_bnd hsp0 hsp_cap hpa_end hsa_end hlen_ks ha0_len ha1_len ha2_len htail864 hk)


end LibsignalBinary.Proofs.Cli.SpqrSend1k
