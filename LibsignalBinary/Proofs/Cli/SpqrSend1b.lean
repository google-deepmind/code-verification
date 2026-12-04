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
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple
import LibsignalBinary.Proofs.Cli.SpqrSendPanic

/-!
# `States::HeaderReceived` Panic & `WeakChainAt0c00` Forwarding (`Cli.SpqrSend1b`)

Proves `send_headerReceived_encaps1_none_panic` (`K.encaps1 = none` -> `result::unwrap_failed`
-> `⌜False⌝`) and `send_headerReceived_weak_ok` (`K.encaps1 = some ...` -> `WeakChainAt0c00`
at `0x0c00`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSend1b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow
  ptsTo_append ptsToUninit_add pers_dup sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (divergeSpec_frameX16 divergeSpec_frameX30)
open CryptoGames.MLKEM (Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator PolyEncoder Chunk V1Send V1State
  PqRatchetState States sckaKeyInfoPrefix u64ToBeBytes spqrPolyApi spqrAuthApi
  spqrDecodeState spqrHkdfWith liftSpqrPanic MlKem)
open LibsignalBinary.Generated.Cli (cst32_off0Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement
  CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
  ChunkOwn OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own UnchunkedCt1SentOwn StatesOwn
  SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn CliSpqrSendBudgets
  CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (sampleNttTerminates_headerReceived
  encaps1_coinsTapePad_eq)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_authenticatorOwn
  relocatable_polyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn
  statesOwn_iff_tag_and_body relocatable_statesBodyOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (sckaKeyInfoAtom CliSpqrSendArmsExtraDeps
  SimdCalleeSaved simdCalleeSaved_refl OptEsSlotAt0c00 PolyEncoderEncodeResTag64Own
  relocatable_polyEncoderTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_cst32_0 ctx_memcpy_ok
  ctx_dealloc_no_refund_ok freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_forget_ptsTo reaches_materialize_pull reaches_reloc_unpack roData_ptsTo_with_bounds
  maxLogOff_ptsTo_with_bound leBytes64_rev64_eq_u64ToBeBytes leBytes128_word128_exact
  ptsToU64_pair_eq_ptsTo16 chunkOwn_to_parts AuthHdrChunks AuthHeapOwn
  authenticatorOwn_to_chunks authenticatorOwn_of_chunks headerReceived_hdr_length
  headerReceived_rootKey_add32_le_max)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple (arm_forget arm_merge arm_absorb)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedStuckPhys
  headerReceivedStuckSlots headerReceivedArmPhys headerReceivedArmSlots headerReceivedArmStack
  simd_eq simd_call header_received_to_05d4)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (headerReceived_send_ok_of_encaps1_some)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps reaches_false_drop
  reaches_false_elim WeakChainAt0c00)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx Mlkem768Encaps1Terminates
  spqrHkdfWith Authenticator.update mallocPhysCost mallocSlotsCost
set_option maxRecDepth 100000

/-! ## 1. `States::HeaderReceived` Forwarding Helpers (`0x05d4..0x0694`) -/

private theorem scka_info_bytes_eq : sckaKeyInfoAtom.bytes.take 32 ++ [0x79#8] = sckaKeyInfoPrefix := by decide
private theorem cst32_zero_bytes_eq : cst32_off0Atom.bytes = List.replicate 32 0#8 := by decide

theorem reaches_ctx_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx] {φ : Prop} {post : BitVec 64 → SepProp}
    (hφ : ctx ⊢ ⌜φ⌝ ∗ emp) (hk : φ → Reaches onExit pc (ctx ∗ R) post) : Reaches onExit pc (ctx ∗ R) post := by
  have hp : (ctx ∗ (⌜φ⌝ ∗ emp)) ∗ R = ⌜φ⌝ ∗ (ctx ∗ R) := by rw [sepConj_emp]; sep_perm
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx hφ))) (Entails.of_eq hp)) (Reaches.pure_left hk)

private theorem push_past_ctx_regs (A ctx : SepProp) (rb : MachineRegs) (R : SepProp) :
    A ∗ ctx ∗ regsOwn rb ∗ R = ctx ∗ regsOwn rb ∗ A ∗ R := by sep_perm

private theorem spqrByteVecOwn_unpack_pos (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) (hn : 0 < n) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢ ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ n ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗ ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 n) (cap - n) ∗ block bufPtr cap := by
  change RustVecU8Own block hdrPtr .full bs ⊢ _; unfold RustVecU8Own; simp only [↓reduceIte]
  refine Carbon.sepExists_mono fun cap => Carbon.sepExists_mono fun bufPtr => ?_
  apply pure_sepConj_elim_left; intro ⟨hhdr, hle, hlt, hne, hbnd⟩
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte, hlen]
  exact pure_sepConj_intro_left ⟨hhdr, by omega, hlt, hne, hbnd⟩ (by sep_perm)

private theorem pack_cap_vec (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (cap n : Nat) (bs : List (BitVec 8)) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n)
    (hn0 : cap ≠ 0) (hle : n ≤ cap) (hlt : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗ ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 n) (cap - n) ∗ block bufPtr cap) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn RustVecU8Own; simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hn0, ↓reduceIte, hlen]; exact pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ (by sep_perm)

private theorem pack_exact_vec (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (n : Nat) (bs : List (BitVec 8)) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n)
    (hn0 : n ≠ 0) (hlt : n < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗ ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  have h := pack_cap_vec block hdrPtr bufPtr n n bs hhdr hlen hn0 (Nat.le_refl _) hlt hne hbnd
  simpa only [Nat.sub_self, Carbon.ptsToUninit_zero, Carbon.emp_sepConj, sepConj_emp] using h

theorem pack_unchunked_ct1_sent {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (dst : BitVec 64) (auth : Authenticator) (hdrCap : Nat)
    (hdrPtr esPtr ct1Ptr : BitVec 64) (hdr es ct1 : List (BitVec 8)) (epoch : BitVec 64)
    (hdst : dst.toNat + 0x80 ≤ 2 ^ 64)
    (hhdr_len : hdr.length = 64) (hhdr_ge : 64 ≤ hdrCap) (hhdr_lt : hdrCap < 2 ^ 63)
    (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_len : es.length = 2080) (hes_ne : esPtr ≠ 0#64) (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hct1_len : ct1.length = 960) (hct1_ne : ct1Ptr ≠ 0#64) (hct1_bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64) :
    let u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F) :=
      { epoch := epoch, auth := auth, hdr := hdr, es := es, ct1 := ct1 }
    (AuthenticatorOwn block dst .full auth ∗
     ptsToU64 (dst + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗ ptsToU64 (dst + 0x38#64) .full hdrPtr ∗
     ptsToU64 (dst + 0x40#64) .full 64#64 ∗ ptsToU64 (dst + 0x48#64) .full 0x820#64 ∗
     ptsToU64 (dst + 0x50#64) .full esPtr ∗ ptsToU64 (dst + 0x58#64) .full 0x820#64 ∗
     ptsToU64 (dst + 0x60#64) .full 0x3c0#64 ∗ ptsToU64 (dst + 0x68#64) .full ct1Ptr ∗
     ptsToU64 (dst + 0x70#64) .full 0x3c0#64 ∗ ptsToU64 (dst + 0x78#64) .full epoch ∗
     ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ block hdrPtr hdrCap ∗
     ptsTo esPtr .full es ∗ block esPtr 2080 ∗ ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960) ⊢
      UnchunkedCt1SentOwn block dst .full u := by
  dsimp only
  have hhdr_pack := pack_cap_vec block (dst + 0x30#64) hdrPtr hdrCap 64 hdr (by bv_omega) hhdr_len (by omega) hhdr_ge hhdr_lt hhdr_ne hhdr_bnd
  have hes_pack := pack_exact_vec block (dst + 0x48#64) esPtr 2080 es (by bv_omega) hes_len (by decide) (by decide) hes_ne hes_bnd
  have hct1_pack := pack_exact_vec block (dst + 0x60#64) ct1Ptr 960 ct1 (by bv_omega) hct1_len (by decide) (by decide) hct1_ne hct1_bnd
  simp only [BitVec.add_assoc] at hhdr_pack hes_pack hct1_pack
  unfold UnchunkedCt1SentOwn
  refine Entails.trans (by sep_perm : _ ⊢ AuthenticatorOwn block dst .full auth ∗
    (ptsToU64 (dst + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗ ptsToU64 (dst + 0x38#64) .full hdrPtr ∗ ptsToU64 (dst + 0x40#64) .full 64#64 ∗ ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ block hdrPtr hdrCap) ∗
    (ptsToU64 (dst + 0x48#64) .full 0x820#64 ∗ ptsToU64 (dst + 0x50#64) .full esPtr ∗ ptsToU64 (dst + 0x58#64) .full 0x820#64 ∗ ptsTo esPtr .full es ∗ block esPtr 2080) ∗
    (ptsToU64 (dst + 0x60#64) .full 0x3c0#64 ∗ ptsToU64 (dst + 0x68#64) .full ct1Ptr ∗ ptsToU64 (dst + 0x70#64) .full 0x3c0#64 ∗ ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960) ∗
    ptsToU64 (dst + 0x78#64) .full epoch) ?_
  exact pure_sepConj_intro_left hdst (sepConj_mono Entails.rfl (sepConj_mono hhdr_pack (sepConj_mono hes_pack (sepConj_mono hct1_pack Entails.rfl))))

theorem ct1Sampled_cmn1_false {F : ShaCompress}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    ((statesTagWord (.ct1Sampled s) + 1#64) == 0#64) = false := by
  rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord] <;> decide

theorem step_tag64_ne2_072c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0)
    (enc0 : PolyEncoder) (rb : MachineRegs) (hsp : rb.sp = sp) {post : BitVec 64 → SepProp}
    (hk : ∀ rb' : MachineRegs, rb'.sp = sp → CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0738#64)
        (ctx ∗ regsOwn rb' ∗ PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 ∗ R) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x072c#64)
      (ctx ∗ regsOwn rb ∗ PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 ∗ R) post := by
  have hcode := ctx_send_code hctx
  have hrb : rb = { rb with sp := sp } := by cases rb; subst hsp; rfl
  rw [hrb]; unfold PolyEncoderTag64Own
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ pad1, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad1 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbnd, hpad1⟩ => ?_
  cases hs : enc0.s with
  | points pts =>
    dsimp only
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pts.length = 16⌝ ∗ _) (Reaches.pure_left fun hpts16 => ?_)
    sym_steps to 0x0738; sym_bind_regs rb'
    refine Reaches.mono_pre ?_ (hk rb' rfl (by dsimp [rb']; constructor <;> simp [hsp]))
    have hpack : (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗ ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗
        ptsToU64 (sp + 0x1be0#64) .full 0#64 ∗ LibsignalBinary.Proofs.Cli.SpqrSendDefs.PointSliceOwn block (sp + 0x1be0#64 + 8#64) .full pts) ⊢
        PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 := by
      unfold PolyEncoderTag64Own; rw [hs]; dsimp only; refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨hbnd, hpad1⟩ (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left hpts16 Entails.rfl))))
    dsimp only [ptsToU64] at hpack ⊢; sep_rw [hpack]; sep_perm
  | polys polys =>
    dsimp only
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜polys.length = 16⌝ ∗ _) (Reaches.pure_left fun hpolys16 => ?_)
    sym_steps to 0x0738; sym_bind_regs rb'
    refine Reaches.mono_pre ?_ (hk rb' rfl (by dsimp [rb']; constructor <;> simp [hsp]))
    have hpack : (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗ ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗
        ptsToU64 (sp + 0x1be0#64) .full 1#64 ∗ LibsignalBinary.Proofs.Cli.SpqrSendDefs.PolySliceOwn block (sp + 0x1be0#64 + 8#64) .full polys) ⊢
        PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 := by
      unfold PolyEncoderTag64Own; rw [hs]; dsimp only; refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨hbnd, hpad1⟩ (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_sepConj_intro_left hpolys16 Entails.rfl))))
    dsimp only [ptsToU64] at hpack ⊢; sep_rw [hpack]; sep_perm

set_option maxHeartbeats 300000 in
theorem hr_05d4_to_061c_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (hdrPtr esPtr ssPtr : BitVec 64) (hdrCap pa2 sa2 calleeStack : Nat)
    (rb0 rb5d4 : MachineRegs) (hdr : List (BitVec 8)) (epoch : BitVec 64) (rand : List.Vector (BitVec 8) 32)
    (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080) (ssVec : List.Vector (BitVec 8) 32) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hhdr_len : hdr.length = 64) (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hes_ne : esPtr ≠ 0#64) (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64) (hss_ne : ssPtr ≠ 0#64) (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hsterm : Mlkem768Encaps1Terminates hdr) (hkem : K.encaps1 hdr rand = some (ct1Vec, esVec, ssVec))
    (hpa_al1 : mallocPhysCost 960 ≤ pa2) (hsa_al1 : mallocSlotsCost 960 ≤ sa2)
    (hsn_80 : 80 ≤ calleeStack) (hsn_ec : B.mlkemEncaps1Stack ≤ calleeStack) (hsn_al : m.mallocStackNeed ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsp5 : rb5d4.sp = rb0.sp - 0x1f80#64)
    (hx0_5 : rb5d4.x0 = hdrPtr) (hx1_5 : rb5d4.x1 = 64#64) (hx2_5 : rb5d4.x2 = (rb0.sp - 0x1f80#64) + 0x1d70#64)
    (hx3_5 : rb5d4.x3 = esPtr) (hx4_5 : rb5d4.x4 = 2080#64) (hx5_5 : rb5d4.x5 = ssPtr) (hx6_5 : rb5d4.x6 = 32#64)
    (hx8_5 : rb5d4.x8 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx20_5 : rb5d4.x20 = ssPtr) (hx21_5 : rb5d4.x21 = hdrPtr)
    (hx22_5 : rb5d4.x22 = epoch) (hx24_5 : rb5d4.x24 = esPtr) (hx25_5 : rb5d4.x25 = BitVec.ofNat 64 hdrCap)
    (hx26_5 : rb5d4.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27_5 : rb5d4.x27 = 64#64) (hx29_5 : rb5d4.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb61c : MachineRegs) (ct1TmpPtr : BitVec 64),
      let sp := rb0.sp - 0x1f80#64
      rb61c.sp = sp → rb61c.x20 = ssPtr → rb61c.x21 = hdrPtr → rb61c.x22 = epoch →
      rb61c.x24 = esPtr → rb61c.x25 = ct1TmpPtr → rb61c.x26 = sp + 0x1260#64 → rb61c.x27 = 64#64 → rb61c.x29 = rb0.sp - 0x60#64 →
      ct1TmpPtr ≠ 0#64 → ct1TmpPtr.toNat + 960 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x061c#64)
        (ctx ∗ regsOwn rb61c ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x20 ∗
         ptsTo (sp + 0x20#64) .full (leBytes64 64#64) ∗ ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 hdrCap)) ∗
         ptsTo hdrPtr .full hdr ∗ ptsTo (sp + 0x1d70#64) .full rand.toList ∗ ptsTo esPtr .full esVec.toList ∗
         ptsTo ssPtr .full ssVec.toList ∗ ptsTo (sp + 0x1260#64) .full [0#8] ∗ ptsTo (sp + 0x1261#64) .full ct1Vec.toList ∗
         ptsTo ct1TmpPtr .full ct1Vec.toList ∗ m.Block ct1TmpPtr 960 ∗
         m.Heap (pa2 - mallocPhysCost 960) (sa2 - mallocSlotsCost 960) ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x05d4#64)
      (ctx ∗ regsOwn rb5d4 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗ ptsTo hdrPtr .full hdr ∗
       ptsTo (sp + 0x1d70#64) .full rand.toList ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
       ptsToUninit (sp + 0x1260#64) 961 ∗ m.Heap pa2 sa2 ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_ec := hpl.no_veneers spqrSendCoinsAtom.id 0x05d4; have hven_na3 := hpl.no_veneers spqrSendCoinsAtom.id 0x05e8
  have hven_al1 := hpl.no_veneers spqrSendCoinsAtom.id 0x05f4; have hven_mc1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0614
  have hven_na4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0618
  have hrb5 : rb5d4 = { rb5d4 with sp := sp, x0 := hdrPtr, x1 := 64#64, x2 := sp + 0x1d70#64, x3 := esPtr, x4 := 2080#64, x5 := ssPtr, x6 := 32#64, x8 := sp + 0x1260#64, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := BitVec.ofNat 64 hdrCap, x26 := sp + 0x1260#64, x27 := 64#64, x29 := rb0.sp - 0x60#64 } := by cases rb5d4; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb5]; clear hrb5; rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 hdr.length by rw [hhdr_len]]
  sym_call (deps.mlkem_encaps1_ok hdrPtr (sp + 0x1d70#64) esPtr ssPtr (sp + 0x1260#64) .full .full hdr rand)
  rw [hkem]; dsimp only [MlkemEncaps1OutOwn]
  rw [show BitVec.ofNat 64 hdr.length = 64#64 by rw [hhdr_len], show sp + 0x1260#64 + 1#64 = sp + 0x1261#64 by bv_omega]
  have hsp0_split : ptsToUninit sp 0x30 = (ptsToUninit sp 0x20 ∗ ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit (sp + 0x28#64) 8) := by
    (conv => lhs; rw [show (0x30 : Nat) = 0x20 + (8 + 8) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hsp0_split]
  refine reaches_materialize_pull (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x28#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  sym_steps; have hcall_na := deps.runtime.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  sym_call hcall_na; sym_steps; sym_call (deps.runtime.rust_alloc_ok m pa2 sa2 hrt_ctx hm); sym_branch hcbz_ct1
  · simp only [beq_iff_eq] at hcbz_ct1; simp only [hcbz_ct1, ne_eq, not_true_eq_false, false_and]; exact reaches_false_elim
  · sym_bind_regs rb_al1; generalize hct1_ptr : rb_al1.x0 = ct1TmpPtr; dsimp only [rb_al1] at hct1_ptr ⊢; clear rb_al1; rw [hct1_ptr]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜ct1TmpPtr ≠ 0#64 ∧ ct1TmpPtr.toNat % 16 = 0 ∧ ct1TmpPtr.toNat + 960 ≤ USER_VA_LIMIT ∧ ct1TmpPtr.toNat + 960 ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨hct1_ne, _, _, hct1_bnd⟩ => ?_)
    sym_steps
    have hor1 : (sp + 0x1260#64) ||| 1#64 = sp + 0x1261#64 := by
      have heven : 2 ^ 1 * ((sp + 0x1260#64).toNat / 2) = (sp + 0x1260#64).toNat := by dsimp [sp]; bv_omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, ← heven, ← Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide), heven]
      dsimp [sp]; bv_omega
    rw [hor1]; sym_call (ctx_memcpy_ok (onExit := onExit) .full ct1Vec.toList hpl hctx); sym_call hcall_na; sym_bind_regs rb61c
    exact Reaches.mono_pre (by sep_perm) (hk rb61c ct1TmpPtr rfl rfl rfl rfl rfl rfl rfl rfl rfl hct1_ne hct1_bnd)

set_option maxHeartbeats 300000 in
theorem hr_061c_to_067c_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (hdrPtr esPtr ssPtr ct1TmpPtr epoch : BitVec 64) (pa3 sa3 calleeStack : Nat)
    (rb0 rb61c : MachineRegs) (rand ssVec : List.Vector (BitVec 8) 32) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hpa_req : mallocPhysCost 41 + B.hkdfToVecPhys ≤ pa3) (hsa_req : mallocSlotsCost 41 + B.hkdfToVecSlots ≤ sa3)
    (hsn_al : m.mallocStackNeed ≤ calleeStack) (hsn_hk : B.hkdfToVecStack ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsp6 : rb61c.sp = rb0.sp - 0x1f80#64) (hx20_6 : rb61c.x20 = ssPtr) (hx21_6 : rb61c.x21 = hdrPtr)
    (hx22_6 : rb61c.x22 = epoch) (hx24_6 : rb61c.x24 = esPtr) (hx25_6 : rb61c.x25 = ct1TmpPtr)
    (hx26_6 : rb61c.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27_6 : rb61c.x27 = 64#64) (hx29_6 : rb61c.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb67c : MachineRegs) (infoPtr : BitVec 64) (pa5 sa5 : Nat),
      let sp := rb0.sp - 0x1f80#64
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      rb67c.sp = sp → rb67c.x20 = ssPtr → rb67c.x21 = hdrPtr → rb67c.x22 = epoch →
      rb67c.x24 = esPtr → rb67c.x25 = ct1TmpPtr → rb67c.x26 = sp + 0x1260#64 →
      rb67c.x27 = 64#64 → rb67c.x28 = infoPtr → rb67c.x29 = rb0.sp - 0x60#64 →
      infoPtr ≠ 0#64 → infoPtr.toNat + 41 ≤ 2 ^ 64 → info.length = 41 →
      pa3 - mallocPhysCost 41 - B.hkdfToVecPhys ≤ pa5 → sa3 - mallocSlotsCost 41 - B.hkdfToVecSlots ≤ sa5 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x067c#64)
        (ctx ∗ regsOwn rb67c ∗ StackBelow sp calleeStack ∗ SpqrByteVecOwn m.Block (sp + 0x1d70#64) .full secret ∗
         ptsToUninit (sp + 0x1d88#64) 8 ∗ ptsTo ssPtr .full ssVec.toList ∗ ptsTo infoPtr .full info ∗ m.Block infoPtr 41 ∗
         m.Heap pa5 sa5 ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x061c#64)
      (ctx ∗ regsOwn rb61c ∗ StackBelow sp calleeStack ∗ ptsTo (sp + 0x1d70#64) .full rand.toList ∗
       ptsTo ssPtr .full ssVec.toList ∗ m.Heap pa3 sa3 ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_send_code hctx
  have hro_scka := roData_ptsTo_with_bounds extra.ctx_scka_info
  have hro_cst32 := roData_ptsTo_with_bounds (ctx_cst32_0 hctx)
  refine reaches_ctx_pure (φ := (pl.atomAddr sckaKeyInfoAtom.id).toNat % Nat.max sckaKeyInfoAtom.align 1 = 0 ∧
      (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.size ≤ 2 ^ 48)
    (Entails.trans hro_scka (by sep_cancel)) fun ⟨hscka_al, hscka_48⟩ => ?_
  refine reaches_ctx_pure (φ := (pl.atomAddr cst32_off0Atom.id).toNat % Nat.max cst32_off0Atom.align 1 = 0 ∧
      (pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 48)
    (Entails.trans hro_cst32 (by sep_cancel)) fun ⟨hcst32_al, hcst32_48⟩ => ?_
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_al2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0624; have hven_hk := hpl.no_veneers spqrSendCoinsAtom.id 0x0678
  have hrb6 : rb61c = { rb61c with sp := sp, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := 64#64, x29 := rb0.sp - 0x60#64 } := by cases rb61c; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb6]; clear hrb6; sym_steps; sym_call (deps.runtime.rust_alloc_ok m pa3 sa3 hrt_ctx hm); sym_branch hcbz_info
  · simp only [beq_iff_eq] at hcbz_info; simp only [hcbz_info, ne_eq, not_true_eq_false, false_and]; exact reaches_false_elim
  · sym_bind_regs rb_al2; generalize hinfo_ptr : rb_al2.x0 = infoPtr; dsimp only [rb_al2] at hinfo_ptr ⊢; clear rb_al2; rw [hinfo_ptr]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜infoPtr ≠ 0#64 ∧ infoPtr.toNat % 16 = 0 ∧ infoPtr.toNat + 41 ≤ USER_VA_LIMIT ∧ infoPtr.toNat + 41 ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨hinfo_ne, _, _, hinfo_bnd⟩ => ?_)
    have hinfo_carve : ptsToUninit infoPtr 41 = (ptsToUninit infoPtr 32 ∗ ptsToUninit (infoPtr + 32#64) 1 ∗ ptsToUninit (infoPtr + 33#64) 8) := by
      (conv => lhs; rw [show (41 : Nat) = 32 + (1 + 8) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hinfo_carve]
    refine reaches_materialize_pull infoPtr 32 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine reaches_materialize_pull (infoPtr + 32#64) 1 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine reaches_materialize_pull (infoPtr + 33#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    repeat rw [push_past_ctx_regs]
    apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans hro_scka (pure_sepConj_elim_left fun _ => Entails.rfl))
    sym_steps
    have hscka32 : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice sckaKeyInfoAtom.bytes 0 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice sckaKeyInfoAtom.bytes 0 32) 16) = sckaKeyInfoAtom.bytes.take 32 := by decide
    rw [hscka32, leBytes64_rev64_eq_u64ToBeBytes]; let info := sckaKeyInfoPrefix ++ u64ToBeBytes epoch
    have hinfo_join : (ptsTo infoPtr .full (sckaKeyInfoAtom.bytes.take 32) ∗ ptsTo (infoPtr + 32#64) .full [0x79#8] ∗ ptsTo (infoPtr + 33#64) .full (u64ToBeBytes epoch)) = ptsTo infoPtr .full info := by
      have hl32 : (sckaKeyInfoAtom.bytes.take 32).length = 32 := by decide
      have hl8 : (u64ToBeBytes epoch).length = 8 := by simp [u64ToBeBytes]
      rw [show info = sckaKeyInfoAtom.bytes.take 32 ++ ([0x79#8] ++ u64ToBeBytes epoch) by rw [← List.append_assoc, scka_info_bytes_eq],
          ptsTo_append (by rw [hl32, List.length_append, List.length_singleton, hl8]; omega), hl32,
          ptsTo_append (by rw [List.length_singleton, hl8]; omega), List.length_singleton,
          show infoPtr + 32#64 + BitVec.ofNat 64 1 = infoPtr + 33#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq hinfo_join]
    refine reaches_forget_ptsTo (sp + 0x1d70#64) 32 (by sep_cancel; exact Entails.rfl) rand.toList_length ?_
    have hcarve_1d70 : ptsToUninit (sp + 0x1d70#64) 32 = (ptsToUninit (sp + 0x1d70#64) 24 ∗ ptsToUninit (sp + 0x1d88#64) 8) := by
      (conv => lhs; rw [show (32 : Nat) = 24 + 8 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
    rw [hcarve_1d70]; let pa4 := pa3 - mallocPhysCost 41; let sa4 := sa3 - mallocSlotsCost 41
    have hinfo_len : info.length = 41 := by simp [info, sckaKeyInfoPrefix, CryptoVerification.LibsignalSpqrV1.asciiBytes, u64ToBeBytes]
    have hss_len : ssVec.toList.length = 32 := ssVec.2
    repeat rw [push_past_ctx_regs]
    apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans hro_cst32 (pure_sepConj_elim_left fun _ => Entails.of_eq (by rw [cst32_zero_bytes_eq])))
    have _hcode_cst : (ctx ∗ ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (List.replicate 32 0#8) ∗ ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes) ⊢ Carbon.ObjLink.CodeAtomLoaded spqrSendCoinsAtom pl := Entails.trans (by sep_cancel) hcode
    have _hinfo_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 41#64) = BitVec.ofNat 64 info.length := by rw [hinfo_len]; rfl
    have _hss_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = BitVec.ofNat 64 ssVec.toList.length := by rw [hss_len]; rfl
    sym_call (deps.hkdf_to_vec_ok (pl.atomAddr cst32_off0Atom.id) ssPtr infoPtr (sp + 0x1d70#64) .discarded .full .full (List.replicate 32 0#8) ssVec.toList info 32 pa4 sa4 (by decide))
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun pa5 => ?_
    repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
    refine Reaches.exists_left fun sa5 => ?_
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pa4 - B.hkdfToVecPhys ≤ pa5 ∧ sa4 - B.hkdfToVecSlots ≤ sa5⌝ ∗ _) (Reaches.pure_left fun ⟨hpa5, hsa5⟩ => ?_)
    have hrep32 : ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)) = List.replicate 32 0#8 := rfl
    rw [hrep32]; sym_bind_regs rb67c
    exact Reaches.mono_pre (by sep_cancel) (hk rb67c infoPtr pa5 sa5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinfo_ne hinfo_bnd hinfo_len hpa5 hsa5)

set_option maxHeartbeats 300000 in
theorem hr_067c_to_0694_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (hdrPtr esPtr ssPtr ct1TmpPtr infoPtr epoch : BitVec 64) (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (pa5 sa5 calleeStack : Nat) (rb0 rb67c : MachineRegs) (auth : Authenticator) (secret : List (BitVec 8)) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hrk_len : auth.rootKey.length = 32) (hsec_len : secret.length = 32) (hrk_max : auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hpa_req : B.authUpdatePhys ≤ pa5) (hsa_req : B.authUpdateSlots ≤ sa5) (hsn_au : B.authUpdateStack ≤ calleeStack)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsp7 : rb67c.sp = rb0.sp - 0x1f80#64) (hx20_7 : rb67c.x20 = ssPtr) (hx21_7 : rb67c.x21 = hdrPtr)
    (hx22_7 : rb67c.x22 = epoch) (hx24_7 : rb67c.x24 = esPtr) (hx25_7 : rb67c.x25 = ct1TmpPtr)
    (hx26_7 : rb67c.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27_7 : rb67c.x27 = 64#64)
    (hx28_7 : rb67c.x28 = infoPtr) (hx29_7 : rb67c.x29 = rb0.sp - 0x60#64)
    (hk : ∀ (rb694 : MachineRegs) (secCap : Nat) (secPtr : BitVec 64) (pa6 sa6 : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb694.sp = sp → rb694.x20 = ssPtr → rb694.x21 = hdrPtr → rb694.x22 = epoch →
      rb694.x24 = esPtr → rb694.x25 = ct1TmpPtr → rb694.x26 = sp + 0x1260#64 → rb694.x27 = 64#64 →
      rb694.x28 = infoPtr → rb694.x29 = rb0.sp - 0x60#64 →
      32 ≤ secCap → secCap < 2 ^ 63 → secPtr ≠ 0#64 → secPtr.toNat + secCap ≤ 2 ^ 64 →
      pa5 - B.authUpdatePhys ≤ pa6 → sa5 - B.authUpdateSlots ≤ sa6 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0694#64)
        (ctx ∗ regsOwn rb694 ∗ StackBelow sp calleeStack ∗ AuthenticatorOwn m.Block (sp + 0x1060#64) .full (auth.update F epoch secret) ∗
         ptsToU64 (sp + 0x1d70#64) .full (BitVec.ofNat 64 secCap) ∗ ptsToU64 (sp + 0x1d78#64) .full secPtr ∗
         ptsToU64 (sp + 0x1d80#64) .full 32#64 ∗ ptsTo secPtr .full secret ∗ ptsToUninit (secPtr + 32#64) (secCap - 32) ∗
         m.Block secPtr secCap ∗ m.Heap pa6 sa6 ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    let ch := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x067c#64)
      (ctx ∗ regsOwn rb67c ∗ StackBelow sp calleeStack ∗ ptsTo (sp + 0x1060#64) .full ch.1 ∗
       ptsTo (sp + 0x1070#64) .full ch.2.1 ∗ ptsTo (sp + 0x1080#64) .full ch.2.2 ∗
       AuthHeapOwn m.Block auth cap0 ptr0 cap1 ptr1 ∗ SpqrByteVecOwn m.Block (sp + 0x1d70#64) .full secret ∗
       m.Heap pa5 sa5 ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp ch; have hcode := ctx_send_code hctx; have hven_au := hpl.no_veneers spqrSendCoinsAtom.id 0x0690
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hrb7 : rb67c = { rb67c with sp := sp, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := 64#64, x28 := infoPtr, x29 := rb0.sp - 0x60#64 } := by cases rb67c; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb7]; clear hrb7
  sep_rw [spqrByteVecOwn_unpack_pos m.Block (sp + 0x1d70#64) hsec_len (by decide)]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun secCap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun secPtr => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(sp + 0x1d70#64).toNat + 24 ≤ 2 ^ 64 ∧ 32 ≤ secCap ∧ secCap < 2 ^ 63 ∧ secPtr ≠ 0#64 ∧ secPtr.toNat + secCap ≤ 2 ^ 64⌝ ∗ _) (Reaches.pure_left fun ⟨_, hsec_cap_ge, hsec_cap_lt, hsec_ne, hsec_bnd⟩ => ?_)
  rw [show sp + 0x1d70#64 + 8#64 = sp + 0x1d78#64 by bv_omega, show sp + 0x1d70#64 + 16#64 = sp + 0x1d80#64 by bv_omega, show BitVec.ofNat 64 32 = 32#64 from rfl]
  have hauth_1060 := authenticatorOwn_of_chunks m.Block (sp + 0x1060#64) auth cap0 ptr0 cap1 ptr1 (by dsimp [sp]; bv_omega)
  dsimp only at hauth_1060; rw [show sp + 0x1060#64 + 16#64 = sp + 0x1070#64 by bv_omega, show sp + 0x1060#64 + 32#64 = sp + 0x1080#64 by bv_omega] at hauth_1060
  dsimp only [ch]; sep_rw [hauth_1060]; sym_steps; rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 secret.length by rw [hsec_len]]
  sym_call (deps.auth_update_ok (sp + 0x1060#64) secPtr .full auth epoch secret pa5 sa5 hrk_len hsec_len)
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun pa6 => ?_
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun sa6 => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pa5 - B.authUpdatePhys ≤ pa6 ∧ sa5 - B.authUpdateSlots ≤ sa6⌝ ∗ _) (Reaches.pure_left fun ⟨hpa6, hsa6⟩ => ?_)
  rw [show BitVec.ofNat 64 secret.length = 32#64 by rw [hsec_len]]; sym_bind_regs rb694; sep_rw [(rfl : ctx = ctx)]
  exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel)) (hk rb694 secCap secPtr pa6 sa6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsec_cap_ge hsec_cap_lt hsec_ne hsec_bnd hpa6 hsa6)


end LibsignalBinary.Proofs.Cli.SpqrSend1b
