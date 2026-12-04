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
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived2 -- proof-setup: allow-public-import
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
# `States::HeaderReceived` Arm Phase 2 (`0x0694..0x0944 -> 0x0c00`) (`Cli.SpqrSendArmHeaderReceived3`)

Proves Phase 2 (`0x0694..0x0944 -> 0x0c00`) of `spqrSendCoinsAtom` from `HeaderReceivedAt0694`
to `SendChainAt0c00` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived3
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow ptsToUninit_add sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator PolyEncoder Chunk V1Send PqRatchetState spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith pqRatchetStateToPb sendAfterStates send sendPanicsPureB MlKem)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn ChunkOwn OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own UnchunkedCt1SentOwn StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_authenticatorOwn relocatable_polyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn statesOwn_iff_tag_and_body relocatable_statesBodyOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (CliSpqrSendArmsExtraDeps SimdCalleeSaved SavedCalleeRegsOwn MsgSlotAt0c00 OptEsSlotAt0c00 SendChainAt0c00 PolyEncoderEncodeResTag64Own relocatable_polyEncoderTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_memcpy_ok ctx_dealloc_no_refund_ok reaches_forget_ptsTo reaches_materialize_pull reaches_reloc_unpack maxLogOff_ptsTo_with_bound leBytes128_word128_exact ptsToU64_pair_eq_ptsTo16 chunkOwn_to_parts chunkOwn_of_parts AuthHdrChunks AuthHeapOwn authenticatorOwn_to_chunks authenticatorOwn_of_chunks)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmStack simd_eq simd_call)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived2 (HeaderReceivedAt0694)
attribute [local irreducible] CliSpqrSendLoadedCtx SpqrOnceStorageInv spqrHkdfWith
  send sendAfterStates sendPanicsPureB spqrSendTapeAfter spqrSendNextPtrAfter
set_option maxRecDepth 100000

/-! ## 1. `SpqrByteVecOwn`, `UnchunkedCt1SentOwn`, & `PolyEncoderTag64Own` Helpers -/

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
private theorem pack_exact_vec (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (n : Nat) (bs : List (BitVec 8)) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n) (hn0 : n ≠ 0)
    (hlt : n < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  have h := pack_cap_vec block hdrPtr bufPtr n n bs hhdr hlen hn0 (Nat.le_refl _) hlt hne hbnd
  simpa only [Nat.sub_self, Carbon.ptsToUninit_zero, Carbon.emp_sepConj, Carbon.sepConj_emp] using h
private theorem pack_unchunked_ct1_sent {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (dst : BitVec 64) (auth : Authenticator) (hdrCap : Nat) (hdrPtr esPtr ct1Ptr : BitVec 64)
    (hdr es ct1 : List (BitVec 8)) (epoch : BitVec 64) (hdst : dst.toNat + 0x80 ≤ 2 ^ 64)
    (hhdr_len : hdr.length = 64) (hhdr_ge : 64 ≤ hdrCap) (hhdr_lt : hdrCap < 2 ^ 63) (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_len : es.length = 2080) (hes_ne : esPtr ≠ 0#64) (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hct1_len : ct1.length = 960) (hct1_ne : ct1Ptr ≠ 0#64) (hct1_bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64) :
    let u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F) :=
      { epoch := epoch, auth := auth, hdr := hdr, es := es, ct1 := ct1 }
    (AuthenticatorOwn block dst .full auth ∗
     ptsToU64 (dst + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗
     ptsToU64 (dst + 0x38#64) .full hdrPtr ∗
     ptsToU64 (dst + 0x40#64) .full 64#64 ∗
     ptsToU64 (dst + 0x48#64) .full 0x820#64 ∗
     ptsToU64 (dst + 0x50#64) .full esPtr ∗
     ptsToU64 (dst + 0x58#64) .full 0x820#64 ∗
     ptsToU64 (dst + 0x60#64) .full 0x3c0#64 ∗
     ptsToU64 (dst + 0x68#64) .full ct1Ptr ∗
     ptsToU64 (dst + 0x70#64) .full 0x3c0#64 ∗
     ptsToU64 (dst + 0x78#64) .full epoch ∗
     ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ block hdrPtr hdrCap ∗
     ptsTo esPtr .full es ∗ block esPtr 2080 ∗
     ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960) ⊢
      UnchunkedCt1SentOwn block dst .full u := by
  dsimp only
  have hhdr_pack := pack_cap_vec block (dst + 0x30#64) hdrPtr hdrCap 64 hdr
    (by bv_omega) hhdr_len (by omega) hhdr_ge hhdr_lt hhdr_ne hhdr_bnd
  have hes_pack := pack_exact_vec block (dst + 0x48#64) esPtr 2080 es
    (by bv_omega) hes_len (by decide) (by decide) hes_ne hes_bnd
  have hct1_pack := pack_exact_vec block (dst + 0x60#64) ct1Ptr 960 ct1
    (by bv_omega) hct1_len (by decide) (by decide) hct1_ne hct1_bnd
  simp only [BitVec.add_assoc] at hhdr_pack hes_pack hct1_pack
  unfold UnchunkedCt1SentOwn
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block dst .full auth ∗
    (ptsToU64 (dst + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗
     ptsToU64 (dst + 0x38#64) .full hdrPtr ∗ ptsToU64 (dst + 0x40#64) .full 64#64 ∗
     ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ block hdrPtr hdrCap) ∗
    (ptsToU64 (dst + 0x48#64) .full 0x820#64 ∗ ptsToU64 (dst + 0x50#64) .full esPtr ∗
     ptsToU64 (dst + 0x58#64) .full 0x820#64 ∗ ptsTo esPtr .full es ∗ block esPtr 2080) ∗
    (ptsToU64 (dst + 0x60#64) .full 0x3c0#64 ∗ ptsToU64 (dst + 0x68#64) .full ct1Ptr ∗
     ptsToU64 (dst + 0x70#64) .full 0x3c0#64 ∗ ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960) ∗
    ptsToU64 (dst + 0x78#64) .full epoch) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono hhdr_pack (sepConj_mono hes_pack (sepConj_mono hct1_pack Entails.rfl)))) ?_
  exact pure_sepConj_intro_left hdst Entails.rfl
private theorem ct1Sampled_cmn1_false {F : ShaCompress}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    ((statesTagWord (.ct1Sampled s) + 1#64) == 0#64) = false := by
  rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord] <;> decide
private theorem step_tag64_ne2_072c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0) (enc0 : PolyEncoder) (rb : MachineRegs) (hsp : rb.sp = sp)
    {post : BitVec 64 → SepProp}
    (hk : ∀ rb' : MachineRegs, rb'.sp = sp → CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0738#64)
        (ctx ∗ regsOwn rb' ∗ PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 ∗ R) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x072c#64)
      (ctx ∗ regsOwn rb ∗ PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 ∗ R) post := by
  have hcode := ctx_send_code hctx
  have hrb : rb = { rb with sp := sp } := by cases rb; subst hsp; rfl
  rw [hrb]
  unfold PolyEncoderTag64Own
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ pad1, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad1 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbnd, hpad1⟩ => ?_
  cases hs : enc0.s with
  | points pts =>
    dsimp only
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine Reaches.pure_left fun hpts16 => ?_
    sym_steps to 0x0738
    sym_bind_regs rb'
    refine Reaches.mono_pre ?_ (hk rb' rfl (by dsimp [rb']; constructor <;> simp [hsp]))
    have hpack : (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗
        ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗
        ptsToU64 (sp + 0x1be0#64) .full 0#64 ∗
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.PointSliceOwn block (sp + 0x1be0#64 + 8#64) .full pts) ⊢
        PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 := by
      unfold PolyEncoderTag64Own; rw [hs]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨hbnd, hpad1⟩
        (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (pure_sepConj_intro_left hpts16 Entails.rfl))))
    dsimp only [ptsToU64] at hpack ⊢
    sep_rw [hpack]; sep_perm
  | polys polys =>
    dsimp only
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine Reaches.pure_left fun hpolys16 => ?_
    sym_steps to 0x0738
    sym_bind_regs rb'
    refine Reaches.mono_pre ?_ (hk rb' rfl (by dsimp [rb']; constructor <;> simp [hsp]))
    have hpack : (ptsToU32 (sp + 0x1be0#64 + 0x188#64) .full enc0.idx ∗
        ptsTo (sp + 0x1be0#64 + 0x18c#64) .full pad1 ∗
        ptsToU64 (sp + 0x1be0#64) .full 1#64 ∗
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.PolySliceOwn block (sp + 0x1be0#64 + 8#64) .full polys) ⊢
        PolyEncoderTag64Own block (sp + 0x1be0#64) .full enc0 := by
      unfold PolyEncoderTag64Own; rw [hs]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨hbnd, hpad1⟩
        (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (pure_sepConj_intro_left hpolys16 Entails.rfl))))
    dsimp only [ptsToU64] at hpack ⊢
    sep_rw [hpack]; sep_perm

/-! ## 2. Phase 2 (`0x0694..0x0944 -> SendChainAt0c00`) -/

set_option maxHeartbeats 400000 in
private theorem header_received_0694_to_0738 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr epoch hdrPtr esPtr ssPtr ct1TmpPtr infoPtr secPtr : BitVec 64) (secCap physCur slotsCur calleeStack callocStack : Nat)
    (a0 a1 a2 ct1 ssBs infoBs : List (BitVec 8)) (enc0 : PolyEncoder) (rb0 rb : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (ha0_len : a0.length = 16) (ha1_len : a1.length = 16) (ha2_len : a2.length = 16)
    (hct1_len : ct1.length = 960) (_hct1_ne : ct1TmpPtr ≠ 0#64) (_hct1_bnd : ct1TmpPtr.toNat + 960 ≤ 2 ^ 64)
    (hss_len : ssBs.length = 32) (hss_ne : ssPtr ≠ 0#64) (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hinfo_len : infoBs.length = 41) (hinfo_ne : infoPtr ≠ 0#64) (hinfo_bnd : infoPtr.toNat + 41 ≤ 2 ^ 64)
    (henc : PolyEncoder.encodeBytes ct1 = .ok (.ok enc0)) (hpa_req : mallocPhysCost 960 + B.encodeBytesPhys 960 ≤ physCur)
    (hsa_req : mallocSlotsCost 960 + B.encodeBytesSlots 960 ≤ slotsCur)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsimd0 : SimdCalleeSaved rb0 rb)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = ssPtr) (hx21 : rb.x21 = hdrPtr) (hx22 : rb.x22 = epoch)
    (hx24 : rb.x24 = esPtr) (hx25 : rb.x25 = ct1TmpPtr) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx27 : rb.x27 = 64#64) (hx28 : rb.x28 = infoPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    {post : BitVec 64 → SepProp}
    (hk : ∀ (rb_738 : MachineRegs) (ct1KeepPtr : BitVec 64) (physAfter slotsAfter : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb_738.sp = sp → SimdCalleeSaved rb0 rb_738 → rb_738.x19 = sretPtr → rb_738.x21 = hdrPtr →
      rb_738.x22 = epoch → rb_738.x24 = esPtr → rb_738.x25 = ct1TmpPtr → rb_738.x26 = sp + 0x1260#64 →
      rb_738.x27 = ct1KeepPtr → rb_738.x29 = rb0.sp - 0x60#64 →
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
         m.Heap physAfter slotsAfter ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0694#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit (sp + 0xff0#64) 48 ∗
       ptsTo (sp + 0x1060#64) .full a0 ∗ ptsTo (sp + 0x1070#64) .full a1 ∗ ptsTo (sp + 0x1080#64) .full a2 ∗
       ptsToUninit (sp + 0x1260#64) 48 ∗ ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1be0#64) 0x190 ∗
       ptsToU64 (sp + 0x1d70#64) .full (BitVec.ofNat 64 secCap) ∗ ptsToU64 (sp + 0x1d78#64) .full secPtr ∗
       ptsToU64 (sp + 0x1d80#64) .full 32#64 ∗ ptsToUninit (sp + 0x1d88#64) (0x1f00 - 0x1d88) ∗
       ptsTo ssPtr .full ssBs ∗ m.Block ssPtr 32 ∗ ptsTo infoPtr .full infoBs ∗ m.Block infoPtr 41 ∗
       ptsTo ct1TmpPtr .full ct1 ∗ m.Heap physCur slotsCur ∗ R_frame) post := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_na := hpl.no_veneers spqrSendCoinsAtom.id 0x06ac; have hven_al := hpl.no_veneers spqrSendCoinsAtom.id 0x06b8
  have hven_mc0 := hpl.no_veneers spqrSendCoinsAtom.id 0x06cc; have hven_da1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0704
  have hven_da2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0714; have hven_eb := hpl.no_veneers spqrSendCoinsAtom.id 0x0728
  unfold headerReceivedArmStack at hstack; simp only [Nat.max_le] at hstack
  have hsn_al : m.mallocStackNeed ≤ calleeStack := hstack.2.2.2.1
  have hsn_eb : B.encodeBytesStack ≤ calleeStack := hstack.2.2.2.2.2.2.1
  have hsn_fr : m.freeStackNeed ≤ calleeStack := hstack.2.2.2.2.2.2.2.2
  have hrb_in :
      rb = { rb with sp := sp, x19 := sretPtr, x20 := ssPtr, x21 := hdrPtr, x22 := epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := 64#64, x28 := infoPtr, x29 := rb0.sp - 0x60#64 } := by
    cases rb; dsimp only [sp] at *; subst_vars; rfl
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
  sym_call (deps.runtime.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx); have hs1 := simd_call hsimd0 hcs; sym_steps
  sym_call (deps.runtime.rust_alloc_ok m physCur slotsCur hrt_ctx hm); have hs2 := simd_call hs1 hcs; sym_branch hcbz_keep
  · simp only [beq_iff_eq] at hcbz_keep; simp only [hcbz_keep, ne_eq, not_true_eq_false, false_and]
    exact Reaches.mono_pre (by sep_frame : _ ⊢ ⌜False⌝ ∗ emp) (Reaches.pure_left False.elim)
  · sym_bind_regs rb_al; generalize hkeep_ptr : rb_al.x0 = ct1KeepPtr; dsimp only [rb_al] at hkeep_ptr ⊢; clear rb_al; rw [hkeep_ptr]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜ct1KeepPtr ≠ 0#64 ∧ ct1KeepPtr.toNat % 16 = 0 ∧ ct1KeepPtr.toNat + 960 ≤ USER_VA_LIMIT ∧ ct1KeepPtr.toNat + 960 ≤ 2 ^ 64⌝ ∗ _)
      (Reaches.pure_left fun ⟨hkeep_ne, _, _, hkeep_bnd⟩ => ?_)
    let pa1 := physCur - mallocPhysCost 960; let sa1 := slotsCur - mallocSlotsCost 960
    sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full ct1 hpl hctx); have hs3 := simd_call hs2 hcs
    have hsec_pair_len : (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr).length = 16 := by simp
    sym_steps; rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len, Carbon.Pure.leBytes128_append]
    refine reaches_forget_ptsTo infoPtr 41 (by sep_cancel; exact Entails.rfl) hinfo_len ?_
    sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm infoPtr 41 pa1 sa1); have hs4 := simd_call hs3 hcs; sym_steps
    refine reaches_forget_ptsTo ssPtr 32 (by sep_cancel; exact Entails.rfl) hss_len ?_
    sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm ssPtr 32 pa1 sa1); have hs5 := simd_call hs4 hcs; sym_steps
    have _heb_x1 : BitVec.zeroExtend 64 (BitVec.truncate 32 960#64) = BitVec.ofNat 64 ct1.length := by rw [hct1_len]; rfl
    have _heb_x1' : (960#64 : BitVec 64) = BitVec.ofNat 64 ct1.length := by rw [hct1_len]
    have _heb_p : B.encodeBytesPhys 960 ≤ pa1 := by dsimp [pa1] at *; omega
    have _heb_s : B.encodeBytesSlots 960 ≤ sa1 := by dsimp [pa1, sa1] at *; omega
    have hcall_eb := extra.poly_encode_bytes_tag64_ok (sp + 0x1be0#64) ct1TmpPtr .full ct1 (.ok enc0) pa1 sa1
    rw [hct1_len] at hcall_eb; sym_call hcall_eb; have hs6 := simd_call hs5 hcs
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun physAfter => ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun slotsAfter => ?_
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ⌜pa1 - B.encodeBytesPhys 960 ≤ physAfter ∧ sa1 - B.encodeBytesSlots 960 ≤ slotsAfter⌝ ∗ _)
      (Reaches.pure_left fun ⟨hpa_fin, hsa_fin⟩ => ?_)
    dsimp only [PolyEncoderEncodeResTag64Own]; sym_bind_regs rb_eb; sep_rw [(rfl : ctx = ctx)]
    refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (step_tag64_ne2_072c hctx hsp_al16 enc0 rb_eb rfl fun rb_738 hsp_738 hcs_738 => ?_)
    have hs7 := simd_call hs6 hcs_738
    refine reaches_forget_ptsTo (sp + 0x1d70#64) 16 (by sep_cancel; exact Entails.rfl) hsec_pair_len ?_
    refine reaches_forget_ptsTo (sp + 0x1d80#64) 8 (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (by simp) ?_
    have hm_1d70 : (ptsToUninit (sp + 0x1d70#64) 16 ∗ ptsToUninit (sp + 0x1d80#64) 8 ∗ ptsToUninit (sp + 0x1d88#64) (0x1f00 - 0x1d88)) = ptsToUninit (sp + 0x1d70#64) 0x190 := by
      symm; (conv => lhs; rw [show (0x190 : Nat) = 16 + (8 + (0x1f00 - 0x1d88)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hm_1d70]; sep_rw [(rfl : ctx = ctx)]
    refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
      (hk rb_738 ct1KeepPtr physAfter slotsAfter hsp_738 hs7
        (hcs_738.x19_eq.trans (by dsimp only [rb_eb])) (hcs_738.x21_eq.trans (by dsimp only [rb_eb]))
        (hcs_738.x22_eq.trans (by dsimp only [rb_eb])) (hcs_738.x24_eq.trans (by dsimp only [rb_eb]))
        (hcs_738.x25_eq.trans (by dsimp only [rb_eb])) (hcs_738.x26_eq.trans (by dsimp only [rb_eb]))
        (hcs_738.x27_eq.trans (by dsimp only [rb_eb])) (hcs_738.x29_eq.trans (by dsimp only [rb_eb]))
        hkeep_ne hkeep_bnd hpa_fin hsa_fin)
set_option maxHeartbeats 400000 in
private theorem header_received_0738_to_07c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr hdrPtr esPtr ct1TmpPtr ct1KeepPtr : BitVec 64)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64) (paEnc saEnc calleeStack callocStack : Nat)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (auth' : Authenticator) (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (rb0 rb_738 : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hwf_enc0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0)
    (hnc_pa : B.nextChunkPhys ≤ paEnc) (hnc_sa : B.nextChunkSlots ≤ saEnc)
    (hnc : PolyEncoder.nextChunk enc0 = .ok (enc1, chunk))
    (hsp_738 : rb_738.sp = rb0.sp - 0x1f80#64) (hs7 : SimdCalleeSaved rb0 rb_738)
    (hx19 : rb_738.x19 = sretPtr) (hx21 : rb_738.x21 = hdrPtr) (hx22 : rb_738.x22 = s.uc.epoch)
    (hx24 : rb_738.x24 = esPtr) (hx25 : rb_738.x25 = ct1TmpPtr) (hx26 : rb_738.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx27 : rb_738.x27 = ct1KeepPtr) (hx29 : rb_738.x29 = rb0.sp - 0x60#64) {post : BitVec 64 → SepProp}
    (hk : ∀ (rb_7c4 : MachineRegs) (paAfter saAfter : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb_7c4.sp = sp → SimdCalleeSaved rb0 rb_7c4 → rb_7c4.x19 = sretPtr → rb_7c4.x21 = hdrPtr →
      rb_7c4.x22 = s.uc.epoch → rb_7c4.x24 = esPtr → rb_7c4.x25 = ct1TmpPtr → rb_7c4.x26 = sp + 0x1260#64 →
      rb_7c4.x27 = ct1KeepPtr → rb_7c4.x28 = sp + 0x1260#64 → rb_7c4.x29 = rb0.sp - 0x60#64 →
      paEnc - B.nextChunkPhys ≤ paAfter → saEnc - B.nextChunkSlots ≤ saAfter →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x07c4#64)
        (ctx ∗ regsOwn rb_7c4 ∗ StackBelow sp calleeStack ∗
         ptsToUninit (sp + 0x9a8#64) 0x190 ∗ ptsToUninit (sp + 0xff0#64) 48 ∗ ptsToUninit (sp + 0x1060#64) 0x1c0 ∗
         PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc1 ∗ AuthenticatorOwn m.Block (sp + 0x13f0#64) .full auth' ∗
         ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) ∗ PolyDecoderOwn m.Block (sp + 0x1470#64) .full s.receiving_ek ∗
         ChunkOwn (sp + 0x1600#64) .full chunk ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
         SpqrOnceStorageInv pl ∗ m.Heap paAfter saAfter ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth'.rootKey.length cap1 ptr1 auth'.macKey.length
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0738#64)
      (ctx ∗ regsOwn rb_738 ∗ StackBelow sp calleeStack ∗ PolyDecoderOwn m.Block (sp + 0x9a8#64) .full s.receiving_ek ∗
       ptsTo (sp + 0xff0#64) .full a0 ∗ ptsTo (sp + 0x1000#64) .full a1 ∗ ptsTo (sp + 0x1010#64) .full a2 ∗
       ptsTo (sp + 0x1060#64) .full a0 ∗ ptsTo (sp + 0x1070#64) .full a1 ∗ ptsTo (sp + 0x1080#64) .full a2 ∗
       ptsToUninit (sp + 0x1090#64) (0x1220 - 0x1090) ∗
       ptsTo (sp + 0x1260#64) .full a0 ∗ ptsTo (sp + 0x1270#64) .full a1 ∗ ptsTo (sp + 0x1280#64) .full a2 ∗
       ptsToUninit (sp + 0x1290#64) (0x1600 - 0x1290) ∗ ptsToUninit (sp + 0x1600#64) 0x22 ∗
       PolyEncoderTag64Own m.Block (sp + 0x1be0#64) .full enc0 ∗ ptsToUninit (sp + 0x1d70#64) 0x190 ∗
       AuthHeapOwn m.Block auth' cap0 ptr0 cap1 ptr1 ∗
       SpqrOnceStorageInv pl ∗ m.Heap paEnc saEnc ∗ R_frame) post := by
  intro sp; dsimp only; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_mc1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0750; have hven_nc := hpl.no_veneers spqrSendCoinsAtom.id 0x0768
  have hven_mc2 := hpl.no_veneers spqrSendCoinsAtom.id 0x0780; have hven_mc3 := hpl.no_veneers spqrSendCoinsAtom.id 0x07a8
  have hven_mc4 := hpl.no_veneers spqrSendCoinsAtom.id 0x07c0
  unfold headerReceivedArmStack at hstack; simp only [Nat.max_le] at hstack
  have hsn_nc : B.nextChunkStack ≤ calleeStack := hstack.2.2.2.2.2.2.2.1
  set a0 := (AuthHdrChunks cap0 ptr0 auth'.rootKey.length cap1 ptr1 auth'.macKey.length).1
  set a1 := (AuthHdrChunks cap0 ptr0 auth'.rootKey.length cap1 ptr1 auth'.macKey.length).2.1
  set a2 := (AuthHdrChunks cap0 ptr0 auth'.rootKey.length cap1 ptr1 auth'.macKey.length).2.2
  have ha0_len : a0.length = 16 := by simp [a0, AuthHdrChunks]
  have ha1_len : a1.length = 16 := by simp [a1, AuthHdrChunks]
  have ha2_len : a2.length = 16 := by simp [a2, AuthHdrChunks]
  have hc_1090 : ptsToUninit (sp + 0x1090#64) (0x1220 - 0x1090) =
      (ptsToUninit (sp + 0x1090#64) (0x11f0 - 0x1090) ∗ ptsToUninit (sp + 0x11f0#64) 16 ∗ ptsToUninit (sp + 0x1200#64) 16 ∗ ptsToUninit (sp + 0x1210#64) 16) := by
    (conv => lhs; rw [show (0x1220 - 0x1090 : Nat) = (0x11f0 - 0x1090) + (16 + (16 + 16)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1290 : ptsToUninit (sp + 0x1290#64) (0x1600 - 0x1290) =
      (ptsToUninit (sp + 0x1290#64) (0x1420 - 0x1290) ∗ ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) ∗ ptsToUninit (sp + 0x1470#64) 0x190) := by
    (conv => lhs; rw [show (0x1600 - 0x1290 : Nat) = (0x1420 - 0x1290) + ((0x1470 - 0x1420) + 0x190) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hc_1090, hc_1290]
  have hrb_738 :
      rb_738 = { rb_738 with sp := sp, x19 := sretPtr, x21 := hdrPtr, x22 := s.uc.epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := ct1KeepPtr, x29 := rb0.sp - 0x60#64 } := by
    cases rb_738; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_738]; clear hrb_738
  refine reaches_reloc_unpack (src := sp + 0x1be0#64) (relocatable_polyEncoderTag64Own m.Block enc0)
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc0 H_enc0 hlen_enc0 hpack_enc0 => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc0 hpl hctx); have hs8 := simd_call hs7 hcs
  refine reaches_forget_ptsTo (sp + 0x1be0#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc0 ?_
  sep_rw [hpack_enc0 (sp + 0x1d70#64) (by dsimp [sp]; bv_omega)]; sym_steps
  have hpre_nc : (SpqrOnceStorageInv pl ∗ m.Heap paEnc saEnc) ⊢ NextChunkExtraPre pl m.Heap B paEnc saEnc :=
    pure_sepConj_intro_left ⟨hnc_pa, hnc_sa⟩ Entails.rfl
  sep_rw [hpre_nc]
  sym_call (extra.poly_next_chunk_tag64_ok (sp + 0x1d70#64) (sp + 0x1600#64) enc0 enc1 chunk paEnc saEnc hwf_enc0 hnc); have hs9 := simd_call hs8 hcs
  dsimp only [NextChunkExtraPost]
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun paAfter => ?_
  repeat (first | rw [sepExists_sepConj_left] | rw [sepExists_sepConj_right])
  refine Reaches.exists_left fun saAfter => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜paEnc - B.nextChunkPhys ≤ paAfter ∧ saEnc - B.nextChunkSlots ≤ saAfter⌝ ∗ _)
    (Reaches.pure_left fun ⟨hpa_nc, hsa_nc⟩ => ?_)
  refine reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) ha0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) ha1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1080#64) 16 (by sep_cancel; exact Entails.rfl) ha2_len ?_
  have hm_1060 : (ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 16 ∗ ptsToUninit (sp + 0x1090#64) (0x11f0 - 0x1090)) = ptsToUninit (sp + 0x1060#64) 0x190 := by
    symm; (conv => lhs; rw [show (0x190 : Nat) = 16 + (16 + (16 + (0x11f0 - 0x1090))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_1060]
  refine reaches_reloc_unpack (src := sp + 0x1d70#64) (relocatable_polyEncoderTag64Own m.Block enc1)
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_enc1 H_enc1 hlen_enc1 hpack_enc1 => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_enc1 hpl hctx); have hs10 := simd_call hs9 hcs
  refine reaches_forget_ptsTo (sp + 0x1d70#64) 0x190 (by sep_cancel; exact Entails.rfl) hlen_enc1 ?_
  sep_rw [hpack_enc1 (sp + 0x1060#64) (by dsimp [sp]; bv_omega)]
  refine reaches_reloc_unpack (src := sp + 0x9a8#64) (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_dec H_dec hlen_dec hpack_dec => ?_
  sym_steps; rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len, leBytes128_word128_exact ha2_len]
  sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_dec hpl hctx); have hs11 := simd_call hs10 hcs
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
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_1c0 hpl hctx); have hs12 := simd_call hs11 hcs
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
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
    (hk rb_7c4 paAfter saAfter ?_ (by dsimp [rb_7c4]; exact simd_eq hs12) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpa_nc hsa_nc)
  all_goals rfl
set_option maxHeartbeats 400000 in
private theorem header_received_07c4_to_0834 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr hdrPtr esPtr ct1TmpPtr ct1KeepPtr secPtr : BitVec 64)
    (hdrCap secCap physAfter slotsAfter calleeStack callocStack : Nat)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (ct1 es : List (BitVec 8)) (auth' : Authenticator) (enc1 : PolyEncoder)
    (rb0 rb_7c4 : MachineRegs) (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hhdr_len : s.uc.hdr.length = 64) (hhdr_ge : 64 ≤ hdrCap) (hhdr_lt : hdrCap < 2 ^ 63)
    (hhdr_ne : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_len : es.length = 2080) (hes_ne : esPtr ≠ 0#64) (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hct1_len : ct1.length = 960) (_hct1_ne : ct1TmpPtr ≠ 0#64) (_hct1_bnd : ct1TmpPtr.toNat + 960 ≤ 2 ^ 64)
    (hkeep_ne : ct1KeepPtr ≠ 0#64) (hkeep_bnd : ct1KeepPtr.toNat + 960 ≤ 2 ^ 64)
    (hsp_7c4 : rb_7c4.sp = rb0.sp - 0x1f80#64) (hs12 : SimdCalleeSaved rb0 rb_7c4)
    (hx19 : rb_7c4.x19 = sretPtr) (hx21 : rb_7c4.x21 = hdrPtr) (hx22 : rb_7c4.x22 = s.uc.epoch)
    (hx24 : rb_7c4.x24 = esPtr) (hx25 : rb_7c4.x25 = ct1TmpPtr) (hx26 : rb_7c4.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx27 : rb_7c4.x27 = ct1KeepPtr) (hx28 : rb_7c4.x28 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx29 : rb_7c4.x29 = rb0.sp - 0x60#64)
    {post : BitVec 64 → SepProp}
    (hk : ∀ (rb_834 : MachineRegs) (bs_sb : List (BitVec 8)) (H_sb : SepProp),
      let sp := rb0.sp - 0x1f80#64
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := es, ct1 := ct1 },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      rb_834.sp = sp → SimdCalleeSaved rb0 rb_834 → rb_834.x19 = sretPtr →
      rb_834.x20 = statesTagWord (.ct1Sampled s') → rb_834.x22 = s.uc.epoch →
      rb_834.x26 = sp + 0x1260#64 → rb_834.x28 = sp + 0x1260#64 → rb_834.x29 = rb0.sp - 0x60#64 →
      bs_sb.length = 0x398 →
      (∀ dst, dst.toNat + 0x398 ≤ 2 ^ 64 → (ptsTo dst .full bs_sb ∗ H_sb) ⊢ StatesBodyOwn m.Block dst .full (.ct1Sampled s')) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0834#64)
        (ctx ∗ regsOwn rb_834 ∗ StackBelow sp calleeStack ∗
         ptsToUninit (sp + 0x20#64) 16 ∗ ptsTo (sp + 0x190#64) .full bs_sb ∗ H_sb ∗
         ptsToUninit (sp + 0x1260#64) 0x3a0 ∗
         ptsToU64 (sp + 0x1628#64) .full (BitVec.ofNat 64 secCap) ∗ ptsToU64 (sp + 0x1630#64) .full secPtr ∗
         ptsTo (sp + 0x1638#64) .full (leBytes64 32#64 ++ leBytes64 s.uc.epoch) ∗
         ptsToUninit (sp + 0x1bc0#64) 24 ∗ m.Heap physAfter slotsAfter ∗ R_frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x07c4#64)
      (ctx ∗ regsOwn rb_7c4 ∗ StackBelow sp calleeStack ∗
       ptsToU64 (sp + 0x20#64) .full 64#64 ∗ ptsToU64 (sp + 0x28#64) .full (BitVec.ofNat 64 hdrCap) ∗
       ptsToUninit (sp + 0x190#64) 0x398 ∗
       PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc1 ∗ AuthenticatorOwn m.Block (sp + 0x13f0#64) .full auth' ∗
       ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) ∗ PolyDecoderOwn m.Block (sp + 0x1470#64) .full s.receiving_ek ∗
       ptsToUninit (sp + 0x1628#64) 32 ∗
       ptsTo (sp + 0x1bc0#64) .full (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) ∗
       ptsTo (sp + 0x1bd0#64) .full (leBytes64 32#64) ∗
       ptsTo hdrPtr .full s.uc.hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ m.Block hdrPtr hdrCap ∗
       ptsTo esPtr .full es ∗ m.Block esPtr 2080 ∗ ptsTo ct1KeepPtr .full ct1 ∗ m.Block ct1KeepPtr 960 ∗
       ptsTo ct1TmpPtr .full ct1 ∗ m.Block ct1TmpPtr 960 ∗ m.Heap physAfter slotsAfter ∗ R_frame) post := by
  intro sp; have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven_da3 := hpl.no_veneers spqrSendCoinsAtom.id 0x081c; have hven_mc5 := hpl.no_veneers spqrSendCoinsAtom.id 0x0830
  unfold headerReceivedArmStack at hstack; simp only [Nat.max_le] at hstack
  have hsn_fr : m.freeStackNeed ≤ calleeStack := hstack.2.2.2.2.2.2.2.2
  have hc_1420 : ptsToUninit (sp + 0x1420#64) (0x1470 - 0x1420) =
      (ptsToUninit (sp + 0x1420#64) 8 ∗ ptsToUninit (sp + 0x1428#64) 8 ∗ ptsToUninit (sp + 0x1430#64) 8 ∗
       ptsToUninit (sp + 0x1438#64) 8 ∗ ptsToUninit (sp + 0x1440#64) 8 ∗ ptsToUninit (sp + 0x1448#64) 8 ∗
       ptsToUninit (sp + 0x1450#64) 8 ∗ ptsToUninit (sp + 0x1458#64) 8 ∗ ptsToUninit (sp + 0x1460#64) 8 ∗
       ptsToUninit (sp + 0x1468#64) 8) := by
    (conv => lhs; rw [show (0x1470 - 0x1420 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8)))))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hc_1628 : ptsToUninit (sp + 0x1628#64) 32 = (ptsToUninit (sp + 0x1628#64) 16 ∗ ptsToUninit (sp + 0x1638#64) 8 ∗ ptsToUninit (sp + 0x1640#64) 8) := by
    (conv => lhs; rw [show (32 : Nat) = 16 + (8 + 8) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hc_1420, hc_1628]
  have hrb_7c4 :
      rb_7c4 = { rb_7c4 with sp := sp, x19 := sretPtr, x21 := hdrPtr, x22 := s.uc.epoch, x24 := esPtr, x25 := ct1TmpPtr, x26 := sp + 0x1260#64, x27 := ct1KeepPtr, x28 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_7c4; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_7c4]; clear hrb_7c4
  sym_steps; rw [Carbon.Pure.leBytes128_append]
  refine reaches_forget_ptsTo ct1TmpPtr 960 (by sep_cancel; exact Entails.rfl) hct1_len ?_
  sym_call (ctx_dealloc_no_refund_ok m deps.runtime hrt_ctx hm ct1TmpPtr 960 physAfter slotsAfter); have hs13 := simd_call hs12 hcs
  have hpack_uc := pack_unchunked_ct1_sent (F := F) m.Block (sp + 0x13f0#64) auth' hdrCap hdrPtr esPtr ct1KeepPtr s.uc.hdr es ct1 s.uc.epoch
    (by dsimp [sp]; bv_omega) hhdr_len hhdr_ge hhdr_lt hhdr_ne hhdr_bnd hes_len hes_ne hes_bnd hct1_len hkeep_ne hkeep_bnd
  simp only [BitVec.add_assoc] at hpack_uc; dsimp only [ptsToU64] at hpack_uc; sep_rw [hpack_uc]
  let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
    { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := es, ct1 := ct1 },
      sending_ct1 := enc1, receiving_ek := s.receiving_ek }
  have hpack_st : (PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc1 ∗ UnchunkedCt1SentOwn m.Block (sp + 0x13f0#64) .full s'.uc ∗
       PolyDecoderOwn m.Block (sp + 0x1470#64) .full s.receiving_ek) ⊢ StatesOwn m.Block (sp + 0x1260#64) .full (.ct1Sampled s') := by
    unfold StatesOwn; dsimp only [s']
    rw [show sp + 0x1260#64 + 0x190#64 = sp + 0x13f0#64 by bv_omega, show sp + 0x1260#64 + 0x210#64 = sp + 0x1470#64 by bv_omega]
    exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
  have hsplit_st := Entails.trans hpack_st ((statesOwn_iff_tag_and_body m.Block (sp + 0x1260#64) .full (.ct1Sampled s') (by dsimp [sp]; bv_omega)).1)
  rw [show sp + 0x1260#64 + 8#64 = sp + 0x1268#64 by bv_omega] at hsplit_st; sep_rw [hsplit_st]
  refine reaches_reloc_unpack (src := sp + 0x1268#64) (relocatable_statesBodyOwn m.Block (.ct1Sampled s'))
    (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs_sb H_sb hlen_sb hpack_sb => ?_
  sym_steps; sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_sb hpl hctx); have hs14 := simd_call hs13 hcs
  have hp_1628 := (ptsToU64_pair_eq_ptsTo16 (sp + 0x1628#64) (BitVec.ofNat 64 secCap) secPtr).symm
  rw [show sp + 0x1628#64 + 8#64 = sp + 0x1630#64 by bv_omega] at hp_1628; sep_rw [Entails.of_eq hp_1628]
  have hp_1638 := ptsToU64_pair_eq_ptsTo16 (sp + 0x1638#64) 32#64 s.uc.epoch
  rw [show sp + 0x1638#64 + 8#64 = sp + 0x1640#64 by bv_omega] at hp_1638; dsimp only [ptsToU64] at hp_1638; sep_rw [Entails.of_eq hp_1638]
  refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by simp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x28#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1260#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1268#64) 0x398 (by sep_cancel; exact Entails.rfl) hlen_sb ?_
  refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1bd0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hm_20 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit (sp + 0x28#64) 8) = ptsToUninit (sp + 0x20#64) 16 := by
    symm; (conv => lhs; rw [show (16 : Nat) = 8 + 8 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  have hm_1260_all : (ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 0x398) = ptsToUninit (sp + 0x1260#64) 0x3a0 := by
    symm; (conv => lhs; rw [show (0x3a0 : Nat) = 8 + 0x398 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  have hm_1bc0 : (ptsToUninit (sp + 0x1bc0#64) 16 ∗ ptsToUninit (sp + 0x1bd0#64) 8) = ptsToUninit (sp + 0x1bc0#64) 24 := by
    symm; (conv => lhs; rw [show (24 : Nat) = 16 + 8 by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_20]; sep_rw [Entails.of_eq hm_1260_all]; sep_rw [Entails.of_eq hm_1bc0]
  sym_bind_regs rb_834; sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel))
    (hk rb_834 bs_sb H_sb ?_ (by dsimp [rb_834]; exact simd_eq hs14) ?_ ?_ ?_ ?_ ?_ ?_ hlen_sb hpack_sb)
  all_goals rfl
set_option maxHeartbeats 400000 in
theorem header_received_phase2_from_0694 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack callocStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (ct1 es secret : List (BitVec 8)) (auth' : Authenticator) (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (_hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hstack : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hsend_eq :
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := es, ct1 := ct1 },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      let sOut : V1Send spqrPolyApi (spqrAuthApi F) :=
        { state := .ct1Sampled s', msg := { epoch := s.uc.epoch, payload := .ct1 chunk },
          key := some { epoch := s.uc.epoch, secret := secret } }
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false)
    {post : BitVec 64 → SepProp}
    (hk : ∀ rbOut,
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := es, ct1 := ct1 },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      let sOut : V1Send spqrPolyApi (spqrAuthApi F) :=
        { state := .ct1Sampled s', msg := { epoch := s.uc.epoch, payload := .ct1 chunk },
          key := some { epoch := s.uc.epoch, secret := secret } }
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rbOut stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0694#64)
      (ctx ∗ HeaderReceivedAt0694 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rb stPb s ct1 es secret auth' enc0 enc1 chunk) post := by
  have hcode := ctx_send_code hctx; have hlog_pts := maxLogOff_ptsTo_with_bound deps.ctx_max_log
  have hlog_pure : ∀ R : SepProp, (ctx ∗ R) ⊢ ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ctx ∗ R) := by
    intro R
    have hp : (ctx ∗ (⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ emp)) ∗ R =
        ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ctx ∗ R) := by rw [Carbon.sepConj_emp]; sep_perm
    exact Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hlog_pts (by sep_cancel))))) (Entails.of_eq hp)
  refine Reaches.mono_pre (hlog_pure _) (Reaches.pure_left fun hlog_bnd => ?_); clear hlog_pure
  unfold HeaderReceivedAt0694; dsimp only; rw [sepConj_comm]
  repeat (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  rename_i physCur slotsCur hdrCap secCap hdrPtr esPtr ssPtr ct1TmpPtr infoPtr secPtr ssBs infoBs
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp_al, hsp_cap, hsimd0, hx19, hx20, hx21, hx22, hx24,
    hx25, hx26, hx27, hx28, hx29, hsret_al, hsret_bnd, hhdr_len, hct1_len, hes_len, hsec_len,
    hss_len, hinfo_len, hhdr_ge, hhdr_lt, hhdr_ne, hhdr_bnd, hsec_ge, hsec_lt, hsec_ne, hsec_bnd,
    hes_ne, hes_bnd, hss_ne, hss_bnd, hct1_ne, hct1_bnd, hinfo_ne, hinfo_bnd,
    henc, hnc, hrem_p, hrem_s, hpa_cur, hsa_cur⟩ => ?_
  rw [sepConj_comm]; set sp := rb0.sp - 0x1f80#64
  have hsp_al16 : sp.toNat % 16 = 0 := by clear * - hsp_al hsp_cap; dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by clear * - hsp_cap; dsimp [sp]; bv_omega
  have hven_mc6 := hpl.no_veneers spqrSendCoinsAtom.id 0x0928
  sep_rw [authenticatorOwn_to_chunks m.Block (sp + 0x1060#64) auth']
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ cap0 ptr0 cap1 ptr1, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ptr0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap1 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ptr1 => ?_
  dsimp only; rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, ha0_len, ha1_len, ha2_len⟩ => ?_
  rw [show sp + 0x1060#64 + 16#64 = sp + 0x1070#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x1060#64 + 32#64 = sp + 0x1080#64 by simp only [BitVec.add_assoc]; rfl]
  have hcarve_lo : ptsToUninit (sp + 0xb0#64) (0x9a8 - 0xb0) =
      (ptsToUninit (sp + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (sp + 0x190#64) 0x398 ∗
       ptsToUninit (sp + 0x528#64) (0x550 - 0x528) ∗ ptsToUninit (sp + 0x550#64) 16 ∗
       ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 2 ∗ ptsToUninit (sp + 0x572#64) 4 ∗
       ptsToUninit (sp + 0x576#64) (0x580 - 0x576) ∗ ptsToUninit (sp + 0x580#64) 16 ∗
       ptsToUninit (sp + 0x590#64) 0x398 ∗ ptsToUninit (sp + 0x928#64) (0x9a8 - 0x928)) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x9a8 - 0xb0 : Nat) = (0x190 - 0xb0) + (0x398 + ((0x550 - 0x528) + (16 + (16 + (2 + (4 + ((0x580 - 0x576) + (16 + (0x398 + (0x9a8 - 0x928)))))))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hcarve_fe0 : ptsToUninit (sp + 0xfe0#64) (0x1060 - 0xfe0) =
      (ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 48 ∗ ptsToUninit (sp + 0x1020#64) (0x1060 - 0x1020)) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x1060 - 0xfe0 : Nat) = 16 + (48 + (0x1060 - 0x1020)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hcarve_mid : ptsToUninit (sp + 0x1090#64) (0x1d70 - 0x1090) =
      (ptsToUninit (sp + 0x1090#64) (0x1220 - 0x1090) ∗ ptsToUninit (sp + 0x1220#64) (0x1260 - 0x1220) ∗
       ptsToUninit (sp + 0x1260#64) 48 ∗ ptsToUninit (sp + 0x1290#64) (0x1600 - 0x1290) ∗
       ptsToUninit (sp + 0x1600#64) 0x22 ∗ ptsToUninit (sp + 0x1622#64) (0x1628 - 0x1622) ∗
       ptsToUninit (sp + 0x1628#64) 32 ∗ ptsToUninit (sp + 0x1648#64) (0x1bc0 - 0x1648) ∗
       ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x190) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x1d70 - 0x1090 : Nat) = (0x1220 - 0x1090) + ((0x1260 - 0x1220) + (48 + ((0x1600 - 0x1290) + (0x22 + ((0x1628 - 0x1622) + (32 + ((0x1bc0 - 0x1648) + (24 + (8 + 0x190))))))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hcarve_hi : ptsToUninit (sp + 0x1d88#64) (0x1f20 - 0x1d88) =
      (ptsToUninit (sp + 0x1d88#64) (0x1f00 - 0x1d88) ∗ ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00)) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x1f20 - 0x1d88 : Nat) = (0x1f00 - 0x1d88) + (0x1f20 - 0x1f00) by decide]); rw [ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  rw [hcarve_lo, hcarve_fe0, hcarve_mid, hcarve_hi]; sep_rw [(rfl : ctx = ctx)]
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_0694_to_0738 F K m B sretPtr s.uc.epoch hdrPtr esPtr ssPtr ct1TmpPtr infoPtr secPtr
      secCap physCur slotsCur calleeStack callocStack _ _ _ ct1 ssBs infoBs enc0 rb0 rb _
      hpl hctx hrt_ctx hm deps extra hsp_al hsp_cap hstack ha0_len ha1_len ha2_len
      hct1_len hct1_ne hct1_bnd hss_len hss_ne hss_bnd hinfo_len hinfo_ne hinfo_bnd henc
      (by clear * - hrem_p; generalize mallocPhysCost 960 = mp at *; omega)
      (by clear * - hrem_s; generalize mallocSlotsCost 960 = ms at *; omega)
      hsp_eq hsimd0 hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hx29
      fun rb_738 ct1KeepPtr paEnc saEnc hsp_738 hs7 hx19_1 hx21_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx29_1
        hkeep_ne hkeep_bnd hpa_enc hsa_enc => ?_)
  have hnc_pa : B.nextChunkPhys ≤ paEnc := by
    clear * - hrem_p hpa_enc; generalize mallocPhysCost 960 = mp at *; omega
  have hnc_sa : B.nextChunkSlots ≤ saEnc := by
    clear * - hrem_s hsa_enc; generalize mallocSlotsCost 960 = ms at *; omega
  have hwf_enc0 : ∃ len, len ≤ 1152 ∧ EncWF len enc0 :=
    encWF_of_encodeBytes_ok henc (by rw [hct1_len]) (by rw [hct1_len]; decide)
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_0738_to_07c4 F m B sretPtr hdrPtr esPtr ct1TmpPtr ct1KeepPtr
      cap0 ptr0 cap1 ptr1 paEnc saEnc calleeStack callocStack s auth' enc0 enc1 chunk rb0 rb_738 _
      hpl hctx extra hsp_al hsp_cap hstack hwf_enc0 hnc_pa hnc_sa hnc
      hsp_738 hs7 hx19_1 hx21_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx29_1
      fun rb_7c4 physAfter slotsAfter hsp_7c4 hs12 hx19_c hx21_c hx22_c hx24_c hx25_c hx26_c hx27_c hx28_c hx29_c hpa_nc hsa_nc => ?_)
  have ⟨hbud1, hbud2, hbud3, hbud4⟩ :
      chainAndEncodePhys ≤ physAfter ∧ chainAndEncodeSlots ≤ slotsAfter ∧
      physAvail - physNeed ≤ physAfter - chainAndEncodePhys ∧
      slotsAvail - slotsNeed ≤ slotsAfter - chainAndEncodeSlots := by
    clear * - hrem_p hrem_s hpa_cur hsa_cur hpa_enc hsa_enc hpa_nc hsa_nc
    generalize mallocPhysCost 960 = mp at *; generalize mallocSlotsCost 960 = ms at *; omega
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
    (header_received_07c4_to_0834 F K m B sretPtr hdrPtr esPtr ct1TmpPtr ct1KeepPtr secPtr
      hdrCap secCap physAfter slotsAfter calleeStack callocStack s ct1 es auth' enc1 rb0 rb_7c4 _
      hpl hctx hrt_ctx hm deps hsp_al hsp_cap hstack
      hhdr_len hhdr_ge hhdr_lt hhdr_ne hhdr_bnd hes_len hes_ne hes_bnd hct1_len hct1_ne hct1_bnd hkeep_ne hkeep_bnd
      hsp_7c4 hs12 hx19_c hx21_c hx22_c hx24_c hx25_c hx26_c hx27_c hx28_c hx29_c
      fun rb_834 bs_sb H_sb hsp_834 hs14 hx19_2 hx20_2 hx22_2 hx26_2 hx28_2 hx29_2 hlen_sb hpack_sb => ?_)
  repeat rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
    { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := es, ct1 := ct1 },
      sending_ct1 := enc1, receiving_ek := s.receiving_ek }
  have hrb_834 :
      rb_834 = { rb_834 with sp := sp, x19 := sretPtr, x20 := statesTagWord (.ct1Sampled s'), x22 := s.uc.epoch, x26 := sp + 0x1260#64, x28 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb_834; dsimp only [sp, s'] at *; subst_vars; rfl
  rw [hrb_834]; clear hrb_834
  have hcarve_1060_ch : ptsToUninit (sp + 0x1060#64) 0x1c0 =
      (ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 2 ∗ ptsToUninit (sp + 0x1082#64) (0x1c0 - 34)) := by
    generalize (sp : BitVec 64) = p; clear * -
    (conv => lhs; rw [show (0x1c0 : Nat) = 16 + (16 + (2 + (0x1c0 - 34))) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hcarve_1060_ch]
  sep_rw [chunkOwn_to_parts (sp + 0x1600#64) chunk]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ c0 c1, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c1 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hc0_len, hc1_len, hchunk_cat⟩ => ?_
  rw [show sp + 0x1600#64 + 16#64 = sp + 0x1610#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x1600#64 + 32#64 = sp + 0x1620#64 by simp only [BitVec.add_assoc]; rfl]
  have h32_ep_len : (leBytes64 32#64 ++ leBytes64 s.uc.epoch).length = 16 := by simp
  sym_steps
  rw [leBytes128_word128_exact hc0_len, leBytes128_word128_exact hc1_len, Carbon.Pure.leBytes128_append]
  apply Carbon.Reaches.with_ctx_ptsTo_discarded (Entails.trans hlog_pts (pure_sepConj_elim_left fun _ => Entails.rfl))
  sym_step; apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
  rw [leBytes128_word128_exact hc0_len, leBytes128_word128_exact hc1_len, Carbon.Pure.leBytes128_append]
  sym_call (ctx_memcpy_ok (onExit := onExit) .full bs_sb hpl hctx); have hs15 := simd_call hs14 hcs
  have _hcmn := ct1Sampled_cmn1_false s'; sym_steps to 0x0c00
  have hidx_eq : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.zeroExtend 64 chunk.index))) = chunk.index := by clear * -; bv_omega
  rw [hidx_eq]
  have hpack_chunk := chunkOwn_of_parts (sp + 0x550#64) chunk c0 c1 (by clear * - hsp_top; bv_omega) hc0_len hc1_len hchunk_cat
  rw [show sp + 0x550#64 + 16#64 = sp + 0x560#64 by simp only [BitVec.add_assoc]; rfl,
      show sp + 0x550#64 + 32#64 = sp + 0x570#64 by simp only [BitVec.add_assoc]; rfl] at hpack_chunk
  dsimp only [Carbon.ptsToU16] at hpack_chunk
  sep_rw [hpack_chunk]; sep_rw [hpack_sb (sp + 0x590#64) (by clear * - hsp_top; bv_omega)]
  have hp_580 := (ptsToU64_pair_eq_ptsTo16 (sp + 0x580#64) 32#64 s.uc.epoch).symm
  rw [show sp + 0x580#64 + 8#64 = sp + 0x588#64 by simp only [BitVec.add_assoc]; rfl] at hp_580; sep_rw [Entails.of_eq hp_580]
  refine reaches_forget_ptsTo (sp + 0x190#64) 0x398 (by sep_cancel; exact Entails.rfl) hlen_sb ?_
  refine reaches_forget_ptsTo (sp + 0xfd8#64) 8 (by simp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0xfe0#64) 16 (by sep_cancel; exact Entails.rfl) h32_ep_len ?_
  refine reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) hc0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) hc1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1080#64) 2 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1600#64) 16 (by sep_cancel; exact Entails.rfl) hc0_len ?_
  refine reaches_forget_ptsTo (sp + 0x1610#64) 16 (by sep_cancel; exact Entails.rfl) hc1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1620#64) 2 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1628#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1630#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1638#64) 16 (by sep_cancel; exact Entails.rfl) h32_ep_len ?_
  have hm_sp_30 : (ptsToUninit sp 0x20 ∗ ptsToUninit (sp + 0x20#64) 16) = ptsToUninit sp 0x30 := by
    generalize (sp : BitVec 64) = p; clear * -; symm; (conv => lhs; rw [show (0x30 : Nat) = 0x20 + 16 by decide]); rw [ptsToUninit_add (by decide)]
  have hm_b0_550 : (ptsToUninit (sp + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (sp + 0x190#64) 0x398 ∗ ptsToUninit (sp + 0x528#64) (0x550 - 0x528)) = ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) := by
    generalize (sp : BitVec 64) = p; clear * -; symm; (conv => lhs; rw [show (0x550 - 0xb0 : Nat) = (0x190 - 0xb0) + (0x398 + (0x550 - 0x528)) by decide]); (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_928_1f20 :
      (ptsToUninit (sp + 0x928#64) (0x9a8 - 0x928) ∗ ptsToUninit (sp + 0x9a8#64) 0x190 ∗ ptsToUninit (sp + 0xb38#64) (0xfd8 - 0xb38) ∗
       ptsToUninit (sp + 0xfd8#64) 8 ∗ ptsToUninit (sp + 0xfe0#64) 16 ∗ ptsToUninit (sp + 0xff0#64) 48 ∗
       ptsToUninit (sp + 0x1020#64) (0x1060 - 0x1020) ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 16 ∗
       ptsToUninit (sp + 0x1080#64) 2 ∗ ptsToUninit (sp + 0x1082#64) (0x1c0 - 34) ∗ ptsToUninit (sp + 0x1220#64) (0x1260 - 0x1220) ∗
       ptsToUninit (sp + 0x1260#64) 0x3a0 ∗ ptsToUninit (sp + 0x1600#64) 16 ∗ ptsToUninit (sp + 0x1610#64) 16 ∗
       ptsToUninit (sp + 0x1620#64) 2 ∗ ptsToUninit (sp + 0x1622#64) (0x1628 - 0x1622) ∗ ptsToUninit (sp + 0x1628#64) 8 ∗
       ptsToUninit (sp + 0x1630#64) 8 ∗ ptsToUninit (sp + 0x1638#64) 16 ∗ ptsToUninit (sp + 0x1648#64) (0x1bc0 - 0x1648) ∗
       ptsToUninit (sp + 0x1bc0#64) 24 ∗ ptsToUninit (sp + 0x1bd8#64) 8 ∗ ptsToUninit (sp + 0x1be0#64) 0x320 ∗
       ptsToUninit (sp + 0x1f00#64) (0x1f20 - 0x1f00)) = ptsToUninit (sp + 0x928#64) (0x1f20 - 0x928) := by
    generalize (sp : BitVec 64) = p; clear * -
    symm; (conv => lhs; rw [show (0x1f20 - 0x928 : Nat) = (0x9a8 - 0x928) + (0x190 + ((0xfd8 - 0xb38) + (8 + (16 + (48 + ((0x1060 - 0x1020) + (16 + (16 + (2 + ((0x1c0 - 34) + ((0x1260 - 0x1220) + (0x3a0 + (16 + (16 + (2 + ((0x1628 - 0x1622) + (8 + (8 + (16 + ((0x1bc0 - 0x1648) + (24 + (8 + (0x320 + (0x1f20 - 0x1f00)))))))))))))))))))))))) by decide])
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hm_sp_30]; sep_rw [Entails.of_eq hm_b0_550]; sep_rw [Entails.of_eq hm_928_1f20]
  sym_bind_regs rb_fin; refine Reaches.mono_pre ?_ (hk rb_fin)
  (conv => rhs; arg 2; rw [Carbon.sepConj_comm])
  unfold SendChainAt0c00 MsgSlotAt0c00 OptEsSlotAt0c00; dsimp only
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ SpqrOnceStorageInv pl ∗ _)
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  refine Entails.trans ?_ (sepExists_intro _ physAfter); refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
  refine pure_sepConj_intro_left ?_ ?_
  · exact ⟨rfl, hsp_al, hsp_cap, (by dsimp [rb_fin]; exact simd_eq hs15),
      rfl, rfl, rfl, rfl, rfl, hsret_al, hsret_bnd, rfl, hsend_eq, hnp, hbud1, hbud2, hbud3, hbud4⟩
  · have hmsg_ok : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
        ⌜rb_fin.x22 = s.uc.epoch⌝ ∗ ⌜rb_fin.x24.truncate 8 = 5#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4 :=
      pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    have hsec_ne0 : secCap ≠ 0 := by omega
    have hes_ok : (ptsToU64 (sp + 0x580#64) .full 32#64 ∗ ptsToU64 (sp + 0x588#64) .full s.uc.epoch ∗
         ptsTo secPtr .full secret ∗ ptsToUninit (secPtr + 32#64) (secCap - 32) ∗ m.Block secPtr secCap) ⊢
          ∃ₛ cap : Nat, ⌜rb_fin.x21 = BitVec.ofNat 64 cap ∧ secret.length ≤ cap ∧ cap < 2 ^ 63 ∧ rb_fin.x27 ≠ 0#64 ∧ rb_fin.x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (sp + 0x580#64) .full (BitVec.ofNat 64 secret.length) ∗ ptsToU64 (sp + 0x588#64) .full s.uc.epoch ∗
            (if cap = 0 then emp else ptsTo rb_fin.x27 .full secret ∗ ptsToUninit (rb_fin.x27 + BitVec.ofNat 64 secret.length) (cap - secret.length) ∗ m.Block rb_fin.x27 cap) := by
      have hx21_fin : rb_fin.x21 = BitVec.ofNat 64 secCap := rfl
      have hx27_fin : rb_fin.x27 = secPtr := rfl
      refine Entails.trans ?_ (sepExists_intro _ secCap)
      simp only [hsec_ne0, ↓reduceIte, hsec_len, hx21_fin, hx27_fin]
      exact pure_sepConj_intro_left ⟨trivial, hsec_ge, hsec_lt, hsec_ne, hsec_bnd⟩ Entails.rfl
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ∗
      (ptsToU64 (sp + 0x580#64) .full 32#64 ∗ ptsToU64 (sp + 0x588#64) .full s.uc.epoch ∗
       ptsTo secPtr .full secret ∗ ptsToUninit (secPtr + 32#64) (secCap - 32) ∗ m.Block secPtr secCap) ∗ _) ?_
    exact Entails.trans (sepConj_mono hmsg_ok (sepConj_mono hes_ok Entails.rfl)) (by sep_perm)

end LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived3
