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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple

/-!
# Non-KEM `States::send` Arms — Part 2 & 9-Arm Dispatcher (`Cli.SpqrSendArmsSimple2`)

Verifies the remaining 4 non-KEM encoder-chunk arms (`.ct1Received`, `.ct1Sampled`,
`.ekReceivedCt1Sampled`, `.ct2Sampled`) and unifies all 9 non-KEM arms from `SendArmEntry` to
`SendChainAt0c00` (`0x0c00`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple2
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU16 ptsToU64 ptsToUninit Reaches sepConj_emp sepConj_assoc sepConj_mono_right sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement relocSiteAt step_atom_call26_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem V1State PqRatchetState V1Send States StatesResult spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrHeaderSentSendEkChunkSym spqrCt1RecvSendEkChunkSym spqrCt1SampledSendCt1ChunkSym spqrEkRecvCt1SampledSendCt1ChunkSym spqrCt2SampledSendCt2ChunkSym CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (ChunkOwn PolyEncoderOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (sendChunkSingleSpec sendChunkSingleSpec_frameX16 sendChunkSingleSpec_frameX30 sendChunkBraidSpec sendChunkBraidSpec_frameX16 sendChunkBraidSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (NextChunkExtraPre NextChunkExtraPost CliSpqrSendBudgets CliSpqrSendExtDeps)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (spqrPolyApi_next_chunk_eq_ok bokTight_encWF_headerSent bokTight_encWF_ct1Received bokTight_encWF_ct1Sampled bokTight_encWF_ekReceivedCt1Sampled bokTight_encWF_ct2Sampled)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body relocatable_unchunkedEkSentOwn relocatable_unchunkedEkSentCt1ReceivedOwn relocatable_unchunkedCt1SentOwn relocatable_unchunkedCt1SentEkReceivedOwn relocatable_unchunkedCt2SentOwn relocatable_chunkedHeaderSentOwn relocatable_chunkedCt1ReceivedOwn relocatable_chunkedEkReceivedCt1SampledOwn relocatable_chunkedCt2SampledOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved simdCalleeSaved_of_call MsgSlotAt0c00 SendChainAt0c00 armEntryOffset SendArmEntry CliSpqrSendArmsExtraDeps sendChunkBraidTag64Spec sendChunkBraidTag64Spec_frameX16 sendChunkBraidTag64Spec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple (arm_ctx_send_code arm_ctx_memcpy_ok arm_simd_eq arm_mat arm_merge arm_absorb chunkOwn_split chunkOwn_pack split_low_for_chunk ncExtraPre_intro reaches_unpack_nc unpack_sendArmEntry finish_nonKem_0c00 arm_ekSentCt1Received_ok arm_ct1Acknowledged_ok arm_noHeaderReceived_ok arm_keysSampled_ok)
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  sendChunkSingleSpec_frameX16 sendChunkSingleSpec_frameX30
  sendChunkBraidSpec_frameX16 sendChunkBraidSpec_frameX30
  sendChunkBraidTag64Spec_frameX16 sendChunkBraidTag64Spec_frameX30
private theorem ct1Sampled_cmn1_false {F : ShaCompress}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    ((statesTagWord (.ct1Sampled s) + 1#64) == 0#64) = false := by
  rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord] <;> decide
private theorem chunk_q16 {c : List (BitVec 8)} (h : c.length = 16) : leBytes128 (word128OfBytesLE c 0) = c := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]
private theorem chunk_q0 {c0 c1 : List (BitVec 8)} (h0 : c0.length = 16) (h1 : c1.length = 16) :
    leBytes128 (word128OfBytesLE (c0 ++ c1) 0) = c0 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [h0, h1])]; simp [h0]
private theorem chunk_q1 {c0 c1 : List (BitVec 8)} (h0 : c0.length = 16) (h1 : c1.length = 16) :
    leBytes128 (word128OfBytesLE (c0 ++ c1) 16) = c1 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [h0, h1])]; simp [h0, h1]
private theorem chunk_idx_ext (idx : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 idx) = idx := by bv_omega
@[expose] def keepCalleeGprs (rb rb_ret : MachineRegs) (sp : BitVec 64) : MachineRegs :=
  MachineRegs.mk rb_ret.x0 rb_ret.x1 rb_ret.x2 rb_ret.x3 rb_ret.x4 rb_ret.x5
    rb_ret.x6 rb_ret.x7 rb_ret.x8 rb_ret.x9 rb_ret.x10 rb_ret.x11
    rb_ret.x12 rb_ret.x13 rb_ret.x14 rb_ret.x15 rb_ret.x16 rb_ret.x17 rb_ret.x18
    rb.x19 rb.x20 rb.x21 rb.x22 rb.x23 rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29
    rb_ret.x30 sp rb_ret.pstate rb_ret.fpsr rb_ret.simd
private theorem step_send_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P pre0 R : SepProp} [SepPersistent ctx] {off nextOff cap : Nat} {sym : String}
    {spec : AbiSpec} {rb : MachineRegs} {sp : BitVec 64} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hven : pl.veneerAt spqrSendCoinsAtom.id off = none)
    (hok : AbiCallOk onExit (pl.symAddr sym) ctx spec)
    (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hpre : pre0 ⊢ spec.pre rb)
    (hpull : P ⊢ regsOwn rb ∗ StackBelow sp cap ∗ pre0 ∗ R)
    (hrel : relocSiteAt spqrSendCoinsAtom.relocs off =
      some (Carbon.ObjLink.RelocSite.mk off .call26 (.sym sym false) 0))
    (hw0 : (word32OfBytesLE spqrSendCoinsAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hoff : (BitVec.ofNat 64 off : BitVec 64) + 4#64 = BitVec.ofNat 64 nextOff)
    (hcont : ∀ rb_ret, CalleeSavedPreserved rb rb_ret →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 nextOff)
        (ctx ∗ regsOwn (keepCalleeGprs rb rb_ret sp) ∗
          StackBelow sp cap ∗ spec.post rb rb_ret ∗ R) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 off) (ctx ∗ P) post := by
  have hct : pl.callTarget spqrSendCoinsAtom.id off (.sym sym false) = pl.symAddr sym := by
    rw [Carbon.ObjLink.LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]; rfl
  rw [← hct] at hok
  have hpull' : P ⊢ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R := by
    rw [hrb_sp]
    exact Entails.trans hpull (sepConj_mono_right _ (sepConj_mono_right _ (Carbon.sepConj_mono_left R hpre)))
  refine Reaches.mono_pre (Carbon.sepConj_mono_right ctx hpull')
    (step_atom_call26_frameX30 (R := R)
      (r := { offset := off, kind := .call26, target := .sym sym false, addend := 0 })
      hx30 hcode hrel rfl rfl rfl hw0 (by decide) (hrb_sp ▸ hsp) hcap hok fun rb_ret hcs => ?_)
  have hrb : rb_ret = keepCalleeGprs rb rb_ret sp := by
    subst hrb_sp; dsimp [keepCalleeGprs]
    apply Carbon.MachineRegs.ext <;> first
      | rfl | exact hcs.x19_eq | exact hcs.x20_eq | exact hcs.x21_eq
      | exact hcs.x22_eq | exact hcs.x23_eq | exact hcs.x24_eq | exact hcs.x25_eq
      | exact hcs.x26_eq | exact hcs.x27_eq | exact hcs.x28_eq | exact hcs.x29_eq
      | exact hcs.sp_eq
  rw [BitVec.add_assoc, hoff, hrb_sp]
  exact Reaches.mono_pre (by rw [congrArg regsOwn hrb]; exact Entails.rfl) (hcont rb_ret hcs)
section Arms6To9
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
  (stateBs tape : List (BitVec 8))
  (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)
attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- Arm 5 (`.headerSent s`, `0x03c4..0x0410 -> 0x0c00`). -/
theorem arm_headerSent_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.headerSent s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.headerSent s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (B.nextChunkPhys + chainAndEncodePhys) (B.nextChunkSlots + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.headerSent s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; have hven1 := hpl.no_veneers spqrSendCoinsAtom.id 0x3d4
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x3e8; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.send_ek_chunk,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hst_send
  cases hnc_raw : spqrPolyApi.next_chunk s.sending_ek with
  | error p => rw [hnc_raw] at hst_send; cases hst_send
  | ok pair =>
    rcases pair with ⟨enc', chunk⟩
    rw [hnc_raw] at hst_send; injection hst_send with hp; injection hp with hsOut htape'; subst hsOut htape'
    have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn, statesTagWord]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail40 => ?_)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
      (⌜((sp + 2384#64) + 8#64).toNat + 0x370 ≤ 2 ^ 64⌝ ∗
        (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _))) ?_
    apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro h50
    have hhi : ptsToUninit (sp + 3312#64) (7968 - 3312) =
        (ptsToUninit (sp + 3312#64) 1392 ∗ ptsToUninit (sp + 0x1260#64) (0x370 + 0x22) ∗
          ptsToUninit (sp + 0x15f2#64) (7968 - 0x15f2)) := by
      rw [ptsToUninit_add (m := 1392 + (0x370 + 0x22)) (n := 7968 - 0x15f2) (by decide),
        ptsToUninit_add (m := 1392) (n := 0x370 + 0x22) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    refine Reaches.mono_pre (by
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64 = sp + 0xb30#64 by bv_omega,
        split_low_for_chunk sp 0x370 40 rfl, hhi]; exact Entails.rfl) ?_
    sym_steps to 0x3d4; sym_bind_regs rbCall
    have huc_pack : (SpqrSendDefs.AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64) .full s.uc.dk ∗
        ptsToU64 (sp + 0xb30#64) .full s.uc.epoch) ⊢
        UnchunkedEkSentOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by
      unfold UnchunkedEkSentOwn
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64 = sp + 0xb30#64 by bv_omega]
      exact pure_sepConj_intro_left h50 Entails.rfl
    refine step_send_call (rb := rbCall) (sp := sp) (off := 0x3d4) (nextOff := 0x3d8) (sym := spqrHeaderSentSendEkChunkSym)
      (sendChunkBraidSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _) hcode hven1
      (deps.header_sent_send_ek_chunk_ok (fun p => UnchunkedEkSentOwn m.Block p .full s.uc)
        ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ek enc' s.receiving_ct1 chunk pa sa
        (relocatable_unchunkedEkSentOwn m.Block s.uc) (bokTight_encWF_headerSent hbok0) hnc)
      rfl hsp_al hstack_chunk
      (by dsimp only [sendChunkBraidSpec]; refine pure_sepConj_intro_left ?_ Entails.rfl
          dsimp [rbCall, sp]; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩)
      (by sep_rw [huc_pack, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl)
      (by decide) (by decide) rfl fun rb_ret hcs => ?_
    dsimp only [keepCalleeGprs, rbCall, sendChunkBraidSpec]
    refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_
    have hsimd_c1 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (by dsimp [rbCall]; exact arm_simd_eq hsimd) hcs
    let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F) :=
      { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }
    have hchs_in : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗
        UnchunkedEkSentOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc ∗
        PolyDecoderOwn m.Block ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 80)) .full s.receiving_ct1) ⊢
        ChunkedHeaderSentOwn m.Block (sp + 0x1260#64) .full s' := by
      unfold ChunkedHeaderSentOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
    have hrel := Entails.trans hchs_in (relocatable_chunkedHeaderSentOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))
    refine Reaches.mono_pre (by
      sep_rw [hrel, chunkOwn_split ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 80 + 0x190)) chunk]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs880; apply Reaches.exists_left; intro H880
    apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs880.length = 0x370 ∧ (∀ dst : BitVec 64, dst.toNat + 0x370 ≤ 2 ^ 64 →
        (ptsTo dst .full bs880 ∗ H880) ⊢ ChunkedHeaderSentOwn m.Block dst .full s')⌝ ∗
      (⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨hbs880, hrec880⟩; apply Reaches.pure_left; intro ⟨hc0, hc1, hcat⟩
    refine arm_mat (sp + 0x550#64) 16 (hk := fun m0 _ => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun m1 _ => ?_)
    refine arm_mat (sp + 0x570#64) 2 (hk := fun m2 _ => ?_)
    refine arm_mat (sp + BitVec.ofNat 64 (0x590 + 0x370)) 40 (hk := fun mTail hmTail => ?_)
    have h590_b : (sp + 0x590#64).toNat + 880 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1260_b : (sp + 0x1260#64).toNat + 880 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 80 + 0x190) = sp + 0x15d0#64 by bv_omega,
        show (sp + 0x15d0#64) + 16#64 = sp + 0x15e0#64 by bv_omega,
        show (sp + 0x15d0#64) + 32#64 = sp + 0x15f0#64 by bv_omega]; exact Entails.rfl) ?_
    sym_steps to 0x3e8
    sym_call (arm_ctx_memcpy_ok .full bs880 hpl hctx)
    have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd_c1) hcs
    sym_steps to 0xc00; sym_bind_regs rbEnd
    rw [chunk_q16 hc0, chunk_q16 hc1, chunk_idx_ext,
      show ptsTo (sp + 1392#64) .full (leBytes16 chunk.index) = ptsToU16 (sp + 1392#64) .full chunk.index from rfl]
    have hout880 := hrec880 (sp + 1424#64) (by dsimp [sp]; bv_omega)
    have hbody_out : (ChunkedHeaderSentOwn m.Block (sp + 1424#64) .full s' ∗
        ptsTo (sp + BitVec.ofNat 64 (0x590 + 0x370)) .full mTail) ⊢
        StatesBodyOwn m.Block (sp + 1424#64) .full (.headerSent s') := by
      unfold StatesBodyOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ mTail)
      rw [show sp + BitVec.ofNat 64 (0x590 + 0x370) = (sp + 1424#64) + 0x370#64 by bv_omega]
      sep_cancel; exact ⟨by dsimp [sp]; bv_omega, hmTail⟩
    have hchunk_out := chunkOwn_pack (sp + 0x550#64) chunk c0 c1 (by dsimp [sp]; bv_omega) hc0 hc1 hcat
    rw [show (sp + 0x550#64) + 16#64 = sp + 0x560#64 by bv_omega,
      show (sp + 0x550#64) + 32#64 = sp + 0x570#64 by bv_omega] at hchunk_out
    have hmsg : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
        MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := s.epoch, payload := .ek chunk } := by
      unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hout880, hbody_out, hchunk_out, hmsg]; exact Entails.rfl) ?_; dsimp only [ptsToU16, ptsToU64]
    refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 2384#64) 40 8 rfl (hk := ?_); refine arm_merge (sp + 2344#64) ((sp + 2384#64) + 8#64) 48 880 (hk := ?_)
    refine arm_absorb (sp + 2344#64) ((sp + 2384#64) + 0x378#64) 928 40 htail (hk := ?_); refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 1392 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1260#64) 2360 880 hbs880 (hk := ?_); refine arm_absorb (sp + 2344#64) (sp + 0x15d0#64) 3240 16 hc0 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x15e0#64) 3256 16 hc1 (hk := ?_); refine arm_absorb (bs := leBytes16 _) (sp + 2344#64) (sp + 0x15f0#64) 3272 2 rfl (hk := ?_)
    refine arm_merge (sp + 2344#64) (sp + 0x15f2#64) 3274 (7968 - 0x15f2) (hk := ?_)
    refine Reaches.mono_pre (by sep_cancel) (finish_nonKem_0c00 (pa := pa') (sa := sa') rbEnd
      { state := .headerSent s', msg := { epoch := s.epoch, payload := .ek chunk }, key := none }
      hbok_out rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp (by omega) (by omega) (by omega) (by omega) hcont)

/-- Arm 6 (`.ct1Received s`, `0x0414..0x0468 -> 0x0c00`). -/
theorem arm_ct1Received_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.ct1Received s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.ct1Received s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (B.nextChunkPhys + chainAndEncodePhys) (B.nextChunkSlots + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.ct1Received s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; have hven1 := hpl.no_veneers spqrSendCoinsAtom.id 0x42c
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x440; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.send_ek_chunk,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hst_send
  cases hnc_raw : spqrPolyApi.next_chunk s.sending_ek with
  | error p => rw [hnc_raw] at hst_send; cases hst_send
  | ok pair =>
    rcases pair with ⟨enc', chunk⟩
    rw [hnc_raw] at hst_send; injection hst_send with hp; injection hp with hsOut htape'; subst hsOut htape'
    have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, statesTagWord]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail416 => ?_)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗
      (⌜((sp + 2384#64) + 8#64).toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗
        (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _))) ?_
    apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro h68
    have hhi : ptsToUninit (sp + 3312#64) (7968 - 3312) =
        (ptsToUninit (sp + 3312#64) 1392 ∗ ptsToUninit (sp + 0x1260#64) (0x1f8 + 0x22) ∗
          ptsToUninit (sp + 0x147a#64) (7968 - 0x147a)) := by
      rw [ptsToUninit_add (m := 1392 + (0x1f8 + 0x22)) (n := 7968 - 0x147a) (by decide),
        ptsToUninit_add (m := 1392) (n := 0x1f8 + 0x22) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    refine Reaches.mono_pre (by
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x60#64 = sp + 0xb48#64 by bv_omega,
        split_low_for_chunk sp 0x1f8 416 rfl, hhi]; exact Entails.rfl) ?_
    sym_steps to 0x42c; sym_bind_regs rbCall
    have huc_pack : (SpqrSendDefs.AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64) .full s.uc.dk ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64) .full s.uc.ct1 ∗
        ptsToU64 (sp + 0xb48#64) .full s.uc.epoch) ⊢
        UnchunkedEkSentCt1ReceivedOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by
      unfold UnchunkedEkSentCt1ReceivedOwn
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x60#64 = sp + 0xb48#64 by bv_omega]
      exact pure_sepConj_intro_left h68 Entails.rfl
    refine step_send_call (rb := rbCall) (sp := sp) (off := 0x42c) (nextOff := 0x430) (sym := spqrCt1RecvSendEkChunkSym)
      (sendChunkSingleSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _) hcode hven1
      (deps.ct1_recv_send_ek_chunk_ok (fun p => UnchunkedEkSentCt1ReceivedOwn m.Block p .full s.uc)
        ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ek enc' chunk pa sa
        (relocatable_unchunkedEkSentCt1ReceivedOwn m.Block s.uc) (bokTight_encWF_ct1Received hbok0) hnc)
      rfl hsp_al hstack_chunk
      (by dsimp only [sendChunkSingleSpec]; refine pure_sepConj_intro_left ?_ Entails.rfl
          dsimp [rbCall, sp]; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩)
      (by sep_rw [huc_pack, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl)
      (by decide) (by decide) rfl fun rb_ret hcs => ?_
    dsimp only [keepCalleeGprs, rbCall, sendChunkSingleSpec]
    refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_
    have hsimd_c1 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (by dsimp [rbCall]; exact arm_simd_eq hsimd) hcs
    let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F) :=
      { uc := s.uc, sending_ek := enc' }
    have hccr_in : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗
        UnchunkedEkSentCt1ReceivedOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc) ⊢
        ChunkedCt1ReceivedOwn m.Block (sp + 0x1260#64) .full s' := by
      unfold ChunkedCt1ReceivedOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
    have hrel := Entails.trans hccr_in (relocatable_chunkedCt1ReceivedOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))
    refine Reaches.mono_pre (by
      sep_rw [hrel, chunkOwn_split ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 104)) chunk]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs504; apply Reaches.exists_left; intro H504
    apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs504.length = 0x1f8 ∧ (∀ dst : BitVec 64, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
        (ptsTo dst .full bs504 ∗ H504) ⊢ ChunkedCt1ReceivedOwn m.Block dst .full s')⌝ ∗
      (⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨hbs504, hrec504⟩; apply Reaches.pure_left; intro ⟨hc0, hc1, hcat⟩
    refine arm_mat (sp + 0x550#64) 16 (hk := fun m0 _ => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun m1 _ => ?_)
    refine arm_mat (sp + 0x570#64) 2 (hk := fun m2 _ => ?_)
    refine arm_mat (sp + BitVec.ofNat 64 (0x590 + 0x1f8)) 416 (hk := fun mTail hmTail => ?_)
    have h590_b : (sp + 0x590#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1260_b : (sp + 0x1260#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 104) = sp + 0x1458#64 by bv_omega,
        show (sp + 0x1458#64) + 16#64 = sp + 0x1468#64 by bv_omega,
        show (sp + 0x1458#64) + 32#64 = sp + 0x1478#64 by bv_omega]; exact Entails.rfl) ?_
    sym_steps to 0x440; sym_call (arm_ctx_memcpy_ok .full bs504 hpl hctx)
    have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd_c1) hcs
    sym_steps to 0xc00; sym_bind_regs rbEnd
    rw [chunk_q0 hc0 hc1, chunk_q1 hc0 hc1, chunk_idx_ext,
      show ptsTo (sp + 1392#64) .full (leBytes16 chunk.index) = ptsToU16 (sp + 1392#64) .full chunk.index from rfl]
    have hout504 := hrec504 (sp + 1424#64) (by dsimp [sp]; bv_omega)
    have hbody_out : (ChunkedCt1ReceivedOwn m.Block (sp + 1424#64) .full s' ∗
        ptsTo (sp + BitVec.ofNat 64 (0x590 + 0x1f8)) .full mTail) ⊢
        StatesBodyOwn m.Block (sp + 1424#64) .full (.ct1Received s') := by
      unfold StatesBodyOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ mTail)
      rw [show sp + BitVec.ofNat 64 (0x590 + 0x1f8) = (sp + 1424#64) + 0x1f8#64 by bv_omega]
      sep_cancel; exact ⟨by dsimp [sp]; bv_omega, hmTail⟩
    have hchunk_out := chunkOwn_pack (sp + 0x550#64) chunk c0 c1 (by dsimp [sp]; bv_omega) hc0 hc1 hcat
    rw [show (sp + 0x550#64) + 16#64 = sp + 0x560#64 by bv_omega,
      show (sp + 0x550#64) + 32#64 = sp + 0x570#64 by bv_omega] at hchunk_out
    have hmsg : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
        MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := s.epoch, payload := .ekCt1Ack chunk } := by
      unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hout504, hbody_out, hchunk_out, hmsg]; exact Entails.rfl) ?_; dsimp only [ptsToU16, ptsToU64]
    refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 2384#64) 40 8 rfl (hk := ?_); refine arm_merge (sp + 2344#64) ((sp + 2384#64) + 8#64) 48 504 (hk := ?_)
    refine arm_absorb (sp + 2344#64) ((sp + 2384#64) + 0x200#64) 552 416 htail (hk := ?_); refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 1392 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1260#64) 2360 504 hbs504 (hk := ?_); refine arm_absorb (sp + 2344#64) (sp + 0x1458#64) 2864 16 hc0 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1468#64) 2880 16 hc1 (hk := ?_); refine arm_absorb (bs := leBytes16 _) (sp + 2344#64) (sp + 0x1478#64) 2896 2 rfl (hk := ?_)
    refine arm_merge (sp + 2344#64) (sp + 0x147a#64) 2898 (7968 - 0x147a) (hk := ?_)
    refine Reaches.mono_pre (by sep_cancel) (finish_nonKem_0c00 (pa := pa') (sa := sa') rbEnd
      { state := .ct1Received s', msg := { epoch := s.epoch, payload := .ekCt1Ack chunk }, key := none }
      hbok_out rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp (by omega) (by omega) (by omega) (by omega) hcont)

/-- Arm 7 (`.ct1Sampled s`, `0x046c..0x04b8 -> 0x0938..0x0944 -> 0x0c00`). -/
theorem arm_ct1Sampled_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.ct1Sampled s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.ct1Sampled s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (B.nextChunkPhys + chainAndEncodePhys) (B.nextChunkSlots + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.ct1Sampled s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; have hven1 := hpl.no_veneers spqrSendCoinsAtom.id 0x484
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x498; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.send_ct1_chunk,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hst_send
  cases hnc_raw : spqrPolyApi.next_chunk s.sending_ct1 with
  | error p => rw [hnc_raw] at hst_send; cases hst_send
  | ok pair =>
    rcases pair with ⟨enc', chunk⟩
    rw [hnc_raw] at hst_send; injection hst_send with hp; injection hp with hsOut htape'; subst hsOut htape'
    have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw
    dsimp only [StatesOwn, UnchunkedCt1SentOwn]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64⌝ ∗
      (⌜((sp + 2384#64) + 0x190#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro h80
    have hhi : ptsToUninit (sp + 3312#64) (7968 - 3312) =
        (ptsToUninit (sp + 3312#64) 1392 ∗ ptsToUninit (sp + 0x1260#64) (0x3a0 + 0x22) ∗
          ptsToUninit (sp + 0x1622#64) (7968 - 0x1622)) := by
      rw [ptsToUninit_add (m := 1392 + (0x3a0 + 0x22)) (n := 7968 - 0x1622) (by decide),
        ptsToUninit_add (m := 1392) (n := 0x3a0 + 0x22) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    have hlow := split_low_for_chunk sp 0x398 0 rfl
    simp only [Carbon.ptsToUninit_zero, Carbon.emp_sepConj] at hlow
    refine Reaches.mono_pre (by
      rw [show ((sp + 2384#64) + 0x190#64) + 0x78#64 = sp + 0xb58#64 by bv_omega, hlow, hhi]; exact Entails.rfl) ?_
    sym_steps to 0x484; sym_bind_regs rbCall
    have huc_pack : (SpqrSendDefs.AuthenticatorOwn m.Block ((sp + 2384#64) + 0x190#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x190#64) + 0x30#64) .full s.uc.hdr ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x190#64) + 0x48#64) .full s.uc.es ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x190#64) + 0x60#64) .full s.uc.ct1 ∗
        ptsToU64 (sp + 0xb58#64) .full s.uc.epoch) ⊢
        UnchunkedCt1SentOwn m.Block ((sp + 2384#64) + 0x190#64) .full s.uc := by
      unfold UnchunkedCt1SentOwn
      rw [show ((sp + 2384#64) + 0x190#64) + 0x78#64 = sp + 0xb58#64 by bv_omega]
      exact pure_sepConj_intro_left h80 Entails.rfl
    refine step_send_call (rb := rbCall) (sp := sp) (off := 0x484) (nextOff := 0x488) (sym := spqrCt1SampledSendCt1ChunkSym)
      (sendChunkBraidTag64Spec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _) hcode hven1
      (extra.ct1_sampled_send_ct1_chunk_tag64_ok (fun p => UnchunkedCt1SentOwn m.Block p .full s.uc)
        (sp + 2384#64) (sp + 0x1260#64) s.sending_ct1 enc' s.receiving_ek chunk pa sa
        (relocatable_unchunkedCt1SentOwn m.Block s.uc) (bokTight_encWF_ct1Sampled hbok0) hnc)
      rfl hsp_al hstack_chunk
      (by dsimp only [sendChunkBraidTag64Spec]; refine pure_sepConj_intro_left ?_ Entails.rfl
          dsimp [rbCall, sp]; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩)
      (by sep_rw [huc_pack, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl)
      (by decide) (by decide) rfl fun rb_ret hcs => ?_
    dsimp only [keepCalleeGprs, rbCall, sendChunkBraidTag64Spec]
    refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_
    have hsimd_c1 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (by dsimp [rbCall]; exact arm_simd_eq hsimd) hcs
    let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
      { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }
    have hst_in : (PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc' ∗
        UnchunkedCt1SentOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc ∗
        PolyDecoderOwn m.Block ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 128)) .full s.receiving_ek) ⊢
        StatesOwn m.Block (sp + 0x1260#64) .full (.ct1Sampled s') := by
      unfold StatesOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
    have hsplit_st := Entails.trans hst_in (Entails.trans
      ((statesOwn_iff_tag_and_body m.Block (sp + 0x1260#64) .full (.ct1Sampled s') (by dsimp [sp]; bv_omega)).1)
      (sepConj_mono_right _ (relocatable_statesBodyOwn m.Block (.ct1Sampled s')
        ((sp + 0x1260#64) + 8#64) (by dsimp [sp]; bv_omega))))
    refine Reaches.mono_pre (by
      sep_rw [hsplit_st, chunkOwn_split ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 128 + 0x190)) chunk]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs920; apply Reaches.exists_left; intro H920
    apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs920.length = 0x398 ∧ (∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
        (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full (.ct1Sampled s'))⌝ ∗
      (⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨hbs920, hrec920⟩; apply Reaches.pure_left; intro ⟨hc0, hc1, hcat⟩
    refine arm_mat (sp + 0x550#64) 16 (hk := fun m0 _ => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun m1 _ => ?_)
    refine arm_mat (sp + 0x570#64) 2 (hk := fun m2 _ => ?_)
    have h590_b : (sp + 0x590#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1268_b : (sp + 0x1268#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega,
        show (sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 128 + 0x190) = sp + 0x1600#64 by bv_omega,
        show (sp + 0x1600#64) + 16#64 = sp + 0x1610#64 by bv_omega,
        show (sp + 0x1600#64) + 32#64 = sp + 0x1620#64 by bv_omega]; exact Entails.rfl) ?_
    sym_steps to 0x498; sym_call (arm_ctx_memcpy_ok .full bs920 hpl hctx)
    have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd_c1) hcs
    have _hcmn := ct1Sampled_cmn1_false s'; sym_steps to 0xc00; sym_bind_regs rbEnd
    rw [chunk_q16 hc0, chunk_q16 hc1, chunk_idx_ext,
      show ptsTo (sp + 1392#64) .full (leBytes16 chunk.index) = ptsToU16 (sp + 1392#64) .full chunk.index from rfl]
    have hout920 := hrec920 (sp + 1424#64) h590_b
    have hchunk_out := chunkOwn_pack (sp + 0x550#64) chunk c0 c1 (by dsimp [sp]; bv_omega) hc0 hc1 hcat
    rw [show (sp + 0x550#64) + 16#64 = sp + 0x560#64 by bv_omega,
      show (sp + 0x550#64) + 32#64 = sp + 0x570#64 by bv_omega] at hchunk_out
    have hmsg : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
        MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := s.epoch, payload := .ct1 chunk } := by
      unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hout920, hchunk_out, hmsg]; exact Entails.rfl) ?_; dsimp only [ptsToU16, ptsToU64]
    refine arm_merge (sp + 2344#64) (sp + 2384#64) 40 928 (hk := ?_); refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 1392 (hk := ?_)
    refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 0x1260#64) 2360 8 rfl (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1268#64) 2368 920 hbs920 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1600#64) 3288 16 hc0 (hk := ?_); refine arm_absorb (sp + 2344#64) (sp + 0x1610#64) 3304 16 hc1 (hk := ?_)
    refine arm_absorb (bs := leBytes16 _) (sp + 2344#64) (sp + 0x1620#64) 3320 2 rfl (hk := ?_)
    refine arm_merge (sp + 2344#64) (sp + 0x1622#64) 3322 (7968 - 0x1622) (hk := ?_)
    refine Reaches.mono_pre (by sep_cancel) (finish_nonKem_0c00 (pa := pa') (sa := sa') rbEnd
      { state := .ct1Sampled s', msg := { epoch := s.epoch, payload := .ct1 chunk }, key := none }
      hbok_out rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp (by omega) (by omega) (by omega) (by omega) hcont)

/-- Arm 8 (`.ekReceivedCt1Sampled s`, `0x09a0..0x09ec -> 0x0c00`). -/
theorem arm_ekReceivedCt1Sampled_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.ekReceivedCt1Sampled s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.ekReceivedCt1Sampled s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (B.nextChunkPhys + chainAndEncodePhys) (B.nextChunkSlots + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.ekReceivedCt1Sampled s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; have hven1 := hpl.no_veneers spqrSendCoinsAtom.id 0x9b0
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x9c4; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hst_send
  cases hnc_raw : spqrPolyApi.next_chunk s.sending_ct1 with
  | error p => rw [hnc_raw] at hst_send; cases hst_send
  | ok pair =>
    rcases pair with ⟨enc', chunk⟩
    rw [hnc_raw] at hst_send; injection hst_send with hp; injection hp with hsOut htape'; subst hsOut htape'
    have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, statesTagWord]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail392 => ?_)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail392.length = 392⌝ ∗
      (⌜((sp + 2384#64) + 8#64).toNat + 0x210 ≤ 2 ^ 64⌝ ∗
        (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _))) ?_
    apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro h80
    have hhi : ptsToUninit (sp + 3312#64) (7968 - 3312) =
        (ptsToUninit (sp + 3312#64) 1392 ∗ ptsToUninit (sp + 0x1260#64) (0x210 + 0x22) ∗
          ptsToUninit (sp + 0x1492#64) (7968 - 0x1492)) := by
      rw [ptsToUninit_add (m := 1392 + (0x210 + 0x22)) (n := 7968 - 0x1492) (by decide),
        ptsToUninit_add (m := 1392) (n := 0x210 + 0x22) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    refine Reaches.mono_pre (by
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x78#64 = sp + 0xb60#64 by bv_omega,
        split_low_for_chunk sp 0x210 392 rfl, hhi]; exact Entails.rfl) ?_
    sym_steps to 0x9b0; sym_bind_regs rbCall
    have huc_pack : (SpqrSendDefs.AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64) .full s.uc.es ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64) .full s.uc.ek ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x60#64) .full s.uc.ct1 ∗
        ptsToU64 (sp + 0xb60#64) .full s.uc.epoch) ⊢
        UnchunkedCt1SentEkReceivedOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by
      unfold UnchunkedCt1SentEkReceivedOwn
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x78#64 = sp + 0xb60#64 by bv_omega]
      exact pure_sepConj_intro_left h80 Entails.rfl
    refine step_send_call (rb := rbCall) (sp := sp) (off := 0x9b0) (nextOff := 0x9b4) (sym := spqrEkRecvCt1SampledSendCt1ChunkSym)
      (sendChunkSingleSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _) hcode hven1
      (deps.ek_recv_ct1_sampled_send_ct1_chunk_ok (fun p => UnchunkedCt1SentEkReceivedOwn m.Block p .full s.uc)
        ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ct1 enc' chunk pa sa
        (relocatable_unchunkedCt1SentEkReceivedOwn m.Block s.uc) (bokTight_encWF_ekReceivedCt1Sampled hbok0) hnc)
      rfl hsp_al hstack_chunk
      (by dsimp only [sendChunkSingleSpec]; refine pure_sepConj_intro_left ?_ Entails.rfl
          dsimp [rbCall, sp]; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩)
      (by sep_rw [huc_pack, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl)
      (by decide) (by decide) rfl fun rb_ret hcs => ?_
    dsimp only [keepCalleeGprs, rbCall, sendChunkSingleSpec]
    refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_
    have hsimd_c1 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (by dsimp [rbCall]; exact arm_simd_eq hsimd) hcs
    let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F) :=
      { uc := s.uc, sending_ct1 := enc' }
    have hcer_in : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗
        UnchunkedCt1SentEkReceivedOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block (sp + 0x1260#64) .full s' := by
      unfold ChunkedEkReceivedCt1SampledOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
    have hrel := Entails.trans hcer_in
      (relocatable_chunkedEkReceivedCt1SampledOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))
    refine Reaches.mono_pre (by
      sep_rw [hrel, chunkOwn_split ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 128)) chunk]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs528; apply Reaches.exists_left; intro H528
    apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs528.length = 0x210 ∧ (∀ dst : BitVec 64, dst.toNat + 0x210 ≤ 2 ^ 64 →
        (ptsTo dst .full bs528 ∗ H528) ⊢ ChunkedEkReceivedCt1SampledOwn m.Block dst .full s')⌝ ∗
      (⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨hbs528, hrec528⟩; apply Reaches.pure_left; intro ⟨hc0, hc1, hcat⟩
    refine arm_mat (sp + 0x550#64) 16 (hk := fun m0 _ => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun m1 _ => ?_)
    refine arm_mat (sp + 0x570#64) 2 (hk := fun m2 _ => ?_)
    refine arm_mat (sp + BitVec.ofNat 64 (0x590 + 0x210)) 392 (hk := fun mTail hmTail => ?_)
    have h590_b : (sp + 0x590#64).toNat + 528 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1260_b : (sp + 0x1260#64).toNat + 528 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 128) = sp + 0x1470#64 by bv_omega,
        show (sp + 0x1470#64) + 16#64 = sp + 0x1480#64 by bv_omega,
        show (sp + 0x1470#64) + 32#64 = sp + 0x1490#64 by bv_omega]; exact Entails.rfl) ?_
    sym_steps to 0x9c4; sym_call (arm_ctx_memcpy_ok .full bs528 hpl hctx)
    have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd_c1) hcs
    sym_steps to 0xc00; sym_bind_regs rbEnd
    rw [chunk_q16 hc0, chunk_q16 hc1, chunk_idx_ext,
      show ptsTo (sp + 1392#64) .full (leBytes16 chunk.index) = ptsToU16 (sp + 1392#64) .full chunk.index from rfl]
    have hout528 := hrec528 (sp + 1424#64) (by dsimp [sp]; bv_omega)
    have hbody_out : (ChunkedEkReceivedCt1SampledOwn m.Block (sp + 1424#64) .full s' ∗
        ptsTo (sp + BitVec.ofNat 64 (0x590 + 0x210)) .full mTail) ⊢
        StatesBodyOwn m.Block (sp + 1424#64) .full (.ekReceivedCt1Sampled s') := by
      unfold StatesBodyOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ mTail)
      rw [show sp + BitVec.ofNat 64 (0x590 + 0x210) = (sp + 1424#64) + 0x210#64 by bv_omega]
      sep_cancel; exact ⟨by dsimp [sp]; bv_omega, hmTail⟩
    have hchunk_out := chunkOwn_pack (sp + 0x550#64) chunk c0 c1 (by dsimp [sp]; bv_omega) hc0 hc1 hcat
    rw [show (sp + 0x550#64) + 16#64 = sp + 0x560#64 by bv_omega,
      show (sp + 0x550#64) + 32#64 = sp + 0x570#64 by bv_omega] at hchunk_out
    have hmsg : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
        MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := s.epoch, payload := .ct1 chunk } := by
      unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hout528, hbody_out, hchunk_out, hmsg]; exact Entails.rfl) ?_; dsimp only [ptsToU16, ptsToU64]
    refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 2384#64) 40 8 rfl (hk := ?_); refine arm_merge (sp + 2344#64) ((sp + 2384#64) + 8#64) 48 528 (hk := ?_)
    refine arm_absorb (sp + 2344#64) ((sp + 2384#64) + 0x218#64) 576 392 htail (hk := ?_); refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 1392 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1260#64) 2360 528 hbs528 (hk := ?_); refine arm_absorb (sp + 2344#64) (sp + 0x1470#64) 2888 16 hc0 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1480#64) 2904 16 hc1 (hk := ?_); refine arm_absorb (bs := leBytes16 _) (sp + 2344#64) (sp + 0x1490#64) 2920 2 rfl (hk := ?_)
    refine arm_merge (sp + 2344#64) (sp + 0x1492#64) 2922 (7968 - 0x1492) (hk := ?_)
    refine Reaches.mono_pre (by sep_cancel) (finish_nonKem_0c00 (pa := pa') (sa := sa') rbEnd
      { state := .ekReceivedCt1Sampled s', msg := { epoch := s.epoch, payload := .ct1 chunk }, key := none }
      hbok_out rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp (by omega) (by omega) (by omega) (by omega) hcont)

/-- Arm 9 (`.ct2Sampled s`, `0x0948..0x099c -> 0x0c00`). -/
theorem arm_ct2Sampled_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (hbok0 : BOkTight (.ct2Sampled s)) {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset (.ct2Sampled s))
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (B.nextChunkPhys + chainAndEncodePhys) (B.nextChunkSlots + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.ct2Sampled s) ∗ SpqrOnceStorageInv pl) post := by
  have hcode := arm_ctx_send_code hctx; have hven1 := hpl.no_veneers spqrSendCoinsAtom.id 0x960
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x974; dsimp only [armEntryOffset]
  refine unpack_sendArmEntry hbok0 fun pa sa sOut tape' hsp0 hsp_bnd hsimd hsret_al hsret_bnd
    hst_send hbok_out hsend hnp hcpa hcsa hrpa hrsa => ?_
  set sp := rb0.sp - 8064#64; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.send_ct2_chunk,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hst_send
  cases hnc_raw : spqrPolyApi.next_chunk s.sending_ct2 with
  | error p => rw [hnc_raw] at hst_send; cases hst_send
  | ok pair =>
    rcases pair with ⟨enc', chunk⟩
    rw [hnc_raw] at hst_send; injection hst_send with hp; injection hp with hsOut htape'; subst hsOut htape'
    have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, statesTagWord]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail464 => ?_)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail464.length = 464⌝ ∗
      (⌜((sp + 2384#64) + 8#64).toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗
        (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _))) ?_
    apply Reaches.pure_left; intro ⟨_, htail⟩; apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro h38
    have hhi : ptsToUninit (sp + 3312#64) (7968 - 3312) =
        (ptsToUninit (sp + 3312#64) 1392 ∗ ptsToUninit (sp + 0x1260#64) (0x1c8 + 0x22) ∗
          ptsToUninit (sp + 0x144a#64) (7968 - 0x144a)) := by
      rw [ptsToUninit_add (m := 1392 + (0x1c8 + 0x22)) (n := 7968 - 0x144a) (by decide),
        ptsToUninit_add (m := 1392) (n := 0x1c8 + 0x22) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    refine Reaches.mono_pre (by
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64 = sp + 0xb18#64 by bv_omega,
        split_low_for_chunk sp 0x1c8 464 rfl, hhi]; exact Entails.rfl) ?_
    sym_steps to 0x960; sym_bind_regs rbCall
    have huc_pack : (SpqrSendDefs.AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗
        ptsToU64 (sp + 0xb18#64) .full s.uc.epoch) ⊢
        UnchunkedCt2SentOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by
      unfold UnchunkedCt2SentOwn
      rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64 = sp + 0xb18#64 by bv_omega]
      exact pure_sepConj_intro_left h38 Entails.rfl
    refine step_send_call (rb := rbCall) (sp := sp) (off := 0x960) (nextOff := 0x964) (sym := spqrCt2SampledSendCt2ChunkSym)
      (sendChunkSingleSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _) hcode hven1
      (deps.ct2_sampled_send_ct2_chunk_ok (fun p => UnchunkedCt2SentOwn m.Block p .full s.uc)
        ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ct2 enc' chunk pa sa
        (relocatable_unchunkedCt2SentOwn m.Block s.uc) (bokTight_encWF_ct2Sampled hbok0) hnc)
      rfl hsp_al hstack_chunk
      (by dsimp only [sendChunkSingleSpec]; refine pure_sepConj_intro_left ?_ Entails.rfl
          dsimp [rbCall, sp]; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩)
      (by sep_rw [huc_pack, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl)
      (by decide) (by decide) rfl fun rb_ret hcs => ?_
    dsimp only [keepCalleeGprs, rbCall, sendChunkSingleSpec]
    refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_
    have hsimd_c1 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (by dsimp [rbCall]; exact arm_simd_eq hsimd) hcs
    let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F) :=
      { uc := s.uc, sending_ct2 := enc' }
    have hcc2_in : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗
        UnchunkedCt2SentOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc) ⊢
        ChunkedCt2SampledOwn m.Block (sp + 0x1260#64) .full s' := by
      unfold ChunkedCt2SampledOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
    have hrel := Entails.trans hcc2_in (relocatable_chunkedCt2SampledOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))
    refine Reaches.mono_pre (by
      sep_rw [hrel, chunkOwn_split ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 56)) chunk]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs456; apply Reaches.exists_left; intro H456
    apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs456.length = 0x1c8 ∧ (∀ dst : BitVec 64, dst.toNat + 0x1c8 ≤ 2 ^ 64 →
        (ptsTo dst .full bs456 ∗ H456) ⊢ ChunkedCt2SampledOwn m.Block dst .full s')⌝ ∗
      (⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨hbs456, hrec456⟩; apply Reaches.pure_left; intro ⟨hc0, hc1, hcat⟩
    refine arm_mat (sp + 0x550#64) 16 (hk := fun m0 _ => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun m1 _ => ?_)
    refine arm_mat (sp + 0x570#64) 2 (hk := fun m2 _ => ?_)
    refine arm_mat (sp + BitVec.ofNat 64 (0x590 + 0x1c8)) 464 (hk := fun mTail hmTail => ?_)
    have h590_b : (sp + 0x590#64).toNat + 456 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1260_b : (sp + 0x1260#64).toNat + 456 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 56) = sp + 0x1428#64 by bv_omega,
        show (sp + 0x1428#64) + 16#64 = sp + 0x1438#64 by bv_omega,
        show (sp + 0x1428#64) + 32#64 = sp + 0x1448#64 by bv_omega]; exact Entails.rfl) ?_
    sym_steps to 0x974; sym_call (arm_ctx_memcpy_ok .full bs456 hpl hctx)
    have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd_c1) hcs
    sym_steps to 0xc00; sym_bind_regs rbEnd
    rw [chunk_q0 hc0 hc1, chunk_q1 hc0 hc1, chunk_idx_ext,
      show ptsTo (sp + 1392#64) .full (leBytes16 chunk.index) = ptsToU16 (sp + 1392#64) .full chunk.index from rfl]
    have hout456 := hrec456 (sp + 1424#64) (by dsimp [sp]; bv_omega)
    have hbody_out : (ChunkedCt2SampledOwn m.Block (sp + 1424#64) .full s' ∗
        ptsTo (sp + BitVec.ofNat 64 (0x590 + 0x1c8)) .full mTail) ⊢
        StatesBodyOwn m.Block (sp + 1424#64) .full (.ct2Sampled s') := by
      unfold StatesBodyOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ mTail)
      rw [show sp + BitVec.ofNat 64 (0x590 + 0x1c8) = (sp + 1424#64) + 0x1c8#64 by bv_omega]
      sep_cancel; exact ⟨by dsimp [sp]; bv_omega, hmTail⟩
    have hchunk_out := chunkOwn_pack (sp + 0x550#64) chunk c0 c1 (by dsimp [sp]; bv_omega) hc0 hc1 hcat
    rw [show (sp + 0x550#64) + 16#64 = sp + 0x560#64 by bv_omega,
      show (sp + 0x550#64) + 32#64 = sp + 0x570#64 by bv_omega] at hchunk_out
    have hmsg : (ChunkOwn (sp + 0x550#64) .full chunk ∗ ptsToUninit (sp + 0x572#64) 4) ⊢
        MsgSlotAt0c00 sp rbEnd.x22 rbEnd.x24 { epoch := s.epoch, payload := .ct2 chunk } := by
      unfold MsgSlotAt0c00; dsimp [rbEnd]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hout456, hbody_out, hchunk_out, hmsg]; exact Entails.rfl) ?_; dsimp only [ptsToU16, ptsToU64]
    refine arm_absorb (bs := leBytes64 _) (sp + 2344#64) (sp + 2384#64) 40 8 rfl (hk := ?_); refine arm_merge (sp + 2344#64) ((sp + 2384#64) + 8#64) 48 456 (hk := ?_)
    refine arm_absorb (sp + 2344#64) ((sp + 2384#64) + 0x1d0#64) 504 464 htail (hk := ?_); refine arm_merge (sp + 2344#64) (sp + 3312#64) 968 1392 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1260#64) 2360 456 hbs456 (hk := ?_); refine arm_absorb (sp + 2344#64) (sp + 0x1428#64) 2816 16 hc0 (hk := ?_)
    refine arm_absorb (sp + 2344#64) (sp + 0x1438#64) 2832 16 hc1 (hk := ?_); refine arm_absorb (bs := leBytes16 _) (sp + 2344#64) (sp + 0x1448#64) 2848 2 rfl (hk := ?_)
    refine arm_merge (sp + 2344#64) (sp + 0x144a#64) 2850 (7968 - 0x144a) (hk := ?_)
    refine Reaches.mono_pre (by sep_cancel) (finish_nonKem_0c00 (pa := pa') (sa := sa') rbEnd
      { state := .ct2Sampled s', msg := { epoch := s.epoch, payload := .ct2 chunk }, key := none }
      hbok_out rfl rfl hsp0 hsp_bnd (by dsimp [rbEnd]; exact arm_simd_eq hsimd_mc)
      rfl rfl rfl rfl rfl rfl rfl hsret_al hsret_bnd hsend hnp (by omega) (by omega) (by omega) (by omega) hcont)
omit [SepPersistent ctx] in
private theorem shrink_arm_nc {ncP ncS : Nat} {rb0 rb : MachineRegs} {stPb : PqRatchetState}
    {v1Pb : V1State} {st0 : States spqrPolyApi (spqrAuthApi F)} {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack rb0 rb stPb v1Pb st0 ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit pc (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed (ncP + chainAndEncodePhys) (ncS + chainAndEncodeSlots) calleeStack rb0 rb stPb v1Pb st0 ∗ SpqrOnceStorageInv pl) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (Carbon.sepConj_mono ?_ Entails.rfl)) h
  unfold SendArmEntry; apply Carbon.sepExists_elim; intro p; apply Carbon.sepExists_elim; intro s
  apply Carbon.pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hp, hs, hrp, hrs⟩
  refine Entails.trans ?_ (sepExists_intro _ p); refine Entails.trans ?_ (sepExists_intro _ s)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, by omega, by omega, by omega, by omega⟩ Entails.rfl

/-- Unified dispatcher for all 9 non-KEM `States::send` arms from `SendArmEntry` to `SendChainAt0c00` (`0x0c00`). -/
theorem send_nonKem_arm_to_0c00_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (st0 : States spqrPolyApi (spqrAuthApi F)) (hbok0 : BOkTight st0)
    (hnot_ku : ∀ s, st0 ≠ .keysUnsampled s) (hnot_hr : ∀ s, st0 ≠ .headerReceived s)
    {post : BitVec 64 → SepProp}
    (hcont : ∀ rb' sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rb' stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (B.nextChunkPhys + chainAndEncodePhys) (B.nextChunkSlots + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb st0 ∗ SpqrOnceStorageInv pl) post := by
  cases st0 with
  | keysUnsampled s => exact False.elim (hnot_ku s rfl)
  | headerReceived s => exact False.elim (hnot_hr s rfl)
  | ekSentCt1Received s => exact shrink_arm_nc m F K sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack (arm_ekSentCt1Received_ok (ctx := ctx) m F K sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx rb0 rb stPb v1Pb s hbok0 hcont)
  | ct1Acknowledged s => exact shrink_arm_nc m F K sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack (arm_ct1Acknowledged_ok (ctx := ctx) m F K sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx rb0 rb stPb v1Pb s hbok0 hcont)
  | noHeaderReceived s => exact shrink_arm_nc m F K sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack (arm_noHeaderReceived_ok (ctx := ctx) m F K sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx rb0 rb stPb v1Pb s hbok0 hcont)
  | keysSampled s => exact (arm_keysSampled_ok (ctx := ctx) m F K B sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx extra hstack_chunk rb0 rb stPb v1Pb s hbok0 hcont)
  | headerSent s => exact (arm_headerSent_ok (ctx := ctx) m F K B sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx deps hstack_chunk rb0 rb stPb v1Pb s hbok0 hcont)
  | ct1Received s => exact (arm_ct1Received_ok (ctx := ctx) m F K B sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx deps hstack_chunk rb0 rb stPb v1Pb s hbok0 hcont)
  | ct1Sampled s => exact (arm_ct1Sampled_ok (ctx := ctx) m F K B sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx extra hstack_chunk rb0 rb stPb v1Pb s hbok0 hcont)
  | ekReceivedCt1Sampled s => exact (arm_ekReceivedCt1Sampled_ok (ctx := ctx) m F K B sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx deps hstack_chunk rb0 rb stPb v1Pb s hbok0 hcont)
  | ct2Sampled s => exact (arm_ct2Sampled_ok (ctx := ctx) m F K B sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack hpl hctx deps hstack_chunk rb0 rb stPb v1Pb s hbok0 hcont)

end Arms6To9

end LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple2
