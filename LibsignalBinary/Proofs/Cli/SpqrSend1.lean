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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendRawVec
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple2

/-! # `spqr::send::<Coins>` Arm Panics & `WeakChainAt0c00` Forwarding (`Cli.SpqrSend1`)
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.SpqrSend1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved StackBelow emp regsOwn ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit Reaches pers_dup sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement relocSiteAt step_atom_call26_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (divergeSpec_frameX16 divergeSpec_frameX30)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Authenticator Chunk PolyEncoder StatesResult V1Send V1State PqRatchetState States spqrPolyApi spqrAuthApi spqrDecodeState spqrHkdfWith)
open LibsignalBinary.Generated.Cli (libsignal_cli_ratchet_cst16_off20Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrKeysSampledSendHdrChunkSym spqrHeaderSentSendEkChunkSym spqrCt1RecvSendEkChunkSym spqrCt1SampledSendCt1ChunkSym spqrEkRecvCt1SampledSendCt1ChunkSym spqrCt2SampledSendCt2ChunkSym CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn PolyDecoderOwn ChunkOwn OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn SpqrSendSampleNttTerminates polyEncoderTag64Own_entails_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad sendChunkSingleSpec sendChunkSingleSpec_frameX30 sendChunkBraidSpec sendChunkBraidSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (NextChunkExtraPre NextChunkExtraPost CliSpqrSendBudgets CliSpqrSendExtDeps)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (sampleNttTerminates_keysUnsampled spqrPolyApi_next_chunk_eq_ok
  bokTight_encWF_keysSampled bokTight_encWF_headerSent bokTight_encWF_ct1Received
  bokTight_encWF_ct1Sampled bokTight_encWF_ekReceivedCt1Sampled bokTight_encWF_ct2Sampled)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body relocatable_unchunkedHeaderSentOwn relocatable_unchunkedEkSentOwn relocatable_unchunkedEkSentCt1ReceivedOwn relocatable_unchunkedCt1SentOwn relocatable_unchunkedCt1SentEkReceivedOwn relocatable_unchunkedCt2SentOwn relocatable_chunkedHeaderSentOwn relocatable_chunkedCt1ReceivedOwn relocatable_chunkedEkReceivedCt1SampledOwn relocatable_chunkedCt2SampledOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (PolyEncoderEncodeResTag64Own sendChunkBraidTag64Spec sendChunkBraidTag64Spec_frameX30 CliSpqrSendArmsExtraDeps OptEsSlotAt0c00 armEntryOffset)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_cst16_off20 ctx_memcpy_ok ctx_coins_fill_drop_ok ctx_dealloc_no_refund_ok coinsFillDropSpec_frameX16 coinsFillDropSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_forget_ptsTo reaches_materialize_pull reaches_reloc_unpack roData_ptsTo_with_bounds maxLogOff_ptsTo_with_bound leBytes128_word128_exact ptsToU64_pair_eq_ptsTo16 chunkOwn_to_parts AuthHdrChunks AuthHeapOwn authenticatorOwn_to_chunks authenticatorOwn_half_split authenticatorOwn_half_rejoin)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (RustVecU8CapOwn rustVecU8Own_eq_exists_cap ratchetDoReserveGrowSpec_frameX16 ratchetDoReserveGrowSpec_frameX30 ratchet_do_reserve_grow_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple (arm_ctx_send_code arm_ctx_memcpy_ok arm_mat arm_forget arm_merge arm_absorb split_low_for_copy split_low_for_chunk ncExtraPre_intro reaches_unpack_nc)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple2 (keepCalleeGprs)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys keysUnsampledArmSlots keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps reaches_false_drop WeakChainAt0c00)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 coinsFillDropSpec_frameX16 coinsFillDropSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 ratchetDoReserveGrowSpec_frameX16 ratchetDoReserveGrowSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx Mlkem768FromSeedTerminates spqrHkdfWith mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
set_option maxRecDepth 100000

private theorem ct1Sampled_cmn1_false {F : ShaCompress}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    ((statesTagWord (.ct1Sampled s) + 1#64) == 0#64) = false := by
  rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord] <;> decide
private theorem step_send_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P pre0 R : SepProp} [SepPersistent ctx]
    {off nextOff cap : Nat} {sym : String} {spec : AbiSpec} {rb : MachineRegs} {sp : BitVec 64} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl) (hven : pl.veneerAt spqrSendCoinsAtom.id off = none)
    (hok : AbiCallOk onExit (pl.symAddr sym) ctx spec) (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hpre : pre0 ⊢ spec.pre rb) (hpull : P ⊢ regsOwn rb ∗ StackBelow sp cap ∗ pre0 ∗ R)
    (hrel : relocSiteAt spqrSendCoinsAtom.relocs off = some (Carbon.ObjLink.RelocSite.mk off .call26 (.sym sym false) 0))
    (hw0 : (word32OfBytesLE spqrSendCoinsAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32) (hoff : (BitVec.ofNat 64 off : BitVec 64) + 4#64 = BitVec.ofNat 64 nextOff)
    (hcont : ∀ rb_ret, CalleeSavedPreserved rb rb_ret → Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 nextOff) (ctx ∗ regsOwn (keepCalleeGprs rb rb_ret sp) ∗ StackBelow sp cap ∗ spec.post rb rb_ret ∗ R) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 off) (ctx ∗ P) post := by
  have hct : pl.callTarget spqrSendCoinsAtom.id off (.sym sym false) = pl.symAddr sym := by rw [Carbon.ObjLink.LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]; rfl
  rw [← hct] at hok
  have hpull' : P ⊢ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R := by rw [hrb_sp]; exact Entails.trans hpull (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left R hpre)))
  refine Reaches.mono_pre (sepConj_mono_right ctx hpull') (step_atom_call26_frameX30 (R := R) (r := { offset := off, kind := .call26, target := .sym sym false, addend := 0 }) hx30 hcode hrel rfl rfl rfl hw0 (by decide) (hrb_sp ▸ hsp) hcap hok fun rb_ret hcs => ?_)
  have hrb : rb_ret = keepCalleeGprs rb rb_ret sp := by
    subst hrb_sp; dsimp [keepCalleeGprs]; apply Carbon.MachineRegs.ext <;> first | rfl | exact hcs.x19_eq | exact hcs.x20_eq | exact hcs.x21_eq | exact hcs.x22_eq | exact hcs.x23_eq | exact hcs.x24_eq | exact hcs.x25_eq | exact hcs.x26_eq | exact hcs.x27_eq | exact hcs.x28_eq | exact hcs.x29_eq | exact hcs.sp_eq
  rw [BitVec.add_assoc, hoff, hrb_sp]; exact Reaches.mono_pre (by rw [congrArg regsOwn hrb]; exact Entails.rfl) (hcont rb_ret hcs)

theorem pack_weak0c00 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (chainPhys chainSlots calleeStack pa sa : Nat) (rb0 rbEnd : MachineRegs) (stPb : PqRatchetState) (epoch : BitVec 64) (abortPre R_drop : SepProp)
    (hsp : rbEnd.sp = rb0.sp - 0x1f80#64) (hsp0 : rb0.sp.toNat % 16 = 0) (hbnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hx21 : rbEnd.x21 = vecNoneNicheWord) (hx22 : rbEnd.x22 = epoch)
    (hx25 : rbEnd.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rbEnd.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rbEnd.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rbEnd.x29 = rb0.sp - 0x60#64)
    (hpa : chainPhys ≤ pa) (hsa : chainSlots ≤ sa)
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb epoch none abortPre) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      ((ctx ∗ regsOwn rbEnd ∗ StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x580 - 0xb0) ∗ ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) (0x1f20 - 0x590) ∗ m.Heap pa sa ∗ abortPre) ∗ R_drop) (fun _ => ⌜False⌝) := by
  intro sp; refine reaches_false_drop Entails.rfl (Reaches.mono_pre ?_ (hk rbEnd))
  unfold WeakChainAt0c00 OptEsSlotAt0c00; dsimp only; simp only [sepExists_sepConj_right]; sep_rw [(rfl : ctx = ctx)]
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  have hx21p : ptsToUninit (sp + 0x580#64) 16 ⊢ ⌜rbEnd.x21 = vecNoneNicheWord⌝ ∗ ptsToUninit (sp + 0x580#64) 16 := pure_sepConj_intro_left hx21 Entails.rfl
  exact sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hsp, hsp0, hbnd, hx22, hx25, hx26, hx28, hx29, hpa, hsa⟩ (by sep_rw [hx21p]; sep_cancel))

private theorem sp_off_eq (sp : BitVec 64) (a b c : Nat) (h : a + b = c) : (sp + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = sp + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem carve_cf0_chunk (sp : BitVec 64) (sz : Nat) (h : 1392 + (sz + 0x22) ≤ 0x1f20 - 0xcf0) :
    ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) = (ptsToUninit (sp + 0xcf0#64) 1392 ∗ ptsToUninit (sp + 0x1260#64) (sz + 0x22) ∗ ptsToUninit (sp + BitVec.ofNat 64 (0x1260 + sz + 0x22)) (0x1f20 - (0x1260 + sz + 0x22))) := by
  rw [show 0x1f20 - 0xcf0 = (1392 + (sz + 0x22)) + (0x1f20 - (0x1260 + sz + 0x22)) by omega, ptsToUninit_add (by omega), ptsToUninit_add (by omega), sepConj_assoc, sp_off_eq sp 0xcf0 1392 0x1260 rfl, sp_off_eq sp 0xcf0 (1392 + (sz + 0x22)) (0x1260 + sz + 0x22) (by omega)]

private theorem finish_copy_050c_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
    (m : MallocngIface onExit pl) (chainPhys chainSlots calleeStack pa sa : Nat) (rb0 rb : MachineRegs) (stPb : PqRatchetState) (st0 : States spqrPolyApi (spqrAuthApi F)) (ep : BitVec 64)
    (abortPre R_drop : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hpa : chainPhys ≤ pa) (hsa : chainSlots ≤ sa)
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb ep none abortPre) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x050c#64)
      (ctx ∗ regsOwn { rb with sp := sp, x22 := ep, x24 := sp + 0x950#64, x25 := sp + 0x550#64, x26 := sp + 0x1260#64, x28 := sp + 0x1060#64, x29 := rb0.sp - 0x60#64 } ∗ StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗ StatesOwn m.Block (sp + 0x950#64) .full st0 ∗ ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗ m.Heap pa sa ∗ abortPre ∗ R_drop) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := arm_ctx_send_code hctx; have hven := hpl.no_veneers spqrSendCoinsAtom.id 0x518; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have htag := (statesOwn_iff_tag_and_body m.Block (sp + 0x950#64) .full st0 (by dsimp [sp]; bv_omega)).1; rw [split_low_for_copy sp]; sep_rw [htag]
  refine reaches_reloc_unpack (src := (sp + 0x950#64) + 8#64) (relocatable_statesBodyOwn m.Block st0) (by dsimp [sp]; bv_omega) (by sep_cancel; exact Entails.rfl) fun bs920 H920 hbs920 _ => ?_
  have h590_b : (sp + 0x590#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h958_b : (sp + 2392#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [show (sp + 0x950#64) + 8#64 = sp + 2392#64 by bv_omega]; sym_steps to 0x518; sym_call (arm_ctx_memcpy_ok .full bs920 hpl hctx); sym_steps to 0x0c00; sym_bind_regs rbEnd; dsimp only [ptsToU64]
  refine arm_merge (sp + 0xb0#64) (sp + 0x550#64) (0x550 - 0xb0) 38 (hk := ?_); refine arm_merge (sp + 0xb0#64) (sp + 0x576#64) (0x576 - 0xb0) 10 (hk := ?_); refine arm_forget (sp + 1424#64) 920 hbs920 (hk := ?_); refine arm_merge (sp + 1424#64) (sp + 2344#64) 920 40 (hk := ?_)
  refine arm_absorb (bs := leBytes64 _) (sp + 1424#64) (sp + 0x950#64) 960 8 rfl (hk := ?_); refine arm_absorb (sp + 1424#64) (sp + 2392#64) 968 920 hbs920 (hk := ?_); refine arm_merge (sp + 1424#64) (sp + 0xcf0#64) 1888 (0x1f20 - 0xcf0) (hk := ?_)
  exact Reaches.mono_pre (by sep_perm) (pack_weak0c00 m chainPhys chainSlots calleeStack pa sa rb0 rbEnd stPb ep abortPre (H920 ∗ R_drop) rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl hpa hsa hk)

private theorem prep_chunk_post_call {onExit : ProcessOutcome → Prop} {ctx P R : SepProp} {rb : MachineRegs} {sp : BitVec 64} {sz : Nat} {NewOwn : SepProp} {Target : BitVec 64 → SepProp} {chunk : Chunk} {off : BitVec 64}
    (hrel : NewOwn ⊢ ∃ₛ (bs : List (BitVec 8)) (H : SepProp), ⌜bs.length = sz ∧ (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Target dst)⌝ ∗ ptsTo (sp + 0x1260#64) .full bs ∗ H)
    (hpull : P ⊢ regsOwn rb ∗ NewOwn ∗ ChunkOwn ((sp + 0x1260#64) + BitVec.ofNat 64 sz) .full chunk ∗ ptsToUninit (sp + 0x550#64) 16 ∗ ptsToUninit (sp + 0x560#64) 16 ∗ ptsToUninit (sp + 0x570#64) 2 ∗ R)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp) (c0 c1 m0 m1 m2 : List (BitVec 8)), bs.length = sz → c0.length = 16 → c1.length = 16 → m0.length = 16 → m1.length = 16 → m2.length = 2 →
      Reaches onExit off (ctx ∗ regsOwn rb ∗ ptsTo (sp + 0x550#64) .full m0 ∗ ptsTo (sp + 0x560#64) .full m1 ∗ ptsTo (sp + 0x570#64) .full m2 ∗ ptsTo (sp + 0x1260#64) .full bs ∗ ptsTo ((sp + 0x1260#64) + BitVec.ofNat 64 sz) .full c0 ∗ ptsTo (((sp + 0x1260#64) + BitVec.ofNat 64 sz) + 16#64) .full c1 ∗ ptsToU16 (((sp + 0x1260#64) + BitVec.ofNat 64 sz) + 32#64) .full chunk.index ∗ H ∗ R) (fun _ => ⌜False⌝)) :
    Reaches onExit off (ctx ∗ P) (fun _ => ⌜False⌝) := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (Entails.trans hpull (sepConj_mono_right _ (sepConj_mono hrel (sepConj_mono (chunkOwn_to_parts ((sp + 0x1260#64) + BitVec.ofNat 64 sz) chunk) Entails.rfl))))) ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun bs => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun H => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun c0 => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]; refine Reaches.exists_left fun c1 => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜bs.length = sz ∧ (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Target dst)⌝ ∗ (⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _)) (Reaches.pure_left fun ⟨hbs, _⟩ => Reaches.pure_left fun ⟨hc0, hc1, _⟩ => ?_)
  refine arm_mat (sp + 0x550#64) 16 (hk := fun m0 hm0 => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun m1 hm1 => ?_); refine arm_mat (sp + 0x570#64) 2 (hk := fun m2 hm2 => ?_); exact Reaches.mono_pre (by sep_perm) (hk bs H c0 c1 m0 m1 m2 hbs hc0 hc1 hm0 hm1 hm2)
private theorem rejoin_chunk_0c00_weak {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P : SepProp} {tag64 : BitVec 64} {m0 m1 m2 : List (BitVec 8)} {R_drop : SepProp}
    (m : MallocngIface onExit pl) (chainPhys chainSlots calleeStack pa sa sz tailLen : Nat) (rb0 rbEnd : MachineRegs) (sp : BitVec 64) (hsp_def : sp = rb0.sp - 0x1f80#64) (stPb : PqRatchetState) (epoch : BitVec 64) (cidx16 : BitVec 16)
    (bs590 tailBs bs1260 c0 c1 : List (BitVec 8)) (abortPre : SepProp)
    (hpull : P ⊢ ctx ∗ regsOwn rbEnd ∗ StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) ∗ ptsTo (sp + 0x550#64) .full m0 ∗ ptsTo (sp + 0x560#64) .full m1 ∗ ptsTo (sp + 0x570#64) .full m2 ∗ ptsToUninit (sp + 0x572#64) 4 ∗ ptsToUninit (sp + 0x576#64) 10 ∗ ptsToUninit (sp + 0x580#64) 16 ∗ ptsTo (sp + 1424#64) .full bs590 ∗ ptsToUninit (sp + BitVec.ofNat 64 (0x590 + sz)) tailLen ∗ ptsToUninit (sp + 2344#64) 40 ∗ ptsToU64 (sp + 2384#64) .full tag64 ∗ ptsToUninit (sp + 2392#64) sz ∗ ptsTo (sp + BitVec.ofNat 64 (2392 + sz)) .full tailBs ∗ ptsToUninit (sp + 3312#64) 1392 ∗ ptsTo (sp + 0x1260#64) .full bs1260 ∗ ptsTo (sp + BitVec.ofNat 64 (0x1260 + sz)) .full c0 ∗ ptsTo (sp + BitVec.ofNat 64 (0x1260 + sz + 16)) .full c1 ∗ ptsToU16 (sp + BitVec.ofNat 64 (0x1260 + sz + 32)) .full cidx16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (0x1260 + sz + 34)) (7968 - (0x1260 + sz + 34)) ∗ m.Heap pa sa ∗ abortPre ∗ R_drop)
    (hsum : sz + tailLen = 920) (hm0 : m0.length = 16) (hm1 : m1.length = 16) (hm2 : m2.length = 2) (hbs590 : bs590.length = sz) (htail : tailBs.length = tailLen) (hbs1260 : bs1260.length = sz) (hc0 : c0.length = 16) (hc1 : c1.length = 16)
    (hsp : rbEnd.sp = rb0.sp - 0x1f80#64) (hsp0 : rb0.sp.toNat % 16 = 0) (hbnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hx21 : rbEnd.x21 = vecNoneNicheWord) (hx22 : rbEnd.x22 = epoch) (hx25 : rbEnd.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rbEnd.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rbEnd.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rbEnd.x29 = rb0.sp - 0x60#64) (hpa : chainPhys ≤ pa) (hsa : chainSlots ≤ sa)
    (hk : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb epoch none abortPre) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) P (fun _ => ⌜False⌝) := by
  refine Reaches.mono_pre hpull ?_; subst hsp_def; let sp := rb0.sp - 0x1f80#64; dsimp only [ptsToU16, ptsToU64]
  refine arm_absorb (sp + 0xb0#64) (sp + 0x550#64) (0x550 - 0xb0) 16 hm0 (hk := ?_); refine arm_absorb (sp + 0xb0#64) (sp + 0x560#64) (0x560 - 0xb0) 16 hm1 (hk := ?_); refine arm_absorb (sp + 0xb0#64) (sp + 0x570#64) (0x570 - 0xb0) 2 hm2 (hk := ?_); refine arm_merge (sp + 0xb0#64) (sp + 0x572#64) (0x572 - 0xb0) 4 (hk := ?_); refine arm_merge (sp + 0xb0#64) (sp + 0x576#64) (0x576 - 0xb0) 10 (hk := ?_); refine arm_forget (bs := bs590) (sp + 1424#64) sz hbs590 (hk := ?_)
  refine arm_merge (sp + 1424#64) (sp + BitVec.ofNat 64 (0x590 + sz)) sz tailLen ?_ (sp_off_eq sp 1424 sz (0x590 + sz) (by omega)) (by omega); rw [hsum]
  refine arm_merge (sp + 1424#64) (sp + 2344#64) 920 40 (hk := ?_); refine arm_absorb (bs := leBytes64 _) (sp + 1424#64) (sp + 2384#64) 960 8 rfl (hk := ?_); refine arm_merge (sp + 1424#64) (sp + 2392#64) 968 sz ?_ (by bv_omega) (by omega)
  refine arm_absorb (bs := tailBs) (sp + 1424#64) (sp + BitVec.ofNat 64 (2392 + sz)) (968 + sz) tailLen htail ?_ (sp_off_eq sp 1424 (968 + sz) (2392 + sz) (by omega)) (by omega); rw [show 968 + sz + tailLen = 1888 by omega]
  refine arm_merge (sp + 1424#64) (sp + 3312#64) 1888 1392 (hk := ?_); refine arm_absorb (bs := bs1260) (sp + 1424#64) (sp + 0x1260#64) 3280 sz hbs1260 ?_ (by bv_omega) (by omega)
  refine arm_absorb (bs := c0) (sp + 1424#64) (sp + BitVec.ofNat 64 (0x1260 + sz)) (3280 + sz) 16 hc0 ?_ (sp_off_eq sp 1424 (3280 + sz) (0x1260 + sz) (by omega)) (by omega)
  refine arm_absorb (bs := c1) (sp + 1424#64) (sp + BitVec.ofNat 64 (0x1260 + sz + 16)) (3280 + sz + 16) 16 hc1 ?_ (sp_off_eq sp 1424 (3280 + sz + 16) (0x1260 + sz + 16) (by omega)) (by omega)
  refine arm_absorb (bs := leBytes16 _) (sp + 1424#64) (sp + BitVec.ofNat 64 (0x1260 + sz + 32)) (3280 + sz + 32) 2 rfl ?_ (sp_off_eq sp 1424 (3280 + sz + 32) (0x1260 + sz + 32) (by omega)) (by omega)
  refine arm_merge (sp + 1424#64) (sp + BitVec.ofNat 64 (0x1260 + sz + 34)) (3280 + sz + 34) (7968 - (0x1260 + sz + 34)) ?_ (sp_off_eq sp 1424 (3280 + sz + 34) (0x1260 + sz + 34) (by omega)) (by omega)
  rw [show 3280 + sz + 34 + (7968 - (0x1260 + sz + 34)) = 0x1f20 - 0x590 by omega]
  exact Reaches.mono_pre (by sep_perm) (pack_weak0c00 m chainPhys chainSlots calleeStack pa sa rb0 rbEnd stPb epoch abortPre R_drop hsp hsp0 hbnd hx21 hx22 hx25 hx26 hx28 hx29 hpa hsa hk)

section NonKemWeak
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (callocStack hookStack chainPhys chainSlots calleeStack pa sa : Nat) (abortPre R_drop : SepProp)
abbrev ArmWeakGoal (rb0 rb : MachineRegs) (stPb : PqRatchetState) (st0 : States spqrPolyApi (spqrAuthApi F)) : Prop :=
  let sp := rb0.sp - 0x1f80#64
  Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
    (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
      ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗ StatesOwn m.Block (sp + 0x950#64) .full st0 ∗ ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗ m.Heap pa sa ∗ SpqrOnceStorageInv pl ∗ abortPre ∗ R_drop) (fun _ => ⌜False⌝)
set_option maxHeartbeats 350000 in
private theorem arm_keysSampled_weak (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre) (rb0 rb : MachineRegs) (stPb : PqRatchetState) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape tape' : List (BitVec 8))
    (hbok0 : BOkTight (.keysSampled s)) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack) (hpa : B.nextChunkPhys + chainPhys ≤ pa) (hsa : B.nextChunkSlots + chainSlots ≤ sa) (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = statesTagWord (.keysSampled s)) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hst : (States.keysSampled s).send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hk : sOut.key = none → ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch none abortPre) (fun _ => ⌜False⌝)) :
    ArmWeakGoal (ctx := ctx) m F calleeStack pa sa abortPre R_drop rb0 rb stPb (.keysSampled s) := by
  unfold ArmWeakGoal; intro sp; have hcode := arm_ctx_send_code hctx; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord (.keysSampled s), x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]; clear hrb_eq
  dsimp only [armEntryOffset]; simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk, StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  rcases hnc_raw : spqrPolyApi.next_chunk s.sending_hdr with p | ⟨enc', chunk⟩ <;> rw [hnc_raw] at hst <;> cases hst; have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, UnchunkedHeaderSentOwn, statesTagWord]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail416 => ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗ (⌜((sp + 2384#64) + 0x198#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _)) (Reaches.pure_left fun ⟨_, htail⟩ => Reaches.pure_left fun h68 => ?_)
  refine Reaches.mono_pre (by rw [show ((sp + 2384#64) + 0x198#64) + 0x60#64 = sp + 0xb48#64 by bv_omega, split_low_for_chunk sp 0x1f8 416 rfl, carve_cf0_chunk sp 0x1f8 (by decide)]; exact Entails.rfl) ?_; sym_steps to 0x4d4; sym_bind_regs rbCall
  have huc : (AuthenticatorOwn m.Block ((sp + 2384#64) + 0x198#64) .full s.uc.auth ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x198#64) + 0x30#64) .full s.uc.ek ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x198#64) + 0x48#64) .full s.uc.dk ∗ ptsToU64 (sp + 0xb48#64) .full s.uc.epoch) ⊢ UnchunkedHeaderSentOwn m.Block ((sp + 2392#64) + 0x190#64) .full s.uc := by unfold UnchunkedHeaderSentOwn; rw [show (sp + 2392#64) + 0x190#64 = (sp + 2384#64) + 0x198#64 by bv_omega, show ((sp + 2384#64) + 0x198#64) + 0x60#64 = sp + 0xb48#64 by bv_omega]; exact pure_sepConj_intro_left h68 Entails.rfl
  refine step_send_call (rb := rbCall) (sp := sp) (off := 0x4d4) (nextOff := 0x4d8) (sym := spqrKeysSampledSendHdrChunkSym) (sendChunkSingleSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _) hcode (hpl.no_veneers spqrSendCoinsAtom.id 0x4d4) (pdeps.arms_extra.keys_sampled_send_hdr_chunk_68_ok (fun q => UnchunkedHeaderSentOwn m.Block q .full s.uc) (sp + 2392#64) (sp + 0x1260#64) s.sending_hdr enc' chunk pa sa (relocatable_unchunkedHeaderSentOwn m.Block s.uc) (bokTight_encWF_keysSampled hbok0) hnc) rfl hsp_al hstack_chunk (by dsimp only [sendChunkSingleSpec, rbCall, sp]; exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩ Entails.rfl) (by sep_rw [huc, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega]; sep_cancel; exact Entails.rfl) (by decide) (by decide) rfl fun rb_ret _ => ?_
  dsimp only [keepCalleeGprs, rbCall, sendChunkSingleSpec]; refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_
  refine prep_chunk_post_call (sz := 0x1f8) (((relocatable_polyEncoderOwn m.Block enc').seq (relocatable_unchunkedHeaderSentOwn m.Block s.uc)) (sp + 0x1260#64) (by dsimp [sp]; bv_omega)) (by dsimp only; sep_cancel; exact Entails.rfl) fun bs504 H504 c0 c1 _ _ _ hbs504 hc0 hc1 _ _ _ => ?_
  have h590_b : (sp + 0x590#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_b : (sp + 0x1260#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x4e8; refine Reaches.mono_pre (by rw [show (sp + 0x1260#64) + BitVec.ofNat 64 0x1f8 = sp + 0x1458#64 by bv_omega, show (sp + 0x1458#64) + 16#64 = sp + 0x1468#64 by bv_omega, show (sp + 0x1458#64) + 32#64 = sp + 0x1478#64 by bv_omega]; exact Entails.rfl) ?_
  sym_steps to 0x4e8; sym_call (arm_ctx_memcpy_ok .full bs504 hpl hctx); sym_steps to 0xc00; sym_bind_regs rbEnd
  exact rejoin_chunk_0c00_weak m chainPhys chainSlots calleeStack pa' sa' 0x1f8 416 rb0 rbEnd sp rfl stPb s.uc.epoch chunk.index bs504 tail416 bs504 c0 c1 abortPre (by simp only [Nat.reduceAdd, Nat.reduceSub]; rw [show (sp + 2384#64) + 0x200#64 = sp + 2896#64 by bv_omega]; sep_cancel; exact Entails.rfl) rfl (by simp) (by simp) (by simp) hbs504 htail hbs504 hc0 hc1 rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl (by omega) (by omega) (hk rfl)
set_option maxHeartbeats 350000 in
private theorem arm_headerSent_weak (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (rb0 rb : MachineRegs) (stPb : PqRatchetState) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape tape' : List (BitVec 8))
    (hbok0 : BOkTight (.headerSent s)) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack) (hpa : B.nextChunkPhys + chainPhys ≤ pa) (hsa : B.nextChunkSlots + chainSlots ≤ sa) (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = statesTagWord (.headerSent s)) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hst : (States.headerSent s).send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hk : sOut.key = none → ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch none abortPre) (fun _ => ⌜False⌝)) :
    ArmWeakGoal (ctx := ctx) m F calleeStack pa sa abortPre R_drop rb0 rb stPb (.headerSent s) := by
  unfold ArmWeakGoal; intro sp; have hcode := arm_ctx_send_code hctx; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord (.headerSent s), x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]; clear hrb_eq
  dsimp only [armEntryOffset]; simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.send_ek_chunk, StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  rcases hnc_raw : spqrPolyApi.next_chunk s.sending_ek with p | ⟨enc', chunk⟩ <;> rw [hnc_raw] at hst <;> cases hst; have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn, statesTagWord]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail40 => ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x370 ≤ 2 ^ 64⌝ ∗ (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _))) (Reaches.pure_left fun ⟨_, htail⟩ => Reaches.pure_left fun _ => Reaches.pure_left fun h50 => ?_)
  refine Reaches.mono_pre (by rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64 = sp + 0xb30#64 by bv_omega, split_low_for_chunk sp 0x370 40 rfl, carve_cf0_chunk sp 0x370 (by decide)]; exact Entails.rfl) ?_; sym_steps to 0x3d4; sym_bind_regs rbCall
  have huc : (AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗ SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64) .full s.uc.dk ∗ ptsToU64 (sp + 0xb30#64) .full s.uc.epoch) ⊢ UnchunkedEkSentOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by unfold UnchunkedEkSentOwn; rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64 = sp + 0xb30#64 by bv_omega]; exact pure_sepConj_intro_left h50 Entails.rfl
  refine step_send_call (rb := rbCall) (sp := sp) (off := 0x3d4) (nextOff := 0x3d8) (sym := spqrHeaderSentSendEkChunkSym) (sendChunkBraidSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _) hcode (hpl.no_veneers spqrSendCoinsAtom.id 0x3d4) (deps.header_sent_send_ek_chunk_ok (fun q => UnchunkedEkSentOwn m.Block q .full s.uc) ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ek enc' s.receiving_ct1 chunk pa sa (relocatable_unchunkedEkSentOwn m.Block s.uc) (bokTight_encWF_headerSent hbok0) hnc) rfl hsp_al hstack_chunk (by dsimp only [sendChunkBraidSpec, rbCall, sp]; exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩ Entails.rfl) (by sep_rw [huc, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl) (by decide) (by decide) rfl fun rb_ret _ => ?_
  dsimp only [keepCalleeGprs, rbCall, sendChunkBraidSpec]; refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_; let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F) := { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }
  have hchs : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗ UnchunkedEkSentOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc ∗ PolyDecoderOwn m.Block ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 80)) .full s.receiving_ct1) ⊢ ChunkedHeaderSentOwn m.Block (sp + 0x1260#64) .full s' := by unfold ChunkedHeaderSentOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
  refine prep_chunk_post_call (sz := 0x370) (Entails.trans hchs (relocatable_chunkedHeaderSentOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))) (by sep_cancel; exact Entails.rfl) fun bs880 H880 c0 c1 _ _ _ hbs880 hc0 hc1 _ _ _ => ?_
  have h590_b : (sp + 0x590#64).toNat + 880 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_b : (sp + 0x1260#64).toNat + 880 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x3e8; refine Reaches.mono_pre (by rw [show (sp + 0x1260#64) + BitVec.ofNat 64 0x370 = sp + 0x15d0#64 by bv_omega, show (sp + 0x15d0#64) + 16#64 = sp + 0x15e0#64 by bv_omega, show (sp + 0x15d0#64) + 32#64 = sp + 0x15f0#64 by bv_omega]; exact Entails.rfl) ?_
  sym_steps to 0x3e8; sym_call (arm_ctx_memcpy_ok .full bs880 hpl hctx); sym_steps to 0xc00; sym_bind_regs rbEnd
  exact rejoin_chunk_0c00_weak m chainPhys chainSlots calleeStack pa' sa' 0x370 40 rb0 rbEnd sp rfl stPb s.uc.epoch chunk.index bs880 tail40 bs880 c0 c1 abortPre (by simp only [Nat.reduceAdd, Nat.reduceSub]; rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega, show (sp + 2384#64) + 0x378#64 = sp + 3272#64 by bv_omega]; sep_cancel; exact Entails.rfl) rfl (by simp) (by simp) (by simp) hbs880 htail hbs880 hc0 hc1 rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl (by omega) (by omega) (hk rfl)
set_option maxHeartbeats 300000 in
private theorem arm_nonKem_chunk_3_weak (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (rb0 rb : MachineRegs) (stPb : PqRatchetState) (st0 : States spqrPolyApi (spqrAuthApi F)) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape tape' : List (BitVec 8)) (hbok0 : BOkTight st0) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack) (hpa : B.nextChunkPhys + chainPhys ≤ pa) (hsa : B.nextChunkSlots + chainSlots ≤ sa)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = statesTagWord st0) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hst : st0.send K (coinsTapePad tape) = .ok (sOut, tape')) (hcase : ∃ s, st0 = .ct1Received s) (hk : sOut.key = none → ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch none abortPre) (fun _ => ⌜False⌝)) :
    ArmWeakGoal (ctx := ctx) m F calleeStack pa sa abortPre R_drop rb0 rb stPb st0 := by
  unfold ArmWeakGoal; intro sp; have hcode := arm_ctx_send_code hctx; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord st0, x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]; clear hrb_eq; rcases hcase with ⟨s, rfl⟩
  dsimp only [armEntryOffset]; simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.send_ek_chunk, StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  rcases hnc_raw : spqrPolyApi.next_chunk s.sending_ek with p | ⟨enc', chunk⟩ <;> rw [hnc_raw] at hst <;> cases hst; have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, statesTagWord]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail416 => ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗ (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _))) (Reaches.pure_left fun ⟨_, htail⟩ => Reaches.pure_left fun _ => Reaches.pure_left fun h68 => ?_)
  refine Reaches.mono_pre (by rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x60#64 = sp + 0xb48#64 by bv_omega, split_low_for_chunk sp 0x1f8 416 rfl, carve_cf0_chunk sp 0x1f8 (by decide)]; exact Entails.rfl) ?_; sym_steps to 0x42c; sym_bind_regs rbCall
  have huc : (AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗ SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64) .full s.uc.dk ∗ SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64) .full s.uc.ct1 ∗ ptsToU64 (sp + 0xb48#64) .full s.uc.epoch) ⊢ UnchunkedEkSentCt1ReceivedOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by unfold UnchunkedEkSentCt1ReceivedOwn; rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x60#64 = sp + 0xb48#64 by bv_omega]; exact pure_sepConj_intro_left h68 Entails.rfl
  refine step_send_call (rb := rbCall) (sp := sp) (off := 0x42c) (nextOff := 0x430) (sym := spqrCt1RecvSendEkChunkSym) (sendChunkSingleSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _) hcode (hpl.no_veneers spqrSendCoinsAtom.id 0x42c) (deps.ct1_recv_send_ek_chunk_ok (fun q => UnchunkedEkSentCt1ReceivedOwn m.Block q .full s.uc) ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ek enc' chunk pa sa (relocatable_unchunkedEkSentCt1ReceivedOwn m.Block s.uc) (bokTight_encWF_ct1Received hbok0) hnc) rfl hsp_al hstack_chunk (by dsimp only [sendChunkSingleSpec, rbCall, sp]; exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩ Entails.rfl) (by sep_rw [huc, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl) (by decide) (by decide) rfl fun rb_ret _ => ?_
  dsimp only [keepCalleeGprs, rbCall, sendChunkSingleSpec]; refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_; let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F) := { uc := s.uc, sending_ek := enc' }
  have hccr : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗ UnchunkedEkSentCt1ReceivedOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc) ⊢ ChunkedCt1ReceivedOwn m.Block (sp + 0x1260#64) .full s' := by unfold ChunkedCt1ReceivedOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
  refine prep_chunk_post_call (sz := 0x1f8) (Entails.trans hccr (relocatable_chunkedCt1ReceivedOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))) (by sep_cancel; exact Entails.rfl) fun bs504 H504 c0 c1 _ _ _ hbs504 hc0 hc1 _ _ _ => ?_
  have h590_b : (sp + 0x590#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_b : (sp + 0x1260#64).toNat + 504 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x440; refine Reaches.mono_pre (by rw [show (sp + 0x1260#64) + BitVec.ofNat 64 0x1f8 = sp + 0x1458#64 by bv_omega, show (sp + 0x1458#64) + 16#64 = sp + 0x1468#64 by bv_omega, show (sp + 0x1458#64) + 32#64 = sp + 0x1478#64 by bv_omega]; exact Entails.rfl) ?_
  sym_steps to 0x440; sym_call (arm_ctx_memcpy_ok .full bs504 hpl hctx); sym_steps to 0xc00; sym_bind_regs rbEnd
  exact rejoin_chunk_0c00_weak m chainPhys chainSlots calleeStack pa' sa' 0x1f8 416 rb0 rbEnd sp rfl stPb s.uc.epoch chunk.index bs504 tail416 bs504 c0 c1 abortPre (by simp only [Nat.reduceAdd, Nat.reduceSub]; rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega, show (sp + 2384#64) + 0x200#64 = sp + 2896#64 by bv_omega]; sep_cancel; exact Entails.rfl) rfl (by simp) (by simp) (by simp) hbs504 htail hbs504 hc0 hc1 rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl (by omega) (by omega) (hk rfl)
set_option maxHeartbeats 300000 in
private theorem arm_ct1Sampled_weak (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre) (rb0 rb : MachineRegs) (stPb : PqRatchetState) (st0 : States spqrPolyApi (spqrAuthApi F)) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape tape' : List (BitVec 8)) (hbok0 : BOkTight st0) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack) (hpa : B.nextChunkPhys + chainPhys ≤ pa) (hsa : B.nextChunkSlots + chainSlots ≤ sa) (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = statesTagWord st0) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hst : st0.send K (coinsTapePad tape) = .ok (sOut, tape')) (hcase : ∃ s, st0 = .ct1Sampled s) (hk : sOut.key = none → ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch none abortPre) (fun _ => ⌜False⌝)) :
    ArmWeakGoal (ctx := ctx) m F calleeStack pa sa abortPre R_drop rb0 rb stPb st0 := by
  unfold ArmWeakGoal; intro sp; have hcode := arm_ctx_send_code hctx; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord st0, x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]; clear hrb_eq; rcases hcase with ⟨s, rfl⟩
  dsimp only [armEntryOffset]; simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.send_ct1_chunk, StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  rcases hnc_raw : spqrPolyApi.next_chunk s.sending_ct1 with p | ⟨enc', chunk⟩ <;> rw [hnc_raw] at hst <;> cases hst; have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, UnchunkedCt1SentOwn]
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64⌝ ∗ (⌜((sp + 2384#64) + 0x190#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _)) (Reaches.pure_left fun _ => Reaches.pure_left fun h80 => ?_)
  have hlow := split_low_for_chunk sp 0x398 0 rfl; simp only [Carbon.ptsToUninit_zero, Carbon.emp_sepConj] at hlow
  refine Reaches.mono_pre (by rw [show ((sp + 2384#64) + 0x190#64) + 0x78#64 = sp + 0xb58#64 by bv_omega, hlow, carve_cf0_chunk sp 0x3a0 (by decide)]; exact Entails.rfl) ?_; sym_steps to 0x484; sym_bind_regs rbCall
  have huc : (AuthenticatorOwn m.Block ((sp + 2384#64) + 0x190#64) .full s.uc.auth ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x190#64) + 0x30#64) .full s.uc.hdr ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x190#64) + 0x48#64) .full s.uc.es ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 0x190#64) + 0x60#64) .full s.uc.ct1 ∗ ptsToU64 (sp + 0xb58#64) .full s.uc.epoch) ⊢ UnchunkedCt1SentOwn m.Block ((sp + 2384#64) + 0x190#64) .full s.uc := by unfold UnchunkedCt1SentOwn; rw [show ((sp + 2384#64) + 0x190#64) + 0x78#64 = sp + 0xb58#64 by bv_omega]; exact pure_sepConj_intro_left h80 Entails.rfl
  refine step_send_call (rb := rbCall) (sp := sp) (off := 0x484) (nextOff := 0x488) (sym := spqrCt1SampledSendCt1ChunkSym) (sendChunkBraidTag64Spec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _) hcode (hpl.no_veneers spqrSendCoinsAtom.id 0x484) (pdeps.arms_extra.ct1_sampled_send_ct1_chunk_tag64_ok (fun q => UnchunkedCt1SentOwn m.Block q .full s.uc) (sp + 2384#64) (sp + 0x1260#64) s.sending_ct1 enc' s.receiving_ek chunk pa sa (relocatable_unchunkedCt1SentOwn m.Block s.uc) (bokTight_encWF_ct1Sampled hbok0) hnc) rfl hsp_al hstack_chunk (by dsimp only [sendChunkBraidTag64Spec, rbCall, sp]; exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩ Entails.rfl) (by sep_rw [huc, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl) (by decide) (by decide) rfl fun rb_ret _ => ?_
  dsimp only [keepCalleeGprs, rbCall, sendChunkBraidTag64Spec]; refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_; rw [show (sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 128 + 0x190) = sp + 0x1600#64 by bv_omega]
  let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) := { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }
  have hst_in : (PolyEncoderTag64Own m.Block (sp + 0x1260#64) .full enc' ∗ UnchunkedCt1SentOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc ∗ PolyDecoderOwn m.Block ((sp + 0x1260#64) + BitVec.ofNat 64 (0x190 + 128)) .full s.receiving_ek) ⊢ ptsToU64 (sp + 0x1260#64) .full (statesTagWord (.ct1Sampled s')) ∗ StatesBodyOwn m.Block ((sp + 0x1260#64) + 8#64) .full (.ct1Sampled s') := by refine Entails.trans ?_ ((statesOwn_iff_tag_and_body m.Block (sp + 0x1260#64) .full (.ct1Sampled s') (by dsimp [sp]; bv_omega)).1); unfold StatesOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
  refine reaches_reloc_unpack (src := (sp + 0x1260#64) + 8#64) (relocatable_statesBodyOwn m.Block (.ct1Sampled s')) (by dsimp [sp]; bv_omega) (by sep_rw [hst_in]; sep_cancel; exact Entails.rfl) fun bs920 H920 hbs920 _ => ?_
  sep_rw [chunkOwn_to_parts (sp + 0x1600#64) chunk]; simp only [sepExists_sepConj_left]; refine Reaches.exists_left fun c0 => Reaches.exists_left fun c1 => Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜c0.length = 16 ∧ c1.length = 16 ∧ chunk.data.toList = c0 ++ c1⌝ ∗ _) (Reaches.pure_left fun ⟨hc0, hc1, _⟩ => ?_)
  refine arm_mat (sp + 0x550#64) 16 (hk := fun _ _ => ?_); refine arm_mat (sp + 0x560#64) 16 (hk := fun _ _ => ?_); refine arm_mat (sp + 0x570#64) 2 (hk := fun _ _ => ?_)
  have h590_b : (sp + 0x590#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1268_b : (sp + 0x1268#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x498; have _hcmn := ct1Sampled_cmn1_false s'
  rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega, show (sp + 0x1600#64) + 16#64 = sp + 0x1610#64 by bv_omega, show (sp + 0x1600#64) + 32#64 = sp + 0x1620#64 by bv_omega]
  sym_steps to 0x498; sym_call (arm_ctx_memcpy_ok .full bs920 hpl hctx); sym_steps to 0xc00; sym_bind_regs rbEnd; dsimp only [ptsToU16, ptsToU64]
  refine arm_absorb (sp + 0xb0#64) (sp + 0x550#64) (0x550 - 0xb0) 16 (Carbon.Pure.leBytes128_length _) (hk := ?_); refine arm_absorb (sp + 0xb0#64) (sp + 0x560#64) (0x560 - 0xb0) 16 (Carbon.Pure.leBytes128_length _) (hk := ?_); refine arm_absorb (sp + 0xb0#64) (sp + 0x570#64) (0x570 - 0xb0) 2 rfl (hk := ?_); refine arm_merge (sp + 0xb0#64) (sp + 0x572#64) (0x572 - 0xb0) 4 (hk := ?_); refine arm_merge (sp + 0xb0#64) (sp + 0x576#64) (0x576 - 0xb0) 10 (hk := ?_); refine arm_forget (sp + 1424#64) 920 hbs920 (hk := ?_)
  refine arm_merge (sp + 1424#64) (sp + 2344#64) 920 40 (hk := ?_); refine arm_merge (sp + 1424#64) (sp + 2384#64) 960 928 (hk := ?_); refine arm_merge (sp + 1424#64) (sp + 0xcf0#64) 1888 1392 (hk := ?_); refine arm_absorb (bs := leBytes64 _) (sp + 1424#64) (sp + 0x1260#64) 3280 8 rfl (hk := ?_); refine arm_absorb (sp + 1424#64) (sp + 0x1268#64) 3288 920 hbs920 (hk := ?_); refine arm_absorb (sp + 1424#64) (sp + 0x1600#64) 4208 16 hc0 (hk := ?_); refine arm_absorb (sp + 1424#64) (sp + 0x1610#64) 4224 16 hc1 (hk := ?_); refine arm_absorb (bs := leBytes16 _) (sp + 1424#64) (sp + 0x1620#64) 4240 2 rfl (hk := ?_); refine arm_merge (sp + 1424#64) (sp + BitVec.ofNat 64 (0x1260 + 0x3a0 + 0x22)) 4242 (0x1f20 - (0x1260 + 0x3a0 + 0x22)) (hk := ?_)
  exact Reaches.mono_pre (by sep_perm) (pack_weak0c00 m chainPhys chainSlots calleeStack pa' sa' rb0 rbEnd stPb s.uc.epoch abortPre (H920 ∗ SpqrOnceStorageInv pl ∗ R_drop) rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl (by omega) (by omega) (hk rfl))
set_option maxHeartbeats 350000 in
private theorem arm_ekReceivedCt1Sampled_weak (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (rb0 rb : MachineRegs) (stPb : PqRatchetState) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F)) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape tape' : List (BitVec 8)) (hbok0 : BOkTight (.ekReceivedCt1Sampled s)) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack) (hpa : B.nextChunkPhys + chainPhys ≤ pa) (hsa : B.nextChunkSlots + chainSlots ≤ sa)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = statesTagWord (.ekReceivedCt1Sampled s)) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hst : (States.ekReceivedCt1Sampled s).send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hk : sOut.key = none → ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch none abortPre) (fun _ => ⌜False⌝)) :
    ArmWeakGoal (ctx := ctx) m F calleeStack pa sa abortPre R_drop rb0 rb stPb (.ekReceivedCt1Sampled s) := by
  unfold ArmWeakGoal; intro sp; have hcode := arm_ctx_send_code hctx; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord (.ekReceivedCt1Sampled s), x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]; clear hrb_eq
  dsimp only [armEntryOffset]; simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk, StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  rcases hnc_raw : spqrPolyApi.next_chunk s.sending_ct1 with p | ⟨enc', chunk⟩ <;> rw [hnc_raw] at hst <;> cases hst; have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, statesTagWord]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail392 => ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail392.length = 392⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x210 ≤ 2 ^ 64⌝ ∗ (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _))) (Reaches.pure_left fun ⟨_, htail⟩ => Reaches.pure_left fun _ => Reaches.pure_left fun h80 => ?_)
  refine Reaches.mono_pre (by rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x78#64 = sp + 0xb60#64 by bv_omega, split_low_for_chunk sp 0x210 392 rfl, carve_cf0_chunk sp 0x210 (by decide)]; exact Entails.rfl) ?_; sym_steps to 0x9b0; sym_bind_regs rbCall
  have huc : (AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗ SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64) .full s.uc.es ∗ SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x48#64) .full s.uc.ek ∗ SpqrByteVecOwn m.Block ((((sp + 2384#64) + 8#64) + 0x190#64) + 0x60#64) .full s.uc.ct1 ∗ ptsToU64 (sp + 0xb60#64) .full s.uc.epoch) ⊢ UnchunkedCt1SentEkReceivedOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by unfold UnchunkedCt1SentEkReceivedOwn; rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x78#64 = sp + 0xb60#64 by bv_omega]; exact pure_sepConj_intro_left h80 Entails.rfl
  refine step_send_call (rb := rbCall) (sp := sp) (off := 0x9b0) (nextOff := 0x9b4) (sym := spqrEkRecvCt1SampledSendCt1ChunkSym) (sendChunkSingleSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _) hcode (hpl.no_veneers spqrSendCoinsAtom.id 0x9b0) (deps.ek_recv_ct1_sampled_send_ct1_chunk_ok (fun q => UnchunkedCt1SentEkReceivedOwn m.Block q .full s.uc) ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ct1 enc' chunk pa sa (relocatable_unchunkedCt1SentEkReceivedOwn m.Block s.uc) (bokTight_encWF_ekReceivedCt1Sampled hbok0) hnc) rfl hsp_al hstack_chunk (by dsimp only [sendChunkSingleSpec, rbCall, sp]; exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩ Entails.rfl) (by sep_rw [huc, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl) (by decide) (by decide) rfl fun rb_ret _ => ?_
  dsimp only [keepCalleeGprs, rbCall, sendChunkSingleSpec]; refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_; let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F) := { uc := s.uc, sending_ct1 := enc' }
  have hcer : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗ UnchunkedCt1SentEkReceivedOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc) ⊢ ChunkedEkReceivedCt1SampledOwn m.Block (sp + 0x1260#64) .full s' := by unfold ChunkedEkReceivedCt1SampledOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
  refine prep_chunk_post_call (sz := 0x210) (Entails.trans hcer (relocatable_chunkedEkReceivedCt1SampledOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))) (by sep_cancel; exact Entails.rfl) fun bs528 H528 c0 c1 _ _ _ hbs528 hc0 hc1 _ _ _ => ?_
  have h590_b : (sp + 0x590#64).toNat + 528 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_b : (sp + 0x1260#64).toNat + 528 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x9c4; refine Reaches.mono_pre (by rw [show (sp + 0x1260#64) + BitVec.ofNat 64 0x210 = sp + 0x1470#64 by bv_omega, show (sp + 0x1470#64) + 16#64 = sp + 0x1480#64 by bv_omega, show (sp + 0x1470#64) + 32#64 = sp + 0x1490#64 by bv_omega]; exact Entails.rfl) ?_
  sym_steps to 0x9c4; sym_call (arm_ctx_memcpy_ok .full bs528 hpl hctx); sym_steps to 0xc00; sym_bind_regs rbEnd
  exact rejoin_chunk_0c00_weak m chainPhys chainSlots calleeStack pa' sa' 0x210 392 rb0 rbEnd sp rfl stPb s.uc.epoch chunk.index bs528 tail392 bs528 c0 c1 abortPre (by simp only [Nat.reduceAdd, Nat.reduceSub]; rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega, show (sp + 2384#64) + 0x218#64 = sp + 2920#64 by bv_omega]; sep_cancel; exact Entails.rfl) rfl (by simp) (by simp) (by simp) hbs528 htail hbs528 hc0 hc1 rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl (by omega) (by omega) (hk rfl)
set_option maxHeartbeats 350000 in
private theorem arm_ct2Sampled_weak (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (rb0 rb : MachineRegs) (stPb : PqRatchetState) (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape tape' : List (BitVec 8)) (hbok0 : BOkTight (.ct2Sampled s)) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack) (hpa : B.nextChunkPhys + chainPhys ≤ pa) (hsa : B.nextChunkSlots + chainSlots ≤ sa)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = statesTagWord (.ct2Sampled s)) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hst : (States.ct2Sampled s).send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hk : sOut.key = none → ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch none abortPre) (fun _ => ⌜False⌝)) :
    ArmWeakGoal (ctx := ctx) m F calleeStack pa sa abortPre R_drop rb0 rb stPb (.ct2Sampled s) := by
  unfold ArmWeakGoal; intro sp; have hcode := arm_ctx_send_code hctx; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord (.ct2Sampled s), x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]; clear hrb_eq
  dsimp only [armEntryOffset]; simp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.send_ct2_chunk, StatesResult.ofPanic, Bind.bind, Except.bind] at hst
  rcases hnc_raw : spqrPolyApi.next_chunk s.sending_ct2 with p | ⟨enc', chunk⟩ <;> rw [hnc_raw] at hst <;> cases hst; have hnc := spqrPolyApi_next_chunk_eq_ok hnc_raw; dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, statesTagWord]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail464 => ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail464.length = 464⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗ (⌜(((sp + 2384#64) + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _))) (Reaches.pure_left fun ⟨_, htail⟩ => Reaches.pure_left fun _ => Reaches.pure_left fun h38 => ?_)
  refine Reaches.mono_pre (by rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64 = sp + 0xb18#64 by bv_omega, split_low_for_chunk sp 0x1c8 464 rfl, carve_cf0_chunk sp 0x1c8 (by decide)]; exact Entails.rfl) ?_; sym_steps to 0x960; sym_bind_regs rbCall
  have huc : (AuthenticatorOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc.auth ∗ ptsToU64 (sp + 0xb18#64) .full s.uc.epoch) ⊢ UnchunkedCt2SentOwn m.Block (((sp + 2384#64) + 8#64) + 0x190#64) .full s.uc := by unfold UnchunkedCt2SentOwn; rw [show (((sp + 2384#64) + 8#64) + 0x190#64) + 0x30#64 = sp + 0xb18#64 by bv_omega]; exact pure_sepConj_intro_left h38 Entails.rfl
  refine step_send_call (rb := rbCall) (sp := sp) (off := 0x960) (nextOff := 0x964) (sym := spqrCt2SampledSendCt2ChunkSym) (sendChunkSingleSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _) hcode (hpl.no_veneers spqrSendCoinsAtom.id 0x960) (deps.ct2_sampled_send_ct2_chunk_ok (fun q => UnchunkedCt2SentOwn m.Block q .full s.uc) ((sp + 2384#64) + 8#64) (sp + 0x1260#64) s.sending_ct2 enc' chunk pa sa (relocatable_unchunkedCt2SentOwn m.Block s.uc) (bokTight_encWF_ct2Sampled hbok0) hnc) rfl hsp_al hstack_chunk (by dsimp only [sendChunkSingleSpec, rbCall, sp]; exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩ Entails.rfl) (by sep_rw [huc, ncExtraPre_intro pl m.Heap B (pa := pa) (sa := sa) (by omega) (by omega)]; sep_cancel; exact Entails.rfl) (by decide) (by decide) rfl fun rb_ret _ => ?_
  dsimp only [keepCalleeGprs, rbCall, sendChunkSingleSpec]; refine reaches_unpack_nc (by sep_cancel; exact Entails.rfl) fun pa' sa' hpa' hsa' => ?_; let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F) := { uc := s.uc, sending_ct2 := enc' }
  have hcc2 : (PolyEncoderOwn m.Block (sp + 0x1260#64) .full enc' ∗ UnchunkedCt2SentOwn m.Block ((sp + 0x1260#64) + 0x190#64) .full s.uc) ⊢ ChunkedCt2SampledOwn m.Block (sp + 0x1260#64) .full s' := by unfold ChunkedCt2SampledOwn; dsimp [s']; exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) Entails.rfl
  refine prep_chunk_post_call (sz := 0x1c8) (Entails.trans hcc2 (relocatable_chunkedCt2SampledOwn m.Block s' (sp + 0x1260#64) (by dsimp [sp]; bv_omega))) (by sep_cancel; exact Entails.rfl) fun bs456 H456 c0 c1 _ _ _ hbs456 hc0 hc1 _ _ _ => ?_
  have h590_b : (sp + 0x590#64).toNat + 456 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_b : (sp + 0x1260#64).toNat + 456 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hven2 := hpl.no_veneers spqrSendCoinsAtom.id 0x974; refine Reaches.mono_pre (by rw [show (sp + 0x1260#64) + BitVec.ofNat 64 0x1c8 = sp + 0x1428#64 by bv_omega, show (sp + 0x1428#64) + 16#64 = sp + 0x1438#64 by bv_omega, show (sp + 0x1428#64) + 32#64 = sp + 0x1448#64 by bv_omega]; exact Entails.rfl) ?_
  sym_steps to 0x974; sym_call (arm_ctx_memcpy_ok .full bs456 hpl hctx); sym_steps to 0xc00; sym_bind_regs rbEnd
  exact rejoin_chunk_0c00_weak m chainPhys chainSlots calleeStack pa' sa' 0x1c8 464 rb0 rbEnd sp rfl stPb s.uc.epoch chunk.index bs456 tail464 bs456 c0 c1 abortPre (by simp only [Nat.reduceAdd, Nat.reduceSub]; rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega, show (sp + 2384#64) + 0x1d0#64 = sp + 2848#64 by bv_omega]; sep_cancel; exact Entails.rfl) rfl (by simp) (by simp) (by simp) hbs456 htail hbs456 hc0 hc1 rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl (by omega) (by omega) (hk rfl)
set_option maxHeartbeats 300000 in
/-- Unified dispatcher forwarding all 9 non-KEM arms to `WeakChainAt0c00` when `st0.send = .ok`. -/
theorem send_nonKem_arm_weak_ok (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (st0 : States spqrPolyApi (spqrAuthApi F)) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape tape' : List (BitVec 8)) (hbok0 : BOkTight st0) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack_chunk : 64 + B.nextChunkStack ≤ calleeStack) (hpa : B.nextChunkPhys + chainPhys ≤ pa) (hsa : B.nextChunkSlots + chainSlots ≤ sa)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hx20 : rb.x20 = statesTagWord st0) (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64) (hx25 : rb.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hnot_ku : ∀ s, st0 ≠ .keysUnsampled s) (hnot_hr : ∀ s, st0 ≠ .headerReceived s) (hst : st0.send K (coinsTapePad tape) = .ok (sOut, tape')) (hk : sOut.key = none → ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64) (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rbOut stPb sOut.msg.epoch none abortPre) (fun _ => ⌜False⌝)) :
    ArmWeakGoal (ctx := ctx) m F calleeStack pa sa abortPre R_drop rb0 rb stPb st0 := by
  unfold ArmWeakGoal; intro sp; have hcode := arm_ctx_send_code hctx; have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  cases st0 with
  | keysUnsampled s => exact False.elim (hnot_ku s rfl)
  | headerReceived s => exact False.elim (hnot_hr s rfl)
  | keysSampled s => exact arm_keysSampled_weak m F K B callocStack hookStack chainPhys chainSlots calleeStack pa sa abortPre R_drop hpl hctx pdeps rb0 rb stPb s sOut tape tape' hbok0 hsp0 hsp_bnd hstack_chunk hpa hsa hsp_eq hx20 hx24 hx25 hx26 hx28 hx29 hst hk
  | headerSent s => exact arm_headerSent_weak m F K B chainPhys chainSlots calleeStack pa sa abortPre R_drop hpl hctx deps rb0 rb stPb s sOut tape tape' hbok0 hsp0 hsp_bnd hstack_chunk hpa hsa hsp_eq hx20 hx24 hx25 hx26 hx28 hx29 hst hk
  | ct1Received s => exact arm_nonKem_chunk_3_weak m F K B chainPhys chainSlots calleeStack pa sa abortPre R_drop hpl hctx deps rb0 rb stPb _ sOut tape tape' hbok0 hsp0 hsp_bnd hstack_chunk hpa hsa hsp_eq hx20 hx24 hx25 hx26 hx28 hx29 hst ⟨s, rfl⟩ hk
  | ct1Sampled s => exact arm_ct1Sampled_weak m F K B callocStack hookStack chainPhys chainSlots calleeStack pa sa abortPre R_drop hpl hctx pdeps rb0 rb stPb _ sOut tape tape' hbok0 hsp0 hsp_bnd hstack_chunk hpa hsa hsp_eq hx20 hx24 hx25 hx26 hx28 hx29 hst ⟨s, rfl⟩ hk
  | ekReceivedCt1Sampled s => exact arm_ekReceivedCt1Sampled_weak m F K B chainPhys chainSlots calleeStack pa sa abortPre R_drop hpl hctx deps rb0 rb stPb s sOut tape tape' hbok0 hsp0 hsp_bnd hstack_chunk hpa hsa hsp_eq hx20 hx24 hx25 hx26 hx28 hx29 hst hk
  | ct2Sampled s => exact arm_ct2Sampled_weak m F K B chainPhys chainSlots calleeStack pa sa abortPre R_drop hpl hctx deps rb0 rb stPb s sOut tape tape' hbok0 hsp0 hsp_bnd hstack_chunk hpa hsa hsp_eq hx20 hx24 hx25 hx26 hx28 hx29 hst hk
  | ekSentCt1Received s =>
    have hven := hpl.no_veneers spqrSendCoinsAtom.id 0x3b0
    have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord (.ekSentCt1Received s), x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
    rw [hrb_eq]; clear hrb_eq; dsimp only [armEntryOffset]; simp only [States.send, Except.ok.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨rfl, rfl⟩; dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, statesTagWord]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail416 => ?_)
    refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _))) (Reaches.pure_left fun ⟨_, htail⟩ => Reaches.pure_left fun _ => Reaches.pure_left fun _ => ?_)
    refine Reaches.mono_pre (by rw [show ((sp + 2384#64) + 8#64) + 0x60#64 = sp + 0x9b8#64 by bv_omega, split_low_for_copy sp]; exact Entails.rfl) ?_; sym_steps to 0x3a4
    have hbody_in : (AuthenticatorOwn m.Block ((sp + 2384#64) + 8#64) .full s.uc.auth ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x30#64) .full s.uc.dk ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x48#64) .full s.uc.ct1 ∗ ptsToU64 (sp + 0x9b8#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block (((sp + 2384#64) + 8#64) + 0x68#64) .full s.receiving_ct2 ∗ ptsTo ((sp + 2384#64) + 0x200#64) .full tail416) ⊢ StatesBodyOwn m.Block ((sp + 2384#64) + 8#64) .full (.ekSentCt1Received s) := by
      unfold StatesBodyOwn ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail416); rw [show ((sp + 2384#64) + 8#64) + 0x60#64 = sp + 0x9b8#64 by bv_omega, show ((sp + 2384#64) + 8#64) + 0x1f8#64 = (sp + 2384#64) + 0x200#64 by bv_omega]; sep_cancel; exact ⟨by dsimp [sp]; bv_omega, htail⟩
    refine reaches_reloc_unpack (src := (sp + 2384#64) + 8#64) (relocatable_statesBodyOwn m.Block (.ekSentCt1Received s)) (by dsimp [sp]; bv_omega) (by sep_rw [hbody_in]; sep_cancel; exact Entails.rfl) fun bs920 H920 hbs920 _ => ?_
    have h590_b : (sp + 0x590#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h958_b : (sp + 2392#64).toNat + 920 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    rw [show (sp + 2384#64) + 8#64 = sp + 2392#64 by bv_omega]; sym_steps to 0x3b0; sym_call (arm_ctx_memcpy_ok .full bs920 hpl hctx); sym_steps to 0xc00; sym_bind_regs rbEnd; dsimp only [ptsToU64]
    refine arm_merge (sp + 0xb0#64) (sp + 0x550#64) (0x550 - 0xb0) 38 (hk := ?_); refine arm_merge (sp + 0xb0#64) (sp + 0x576#64) (0x576 - 0xb0) 10 (hk := ?_); refine arm_forget (sp + 1424#64) 920 hbs920 (hk := ?_); refine arm_merge (sp + 1424#64) (sp + 2344#64) 920 40 (hk := ?_); refine arm_absorb (bs := leBytes64 _) (sp + 1424#64) (sp + 2384#64) 960 8 rfl (hk := ?_); refine arm_absorb (sp + 1424#64) (sp + 2392#64) 968 920 hbs920 (hk := ?_); refine arm_merge (sp + 1424#64) (sp + 3312#64) 1888 (7968 - 3312) (hk := ?_)
    exact Reaches.mono_pre (by sep_perm) (pack_weak0c00 m chainPhys chainSlots calleeStack pa sa rb0 rbEnd stPb s.uc.epoch abortPre (H920 ∗ SpqrOnceStorageInv pl ∗ R_drop) rfl hsp0 hsp_bnd rfl rfl rfl rfl rfl rfl (by omega) (by omega) (hk rfl))
  | ct1Acknowledged s =>
    have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord (.ct1Acknowledged s), x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
    rw [hrb_eq]; clear hrb_eq; dsimp only [armEntryOffset]; simp only [States.send, Except.ok.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨rfl, rfl⟩; dsimp only [StatesOwn, UnchunkedCt1SentOwn]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail392 => ?_)
    refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail392.length = 392⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _)) (Reaches.pure_left fun h1 => Reaches.pure_left fun h2 => ?_)
    refine Reaches.mono_pre (by rw [show ((sp + 2384#64) + 8#64) + 0x78#64 = sp + 0x9d0#64 by bv_omega]; exact Entails.rfl) ?_; sym_steps to 0x50c; sym_bind_regs rb50c
    have hst_pack : (ptsToU64 (sp + 2384#64) .full (statesTagWord (.ct1Acknowledged s)) ∗ AuthenticatorOwn m.Block ((sp + 2384#64) + 8#64) .full s.uc.auth ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x30#64) .full s.uc.hdr ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x48#64) .full s.uc.es ∗ SpqrByteVecOwn m.Block (((sp + 2384#64) + 8#64) + 0x60#64) .full s.uc.ct1 ∗ ptsToU64 (sp + 0x9d0#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block ((sp + 2384#64) + 0x88#64) .full s.receiving_ek ∗ ptsTo ((sp + 2384#64) + 0x218#64) .full tail392) ⊢ StatesOwn m.Block (sp + 0x950#64) .full (.ct1Acknowledged s) := by
      unfold StatesOwn UnchunkedCt1SentOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail392); rw [show (sp + 0x950#64 : BitVec 64) = sp + 2384#64 from rfl, show ((sp + 2384#64) + 8#64) + 0x78#64 = sp + 0x9d0#64 by bv_omega]; sep_cancel
    exact Reaches.mono_pre (by sep_rw [hst_pack]; sep_perm) (finish_copy_050c_weak m chainPhys chainSlots calleeStack pa sa rb0 rb50c stPb (.ct1Acknowledged s) s.uc.epoch abortPre (SpqrOnceStorageInv pl ∗ R_drop) hpl hctx hsp0 hsp_bnd (by omega) (by omega) (hk rfl))
  | noHeaderReceived s =>
    have hrb_eq : rb = { rb with sp := sp, x20 := statesTagWord (.noHeaderReceived s), x24 := sp + 2384#64, x25 := sp + 1360#64, x26 := sp + 4704#64, x28 := sp + 4192#64, x29 := rb0.sp - 96#64 } := by cases rb; dsimp only [sp] at *; subst_vars; rfl
    rw [hrb_eq]; clear hrb_eq; dsimp only [armEntryOffset]; simp only [States.send, Except.ok.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨rfl, rfl⟩; dsimp only [StatesOwn, UnchunkedNoHeaderReceivedOwn]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) (Reaches.exists_left fun tail464 => ?_)
    refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl : _ ⊢ ⌜(sp + 2384#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail464.length = 464⌝ ∗ (⌜((sp + 2384#64) + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _)) (Reaches.pure_left fun h1 => Reaches.pure_left fun h2 => ?_)
    refine Reaches.mono_pre (by rw [show ((sp + 2384#64) + 8#64) + 0x30#64 = sp + 0x988#64 by bv_omega]; exact Entails.rfl) ?_; sym_steps to 0x50c; sym_bind_regs rb50c
    have hst_pack : (ptsToU64 (sp + 2384#64) .full (statesTagWord (.noHeaderReceived s)) ∗ AuthenticatorOwn m.Block ((sp + 2384#64) + 8#64) .full s.uc.auth ∗ ptsToU64 (sp + 0x988#64) .full s.uc.epoch ∗ PolyDecoderOwn m.Block ((sp + 2384#64) + 0x40#64) .full s.receiving_hdr ∗ ptsTo ((sp + 2384#64) + 0x1d0#64) .full tail464) ⊢ StatesOwn m.Block (sp + 0x950#64) .full (.noHeaderReceived s) := by
      unfold StatesOwn UnchunkedNoHeaderReceivedOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail464); rw [show (sp + 0x950#64 : BitVec 64) = sp + 2384#64 from rfl, show ((sp + 2384#64) + 8#64) + 0x30#64 = sp + 0x988#64 by bv_omega]; sep_cancel
    exact Reaches.mono_pre (by sep_rw [hst_pack]; sep_perm) (finish_copy_050c_weak m chainPhys chainSlots calleeStack pa sa rb0 rb50c stPb (.noHeaderReceived s) s.uc.epoch abortPre (SpqrOnceStorageInv pl ∗ R_drop) hpl hctx hsp0 hsp_bnd (by omega) (by omega) (hk rfl))
end NonKemWeak

end LibsignalBinary.Proofs.Cli.SpqrSend1
