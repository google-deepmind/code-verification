/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrStill
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrSome

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Top-Level Proof (`ChunkedRecvNoHdr`)

Exports `noHdrPhysNeed`, `noHdrSlotsNeed`, `noHdrStackNeed`, and `no_hdr_recv_hdr_chunk_ok`
(`AbiCallOk` for `noHdrRecvHdrChunkAtom`, `0x5ec` B) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add ptsToUninit_remerge_eq
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn ChunkOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn reaches_reloc_4th
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedNoHeaderReceivedOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (reaches_materialize_4th)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf
  optAllocPhysCost optAllocSlotsCost hdrLabelAtom noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  NoHdrRecvHdrResOwn noHdrRecvHdrChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (
  recv_hdr_chunk_nonpanic recv_hdr_chunk_eq_stillReceiving recv_hdr_chunk_some_props
  SimdEq GprSpEq calleeSaved_of_gpr_simd
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (reaches_perm_tail)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec (
  vecHdrBytes vecHdrBytes_length SpqrByteVecBufOwn spqrByteVecOwn_unpack
  readSlice_vecHdr_0 readSlice_vecHdr_8 readSlice_vecHdr_16
  cap_cmn_one_false
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrStill (
  stillRes auth48_copy_merge no_hdr_still_b4_reaches
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrSome (no_hdr_some_fc_reaches)

attribute [local simp]
  Carbon.Pure.leBytes16_length Carbon.Pure.leBytes32_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length


@[expose] def noHdrPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  let n := self.receiving_hdr.ptsNeeded
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed n +
    optAllocPhysCost (2 * n - 64) + mallocPhysCost 64 + mallocPhysCost 105 +
    deps.hmacPhysNeed

@[expose] def noHdrSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  let n := self.receiving_hdr.ptsNeeded
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed n +
    optAllocSlotsCost (2 * n - 64) + mallocSlotsCost 64 + mallocSlotsCost 105 +
    deps.hmacSlotsNeed

@[expose] def noHdrStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x670 + Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN
    (Nat.max deps.allocSN (Nat.max deps.concat3SN (Nat.max deps.hmacSN
      (Nat.max deps.deallocSN deps.dropSortedSet16SN))))))

/-! ## 2. Internal Combinators & `StillReceiving` / Allocation Helpers -/


private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem reaches_with_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (post' : BitVec 64 → SepProp), post' = post → Reaches onExit pc pre post') :
    Reaches onExit pc pre post :=
  hk post rfl

@[local simp] private theorem readSlice_pair64 (a b : BitVec 64) :
    readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [readSlice]

private theorem word64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_pair64, ← Carbon.Pure.leBytes128_append b a,
      Carbon.Pure.word64OfBytesLE_leBytes128_lo]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
  simp [hi]

private theorem word64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_pair64, ← Carbon.Pure.leBytes128_append b a,
      Carbon.Pure.word64OfBytesLE_leBytes128_hi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (64 + i < 64) := by omega
  have hsub : 64 + i - 64 = i := by omega
  simp [hi, hge, hsub]

private theorem pull_regs {r : MachineRegs} : regsOwn r = regsOwn r := rfl
private theorem pull_stackBelow {sp : BitVec 64} {n : Nat} : StackBelow sp n = StackBelow sp n := rfl

private theorem reaches_ret_exact {onExit : ProcessOutcome → Prop}
    {rb r_out : MachineRegs} {stackNeed : Nat}
    {rest : SepProp} {Q : MachineRegs → SepProp}
    (hcs : CalleeSavedPreserved rb r_out)
    (hframe : rest ⊢ |==> Q r_out) :
    Reaches onExit rb.x30 (StackBelow rb.sp stackNeed ∗ regsOwn r_out ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ Q rb') :=
  Reaches.ret rfl hcs (by sep_rw [hframe]; sep_frame)


private theorem reaches_unpack_call_exists2 {α β : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {sb : SepProp}
    {φ : α → β → Prop} {Q : α → β → SepProp} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (a : α) (b : β), φ a b → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ Q a b ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ (a : α) (b : β), ⌜φ a b⌝ ∗ Q a b) ∗ R) post := by
  have hpulled :
      (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ (a : α) (b : β), ⌜φ a b⌝ ∗ Q a b) ∗ R) ⊢
        ∃ₛ (a : α) (b : β), ⌜φ a b⌝ ∗ (ctx ∗ regsOwn rb ∗ sb ∗ Q a b ∗ R) := by
    simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    apply sepExists_elim; intro a
    apply sepExists_elim; intro b
    apply Entails.trans _ (sepExists_intro _ a)
    apply Entails.trans _ (sepExists_intro _ b)
    sep_perm
  exact Reaches.mono_pre hpulled
    (Reaches.exists_left fun a => Reaches.exists_left fun b => Reaches.pure_left (hk a b))

private theorem reaches_pull_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {sb : SepProp} {φ : Prop} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ ⌜φ⌝ ∗ R) post := by
  have hpulled : (ctx ∗ regsOwn rb ∗ sb ∗ ⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ sb ∗ R) := by
    sep_perm
  exact Reaches.mono_pre hpulled (Reaches.pure_left hk)

private theorem reaches_unpack_vec_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗
          SpqrByteVecBufOwn block cap bufPtr bs ∗ Rest)
        post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ SpqrByteVecOwn block hdrPtr .full bs ∗ Rest) post := by
  have hpulled :
      (ctx ∗ regsOwn rb ∗ SpqrByteVecOwn block hdrPtr .full bs ∗ Rest) ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗
          ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗
          SpqrByteVecBufOwn block cap bufPtr bs ∗ Rest) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (spqrByteVecOwn_unpack block hdrPtr bs)))) ?_
    simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    apply Entails.trans _ (sepExists_intro _ cap)
    apply Entails.trans _ (sepExists_intro _ bufPtr)
    sep_perm
  exact Reaches.mono_pre hpulled
    (Reaches.exists_left fun cap => Reaches.exists_left fun bufPtr =>
      Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => hk cap bufPtr h1 h2 h3 h4 h5)



private theorem no_hdr_opt_some_88_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (hro_hdr : ctx ⊢ RODataAtomLoaded hdrLabelAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr sp0 rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder)
    (hdrFull decInitBs : List (BitVec 8))
    (pa2 sa2 stackCap : Nat)
    (hpan : !(self.recv_hdr_chunk ep chunk).isPanic)
    (hep : ep = self.uc.epoch)
    (hadd : self.receiving_hdr.addChunk chunk = .ok dec')
    (hpts_eq : dec'.ptsNeeded = self.receiving_hdr.ptsNeeded)
    (hdec : dec'.decodedMessage = .ok (some hdrFull))
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64)
    (hsp0_al16 : sp0.toNat % 16 = 0)
    (hsp0_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hdecInit_len : decInitBs.length = 0x190)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hpa2_need : optAllocPhysCost (2 * self.receiving_hdr.ptsNeeded - 64) +
      mallocPhysCost 64 + mallocPhysCost 105 + deps.hmacPhysNeed ≤ pa2)
    (hsa2_need : optAllocSlotsCost (2 * self.receiving_hdr.ptsNeeded - 64) +
      mallocSlotsCost 64 + mallocSlotsCost 105 + deps.hmacSlotsNeed ≤ sa2)
    (hsn_mc : 16 ≤ stackCap)
    (hsn_alloc : deps.allocSN ≤ stackCap)
    (hsn_cat3 : deps.concat3SN ≤ stackCap)
    (hsn_hmac : deps.hmacSN ≤ stackCap)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx29 : rb.x29 = sp0 + 0x610#64)
    (hx19 : rb.x19 = outPtr) (hx24 : rb.x24 = ep)
    (hcont : ∀ (rb_e : MachineRegs) (pa_fin sa_fin : Nat),
      rb_e.sp = sp0 →
      SimdEq rb rb_e →
      pa2 - (optAllocPhysCost (2 * self.receiving_hdr.ptsNeeded - 64) +
        mallocPhysCost 64 + mallocPhysCost 105 + deps.hmacPhysNeed) ≤ pa_fin →
      sa2 - (optAllocSlotsCost (2 * self.receiving_hdr.ptsNeeded - 64) +
        mallocSlotsCost 64 + mallocSlotsCost 105 + deps.hmacSlotsNeed) ≤ sa_fin →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb_e ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          ptsToUninit selfPtr 0x1c8 ∗
          ptsToUninit sp0 0x610 ∗
          m.Heap pa_fin sa_fin ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        SpqrByteVecOwn m.Block (sp0 + 0x1e8#64) .full hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa2 sa2 ∗
        ptsToUninit outPtr 0x1e0 ∗
        ptsTo selfPtr .full
          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (selfPtr + 0x30#64) .full (leBytes64 self.uc.epoch) ∗
        ptsTo (selfPtr + 0x38#64) .full decInitBs ∗
        ptsTo sp0 .full (leBytes64 0#64) ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
        ptsTo (sp0 + 0x20#64) .full
          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16 ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗ R)
      post := by
  let auth48 :=
    vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
      vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length
  apply reaches_perm_tail
  · refine reaches_unpack_vec_3rd m.Block (sp0 + 0x1e8#64) hdrFull
      (StackBelow sp0 stackCap ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa2 sa2 ∗
        ptsToUninit outPtr 0x1e0 ∗
        ptsTo selfPtr .full auth48 ∗
        ptsTo (selfPtr + 0x30#64) .full (leBytes64 self.uc.epoch) ∗
        ptsTo (selfPtr + 0x38#64) .full decInitBs ∗
        ptsTo sp0 .full (leBytes64 0#64) ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
        ptsTo (sp0 + 0x20#64) .full auth48 ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16 ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗ R)
      fun hdrFullCap hdrFullPtr _ hhf_le hhf_cap hhf_nz hhf_bnd => ?_
    have hv_hf_len : (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length).length = 24 := rfl
    obtain ⟨_, hhf_ge64, hhf_le96, _, _, _, _, _, _, _⟩ :=
      recv_hdr_chunk_some_props self ep chunk dec' hdrFull hpan hep hadd hpts_eq hdec
    obtain ⟨hhf_ne_niche, hhf_add1_nz⟩ := cap_cmn_one_false hhf_cap
    have hrb : rb = { rb with sp := sp0, x29 := sp0 + 0x610#64, x19 := outPtr, x24 := ep } := by
      cases rb; dsimp only at hsp hx29 hx19 hx24; subst hsp hx29 hx19 hx24; rfl
    rw [hrb]
    sym_steps to 0x90
    have hx20_cap :
        word64OfBytesLE (readSlice (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length) 0 8) 0 =
          BitVec.ofNat 64 hdrFullCap :=
      readSlice_vecHdr_0 hdrFullCap hdrFullPtr hdrFull.length
    sym_branch hbr_niche
    · exfalso
      rw [hx20_cap] at hbr_niche
      simp [vecNoneNicheWord] at hbr_niche hhf_ne_niche hhf_add1_nz
      try exact hhf_ne_niche hbr_niche
      try exact hhf_add1_nz hbr_niche
    · sym_steps to 0x9c
      have hx26_len :
          word64OfBytesLE (readSlice (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length) 16 8) 0 =
            BitVec.ofNat 64 hdrFull.length :=
        readSlice_vecHdr_16 hdrFullCap hdrFullPtr hdrFull.length
      rw [hx26_len]
      have hsub_len :
          BitVec.ofNat 64 hdrFull.length - 0x40#64 =
            BitVec.ofNat 64 (hdrFull.length - 64) := by
        apply BitVec.eq_of_toNat_eq
        have hle64 : 0x40#64 ≤ BitVec.ofNat 64 hdrFull.length := by
          rw [BitVec.le_def, toNat_ofNat_lt (n := hdrFull.length) (by omega)]
          change 64 ≤ hdrFull.length; exact hhf_ge64
        rw [BitVec.toNat_sub_of_le hle64,
            toNat_ofNat_lt (n := hdrFull.length) (by omega),
            toNat_ofNat_lt (n := hdrFull.length - 64) (by omega)]
        rfl
      sym_branch hbr_lo
      · exfalso
        have hlt : BitVec.ofNat 64 hdrFull.length < 0x40#64 := of_decide_eq_true hbr_lo
        rw [BitVec.lt_def, toNat_ofNat_lt (n := hdrFull.length) (by omega)] at hlt
        change hdrFull.length < 64 at hlt; omega
      · sym_branch hbr_pl
        · apply reaches_perm_tail
          · apply no_hdr_some_fc_reaches hpl hcode hro_hdr deps
              outPtr selfPtr sp0 hdrFullPtr rootPtr macKeyPtr
              rootCap macKeyCap hdrFullCap self ep chunk dec' hdrFull decInitBs
              pa2 sa2 stackCap hpan hep hadd hpts_eq hdec hout_bnd
              hsp0_al16 hsp0_bnd hdecInit_len
              hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd
              hhf_le hhf_cap hhf_nz hhf_bnd hpa2_need hsa2_need
              hsn_mc hsn_alloc hsn_cat3 hsn_hmac hsn_dealloc hsn_drop R
            · exact Eq.refl _
            · exact Eq.refl _
            · exact Eq.refl _
            · exact hx20_cap
            · exact hsub_len
            · exact Eq.refl _
            · exact Eq.refl _
            · intro rb_e pa_fin sa_fin hsp_e hsimd_e hpa_fin hsa_fin
              exact hcont rb_e pa_fin sa_fin hsp_e ((SimdEq.refl rb).step_simd hsimd_e) hpa_fin hsa_fin
          · dsimp only [auth48]; sep_perm
        · exfalso
          have hmsb_false : (BitVec.ofNat 64 (hdrFull.length - 64)).msb = false := by
            rw [BitVec.msb_eq_toNat, toNat_ofNat_lt (n := hdrFull.length - 64) (by omega)]
            rw [decide_eq_false_iff_not]; omega
          rw [hsub_len] at hbr_pl
          simp [hmsb_false] at hbr_pl
  · dsimp only [auth48]; sep_perm

set_option maxHeartbeats 350000 in
theorem no_hdr_recv_hdr_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id) ctx
      (noHdrRecvHdrChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk pa sa
        (noHdrPhysNeed deps self) (noHdrSlotsNeed deps self) (noHdrStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hro_hdr : ctx ⊢ RODataAtomLoaded hdrLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven6c : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x6c = none := hpl.ven_no_hdr 0x6c (by decide)
  have hven78 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x78 = none := hpl.ven_no_hdr 0x78 (by decide)
  have hven84 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x84 = none := hpl.ven_no_hdr 0x84 (by decide)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0_al
  dsimp only [noHdrRecvHdrChunkSpec, noHdrStackNeed]
  let stackCap := Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN
    (Nat.max deps.allocSN (Nat.max deps.concat3SN (Nat.max deps.hmacSN
      (Nat.max deps.deallocSN deps.dropSortedSet16SN))))))
  have hsn_mc : 16 ≤ stackCap := Nat.le_max_left _ _
  have hsn_r1 : Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN
    (Nat.max deps.allocSN (Nat.max deps.concat3SN (Nat.max deps.hmacSN
      (Nat.max deps.deallocSN deps.dropSortedSet16SN))))) ≤ stackCap := Nat.le_max_right _ _
  have hsn_add : deps.addChunkSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) hsn_r1
  have hsn_r2 := Nat.le_trans (Nat.le_max_right _ _) hsn_r1
  have hsn_dec : deps.decodedMsgSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) hsn_r2
  have hsn_r3 := Nat.le_trans (Nat.le_max_right _ _) hsn_r2
  have hsn_alloc : deps.allocSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) hsn_r3
  have hsn_r4 := Nat.le_trans (Nat.le_max_right _ _) hsn_r3
  have hsn_cat3 : deps.concat3SN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) hsn_r4
  have hsn_r5 := Nat.le_trans (Nat.le_max_right _ _) hsn_r4
  have hsn_hmac : deps.hmacSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) hsn_r5
  have hsn_r6 := Nat.le_trans (Nat.le_max_right _ _) hsn_r5
  have hsn_dealloc : deps.deallocSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) hsn_r6
  have hsn_drop : deps.dropSortedSet16SN ≤ stackCap := Nat.le_trans (Nat.le_max_right _ _) hsn_r6
  refine reaches_pull_pure
    fun ⟨hx0, hx1, hx2, hx3, hpan, hwf, hout_al, hout_bnd, hself_al, hself_bnd,
         hchunk_bnd, hpa_all, hsa_all⟩ => ?_
  obtain ⟨hep, dec', optMsg, hadd, hdec⟩ := recv_hdr_chunk_nonpanic self ep chunk hpan
  -- Relocate `self.receiving_hdr` (`selfPtr + 0x38`) and unpack `self.uc` (`selfPtr`):
  apply reaches_perm_tail
  case hperm =>
    sep_rw [show (StackBelow rb0.sp (0x670 + stackCap) ∗
        PolyDecoderOwn m.Block (selfPtr + 0x38#64) .full self.receiving_hdr) ⊢
      (StackBelow rb0.sp (0x670 + stackCap) ∗
        PolyDecoderOwn m.Block (selfPtr + 0x38#64) .full self.receiving_hdr) from Entails.rfl]
    exact Entails.rfl
  · refine reaches_reloc_4th (relocatable_polyDecoderOwn m.Block self.receiving_hdr)
      (add_ofNat_bound (n1 := 0x38) (n2 := 0x190) hself_bnd)
      fun decInitBs HdecInit hdecInit_len hdecInit_rec => ?_
    unfold UnchunkedNoHeaderReceivedOwn AuthenticatorOwn
    apply reaches_perm_tail
    · refine reaches_unpack_vec_3rd m.Block selfPtr self.uc.auth.rootKey
        (StackBelow rb0.sp (0x670 + stackCap) ∗
          SpqrByteVecOwn m.Block (selfPtr + 24#64) .full self.uc.auth.macKey ∗
          ptsToU64 (selfPtr + 0x30#64) .full self.uc.epoch ∗
          ptsTo (selfPtr + 0x38#64) .full decInitBs ∗ HdecInit ∗
          ptsToUninit outPtr 0x1e0 ∗ ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap pa sa)
        fun rootCap rootPtr _ hr_le hr_cap hr_nz hr_bnd => ?_
      apply reaches_perm_tail
      · refine reaches_unpack_vec_3rd m.Block (selfPtr + 24#64) self.uc.auth.macKey
          (StackBelow rb0.sp (0x670 + stackCap) ∗
            ptsTo selfPtr .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length) ∗
            SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
            ptsToU64 (selfPtr + 0x30#64) .full self.uc.epoch ∗
            ptsTo (selfPtr + 0x38#64) .full decInitBs ∗ HdecInit ∗
            ptsToUninit outPtr 0x1e0 ∗ ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap pa sa)
          fun macKeyCap macKeyPtr _ hm_le hm_cap hm_nz hm_bnd => ?_
        let auth48 :=
          vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length
        have hauth48_len : auth48.length = 48 := rfl
        have hself_auth_merge :
            (ptsTo selfPtr .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length) ∗
              ptsTo (selfPtr + 24#64) .full
                (vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length)) =
            ptsTo selfPtr .full auth48 := by
          dsimp only [auth48]
          rw [ptsTo_append (by rw [vecHdrBytes_length, vecHdrBytes_length]; decide)]; rfl
        unfold ptsToU64
        -- Allocate `0x670` downward stack bytes and step prologue `0x000..0x034`:
        sym_stack_alloc 0x670
        have hrb0_args :
            regsOwn rb0 =
              regsOwn { rb0 with x0 := outPtr, x1 := selfPtr, x2 := ep, x3 := chunkPtr } := by
          congr 1; cases rb0; dsimp only at hx0 hx1 hx2 hx3; subst hx0 hx1 hx2 hx3; rfl
        rw [hrb0_args]
        let sp0 := rb0.sp - 0x670#64
        have hsp0_sub : rb0.sp - 0x60#64 - 0x610#64 = sp0 := by
          dsimp only [sp0]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        have hsp0_29 : rb0.sp - 0x60#64 = sp0 + 0x610#64 := by
          dsimp only [sp0]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        have hsp0_nat : sp0.toNat = rb0.sp.toNat - 0x670 := by
          dsimp only [sp0]
          have hle : (0x670#64 : BitVec 64) ≤ rb0.sp := by
            rw [BitVec.le_def]; change 0x670 ≤ rb0.sp.toNat; exact hsp_bound
          rw [BitVec.toNat_sub_of_le hle]; rfl
        have hsp0_al16 : sp0.toNat % 16 = 0 := by omega
        have hsp0_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64 := by
          have := rb0.sp.isLt; omega
        have hsp0_fold : rb0.sp - 0x670#64 = sp0 := rfl
        sym_steps 8
        repeat rw [hsp0_sub]
        repeat rw [hsp0_fold]
        repeat rw [hsp0_29]
        -- Carve `ptsToUninit sp0 0x610` into exact stack slots:
        have h610_carve :
            ptsToUninit sp0 0x610 =
              (ptsToUninit sp0 8 ∗
                ptsToUninit (sp0 + 0x8#64) 8 ∗
                ptsToUninit (sp0 + 0x10#64) 8 ∗
                ptsToUninit (sp0 + 0x18#64) 8 ∗
                ptsToUninit (sp0 + 0x20#64) 32 ∗
                ptsToUninit (sp0 + 0x40#64) 16 ∗
                ptsToUninit (sp0 + 0x50#64) 8 ∗
                ptsToUninit (sp0 + 0x58#64) 0x190 ∗
                ptsToUninit (sp0 + 0x1e8#64) 24 ∗
                ptsToUninit (sp0 + 0x200#64) 0x190 ∗
                ptsToUninit (sp0 + 0x390#64) 0x50 ∗
                ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
                ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
                ptsToUninit (sp0 + 0x600#64) 16) := by
          conv_lhs => rw [show (0x610 : Nat) =
            8 + (8 + (8 + (8 + (32 + (16 + (8 + (400 + (24 + (400 + (80 + (456 + (88 + 16)))))))))))) from rfl]
          repeat rw [ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc]; rfl
        rw [h610_carve]
        have hsb_cap : 0x670 + stackCap - 0x670 = stackCap := Nat.add_sub_cancel_left _ _
        rw [hsb_cap]
        apply reaches_perm_tail
        case hperm =>
          sep_rw [Entails.of_eq hself_auth_merge]
          exact Entails.rfl
        have _ : auth48.length = 48 := hauth48_len
        sym_steps to 0x34
        sym_branch hbr_ep0
        · exfalso; rw [hep] at hbr_ep0; simp at hbr_ep0
        · -- Step `0x038..0x068` and `0x06c: bl memcpy(sp0 + 0x58, selfPtr + 0x38, 0x190)`:
          sym_steps to 0x6c
          have h20_48 := auth48_copy_merge hauth48_len (sp0 + 0x20#64)
            (add_ofNat_bound (n1 := 0x20) (n2 := 48) (by omega))
          simp only [BitVec.add_assoc] at h20_48
          have h58_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 :=
            add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega)
          have hself38_bnd : (selfPtr + 0x38#64).toNat + 0x190 ≤ 2 ^ 64 :=
            add_ofNat_bound (n1 := 0x38) (n2 := 0x190) hself_bnd
          have hmc0 := deps.memcpy_ok .full decInitBs
          have hpure_mc0 :
              (400#64 : BitVec 64).toNat = decInitBs.length ∧
              (sp0 + 0x58#64).toNat + decInitBs.length ≤ 2 ^ 64 ∧
              (selfPtr + 0x38#64).toNat + decInitBs.length ≤ 2 ^ 64 :=
            ⟨hdecInit_len.symm, by omega, by omega⟩
          sym_call hmc0
          have hs_mc0 := (SimdEq.refl rb0).step_cs hcs
          have hrec_58 := hdecInit_rec (sp0 + 0x58#64) h58_bnd
          -- Reconstruct `PolyDecoderOwn` at `sp0 + 0x58` and call `add_chunk` (`0x078`):
          apply reaches_perm_tail
          case hperm =>
            sep_rw [Entails.of_eq h20_48, hrec_58]
            exact Entails.rfl
          · sym_steps to 0x78
            have h58_al8 : (sp0 + 0x58#64).toNat % 8 = 0 := by
              have hadd88 : (sp0 + 0x58#64).toNat = sp0.toNat + 88 := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 88 < 2 ^ 64; omega)]; rfl
              omega
            have hadd_call := deps.poly_add_chunk_ok (sp0 + 0x58#64) chunkPtr dqChunk
              self.receiving_hdr dec' chunk pa sa
            have hpure_add :=
              And.intro hadd (And.intro hwf.1 (And.intro h58_al8 (And.intro h58_bnd
                (And.intro hchunk_bnd (And.intro
                  (show deps.addChunkPhysNeed ≤ pa by dsimp only [noHdrPhysNeed] at hpa_all; omega)
                  (show deps.addChunkSlotsNeed ≤ sa by dsimp only [noHdrSlotsNeed] at hsa_all; omega))))))
            have hwf_base := hwf.1
            sym_call hadd_call
            have hs_add := hs_mc0.step_cs hcs
            refine reaches_unpack_call_exists2
              fun pa1 sa1 ⟨hpa1, hsa1, hdec'_wf, hpts_eq⟩ => ?_
            have hwf' : DecoderRecvWf dec' :=
              ⟨hdec'_wf, by rw [hpts_eq]; exact hwf.2⟩
            -- Call `decoded_message` (`0x084`):
            sym_steps to 0x84
            have h1e8_al8 : (sp0 + 0x1e8#64).toNat % 8 = 0 := by
              have hadd488 : (sp0 + 0x1e8#64).toNat = sp0.toNat + 488 := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 488 < 2 ^ 64; omega)]; rfl
              omega
            have h1e8_bnd : (sp0 + 0x1e8#64).toNat + 24 ≤ 2 ^ 64 :=
              add_ofNat_bound (n1 := 0x1e8) (n2 := 24) (by omega)
            have hdec_call := deps.poly_decoded_msg_ok (sp0 + 0x58#64) (sp0 + 0x1e8#64) .full
              dec' optMsg pa1 sa1
            have hpure_dec :
                dec'.decodedMessage = .ok optMsg ∧
                DecoderRecvWf dec' ∧
                (sp0 + 0x58#64).toNat % 8 = 0 ∧
                (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 ∧
                (sp0 + 0x1e8#64).toNat % 8 = 0 ∧
                (sp0 + 0x1e8#64).toNat + 24 ≤ 2 ^ 64 ∧
                deps.decodedMsgPhysNeed dec'.ptsNeeded ≤ pa1 ∧
                deps.decodedMsgSlotsNeed dec'.ptsNeeded ≤ sa1 :=
              ⟨hdec, hwf', h58_al8, h58_bnd, h1e8_al8, h1e8_bnd,
                by rw [hpts_eq]; dsimp only [noHdrPhysNeed] at hpa_all; omega,
                by rw [hpts_eq]; dsimp only [noHdrSlotsNeed] at hsa_all; omega⟩
            sym_call hdec_call
            have hs_dec := hs_add.step_cs hcs
            refine reaches_unpack_call_exists2 fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
            rw [hpts_eq] at hpa2 hsa2
            -- Shared epilogue continuation at `0x4dc..0x4f8`:
            let savedRegs60 : SepProp :=
              ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
              ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
              ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
              ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
              ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
            have hsaved_eq :
                (ptsTo (sp0 + 0x610#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsTo (sp0 + 0x610#64 + 0x10#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
                  ptsTo (sp0 + 0x610#64 + 0x20#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
                  ptsTo (sp0 + 0x610#64 + 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
                  ptsTo (sp0 + 0x610#64 + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
                  ptsTo (sp0 + 0x610#64 + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
                savedRegs60 := by
              dsimp only [savedRegs60, sp0]
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
            apply reaches_with_post; intro postGoal hpostGoal
            have hat4dc :
                ∀ (rb_e : MachineRegs) (pa_fin sa_fin : Nat),
                  rb_e.sp = sp0 →
                  SimdEq rb0 rb_e →
                  pa - noHdrPhysNeed deps self ≤ pa_fin →
                  sa - noHdrSlotsNeed deps self ≤ sa_fin →
                  Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
                    (ctx ∗ regsOwn rb_e ∗ StackBelow sp0 stackCap ∗
                      NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
                      ptsToUninit selfPtr 0x1c8 ∗
                      ptsToUninit sp0 0x610 ∗
                      m.Heap pa_fin sa_fin ∗
                      (ChunkOwn chunkPtr dqChunk chunk ∗ savedRegs60))
                    postGoal := by
              intro rb_e pa_fin sa_fin hsp_e hsimd_e hpa_fin hsa_fin
              dsimp only [savedRegs60]
              have hrb_e : rb_e = { rb_e with sp := sp0 } := by
                cases rb_e; dsimp only at hsp_e; subst hsp_e; rfl
              rw [hrb_e]
              have hsp_add610 : sp0 + 0x610#64 = rb0.sp - 0x60#64 := hsp0_29.symm
              sym_steps 1
              repeat rw [hsp_add610]
              sym_steps
              dsimp only [sp0]
              sym_stack_free
              rw [Nat.add_comm stackCap 0x670]
              simp only [word64_pair_0, word64_pair_8]
              rw [hpostGoal]
              sep_rw [pull_regs, pull_stackBelow]
              apply reaches_ret_exact
              · exact calleeSaved_of_gpr_simd {} hsimd_e.trans_rfl
              · refine Entails.trans ?_ (bupd_intro _)
                apply Entails.trans _ (sepExists_intro _ pa_fin)
                apply Entails.trans _ (sepExists_intro _ sa_fin)
                refine Entails.trans ?_ (pure_intro_left ⟨hpa_fin, hsa_fin⟩)
                sep_cancel
            -- Branch on `optMsg` at `0x088..0x0a0`:
            cases optMsg with
            | none =>
              have hres_still : self.recv_hdr_chunk ep chunk = stillRes F self.uc dec' :=
                recv_hdr_chunk_eq_stillReceiving self ep chunk dec' hep hadd hdec
              dsimp only [SpqrOptByteVecOwn]
              simp only [sepConj_assoc]
              have hpulled_none :
                  ∀ {rb_cur : MachineRegs} {Rest_n : SepProp},
                    (ctx ∗ regsOwn rb_cur ∗ StackBelow sp0 stackCap ∗
                      (∃ₛ tail : List (BitVec 8),
                        ⌜(sp0 + 0x1e8#64).toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
                        ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗
                        ptsTo ((sp0 + 0x1e8#64) + 8#64) .full tail) ∗ Rest_n) ⊢
                    ∃ₛ tail : List (BitVec 8),
                      ⌜tail.length = 16⌝ ∗
                      (ctx ∗ regsOwn rb_cur ∗ StackBelow sp0 stackCap ∗
                        ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗
                        ptsTo (sp0 + 0x1f0#64) .full tail ∗ Rest_n) := by
                intro rb_cur Rest_n
                simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right, BitVec.add_assoc]
                rw [show (0x1e8#64 : BitVec 64) + 8#64 = 0x1f0#64 from rfl]
                apply sepExists_elim; intro tail
                apply Entails.trans _ (sepExists_intro _ tail)
                have hpure_drop16 :
                    (⌜(sp0 + 0x1e8#64).toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ : SepProp) ⊢
                      ⌜tail.length = 16⌝ := by
                  rw [← Carbon.sepConj_emp (⌜_ ∧ _⌝)]
                  apply pure_sepConj_elim_left; rintro ⟨_, h16⟩
                  simpa using pure_intro_left (P := emp) h16
                sep_rw [hpure_drop16]
                sep_cancel
              refine Reaches.mono_pre hpulled_none
                (Reaches.exists_left fun tail16Opt => Reaches.pure_left fun htail16Opt => ?_)
              sym_steps to 0x90
              sym_branch hbr_none
              apply reaches_perm_tail
              · apply no_hdr_still_b4_reaches hpl hcode deps outPtr selfPtr sp0
                  rootPtr macKeyPtr rootCap macKeyCap self ep chunk dec'
                  decInitBs tail16Opt pa2 sa2 stackCap
                  hres_still hwf' hout_bnd hself_bnd hsp0_al16 hsp0_bnd
                  hdecInit_len htail16Opt
                  hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd hsn_mc
                  (ChunkOwn chunkPtr dqChunk chunk ∗ savedRegs60)
                · rfl
                · rfl
                · rfl
                · rfl
                · intro rb_e hsp_e hsimd_e
                  exact hat4dc rb_e pa2 sa2 hsp_e (hs_dec.step_simd hsimd_e)
                    (by dsimp only [noHdrPhysNeed] at hpa_all ⊢; omega)
                    (by dsimp only [noHdrSlotsNeed] at hsa_all ⊢; omega)
              · try sep_rw [Entails.of_eq hsaved_eq]
                dsimp only [savedRegs60]; sep_perm
            | some hdrFull =>
              dsimp only [SpqrOptByteVecOwn]
              apply reaches_perm_tail
              · apply no_hdr_opt_some_88_reaches hpl hcode hro_hdr deps
                  outPtr selfPtr sp0 rootPtr macKeyPtr rootCap macKeyCap
                  self ep chunk dec' hdrFull decInitBs pa2 sa2 stackCap
                  hpan hep hadd hpts_eq hdec hout_bnd hsp0_al16 hsp0_bnd hdecInit_len
                  hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd
                  (by dsimp only [noHdrPhysNeed] at hpa_all; omega)
                  (by dsimp only [noHdrSlotsNeed] at hsa_all; omega)
                  hsn_mc hsn_alloc hsn_cat3 hsn_hmac hsn_dealloc hsn_drop
                  (ChunkOwn chunkPtr dqChunk chunk ∗ savedRegs60)
                · exact Eq.refl _
                · exact Eq.refl _
                · exact Eq.refl _
                · exact Eq.refl _
                · intro rb_e pa_fin sa_fin hsp_e hsimd_e hpa_fin hsa_fin
                  exact hat4dc rb_e pa_fin sa_fin hsp_e (hs_dec.step_simd hsimd_e)
                    (by dsimp only [noHdrPhysNeed] at hpa_all ⊢; omega)
                    (by dsimp only [noHdrSlotsNeed] at hsa_all ⊢; omega)
              · try sep_rw [Entails.of_eq hsaved_eq]
                dsimp only [auth48, savedRegs60]; sep_perm
      · sep_perm
    · sep_cancel

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr
