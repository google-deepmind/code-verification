/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Mid

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Contract (`ChunkedRecvEkCt2`)

Proves `0-sorry` `ek_sent_ct1_recv_recv_ct2_chunk_ok` (`AbiCallOk` for
`ekSentCt1RecvRecvCt2ChunkAtom` against `ekSentCt1RecvRecvCt2ChunkSpec`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_elim_left emp_sepConj pers_dup
  sepConj_mono sepExists_intro sepExists_sepConj_left
  bupd_intro bupd_mono
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator StatesResult MlKem
  sckaKeyInfoPrefix hkdfToSliceUnchecked spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound relocatable_polyDecoderOwn ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf optAllocPhysCost optAllocSlotsCost cap_ne_niche_words
  decodedMessage_some_length req_le_max_of_phys_avail ekSentCt1RecvRecvCt2ChunkAtom
  ctLabelAtom sckaLabelAtom zeroSalt32Atom ctLabelAtom_bytes sckaLabelAtom_bytes zeroSalt32Atom_bytes
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn ekSentCt1RecvRecvCt2ChunkSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  maxUpTo le_maxUpTo movw_1 movw_128 movw_400 movw_504 readSlice_leBytes128_pair
  reaches_pure_4th sp_sub_add_bnd_al8 memcpy_pure relocatable_auth_dk_ct1 ptsTo_96_split_add
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_reloc_pull reaches_exists_pull reaches_pure_pull
  polyDecoder_prepare_drop EkSentCt1SomeWitness unpack_ekSentCt1_nonPanic
  SpSimdEq spSimdEq_trans calleeSavedPreserved_of_spSimdEq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr (bv64_ofNat_ne_zero reaches_intro_regs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk (word128_readSlice16 reaches_pull_regs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper (
  u64_triple_uninit spqrByteVecOwn_eq word128_readSlice32_0 word128_readSlice32_16 sp_frame_sub
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Mid (ek_ct2_from_128_reaches)

attribute [local irreducible] hkdfToSliceUnchecked hmacWith word64OfBytesLE word128OfBytesLE

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
  readSlice_leBytes128_pair word128_readSlice16
  word128_readSlice32_0 word128_readSlice32_16 sp_frame_sub

/-! ## 1. Resource Budgets & `.rodata` Extraction -/

@[expose] def ekSentCt1PhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ct2.ptsNeeded +
  maxUpTo mallocPhysCost 32 + mallocPhysCost 128 + mallocPhysCost 32 +
  optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed self.uc.auth +
  maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32

@[expose] def ekSentCt1SlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ct2.ptsNeeded +
  maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 + mallocSlotsCost 32 +
  optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed self.uc.auth +
  maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32

@[expose] def ekSentCt1MidSN {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max deps.allocSN (Nat.max deps.allocZeroedSN
    (Nat.max deps.deallocSN (Nat.max (112 + deps.reallocSN)
      (Nat.max deps.decapsSN (Nat.max deps.concat2SN
        (Nat.max deps.hkdfSN (Nat.max deps.authUpdateSN
          (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))))))))

@[expose] def ekSentCt1StackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x9c0 + Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps)))

private theorem bupd_exists2_intro {α β : Type} {P : SepProp} {F : α → β → SepProp}
    (a : α) (b : β) (h : P ⊢ |==> F a b) :
    P ⊢ |==> (∃ₛ x : α, ∃ₛ y : β, F x y) :=
  Entails.trans h (bupd_mono (Entails.trans (sepExists_intro (fun y => F a y) b)
    (sepExists_intro (fun x => ∃ₛ y : β, F x y) a)))

private theorem spqrOptByteVecOwn_some_eq (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrOptByteVecOwn block hdrPtr .full (some bs) = SpqrByteVecOwn block hdrPtr .full bs := rfl

private theorem rodata_3_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢
      ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48 ∧
        (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48 ∧
        (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
      ctx ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
  have hs1 : ctx ⊢ RODataAtomLoaded sckaLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hs2 : ctx ⊢ RODataAtomLoaded zeroSalt32Atom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hs3 : ctx ⊢ RODataAtomLoaded ctLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hb1 := Entails.trans hs1 roDataAtomLoaded_ptsTo_bounds
  have hb2 := Entails.trans hs2 roDataAtomLoaded_ptsTo_bounds
  have hb3 := Entails.trans hs3 roDataAtomLoaded_ptsTo_bounds
  have hs1_sz : sckaLabelAtom.size = 33 := by decide
  have hs2_sz : zeroSalt32Atom.size = 32 := by decide
  have hs3_sz : ctLabelAtom.size = 35 := by decide
  rw [sckaLabelAtom_bytes, hs1_sz] at hb1
  rw [zeroSalt32Atom_bytes, hs2_sz] at hb2
  rw [ctLabelAtom_bytes, hs3_sz] at hb3
  have h1 : ctx ⊢ ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix := by
    refine Entails.trans hb1 ?_; sep_cancel; omega
  have h2 : ctx ⊢ ⌜(pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) := by
    refine Entails.trans hb2 ?_; sep_cancel; omega
  have h3 : ctx ⊢ ⌜(pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
    refine Entails.trans hb3 ?_; sep_cancel; omega
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx ∗ ctx := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono Entails.rfl
      (Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono Entails.rfl (Entails.of_eq (pers_dup ctx))))
  refine Entails.trans hdup ?_
  refine Entails.trans
    (sepConj_mono Entails.rfl (sepConj_mono h1 (sepConj_mono h2 h3))) ?_
  sep_cancel

/-! ## 2. `some decoded` Branch Helper (`0x6c..0x5e0`) -/

attribute [local irreducible] maxUpTo

set_option maxHeartbeats 400000 in
private theorem ek_ct2_from_6c_some_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stRem pa2 sa2 : Nat)
    (outPtr selfPtr : BitVec 64) (ep : Epoch)
    (authSelf : Authenticator) (dkSelf ct1Self decoded : List (BitVec 8))
    (dec1 : PolyDecoder)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (w : EkSentCt1SomeWitness F K ep authSelf dkSelf ct1Self decoded res)
    (hmsg : dec1.decodedMessage = .ok (some decoded))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_base_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst_mid : Nat.max 16 (ekSentCt1MidSN deps) ≤ stRem) (hst_al : deps.allocSN ≤ stRem)
    (hpa2 : maxUpTo mallocPhysCost 32 + mallocPhysCost 128 + mallocPhysCost 32 +
      optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed authSelf +
      maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed +
      mallocPhysCost 32 ≤ pa2)
    (hsa2 : maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 + mallocSlotsCost 32 +
      optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed authSelf +
      maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed +
      mallocSlotsCost 32 ≤ sa2)
    (hroot_max : authSelf.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hscka_bnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48)
    (hsalt_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48)
    (hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hx19 : rb.x19 = outPtr) (hx22 : rb.x22 = ep)
    (hx24 : rb.x24 = selfPtr) (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stRem ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
      ptsToUninit outPtr 0x1f8 ∗ AuthenticatorOwn m.Block selfPtr .full authSelf ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
      ptsToU64 (selfPtr + 0x60#64) .full ep ∗ ptsToUninit (selfPtr + 0x68#64) 0x190 ∗
      ptsToUninit rb.sp 8 ∗ ptsToUninit (rb.sp + 8#64) 8 ∗
      ptsToUninit (rb.sp + 0x10#64) 8 ∗ ptsToUninit (rb.sp + 0x18#64) 16 ∗
      ptsToUninit (rb.sp + 0x28#64) 8 ∗ ptsToUninit (rb.sp + 0x30#64) 8 ∗
      ptsToUninit (rb.sp + 0x38#64) 8 ∗ PolyDecoderOwn m.Block (rb.sp + 0x48#64) .full dec1 ∗
      SpqrOptByteVecOwn m.Block (rb.sp + 0x1d8#64) .full (some decoded) ∗
      ptsToUninit (rb.sp + 0x1f0#64) 32 ∗ ptsToUninit (rb.sp + 0x210#64) 48 ∗
      ptsToUninit (rb.sp + 0x240#64) 64 ∗ ptsToUninit (rb.sp + 0x480#64) 16 ∗
      ptsToUninit (rb.sp + 0x490#64) 48 ∗ ptsToUninit (rb.sp + 0x4c0#64) 24 ∗
      ptsToUninit (rb.sp + 0x4e0#64) 960 ∗ ptsToUninit (rb.sp + 0x8a0#64) 128 ∗
      ptsToUninit (rb.sp + 0x928#64) 32 ∗ m.Heap pa2 sa2 ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa2 - (maxUpTo mallocPhysCost 32 + mallocPhysCost 128 + mallocPhysCost 32 +
        optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed authSelf +
        maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed +
        mallocPhysCost 32) ≤ pa_end →
      sa2 - (maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 + mallocSlotsCost 32 +
        optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed authSelf +
        maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed +
        mallocSlotsCost 32) ≤ sa_end →
      SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full res ∗
          ptsToUninit selfPtr 0x1f8 ∗
          ptsToUninit rb.sp 8 ∗ ptsToUninit (rb.sp + 8#64) 8 ∗
          ptsToUninit (rb.sp + 0x10#64) 16 ∗ ptsToUninit (rb.sp + 0x20#64) 8 ∗
          ptsToUninit (rb.sp + 0x28#64) 8 ∗ ptsToUninit (rb.sp + 0x30#64) 8 ∗
          ptsToUninit (rb.sp + 0x38#64) 8 ∗ ptsToUninit (rb.sp + 0x48#64) 0x180 ∗
          ptsToUninit (rb.sp + 0x1c8#64) 16 ∗ ptsToUninit (rb.sp + 0x1d8#64) 24 ∗
          ptsToUninit (rb.sp + 0x1f0#64) 32 ∗ ptsToUninit (rb.sp + 0x210#64) 48 ∗
          ptsToUninit (rb.sp + 0x240#64) 64 ∗ ptsToUninit (rb.sp + 0x480#64) 16 ∗
          ptsToUninit (rb.sp + 0x490#64) 48 ∗ ptsToUninit (rb.sp + 0x4c0#64) 24 ∗
          ptsToUninit (rb.sp + 0x4e0#64) 960 ∗ ptsToUninit (rb.sp + 0x8a0#64) 128 ∗
          ptsToUninit (rb.sp + 0x928#64) 32 ∗ m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x6c#64) pre post := by
  have hven_ec  := hpl.ven_ek_sent_ct1 0xec (by decide)
  have hven_fc  := hpl.ven_ek_sent_ct1 0xfc (by decide)
  have hven_110 := hpl.ven_ek_sent_ct1 0x110 (by decide)
  have hven_114 := hpl.ven_ek_sent_ct1 0x114 (by decide)
  have hven_120 := hpl.ven_ek_sent_ct1 0x120 (by decide)
  have hven_394 := hpl.ven_ek_sent_ct1 0x394 (by decide)
  have hven_3a0 := hpl.ven_ek_sent_ct1 0x3a0 (by decide)
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have hcode_la :
      (((ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix) ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by
    simp only [sepConj_assoc]; exact hcode_ra
  subst hx19 hx22 hx24
  obtain ⟨hlen_ge, dkVec, ct1Vec, ct2Vec, hdk_eq, hct1_eq, hct2_eq, hmac_le, herr, hok⟩ := w
  subst hdk_eq hct1_eq
  have hct2_len : ct2Vec.toList.length = 128 := ct2Vec.2
  have _hdec_len : decoded.length = 2 * dec1.ptsNeeded := decodedMessage_some_length hmsg
  let mac := decoded.drop 128
  have hdec_split : decoded = ct2Vec.toList ++ mac := by
    rw [hct2_eq]; exact (List.take_append_drop 128 decoded).symm
  have hdec_len_sum : decoded.length = 128 + mac.length := by
    rw [hdec_split, List.length_append, hct2_len]
  refine Reaches.mono_pre hpull ?_
  rw [spqrOptByteVecOwn_some_eq, spqrByteVecOwn_eq m.Block (rb.sp + 0x1d8#64) .full decoded]
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun decCap => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro decPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, hdec_le_cap, hdec_cap_lt, hdecPtr_nz, hdecPtr_bnd⟩
  have hdecCap0 : decCap ≠ 0 := by omega
  simp only [hdecCap0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  have hcap_ne := (cap_ne_niche_words hdec_cap_lt).1
  have hdec_toNat : (BitVec.ofNat 64 decoded.length).toNat = decoded.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmac_toNat : (BitVec.ofNat 64 mac.length).toNat = mac.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sep_rw [polyDecoder_prepare_drop m.Block (rb.sp + 0x48#64) dec1]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pure_pull (φ := dec1.pts.length = 16) (by sep_cancel; exact Entails.rfl) fun hsets => ?_
  have hdec_pts_split :
      ptsTo decPtr .full decoded =
        (ptsTo decPtr .full ct2Vec.toList ∗ ptsTo (decPtr + 128#64) .full mac) := by
    conv_lhs => rw [hdec_split]
    rw [ptsTo_append (addr := decPtr) (dq := .full) (bs1 := ct2Vec.toList)
      (by simp [hct2_len]; omega), hct2_len]
  rw [hdec_pts_split]
  sym_steps 2
  sym_branch hbr_none
  · have h0 : BitVec.ofNat 64 decCap + 1#64 = 0#64 := by simpa using hbr_none
    have heq : BitVec.ofNat 64 decCap = LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord := by
      dsimp only [LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord]
      have := congrArg (· - 1#64) h0
      simpa [BitVec.add_sub_cancel] using this
    exact absurd heq hcap_ne
  · sym_steps 2
    have hnlo : ¬ (BitVec.ofNat 64 decoded.length < 0x80#64) := by
      rw [BitVec.lt_def, hdec_toNat]
      change ¬ (decoded.length < 128); omega
    sym_branch hbr_lo
    · exact absurd (of_decide_eq_true hbr_lo) hnlo
    · have hx23_eq : BitVec.ofNat 64 decoded.length - 0x80#64 = BitVec.ofNat 64 mac.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdec_toNat]; exact hlen_ge),
            hdec_toNat, hmac_toNat]
        change decoded.length - 128 = mac.length; omega
      have hmsb_false : (BitVec.ofNat 64 mac.length).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt, hmac_toNat]; omega
      sym_branch hbr_pl
      · sym_steps 2
        have hu_1d8 := u64_triple_uninit (rb.sp + 0x1d8#64)
          (BitVec.ofNat 64 decCap) decPtr (BitVec.ofNat 64 (128 + mac.length))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu_1d8
        rw [hx23_eq, hdec_len_sum]
        sep_rw [hu_1d8]
        by_cases hmac0 : mac.length = 0
        · have hnil : mac = [] := List.eq_nil_of_length_eq_zero hmac0
          have hm_pts1 : ptsTo 1#64 .full mac = emp := by rw [hnil, ptsTo_nil]
          have hm_pts_dec : ptsTo (decPtr + 128#64) .full mac = emp := by rw [hnil, ptsTo_nil]
          have hrem_eq : decCap - (128 + mac.length) = decCap - 128 := by omega
          have haddr_128 : decPtr + BitVec.ofNat 64 (128 + mac.length) = decPtr + 128#64 := by
            rw [hmac0]
          rw [hm_pts_dec, haddr_128, hrem_eq]
          simp only [hmac0]
          sym_branch hbr_mac0
          sym_steps 2
          simp only [movw_1]
          sym_call deps.shim_ok
          sym_steps 2
          simp only [movw_128, movw_1]
          sym_call (deps.alloc_ok pa2 sa2)
          rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
          refine reaches_intro_regs fun rb_ct2 hrb_ct2 => ?_
          refine reaches_pure_pull
            (φ := rb_ct2.x0 ≠ 0#64 ∧ rb_ct2.x0.toNat % 16 = 0 ∧
              rb_ct2.x0.toNat + 128 ≤ Arm64.USER_VA_LIMIT ∧ rb_ct2.x0.toNat + 128 ≤ 2 ^ 64)
            (by sep_cancel <;> first | exact Entails.rfl |
                (rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨h1, h2, h3, _⟩; rw [hrb_ct2]; dsimp only;
                 exact ⟨h1, h2, h3, Nat.le_trans h3 (by decide)⟩))
            fun ⟨hct2_nz, _, _, hct2_bnd⟩ => ?_
          rw [hrb_ct2]
          sym_branch hbr_ct2_ok
          · refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_128 hrb_128 => ?_
            have hsp_cur : rb_128.sp = rb.sp := by rw [hrb_128]
            have hct2_bnd' : rb_ct2.x0.toNat + 128 ≤ 2 ^ 64 := by simpa using hct2_bnd
            refine ek_ct2_from_128_reaches hcode hctx hpl deps rb_128 stRem
              (pa2 - mallocPhysCost 128) (sa2 - mallocSlotsCost 128)
              rb.x19 rb.x24 decPtr 1#64 rb_ct2.x0 decCap rb.x22 authSelf dkVec ct1Vec ct2Vec mac
              dec1.pts res
              (by rw [hsp_cur]; exact hsp16) (by rw [hsp_cur]; exact hsp_base_bnd) hst_mid
              (by omega) (by omega) hroot_max hout_bnd hself_bnd
              hscka_bnd hsalt_bnd hctl_bnd
              (by rw [hrb_128, hrb_ct2]) (by rw [hrb_128]) (by rw [hrb_128])
              (by rw [hrb_128]) (by rw [hrb_128]; simp [hmac0])
              (by rw [hrb_128]) (by rw [hrb_128]) (by rw [hrb_128]; dsimp only; exact hx29)
              hmac_le hsets
              ⟨hdec_cap_lt, fun _ => hdecPtr_nz, fun _ => hdecPtr_bnd, by omega⟩
              (fun h => absurd hmac0 h) hct2_nz hct2_bnd'
              (by simpa only [← hct2_eq] using herr)
              (by simpa only [← hct2_eq] using hok)
              (by rw [hsp_cur, hrb_ct2, hm_pts1]; simp only [hmac0, ↓reduceIte, emp_sepConj];
                  unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
            intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
            rw [hsp_cur]
            refine Reaches.mono_pre (by sep_cancel)
              (hk rb_end pa_end sa_end (by omega) (by omega)
                (spSimdEq_trans (by prove_sp_simd [hrb_128, hrb_ct2]) hsp_end))
          · have hnz' := hct2_nz; rw [hrb_ct2] at hnz'
            exact absurd (bne_eq_false_iff_eq.mp hbr_ct2_ok) hnz'
        · have hmac_bv_nz := bv64_ofNat_ne_zero (by omega) (by omega : mac.length < 2 ^ 63)
          have hp_mac := le_maxUpTo mallocPhysCost hmac_le
          have hs_mac := le_maxUpTo mallocSlotsCost hmac_le
          sym_branch hbr_mac0
          · exact absurd (beq_iff_eq.mp hbr_mac0) hmac_bv_nz
          · sym_call deps.shim_ok
            sym_steps 3
            simp only [movw_1]
            have hmac_max : (BitVec.ofNat 64 mac.length).toNat ≤ MAX_MALLOC_REQ := by
              rw [hmac_toNat]; exact Nat.le_trans hmac_le (by decide)
            have hp_mac' : mallocPhysCost (BitVec.ofNat 64 mac.length).toNat ≤ maxUpTo mallocPhysCost 32 := by
              rw [hmac_toNat]; exact hp_mac
            have hs_mac' : mallocSlotsCost (BitVec.ofNat 64 mac.length).toNat ≤ maxUpTo mallocSlotsCost 32 := by
              rw [hmac_toNat]; exact hs_mac
            have halloc_mac := deps.alloc_ok pa2 sa2
            sym_call halloc_mac
            simp only [hmac_toNat]
            rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
            refine reaches_intro_regs fun rb_mac hrb_mac => ?_
            refine reaches_pure_pull
              (φ := rb_mac.x0 ≠ 0#64 ∧ rb_mac.x0.toNat % 16 = 0 ∧
                rb_mac.x0.toNat + mac.length ≤ Arm64.USER_VA_LIMIT ∧
                rb_mac.x0.toNat + mac.length ≤ 2 ^ 64)
              (by sep_cancel <;> first | exact Entails.rfl |
                  (rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨h1, h2, h3, _⟩; rw [hrb_mac]; dsimp only;
                   exact ⟨h1, h2, h3, Nat.le_trans h3 (by decide)⟩))
              fun ⟨hmacPtr_nz, _, _, hmacPtr_bnd⟩ => ?_
            rw [hrb_mac]
            sym_branch hbr_mac_oom
            · have hnz' := hmacPtr_nz; rw [hrb_mac] at hnz'
              exact absurd (beq_iff_eq.mp hbr_mac_oom) hnz'
            · sym_steps 3
              have hdec128_bnd : (decPtr + 128#64).toNat + mac.length ≤ 2 ^ 64 :=
                add_ofNat_bound (ptr := decPtr) (n1 := 128) (n2 := mac.length) (by omega)
              have hpure_mc_mac := memcpy_pure mac rb_mac.x0 (decPtr + 128#64)
                (BitVec.ofNat 64 mac.length) mac.length hmac_toNat rfl hmacPtr_bnd hdec128_bnd
              rw [hrb_mac] at hpure_mc_mac; dsimp only at hpure_mc_mac
              sym_call (deps.memcpy_ok .full mac)
              have hu_dec_mac :
                  (ptsTo (decPtr + 128#64) .full mac ∗
                   ptsToUninit (decPtr + BitVec.ofNat 64 (128 + mac.length)) (decCap - (128 + mac.length))) ⊢
                    |==> ptsToUninit (decPtr + 128#64) (decCap - 128) := by
                have ha : decPtr + BitVec.ofNat 64 (128 + mac.length) =
                    (decPtr + 128#64) + BitVec.ofNat 64 mac.length := by
                  rw [BitVec.ofNat_add, BitVec.add_assoc]
                rw [ha]
                sep_rw [ptsTo_uninit_of_full (decPtr + 128#64) mac]
                have hm := (ptsToUninit_add (addr := decPtr + 128#64)
                  (m := mac.length) (n := decCap - (128 + mac.length)) (by omega)).symm
                have hsum : mac.length + (decCap - (128 + mac.length)) = decCap - 128 := by omega
                sep_rw [Entails.of_eq hm]; rw [hsum]; exact bupd_intro _
              sep_rw [hu_dec_mac]
              sym_call deps.shim_ok
              sym_steps 2
              simp only [movw_128, movw_1]
              have hpa_ct2 : mallocPhysCost (128#64 : BitVec 64).toNat ≤ pa2 - mallocPhysCost mac.length := by
                dsimp only [mac] at *; change mallocPhysCost 128 ≤ _; omega
              have hsa_ct2 : mallocSlotsCost (128#64 : BitVec 64).toNat ≤ sa2 - mallocSlotsCost mac.length := by
                dsimp only [mac] at *; change mallocSlotsCost 128 ≤ _; omega
              sym_call (deps.alloc_ok (pa2 - mallocPhysCost mac.length) (sa2 - mallocSlotsCost mac.length))
              rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
              refine reaches_intro_regs fun rb_ct2 hrb_ct2 => ?_
              refine reaches_pure_pull
                (φ := rb_ct2.x0 ≠ 0#64 ∧ rb_ct2.x0.toNat % 16 = 0 ∧
                  rb_ct2.x0.toNat + 128 ≤ Arm64.USER_VA_LIMIT ∧ rb_ct2.x0.toNat + 128 ≤ 2 ^ 64)
                (by sep_cancel <;> first | exact Entails.rfl |
                    (rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨h1, h2, h3, _⟩; rw [hrb_ct2]; dsimp only;
                     exact ⟨h1, h2, h3, Nat.le_trans h3 (by decide)⟩))
                fun ⟨hct2_nz, _, _, hct2_bnd⟩ => ?_
              rw [hrb_ct2]
              sym_branch hbr_ct2_oom
              · have hnz' := hct2_nz; rw [hrb_ct2] at hnz'
                exact absurd (beq_iff_eq.mp hbr_ct2_oom) hnz'
              · refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_128 hrb_128 => ?_
                have hsp_cur : rb_128.sp = rb.sp := by rw [hrb_128]
                have hct2_bnd' : rb_ct2.x0.toNat + 128 ≤ 2 ^ 64 := by simpa using hct2_bnd
                refine ek_ct2_from_128_reaches hcode hctx hpl deps rb_128 stRem
                  (pa2 - mallocPhysCost mac.length - mallocPhysCost 128)
                  (sa2 - mallocSlotsCost mac.length - mallocSlotsCost 128)
                  rb.x19 rb.x24 decPtr rb_mac.x0 rb_ct2.x0 decCap rb.x22 authSelf dkVec ct1Vec ct2Vec mac
                  dec1.pts res
                  (by rw [hsp_cur]; exact hsp16) (by rw [hsp_cur]; exact hsp_base_bnd) hst_mid
                  (by dsimp only [mac] at *; omega) (by dsimp only [mac] at *; omega)
                  hroot_max hout_bnd hself_bnd hscka_bnd hsalt_bnd hctl_bnd
                  (by rw [hrb_128, hrb_ct2]) (by rw [hrb_128]) (by rw [hrb_128]) (by rw [hrb_128])
                  (by rw [hrb_128]) (by rw [hrb_128]) (by rw [hrb_128])
                  (by rw [hrb_128]; dsimp only; exact hx29)
                  hmac_le hsets ⟨hdec_cap_lt, fun _ => hdecPtr_nz, fun _ => hdecPtr_bnd, by omega⟩
                  (fun _ => ⟨hmacPtr_nz, hmacPtr_bnd⟩) hct2_nz hct2_bnd'
                  (by simpa only [← hct2_eq] using herr) (by simpa only [← hct2_eq] using hok)
                  (by rw [hsp_cur, hrb_mac, hrb_ct2]; simp only [hmac0, ↓reduceIte, Carbon.ptsToUninit_zero, emp_sepConj];
                      unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
                intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
                rw [hsp_cur]
                refine Reaches.mono_pre (by sep_cancel)
                  (hk rb_end pa_end sa_end (by dsimp only [mac] at *; omega)
                    (by dsimp only [mac] at *; omega)
                    (spSimdEq_trans (by prove_sp_simd [hrb_128, hrb_ct2, hrb_mac]) hsp_end))
      · rw [hx23_eq] at hbr_pl
        simp [hmsb_false] at hbr_pl

/-! ## 3. Main `AbiCallOk` Theorem (`ek_sent_ct1_recv_recv_ct2_chunk_ok`) -/

set_option maxHeartbeats 800000 in
/-- `AbiCallOk` for `EkSentCt1Received::recv_ct2_chunk` (`ekSentCt1RecvRecvCt2ChunkAtom`). -/
theorem ek_sent_ct1_recv_recv_ct2_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx
      (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk physAvail slotsAvail
        (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self) (ekSentCt1StackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven_50  := hpl.ven_ek_sent_ct1 0x50 (by decide)
  have hven_5c  := hpl.ven_ek_sent_ct1 0x5c (by decide)
  have hven_68  := hpl.ven_ek_sent_ct1 0x68 (by decide)
  have hven_a8  := hpl.ven_ek_sent_ct1 0xa8 (by decide)
  have hven_d8  := hpl.ven_ek_sent_ct1 0xd8 (by decide)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ekSentCt1RecvRecvCt2ChunkSpec, ekSentCt1PhysNeed, ekSentCt1SlotsNeed, ekSentCt1StackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hnp, hd_wf0, hroot_or,
      hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  subst hx0 hx1 hx3
  have hroot_max : self.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ :=
    req_le_max_of_phys_avail
      (Nat.le_trans (deps.auth_update_phys_ge self.uc.auth) (by omega))
      hroot_or
  rcases self with ⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩
  obtain ⟨hep, dec1, optMsg, hadd, hmsg, hbranch⟩ :=
    unpack_ekSentCt1_nonPanic (by simpa using hnp)
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep_x2 : epSelf = rb.x2 := hep.symm.trans hx2.symm
  subst hx2; subst hep_x2
  refine Reaches.mono_pre (sepConj_mono (rodata_3_extract hctx) Entails.rfl) ?_
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hscka_bnd, hsalt_bnd, hctl_bnd⟩
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hcode_la :
      (((ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix) ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by
    simp only [sepConj_assoc]; exact hcode_ra
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  refine reaches_pure_pull (φ := rb.x1.toNat + 0x1f8 ≤ 2 ^ 64) (by sep_cancel; exact Entails.rfl) fun _ => ?_
  refine reaches_pure_pull (φ := rb.x1.toNat + 0x68 ≤ 2 ^ 64)
    (by sep_cancel <;> first | exact Entails.rfl | omega) fun _ => ?_
  have hdec0_bnd := add_ofNat_bound (ptr := rb.x1) (n1 := 0x68) (n2 := 0x190) (by omega)
  refine reaches_reloc_pull (rb.x1 + 0x68#64) (relocatable_polyDecoderOwn m.Block receivingCt2) hdec0_bnd
    (by sep_cancel; exact Entails.rfl) fun dec0Bs Hdec0 hdec0_len hdec0_rec => ?_
  sym_stack_alloc 0x9c0
  sym_steps 8
  have hsp_eq : rb.sp - 96#64 - 2400#64 = rb.sp - 0x9c0#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hx29_eq : rb.sp - 96#64 = (rb.sp - 0x9c0#64) + 0x960#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq]
  rw [ptsToUninit_split2 (rb.sp - 0x9c0#64) 72 2328 (by decide),
      ptsToUninit_split2 (rb.sp - 0x9c0#64) 8 64 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x9c0#64) + 8#64) 8 56 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x9c0#64) + 8#64) + 8#64) 8 48 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x9c0#64) + 8#64) + 8#64) + 8#64) 16 32 (by decide),
      ptsToUninit_split2 (((((rb.sp - 0x9c0#64) + 8#64) + 8#64) + 8#64) + 16#64) 8 24 (by decide),
      ptsToUninit_split2 ((((((rb.sp - 0x9c0#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) 8 16 (by decide),
      ptsToUninit_split2 (((((((rb.sp - 0x9c0#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) 8 8 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x9c0#64) + 72#64) 400 1928 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x9c0#64) + 72#64) + 400#64) 24 1904 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) 32 1872 (by decide),
      ptsToUninit_split2 (((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) 48 1824 (by decide),
      ptsToUninit_split2 ((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) 64 1760 (by decide),
      ptsToUninit_split2 (((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) 504 1256 (by decide),
      ptsToUninit_split2 ((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) 8 1248 (by decide),
      ptsToUninit_split2 (((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) 16 1232 (by decide),
      ptsToUninit_split2 ((((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) + 16#64) 48 1184 (by decide),
      ptsToUninit_split2 (((((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) + 16#64) + 48#64) 24 1160 (by decide),
      ptsToUninit_split2 ((((((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) + 16#64) + 48#64) + 24#64) 8 1152 (by decide),
      ptsToUninit_split2 (((((((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) + 16#64) + 48#64) + 24#64) + 8#64) 960 192 (by decide),
      ptsToUninit_split2 ((((((((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) + 16#64) + 48#64) + 24#64) + 8#64) + 960#64) 128 64 (by decide),
      ptsToUninit_split2 (((((((((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) + 16#64) + 48#64) + 24#64) + 8#64) + 960#64) + 128#64) 8 56 (by decide),
      ptsToUninit_split2 ((((((((((((((((rb.sp - 0x9c0#64) + 72#64) + 400#64) + 24#64) + 32#64) + 48#64) + 64#64) + 504#64) + 8#64) + 16#64) + 48#64) + 24#64) + 8#64) + 960#64) + 128#64) + 8#64) 32 24 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  obtain ⟨hsp_dec_bnd, hsp_dec_al⟩ := sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0x48) (sz := 0x190)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_1d8_bnd, hsp_1d8_al⟩ := sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0x1d8) (sz := 24)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_base_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0) (sz := 0x960)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  have hsp16 : (rb.sp - 0x9c0#64).toNat % 16 = 0 := by
    have := BitVec.toNat_sub_of_le (x := rb.sp) (y := 0x9c0#64) (by rw [BitVec.le_def]; exact hsp_bound)
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  sym_steps 12; simp only [movw_400]
  have hpure_mc0 := memcpy_pure dec0Bs ((rb.sp - 0x9c0#64) + 0x48#64) (rb.x1 + 0x68#64)
    400#64 400 rfl hdec0_len hsp_dec_bnd hdec0_bnd
  sym_call (deps.memcpy_ok .full dec0Bs)
  sep_rw [hdec0_rec ((rb.sp - 0x9c0#64) + 0x48#64) hsp_dec_bnd]
  have hwf0 : PolyDecoderWf receivingCt2 := hd_wf0.1
  sym_steps 2
  sym_call (deps.poly_add_chunk_ok ((rb.sp - 0x9c0#64) + 0x48#64) rb.x3 dqChunk
    receivingCt2 dec1 chunk physAvail slotsAvail)
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa1 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after1, hs_after1, hwf_dec1, hpts_eq⟩
  have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, hpts_eq ▸ hd_wf0.2⟩
  sym_steps 2
  have hcall_msg := deps.poly_decoded_msg_ok ((rb.sp - 0x9c0#64) + 0x48#64)
    ((rb.sp - 0x9c0#64) + 0x1d8#64) .full dec1 optMsg pa1 sa1
  rw [hpts_eq] at hcall_msg
  sym_call hcall_msg
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa2 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa2
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after2, hs_after2⟩
  cases optMsg with
  | none =>
    have hpa2_none : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed receivingCt2.ptsNeeded +
        maxUpTo mallocPhysCost 32 + mallocPhysCost 128 + mallocPhysCost 32 +
        optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed authSelf +
        maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed +
        mallocPhysCost 32) ≤ pa2 := by omega
    have hsa2_none : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed receivingCt2.ptsNeeded +
        maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 + mallocSlotsCost 32 +
        optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed authSelf +
        maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed +
        mallocSlotsCost 32) ≤ sa2 := by omega
    have hout_504 : rb.x0.toNat ≤ 18446744073709551112 := by omega
    have hout_104 : rb.x0.toNat ≤ 18446744073709551512 := by omega
    have hx2_lt : rb.x2.toNat < 2 ^ 64 := BitVec.isLt rb.x2
    rw [hbranch]
    unfold SpqrOptByteVecOwn EkSentCt1RecvCt2ResOwn
      ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
    dsimp only [spqrPolyApi, spqrAuthApi]
    refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun optTail => ?_
    rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, hoptTail⟩
    sym_steps 3
    refine reaches_reloc_pull rb.x1 (relocatable_auth_dk_ct1 m.Block ⟨rb.x2, authSelf, dkSelf, ct1Self⟩)
      (by omega) (by sep_cancel; exact Entails.rfl) fun uc96Bs Huc huc96_len huc96_rec => ?_
    refine reaches_reloc_pull ((rb.sp - 0x9c0#64) + 0x48#64)
      (relocatable_polyDecoderOwn m.Block dec1) hsp_dec_bnd
      (by sep_cancel; exact Entails.rfl) fun dec1Bs Hdec1 hdec1_len hdec1_rec => ?_
    obtain ⟨hsp_280_bnd, _⟩ :=
      sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0x280) (sz := 0x1f8)
        hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hsp_2e8_bnd, _⟩ :=
      sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0x2e8) (sz := 0x190)
        hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
    have huc_split := ptsTo_96_split_add rb.x1 0#64 huc96_len
    simp only [BitVec.add_zero] at huc_split
    rw [huc_split,
        ptsToUninit_split2 ((rb.sp - 0x9c0#64) + 0x280#64) 104 400 (by decide),
        ptsToUninit_split2 ((rb.sp - 0x9c0#64) + 0x280#64) 96 8 (by decide),
        ptsToUninit_split2 ((rb.sp - 0x9c0#64) + 0x280#64) 32 64 (by decide),
        ptsToUninit_split2 (((rb.sp - 0x9c0#64) + 0x280#64) + 32#64) 32 32 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 4
    simp only [movw_400]
    have hpure_mcn1 := memcpy_pure dec1Bs ((rb.sp - 0x9c0#64) + 0x2e8#64)
      ((rb.sp - 0x9c0#64) + 0x48#64) 400#64 400 rfl hdec1_len hsp_2e8_bnd hsp_dec_bnd
    sym_call (deps.memcpy_ok .full dec1Bs)
    sym_steps 11
    simp only [movw_504]
    rw [ptsTo_append (addr := (rb.sp - 0x9c0#64) + 0x280#64) (dq := .full) (by simp),
        ptsTo_append (addr := (rb.sp - 0x9c0#64) + 0x2a0#64) (dq := .full) (by simp),
        ptsTo_append (addr := (rb.sp - 0x9c0#64) + 0x2c0#64) (dq := .full) (by simp)]
    simp only [Carbon.Pure.leBytes128_length]
    have hstk_uc96 := (ptsTo_96_split_add (rb.sp - 0x9c0#64) 0x280#64 huc96_len).symm
    simp only [BitVec.reduceAdd] at hstk_uc96
    sep_rw [Entails.of_eq hstk_uc96]
    have hstk_504 :
        (ptsTo ((rb.sp - 0x9c0#64) + 0x280#64) .full uc96Bs ∗
         ptsTo ((rb.sp - 0x9c0#64) + 0x2e0#64) .full (leBytes64 rb.x2) ∗
         ptsTo ((rb.sp - 0x9c0#64) + 0x2e8#64) .full dec1Bs) =
          ptsTo ((rb.sp - 0x9c0#64) + 0x280#64) .full (uc96Bs ++ (leBytes64 rb.x2 ++ dec1Bs)) := by
      rw [ptsTo_append (addr := (rb.sp - 0x9c0#64) + 0x280#64) (dq := .full) (bs1 := uc96Bs)
            (by simp [huc96_len, hdec1_len]), huc96_len,
          ptsTo_append (addr := ((rb.sp - 0x9c0#64) + 0x280#64) + 96#64) (dq := .full) (bs1 := leBytes64 rb.x2)
            (by simp [hdec1_len]), Carbon.Pure.leBytes64_length]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hstk_504]
    have hpure_mcn2 := memcpy_pure (uc96Bs ++ (leBytes64 rb.x2 ++ dec1Bs)) rb.x0
      ((rb.sp - 0x9c0#64) + 0x280#64) 504#64 504 rfl
      (by simp [huc96_len, hdec1_len]) hout_bnd hsp_280_bnd
    sym_call (deps.memcpy_ok .full (uc96Bs ++ (leBytes64 rb.x2 ++ dec1Bs)))
    rw [ptsTo_append (addr := rb.x0) (dq := .full) (bs1 := uc96Bs) (by simp [huc96_len, hdec1_len]), huc96_len,
        ptsTo_append (addr := rb.x0 + 96#64) (dq := .full) (bs1 := leBytes64 rb.x2) (by simp [hdec1_len]),
        Carbon.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hself_uc_back := (ptsTo_96_split_add rb.x1 0#64 huc96_len).symm
    simp only [BitVec.add_zero, BitVec.reduceAdd] at hself_uc_back
    have hu_self :
        (ptsTo rb.x1 .full uc96Bs ∗ ptsToU64 (rb.x1 + 0x60#64) .full rb.x2 ∗
         ptsTo (rb.x1 + 0x68#64) .full dec0Bs) ⊢ |==> ptsToUninit rb.x1 0x1f8 := by
      have heq :
          (ptsTo rb.x1 .full uc96Bs ∗ ptsToU64 (rb.x1 + 0x60#64) .full rb.x2 ∗
           ptsTo (rb.x1 + 0x68#64) .full dec0Bs) =
            ptsTo rb.x1 .full (uc96Bs ++ (leBytes64 rb.x2 ++ dec0Bs)) := by
        change (_ ∗ ptsTo (rb.x1 + 0x60#64) .full (leBytes64 rb.x2) ∗ _) = _
        rw [ptsTo_append (dq := .full) (by simp [huc96_len, hdec0_len]), huc96_len,
            ptsTo_append (dq := .full) (by simp [hdec0_len]), Carbon.Pure.leBytes64_length]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hlen : (uc96Bs ++ (leBytes64 rb.x2 ++ dec0Bs)).length = 0x1f8 := by
        simp [huc96_len, hdec0_len]
      rw [heq, ← hlen]
      exact ptsTo_uninit_of_full rb.x1 (uc96Bs ++ (leBytes64 rb.x2 ++ dec0Bs))
    have hu_1d8 :
        (ptsToU64 ((rb.sp - 0x9c0#64) + 0x1d8#64) .full LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord ∗
         ptsTo ((rb.sp - 0x9c0#64) + 0x1e0#64) .full optTail) ⊢
          |==> ptsToUninit ((rb.sp - 0x9c0#64) + 0x1d8#64) 24 := by
      change (ptsTo ((rb.sp - 0x9c0#64) + 0x1d8#64) .full
        (leBytes64 LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord) ∗ _) ⊢ _
      sep_rw [ptsTo_uninit_of_full ((rb.sp - 0x9c0#64) + 0x1d8#64)
          (leBytes64 LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord),
        ptsTo_uninit_of_full ((rb.sp - 0x9c0#64) + 0x1e0#64) optTail]
      simp only [Carbon.Pure.leBytes64_length, hoptTail]
      have hm := (ptsToUninit_add (addr := (rb.sp - 0x9c0#64) + 0x1d8#64) (by decide : 8 + 16 ≤ 2 ^ 64)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      sep_rw [Entails.of_eq hm]; exact bupd_intro _
    have hu_48 : ptsTo ((rb.sp - 0x9c0#64) + 0x48#64) .full dec1Bs ⊢
        |==> ptsToUninit ((rb.sp - 0x9c0#64) + 0x48#64) 400 := by
      rw [← hdec1_len]; exact ptsTo_uninit_of_full ((rb.sp - 0x9c0#64) + 0x48#64) dec1Bs
    have hu_280 : ptsTo ((rb.sp - 0x9c0#64) + 0x280#64) .full (uc96Bs ++ (leBytes64 rb.x2 ++ dec1Bs)) ⊢
        |==> ptsToUninit ((rb.sp - 0x9c0#64) + 0x280#64) 504 := by
      have hl : (uc96Bs ++ (leBytes64 rb.x2 ++ dec1Bs)).length = 504 := by
        simp [huc96_len, hdec1_len]
      rw [← hl]; exact ptsTo_uninit_of_full ((rb.sp - 0x9c0#64) + 0x280#64) (uc96Bs ++ (leBytes64 rb.x2 ++ dec1Bs))
    have hout_ep_u64 : ptsTo (rb.x0 + 0x60#64) .full (leBytes64 rb.x2) =
        ptsToU64 (rb.x0 + 0x60#64) .full rb.x2 := rfl
    sep_rw [Entails.of_eq hself_uc_back, hu_self, hu_1d8, hu_48, hu_280,
      ptsTo_uninit_of_full (rb.sp - 0x9c0#64) (leBytes64 0#64),
      ptsTo_uninit_of_full ((rb.sp - 0x9c0#64) + 0x40#64) (leBytes64 rb.x2),
      Entails.of_eq hout_ep_u64,
      huc96_rec rb.x0 (by omega),
      hdec1_rec (rb.x0 + 0x68#64) (add_ofNat_bound (ptr := rb.x0) (n1 := 0x68) (n2 := 0x190) hout_bnd)]
    simp only [Carbon.Pure.leBytes64_length]
    sym_steps
    sym_stack_free
    sym_ret
    refine bupd_exists2_intro pa2 sa2 ?_
    sep_cancel
  | some decoded =>
    rcases hbranch with ⟨w⟩
    have hu_sp0 := ptsTo_uninit_of_full (rb.sp - 0x9c0#64) (leBytes64 0#64)
    have hu_sp40 := ptsTo_uninit_of_full ((rb.sp - 0x9c0#64) + 0x40#64) (leBytes64 rb.x2)
    have hu_self_dec : ptsTo (rb.x1 + 0x68#64) .full dec0Bs ⊢
        |==> ptsToUninit (rb.x1 + 0x68#64) 0x190 := by
      rw [← hdec0_len]; exact ptsTo_uninit_of_full (rb.x1 + 0x68#64) dec0Bs
    simp only [Carbon.Pure.leBytes64_length] at hu_sp0 hu_sp40
    sep_rw [hu_sp0, hu_sp40, hu_self_dec]
    let stRem := Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps)))
    have htail_le : ekSentCt1MidSN deps ≤ stRem :=
      Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hst_mid : Nat.max 16 (ekSentCt1MidSN deps) ≤ stRem :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, htail_le⟩
    have hst_al : deps.allocSN ≤ stRem :=
      Nat.le_trans (Nat.le_max_left _ _) htail_le
    have hsb_eq : 0x9c0 + stRem - 0x9c0 = stRem := Nat.add_sub_cancel_left 0x9c0 stRem
    refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_6c hrb_6c => ?_
    have hsp_6c : rb_6c.sp = rb.sp - 0x9c0#64 := by rw [hrb_6c]
    refine ek_ct2_from_6c_some_reaches hcode hctx hpl deps rb_6c stRem pa2 sa2
      rb.x0 rb.x1 rb.x2 authSelf dkSelf ct1Self decoded dec1 _ w hmsg
      (by rw [hsp_6c]; exact hsp16)
      (by rw [hsp_6c]; simpa only [BitVec.add_zero] using hsp_base_bnd)
      hst_mid hst_al
      (by omega) (by omega) hroot_max hout_bnd hself_bnd hscka_bnd hsalt_bnd hctl_bnd
      (by rw [hrb_6c]) (by rw [hrb_6c]) (by rw [hrb_6c]) (by rw [hrb_6c]; dsimp only; exact hx29_eq)
      (by rw [hsp_6c, hsb_eq]; unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
    intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
    have hpa_end_ok : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed receivingCt2.ptsNeeded +
        maxUpTo mallocPhysCost 32 + mallocPhysCost 128 + mallocPhysCost 32 +
        optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed authSelf +
        maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed +
        mallocPhysCost 32) ≤ pa_end := by omega
    have hsa_end_ok : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed receivingCt2.ptsNeeded +
        maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 + mallocSlotsCost 32 +
        optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed authSelf +
        maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed +
        mallocSlotsCost 32) ≤ sa_end := by omega
    have hsp_0 : SpSimdEq { rb with sp := rb.sp - 0x9c0#64 } rb_end :=
      spSimdEq_trans
        (by (repeat cases ‹Carbon.CalleeSavedPreserved _ _›); constructor <;> simp only [*])
        hsp_end
    have _hcs := calleeSavedPreserved_of_spSimdEq hsp_0
    have hsp_end_eq : rb_end.sp = rb.sp - 0x9c0#64 := hsp_0.sp_eq
    rw [hsp_6c, ← hsb_eq]
    have hrb_end : regsOwn rb_end = regsOwn { rb_end with sp := rb.sp - 0x9c0#64 } :=
      congrArg regsOwn (by cases rb_end; simp_all)
    sep_rw [Entails.of_eq hrb_end]
    sym_steps
    sym_stack_free
    sym_ret
    refine bupd_exists2_intro pa_end sa_end ?_
    sep_cancel

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2
