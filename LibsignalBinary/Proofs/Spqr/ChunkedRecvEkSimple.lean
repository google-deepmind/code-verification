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
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.SpqrKeysSampRecvCt1Decomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure

/-!
# SPQR v1.6.0 `send_ek` Simple Chunked Receive Transitions (`ChunkedRecvEkSimple`)

Proves `0-sorry` `AbiCallOk` contracts for the three non-MAC-verifying `send_ek` chunked receive
transitions in [LibsignalBinary](../../../README.md):
1. `KeysSampled::recv_ct1_chunk` (`keys_sampled_recv_ct1_chunk_ok`, via VDec
   `GeneratedLean.VDec.SpqrKeysSampRecvCt1Decomp`),
2. `HeaderSent::recv_ct1_chunk` (`header_sent_recv_ct1_chunk_ok`, re-exported from `ChunkedRecvEkHdrSent`),
3. `Ct1Received::recv_ct2_chunk` (`ct1_recv_recv_ct2_chunk_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple

export LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent (
  hdrSentPhysNeed hdrSentSlotsNeed hdrSentStackNeed header_sent_recv_ct1_chunk_ok
)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_mono
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnvTail_ofList calleeEntryOk_abi calleeEntryOk_abi_sret
  abiCallSpec abiCallSpecSret abiCallPost
  liftFnAtom_abi_sound_alloca_tail_deadBlocks
  checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyEncoder MlKem spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrKeysSampRecvCt1Decomp (
  spqrKeysSampRecvCt1MachCFG spqrKeysSampRecvCt1Hints spqrKeysSampRecvCt1IR
  spqrKeysSampRecvCt1_decompiled spqrKeysSampRecvCt1_all64 spqrKeysSampRecvCt1_relocs_eq
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn ChunkOwn PolyEncoderOwn PolyDecoderOwn PointSliceOwn PolySliceOwn
  spqrPolyDecoderAddChunkSym spqrPolyEncoderEncodeBytesSym
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
  ptsToUninit_split2 reaches_reloc_4th
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  PolyDecoderWf PolyEncoderEncodeResOwn reclaim_byteVec_buf
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedHeaderSentOwn UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf
  keysSampledRecvCt1ChunkAtom ct1RecvRecvCt2ChunkAtom dropGluePoly16Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec
  polyEncoderEncodeBytesCallSpec polyDecoderAddChunkCallSpec
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  keysSampledRecvCt1ChunkSpec ct1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  emptyPolyDecoder emptyPolyDecoder_wf
  unpack_keysSampled_ok unpack_ct1Recv_ok
  movw_2 movw_80 movw_400
  readSlice_leBytes128_pair reaches_pure_4th reaches_materialize_3rd
  sp_sub_bnd_al8 memcpy_pure
  ptsToUninit_393_slots ptsTo_emptyPolyDecoderOwn
  relocatable_auth_dk_ct1 ptsTo_96_split ptsTo_96_split_add
  polyEncoder_prepare_drop merge_self_1f8 polyEncoder_expose_word0
  leBytes64_eq_self leBytes128_eq_self ptsTo_24_to_16_8 ptsTo_48_to_3x16
  ptsToU64_48_emptyPolyDecoderOwn cap_eq_zero_of_bv
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_reloc_pull reaches_exists_pull reaches_pure_pull
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  readSlice_leBytes128_pair

/-! ## 1. Resource Budgets & Local Helpers -/

@[expose] def keysSampledPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.encodeBytesPhysNeed s.uc.ek.length

@[expose] def keysSampledSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.encodeBytesSlotsNeed s.uc.ek.length

@[expose] def keysSampledStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max (0x3d0 + Nat.max deps.addChunkSN (Nat.max deps.encodeBytesSN deps.deallocSN))
    deps.dropPoly16SN

@[expose] def ct1RecvPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  deps.addChunkPhysNeed

@[expose] def ct1RecvSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  deps.addChunkSlotsNeed

@[expose] def ct1RecvStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max (0x1c0 + deps.addChunkSN) deps.dropPoly16SN

private theorem entails_drop_tail {heap : Nat → Nat → SepProp} {Rest : SepProp} {F : Nat → Nat → SepProp}
    (ptr : BitVec 64) (pa sa : Nat)
    (hk : ∀ pa' : Nat, pa ≤ pa' → (ptsToUninit (ptr + 8#64) 384 ∗ heap pa' sa) ∗ Rest ⊢ F pa' sa) :
    (∃ₛ physAfter : Nat, ⌜pa ≤ physAfter⌝ ∗ ptsToUninit (ptr + 8#64) 384 ∗ heap physAfter sa) ∗ Rest ⊢
      ∃ₛ physAfter : Nat, ∃ₛ slotsAfter : Nat, F physAfter slotsAfter := by
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpa'
  exact Entails.trans (hk pa' hpa')
    (Entails.trans (sepExists_intro (fun y => F pa' y) sa) (sepExists_intro (fun x => ∃ₛ y : Nat, F x y) pa'))

private theorem spqrByteVecOwn_unpack_flat (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
        (if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  unfold SpqrByteVecOwn
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

/-! ## 2. `Ct1Received::recv_ct2_chunk` (`ct1_recv_recv_ct2_chunk_ok`) -/

/-- `AbiCallOk` for `Ct1Received::recv_ct2_chunk` (`ct1RecvRecvCt2ChunkAtom`). -/
theorem ct1_recv_recv_ct2_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1RecvRecvCt2ChunkAtom.id) ctx
      (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail
        (ct1RecvPhysNeed deps) (ct1RecvSlotsNeed deps) (ct1RecvStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1RecvRecvCt2ChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven_add := hpl.ven_ct1_recv 0xa4 (by decide)
  have hven_mc := hpl.ven_ct1_recv 0xd4 (by decide)
  have hven_drop := hpl.ven_ct1_recv 0xec (by decide)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ct1RecvRecvCt2ChunkSpec, ct1RecvPhysNeed, ct1RecvSlotsNeed, ct1RecvStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hok, hout_al, hout_bnd,
      hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  obtain ⟨hep, dec1, hadd, hres⟩ := unpack_ct1Recv_ok hok
  subst hres hx0 hx1 hx3
  rcases self with ⟨⟨epSelf, auth, dk, ct1⟩, sendingEk⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep_x2 : epSelf = rb.x2 := hep.symm.trans hx2.symm
  subst hx2; subst hep_x2
  unfold ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  have hpre_perm :
      (ctx ∗ regsOwn rb ∗
        StackBelow rb.sp (Nat.max (0x1c0 + deps.addChunkSN) deps.dropPoly16SN) ∗
        (ptsToUninit rb.x0 0x1f8 ∗
          (⌜rb.x1.toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗
            PolyEncoderOwn m.Block rb.x1 .full sendingEk ∗
            (⌜(rb.x1 + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗
              AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗
              SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x30#64) .full dk ∗
              SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x48#64) .full ct1 ∗
              ptsToU64 ((rb.x1 + 0x190#64) + 0x60#64) .full rb.x2)) ∗
          ChunkOwn rb.x3 dqChunk chunk ∗
          m.Heap physAvail slotsAvail)) ⊢
      (⌜(rb.x1 + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗
          StackBelow rb.sp (Nat.max (0x1c0 + deps.addChunkSN) deps.dropPoly16SN) ∗
          (AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗
            SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x30#64) .full dk ∗
            SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x48#64) .full ct1) ∗
          (ptsToU64 (rb.x1 + 0x1f0#64) .full rb.x2 ∗
            ptsToUninit rb.x0 0x1f8 ∗
            PolyEncoderOwn m.Block rb.x1 .full sendingEk ∗
            ChunkOwn rb.x3 dqChunk chunk ∗
            m.Heap physAvail slotsAvail))) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  refine Reaches.mono_pre hpre_perm (Reaches.pure_left fun huc_bnd => ?_)
  refine reaches_reloc_4th (sz := 96)
    (relocatable_auth_dk_ct1 (F := F) m.Block ⟨rb.x2, auth, dk, ct1⟩) (by omega)
    fun uc96Bs Huc96 huc96_len huc96_rec => ?_
  dsimp only at huc96_rec
  rw [ptsTo_96_split_add rb.x1 0x190#64 huc96_len]
  rw [ptsToUninit_split2 rb.x0 0x68 0x190 (by decide)]
  sym_stack_alloc 0x1c0
  rw [ptsToUninit_split2 (rb.sp - 0x1c0#64) 0x189 55 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x1c0#64) + 0x189#64) 7 48 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine reaches_materialize_3rd ((rb.sp - 0x1c0#64) + 0x189#64) 7 fun pad7 hpad7 => ?_
  rw [ptsToUninit_393_slots (rb.sp - 0x1c0#64),
      ptsToUninit_split2 ((rb.sp - 0x1c0#64) + 0x190#64) 16 32 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x1c0#64) + 0x190#64) + 16#64) 8 24 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x1c0#64) + 0x190#64) + 16#64) + 8#64) 8 16 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sym_steps 50
  simp only [movw_2, movw_80]
  obtain ⟨hsp_dec_bnd, hsp_dec_al⟩ :=
    sp_sub_bnd_al8 (frame := 0x1c0) (sz := 0x190) hsp hsp_bound (by decide) (by decide) (by decide)
  sep_rw [ptsTo_emptyPolyDecoderOwn m.Block (rb.sp - 0x1c0#64) 80 pad7
    hsp_dec_bnd (by decide) hpad7]
  have hwf0 : PolyDecoderWf (emptyPolyDecoder 80) := emptyPolyDecoder_wf 80
  have hcall_add := deps.poly_add_chunk_ok (rb.sp - 0x1c0#64) rb.x3 dqChunk
    (emptyPolyDecoder 80) dec1 chunk physAvail slotsAvail
  sym_call hcall_add
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa1 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after1, hs_after1, hwf_dec1, hpts_eq⟩
  refine reaches_reloc_pull (rb.sp - 0x1c0#64) (relocatable_polyDecoderOwn m.Block dec1) hsp_dec_bnd
    (by sep_cancel; exact Entails.rfl) fun decBs Hdec hdec_len hdec_rec => ?_
  rw [ptsToUninit_split2 rb.x0 96 8 (by decide)]
  rw [ptsToUninit_split2 rb.x0 32 64 (by decide),
      ptsToUninit_split2 (rb.x0 + 32#64) 32 32 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps
  simp only [movw_400]
  have hout_dec_bnd : (rb.x0 + 0x68#64).toNat + 0x190 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x68) (n2 := 0x190) hout_bnd
  have hpure_mc := memcpy_pure decBs (rb.x0 + 0x68#64) (rb.sp - 0x1c0#64) 400#64 400
    rfl hdec_len hout_dec_bnd hsp_dec_bnd
  have hmc := deps.memcpy_ok .full decBs
  sym_call hmc
  rw [ptsTo_append (addr := rb.x0) (bs1 := leBytes128 (word128OfBytesLE uc96Bs 0)) (by simp),
      ptsTo_append (addr := rb.x0 + 32#64) (bs1 := leBytes128 (word128OfBytesLE uc96Bs 32)) (by simp),
      ptsTo_append (addr := rb.x0 + 64#64) (bs1 := leBytes128 (word128OfBytesLE uc96Bs 64)) (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd]
  have hout_uc96_merge := (ptsTo_96_split rb.x0 huc96_len).symm
  have hself_uc96_merge := (ptsTo_96_split_add rb.x1 0x190#64 huc96_len).symm
  have hself_uc_uninit :
      (ptsTo (rb.x1 + 0x190#64) .full uc96Bs ∗ ptsToU64 (rb.x1 + 0x1f0#64) .full rb.x2) ⊢
        |==> ptsToUninit (rb.x1 + 0x190#64) 0x68 := by
    have heq :
        (ptsTo (rb.x1 + 0x190#64) .full uc96Bs ∗ ptsToU64 (rb.x1 + 0x1f0#64) .full rb.x2) =
          ptsTo (rb.x1 + 0x190#64) .full (uc96Bs ++ leBytes64 rb.x2) := by
      have ha : rb.x1 + 0x1f0#64 = (rb.x1 + 0x190#64) + 96#64 := by rw [BitVec.add_assoc]; rfl
      change (ptsTo (rb.x1 + 0x190#64) .full uc96Bs ∗
        ptsTo (rb.x1 + 0x1f0#64) .full (leBytes64 rb.x2)) = _
      rw [ha, ptsTo_append (by simp [huc96_len]), huc96_len]
    have hlen104 : (uc96Bs ++ leBytes64 rb.x2).length = 0x68 := by simp [huc96_len]
    rw [heq]
    simpa only [hlen104] using ptsTo_uninit_of_full (rb.x1 + 0x190#64) (uc96Bs ++ leBytes64 rb.x2)
  have hsp_dec_uninit :
      ptsTo (rb.sp - 0x1c0#64) .full decBs ⊢ |==> ptsToUninit (rb.sp - 0x1c0#64) 0x190 := by
    simpa only [hdec_len] using ptsTo_uninit_of_full (rb.sp - 0x1c0#64) decBs
  have hout_ep_u64 :
      ptsTo (rb.x0 + 0x60#64) .full (leBytes64 rb.x2) =
        ptsToU64 (rb.x0 + 0x60#64) .full rb.x2 := rfl
  have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; decide⟩
  have hout_68_bnd : rb.x0.toNat + 0x68 ≤ 2 ^ 64 := by omega
  sep_rw [hout_uc96_merge, hself_uc96_merge, Entails.of_eq hout_ep_u64,
    huc96_rec rb.x0 (by omega), hdec_rec (rb.x0 + 0x68#64) hout_dec_bnd]
  sep_rw [hself_uc_uninit, hsp_dec_uninit, polyEncoder_prepare_drop m.Block rb.x1 sendingEk]
  sym_steps 5
  sym_stack_free
  have hpost_pure : ∀ pa2 : Nat, pa1 ≤ pa2 →
      physAvail - deps.addChunkPhysNeed ≤ pa2 ∧
      slotsAvail - deps.addChunkSlotsNeed ≤ sa1 ∧ DecoderRecvWf dec1 :=
    fun pa2 hp_after2 => ⟨by omega, by omega, hd_wf1⟩
  cases hs : sendingEk.s with
  | points pts =>
    dsimp only
    refine reaches_pure_pull (φ := pts.length = 16) (by sep_cancel; exact Entails.rfl) fun h16 => ?_
    have hdrop := deps.drop_poly16_pts_ok (rb.x1 + 8#64) pts pa1 sa1 h16
    sym_call hdrop
    refine entails_drop_tail rb.x1 pa1 sa1 fun pa2 hp_after2 => ?_
    rw [(merge_self_1f8 rb.x1).symm]
    sep_cancel
    all_goals first | exact hpost_pure pa2 hp_after2 | omega
  | polys polys =>
    dsimp only
    refine reaches_pure_pull (φ := polys.length = 16) (by sep_cancel; exact Entails.rfl) fun h16 => ?_
    have hdrop := deps.drop_poly16_polys_ok (rb.x1 + 8#64) polys pa1 sa1 h16
    sym_call hdrop
    refine entails_drop_tail rb.x1 pa1 sa1 fun pa2 hp_after2 => ?_
    rw [(merge_self_1f8 rb.x1).symm]
    sep_cancel
    all_goals first | exact hpost_pure pa2 hp_after2 | omega

/-! ## 3. `KeysSampled::recv_ct1_chunk` (`keys_sampled_recv_ct1_chunk_ok`, VDec) -/

set_option maxHeartbeats 600000 in
/-- `AbiCallOk` for `KeysSampled::recv_ct1_chunk` (`keysSampledRecvCt1ChunkAtom`). -/
theorem keys_sampled_recv_ct1_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr keysSampledRecvCt1ChunkAtom.id) ctx
      (keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail
        (keysSampledPhysNeed deps self) (keysSampledSlotsNeed deps self) (keysSampledStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded keysSampledRecvCt1ChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hnoVen : ∀ r ∈ keysSampledRecvCt1ChunkAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt keysSampledRecvCt1ChunkAtom.id r.offset = none := by
    intro r hr hk
    have hall : (keysSampledRecvCt1ChunkAtom.relocs.all fun x =>
        !(x.kind == .call26 || x.kind == .jump26) ||
        decide (x.offset ∈ [0xb4, 0xe8, 0x104, 0x114, 0x140, 0x160, 0x17c, 0x1a8])) = true := by
      dsimp only [keysSampledRecvCt1ChunkAtom]; rw [spqrKeysSampRecvCt1_relocs_eq]; decide
    have hr' := List.all_eq_true.mp hall r hr
    have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
    simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
    exact hpl.ven_keys_sampled r.offset hr'
  let mcs := max (max deps.addChunkSN (max deps.encodeBytesSN deps.deallocSN))
    (deps.dropPoly16SN - 0x3d0)
  let callees : CalleeEnv := calleeEnvOfList pl spqrKeysSampRecvCt1MachCFG.symSigs [
    fun sp => ∃ ptr sz pa0 sa0,
      sp = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa0 sa0 deps.deallocSN),
    fun sp => ∃ outP srcP dq bs r pa0 sa0,
      sp = abiCallSpecSret 2 0 (polyEncoderEncodeBytesCallSpec m.Heap m.Block outP srcP dq bs r pa0 sa0
        (deps.encodeBytesPhysNeed bs.length) (deps.encodeBytesSlotsNeed bs.length) deps.encodeBytesSN),
    fun sp => ∃ p cp dqC d d' ch pa0 sa0,
      sp = abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block p cp dqC d d' ch pa0 sa0
        deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN),
    fun sp => ∃ bs, sp = abiCallSpec 3 1 (memcpyUninitSpec .full bs),
    fun sp =>
      (∃ p pts pa0 sa0, pts.length = 16 ∧
        sp = abiCallSpec 1 0 (dropGlueSpec m.Heap p 0x180 (PointSliceOwn m.Block p .full pts) pa0 sa0 deps.dropPoly16SN)) ∨
      (∃ p polys pa0 sa0, polys.length = 16 ∧
        sp = abiCallSpec 1 0 (dropGlueSpec m.Heap p 0x180 (PolySliceOwn m.Block p .full polys) pa0 sa0 deps.dropPoly16SN))
  ]
  have hcallees_tail : VDec.Lift.CalleeAbiEnvTailOn onExit keysSampledRecvCt1ChunkAtom pl ctx mcs (0x3d0 + mcs)
      spqrKeysSampRecvCt1MachCFG.symSigs callees
      (· ∈ (spqrKeysSampRecvCt1MachCFG.markDeadBlocks []).liveCallOffsets)
      spqrKeysSampRecvCt1MachCFG.sretSyms := by
    apply VDec.Lift.calleeAbiEnvTailOn_ofList; intro i sym hget
    match i with
    | 0 =>
      cases hget
      apply VDec.Lift.CalleeEntryOkTail.toOn; apply VDec.Lift.CalleeEntryOk.toTail (by omega)
      exact calleeEntryOk_abi (symId := 0) (symName := rustDeallocSym) (argCount := 3) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨ptr, sz, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, mcs]; omega,
            deps.dealloc_no_refund_ok ptr sz pa0 sa0⟩
    | 1 =>
      cases hget
      apply VDec.Lift.CalleeEntryOkTail.toOn; apply VDec.Lift.CalleeEntryOk.toTail (by omega)
      exact calleeEntryOk_abi_sret (symId := 1) (symName := spqrPolyEncoderEncodeBytesSym) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨outP, srcP, dq, bs, r, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [polyEncoderEncodeBytesCallSpec, mcs]; omega,
            deps.poly_encode_bytes_ok outP srcP dq bs r pa0 sa0⟩
    | 2 =>
      cases hget
      apply VDec.Lift.CalleeEntryOkTail.toOn; apply VDec.Lift.CalleeEntryOk.toTail (by omega)
      exact calleeEntryOk_abi (symId := 2) (symName := spqrPolyDecoderAddChunkSym) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨p, cp, dqC, d, d', ch, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [polyDecoderAddChunkCallSpec, mcs]; omega,
            deps.poly_add_chunk_ok p cp dqC d d' ch pa0 sa0⟩
    | 3 =>
      cases hget
      apply VDec.Lift.CalleeEntryOkTail.toOn; apply VDec.Lift.CalleeEntryOk.toTail (by omega)
      exact calleeEntryOk_abi (symId := 3) (symName := "memcpy") (argCount := 3) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨bs, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, mcs]; omega, deps.memcpy_ok .full bs⟩
    | 4 =>
      cases hget
      apply VDec.Lift.CalleeEntryOkTail.toOn
      have hdrop_ok : VDec.Lift.CalleeEntryOk onExit keysSampledRecvCt1ChunkAtom pl ctx (0x3d0 + mcs)
          spqrKeysSampRecvCt1MachCFG.symSigs 4
          (fun sp =>
            (∃ p pts pa0 sa0, pts.length = 16 ∧
              sp = abiCallSpec 1 0 (dropGlueSpec m.Heap p 0x180 (PointSliceOwn m.Block p .full pts) pa0 sa0 deps.dropPoly16SN)) ∨
            (∃ p polys pa0 sa0, polys.length = 16 ∧
              sp = abiCallSpec 1 0 (dropGlueSpec m.Heap p 0x180 (PolySliceOwn m.Block p .full polys) pa0 sa0 deps.dropPoly16SN)))
          spqrKeysSampRecvCt1MachCFG.sretSyms :=
        VDec.Lift.calleeEntryOk_abi_atom (symId := 4) (calleeId := dropGluePoly16Atom.id) (argCount := 1) (retCount := 0) rfl
          (fun r hr hk _ => hnoVen r hr hk)
          fun _ h => by
            rcases h with ⟨p, pts, pa0, sa0, h16, hs⟩ | ⟨p, polys, pa0, sa0, h16, hs⟩
            · exact ⟨_, hs, {}, by dsimp only [dropGlueSpec, mcs]; omega, deps.drop_poly16_pts_ok p pts pa0 sa0 h16⟩
            · exact ⟨_, hs, {}, by dsimp only [dropGlueSpec, mcs]; omega, deps.drop_poly16_polys_ok p polys pa0 sa0 h16⟩
      rcases hdrop_ok.toTail (Nat.le_refl _) with ⟨_, hdrop_j, _, _⟩
      exact
        ⟨fun off _ _ _ _ _ _ _ hsig heff _ hrel _ _ => by
           rcases hrel with ⟨r, hr, hk, _, ht⟩
           cases hsig
           have hmem : r ∈ keysSampledRecvCt1ChunkAtom.relocs :=
             List.mem_of_find?_eq_some hr
           have hno_atom_call : (keysSampledRecvCt1ChunkAtom.relocs.all fun x =>
               !(x.kind == .call26 && match x.target with | .atom _ _ => true | _ => false)) = true := by
             dsimp only [keysSampledRecvCt1ChunkAtom]; rw [spqrKeysSampRecvCt1_relocs_eq]; decide
           have hr' := List.all_eq_true.mp hno_atom_call r hmem
           cases hrt : r.target with
           | atom aid aoff => simp [hk, hrt] at hr'
           | sym sn sw => rw [← ht, hrt] at heff; simp [VDec.Lift.effectiveCallTarget] at heff,
         hdrop_j,
         (by intro _ _ _ _ _ hsig; cases hsig),
         (by intro _ _ _ _ _ hsig; cases hsig)⟩
    | _ + 5 => cases hget
  refine liftFnAtom_abi_sound_alloca_tail_deadBlocks keysSampledRecvCt1ChunkAtom
    spqrKeysSampRecvCt1MachCFG
    { spqrKeysSampRecvCt1Hints with layout := { spqrKeysSampRecvCt1Hints.layout with maxCalleeStack := mcs } }
    spqrKeysSampRecvCt1IR [] callees _ 4 0
    hcode (checkFnDecompiled_withMaxCalleeStack mcs spqrKeysSampRecvCt1_decompiled)
    (allBlockIn64_withMaxCalleeStack mcs spqrKeysSampRecvCt1_all64) rfl rfl rfl
    (by dsimp only [keysSampledRecvCt1ChunkSpec, keysSampledStackNeed, spqrKeysSampRecvCt1Hints, mcs]
        simp only [Nat.max_def]; repeat (split <;> try omega))
    {} hcallees_tail ?_
    (halign := by dsimp only [VDec.Lift.FrameLayout.allAllocasAligned8]; decide)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (Nat.zero_le _))
  intro ab args hab
  rcases hab 0 880 rfl with ⟨_, hab_al8, hab_bnd⟩
  dsimp only [USER_VA_LIMIT] at hab_bnd
  have hpack_none : ∀ {vs : List VDec.IR.Val} {P tp : List VDec.IR.Val → SepProp} {spec : AbiSpec},
      VDec.Lift.packArgsAux {} 0 4 vs = none →
      IRReaches (spqrKeysSampRecvCt1IR.markDeadBlocks []) callees ab P
        (spqrKeysSampRecvCt1IR.markDeadBlocks []).entry vs
        ((abiCallSpec 4 0 spec).pre vs ∗ VDec.IR.allocasUninit ab (spqrKeysSampRecvCt1IR.markDeadBlocks []).allocas 0)
        (tailPost := tp) := by
    intro vs P tp spec hv
    simp only [abiCallSpec, VDec.Lift.abiCallPre, hv, Option.elim]
    exact IRReaches.pure_left False.elim
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  · exact hpack_none rfl
  · cases a0 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> cases a2 <;> exact hpack_none rfl
  swap
  · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> exact hpack_none rfl
  cases a0 with | i64 x0 => _ | _ => exact hpack_none rfl
  cases a1 with | i64 x1 => _ | _ => exact hpack_none rfl
  cases a2 with | i64 x2 => _ | _ => exact hpack_none rfl
  cases a3 with | i64 x3 => _ | _ => exact hpack_none rfl
  dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim,
    keysSampledRecvCt1ChunkSpec, keysSampledPhysNeed, keysSampledSlotsNeed, keysSampledStackNeed,
    VDec.IR.IRFn.markDeadBlocks, spqrKeysSampRecvCt1IR, VDec.IR.allocasUninit]
  simp only [sepConj_emp]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hok, hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩
  change x0 = outPtr at hx0; change x1 = selfPtr at hx1; change x2 = epoch at hx2; change x3 = chunkPtr at hx3
  rw [hx0, hx1, hx2, hx3]
  obtain ⟨hep, dec1, sendingEk, hadd, henc, _, hres⟩ := unpack_keysSampled_ok hok
  subst hres
  rcases self with ⟨⟨epSelf, auth, ek, dk⟩, sendingHdr⟩
  change PolyEncoder at sendingHdr
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep' : epSelf = epoch := hep.symm
  subst epSelf
  let tailPost : List VDec.IR.Val → SepProp := abiCallPost
    (keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
      ⟨⟨epoch, auth, ek, dk⟩, sendingHdr⟩ epoch chunk ⟨⟨epoch, auth, dk⟩, sendingEk, dec1⟩
      physAvail slotsAvail
      (deps.addChunkPhysNeed + deps.encodeBytesPhysNeed ek.length)
      (deps.addChunkSlotsNeed + deps.encodeBytesSlotsNeed ek.length)
      (Nat.max (0x3d0 + Nat.max deps.addChunkSN (Nat.max deps.encodeBytesSN deps.deallocSN)) deps.dropPoly16SN))
    [.i64 outPtr, .i64 selfPtr, .i64 epoch, .i64 chunkPtr] 0
  change IRReaches (spqrKeysSampRecvCt1IR.markDeadBlocks []) callees ab
    (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 880 ∗ emp) 0 _ _ tailPost
  conv => arg 7; dsimp only [UnchunkedHeaderSentOwn, spqrPolyApi, spqrAuthApi]
  ir_pure_left huc_bnd
  simp only [BitVec.add_assoc]
  ir_sep_apply (relocatable_authenticatorOwn m.Block auth (selfPtr + 0x190#64) (by omega))
  ir_exists authBs; ir_exists Hauth; ir_pure_left ⟨hauth_len, hauth_rec⟩
  ir_sep_apply (relocatable_spqrByteVecOwn m.Block dk (selfPtr + 0x1d8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x1d8) (n2 := 24) (by omega)))
  ir_exists dkBs; ir_exists Hdk; ir_pure_left ⟨hdk_len, hdk_rec⟩
  ir_sep_apply (spqrByteVecOwn_unpack_flat m.Block (selfPtr + 0x1c0#64) ek)
  ir_exists ekCap; ir_exists ekPtr; ir_pure_left ⟨_, hek_le, hek_cap, hek_ne, hek_bnd⟩
  -- B0: check epoch == self.uc.epoch -> B1
  ir_enter; ir_steps; ir_branch hne_ep
  · exfalso; simp at hne_ep
  · -- B1: materialize pad7 at `ab 0 + 393`, initialize emptyPolyDecoder 480, call add_chunk & encode_bytes
    ir_alloca_split (ab 0) [393, 7, 400, 32, 32, 8, 8]
    simp only [BitVec.add_assoc]
    refine VDec.IR.IRReaches.materialize_uninit_pre (ab 0 + 393#64) 7 (by sep_perm) fun pad7 hpad7 => ?_
    ir_enter; ir_steps
    simp only [BitVec.reduceOfInt, BitVec.add_assoc, BitVec.reduceAdd,
      show BitVec.truncate 8 0#32 = 0#8 from rfl,
      show BitVec.zeroExtend 64 2#32 = 2#64 from rfl,
      show BitVec.zeroExtend 64 480#32 = 480#64 from rfl]
    ir_conseq
      (PolyDecoderOwn m.Block (ab 0) .full (emptyPolyDecoder 480) ∗
       ptsToUninit (ab 0 + 400#64) 400 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗
       ptsToUninit (ab 0 + 832#64) 32 ∗ ptsToUninit (ab 0 + 864#64) 8 ∗
       ptsToUninit (ab 0 + 872#64) 8 ∗
       ptsToUninit outPtr 0x370 ∗
       PolyEncoderOwn m.Block selfPtr .full sendingHdr ∗
       ptsTo (selfPtr + 0x190#64) .full authBs ∗ Hauth ∗
       ptsToU64 (selfPtr + 0x1c0#64) .full (BitVec.ofNat 64 ekCap) ∗
       ptsToU64 (selfPtr + 0x1c8#64) .full ekPtr ∗
       ptsToU64 (selfPtr + 0x1d0#64) .full (BitVec.ofNat 64 ek.length) ∗
       ptsTo ekPtr .full ek ∗
       (if ekCap = 0 then emp else ptsToUninit (ekPtr + BitVec.ofNat 64 ek.length) (ekCap - ek.length) ∗ m.Block ekPtr ekCap) ∗
       ptsTo (selfPtr + 0x1d8#64) .full dkBs ∗ Hdk ∗
       ptsToU64 (selfPtr + 0x1f0#64) .full epoch ∗
       ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAvail slotsAvail)
    · refine Entails.trans (by sep_perm)
        (sepConj_mono_left _ (ptsToU64_48_emptyPolyDecoderOwn m.Block (ab 0) 480 pad7 (by omega) (by decide) hpad7))
    ir_call (abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block (ab 0) chunkPtr dqChunk
      (emptyPolyDecoder 480) dec1 chunk physAvail slotsAvail
      deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN))
    · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1, hwf_dec1, hpts_eq⟩
      have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; decide⟩
      ir_sep_rw [ptsTo_48_to_3x16 (selfPtr + 0x190#64) authBs hauth_len]
      ir_sep_rw [ptsTo_24_to_16_8 (selfPtr + 0x1d8#64) dkBs hdk_len]
      simp only [BitVec.add_assoc]
      ir_steps
      ir_call (abiCallSpecSret 2 0 (polyEncoderEncodeBytesCallSpec m.Heap m.Block
        (ab 0 + 400#64) ekPtr .full ek (.ok sendingEk) pa1 sa1
        (deps.encodeBytesPhysNeed ek.length) (deps.encodeBytesSlotsNeed ek.length) deps.encodeBytesSN))
      · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [PolyEncoderEncodeResOwn]
        ir_sep_apply (polyEncoder_expose_word0 m.Block (ab 0 + 400#64) sendingEk)
        ir_exists w0; ir_exists EncRest; ir_pure_left ⟨hw0_ne2, henc_fold⟩
        ir_steps; ir_branch hbr_w0
        · exfalso; exact hw0_ne2 (by simpa [AtomSep.subPState] using hbr_w0)
        · -- B2: memcpy sendingEk & dec1 to outPtr, write auth+dk+epoch, then B3/B4
          ir_sep_apply henc_fold
          ir_sep_apply (relocatable_polyEncoderOwn m.Block sendingEk (ab 0 + 400#64)
            (add_ofNat_bound (ptr := ab 0) (n1 := 400) (n2 := 400) (by omega)))
          ir_exists encBs; ir_exists Henc; ir_pure_left ⟨henc_len, henc_rec⟩
          ir_sep_apply (relocatable_polyDecoderOwn m.Block dec1 (ab 0) (by omega))
          ir_exists decBs; ir_exists Hdec; ir_pure_left ⟨hdec_len, hdec_rec⟩
          ir_alloca_split outPtr [400, 32, 32, 16, 400]
          simp only [BitVec.add_assoc]
          ir_enter
          ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full encBs)) with rvMc1
          · ir_steps
            ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full decBs)) with rvMc2
            · have ha0 := leBytes128_eq_self (authBs.take 16) (by simp [hauth_len])
              have ha1 := leBytes128_eq_self ((authBs.drop 16).take 16) (by simp [hauth_len])
              have ha2 := leBytes128_eq_self (authBs.drop 32) (by simp [hauth_len])
              have hd0 := leBytes128_eq_self (dkBs.take 16) (by simp [hdk_len])
              have hd1 := leBytes64_eq_self (dkBs.drop 16) (by simp [hdk_len])
              simp only [ha0, ha1, ha2, hd0]
              ir_steps
              simp only [ha0, ha1, ha2, hd0, BitVec.add_assoc, BitVec.reduceAdd]
              have hd1' : leBytes64 (word64OfBytesLE (dkBs.drop 16) 0) = dkBs.drop 16 := hd1
              have hout_auth :
                  (ptsTo (outPtr + 0x190#64) .full (authBs.take 16) ∗
                   ptsTo (outPtr + 0x1a0#64) .full ((authBs.drop 16).take 16) ∗
                   ptsTo (outPtr + 0x1b0#64) .full (authBs.drop 32)) =
                  ptsTo (outPtr + 0x190#64) .full authBs := by
                have h := (ptsTo_48_to_3x16 (outPtr + 0x190#64) authBs hauth_len).symm
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
              have hout_dk :
                  (ptsTo (outPtr + 0x1c0#64) .full (dkBs.take 16) ∗
                   ptsToU64 (outPtr + 0x1d0#64) .full (word64OfBytesLE (dkBs.drop 16) 0)) =
                  ptsTo (outPtr + 0x1c0#64) .full dkBs := by
                change (_ ∗ ptsTo (outPtr + 0x1d0#64) .full (leBytes64 (word64OfBytesLE (dkBs.drop 16) 0))) = _
                rw [hd1']
                have h := (ptsTo_24_to_16_8 (outPtr + 0x1c0#64) dkBs hdk_len).symm
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
              have hself_auth :
                  (ptsTo (selfPtr + 0x190#64) .full (authBs.take 16) ∗
                   ptsTo (selfPtr + 0x1a0#64) .full ((authBs.drop 16).take 16) ∗
                   ptsTo (selfPtr + 0x1b0#64) .full (authBs.drop 32)) =
                  ptsTo (selfPtr + 0x190#64) .full authBs := by
                have h := (ptsTo_48_to_3x16 (selfPtr + 0x190#64) authBs hauth_len).symm
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
              have hself_dk :
                  (ptsTo (selfPtr + 0x1d8#64) .full (dkBs.take 16) ∗
                   ptsTo (selfPtr + 0x1e8#64) .full (dkBs.drop 16)) =
                  ptsTo (selfPtr + 0x1d8#64) .full dkBs := by
                have h := (ptsTo_24_to_16_8 (selfPtr + 0x1d8#64) dkBs hdk_len).symm
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
              -- Shared B4: tailCall `dropGluePoly16Atom` on `selfPtr + 8`
              have hB4 :
                  IRReaches (spqrKeysSampRecvCt1IR.markDeadBlocks []) callees ab
                    (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 880 ∗ emp) 4 [.i64 selfPtr]
                    (PolyEncoderOwn m.Block outPtr .full sendingEk ∗
                     AuthenticatorOwn m.Block (outPtr + 0x190#64) .full auth ∗
                     SpqrByteVecOwn m.Block (outPtr + 0x1c0#64) .full dk ∗
                     ptsToU64 (outPtr + 0x1d8#64) .full epoch ∗
                     PolyDecoderOwn m.Block (outPtr + 0x1e0#64) .full dec1 ∗
                     PolyEncoderOwn m.Block selfPtr .full sendingHdr ∗
                     ptsToUninit (selfPtr + 0x190#64) 0x68 ∗
                     ChunkOwn chunkPtr dqChunk chunk ∗
                     m.Heap pa2 sa2 ∗ ptsToUninit (ab 0) 880) tailPost := by
                ir_sep_apply (polyEncoder_prepare_drop m.Block selfPtr sendingHdr)
                have hout_190_bnd := add_ofNat_bound (ptr := outPtr) (n1 := 0x190) (n2 := 0x50) (by omega)
                have hself_8_bnd := add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x180) (by omega)
                have hfin : ∀ pa3, pa2 ≤ pa3 →
                    (ptsToUninit (selfPtr + 8#64) 384 ∗ m.Heap pa3 sa2 ∗
                     PolyEncoderOwn m.Block outPtr .full sendingEk ∗
                     AuthenticatorOwn m.Block (outPtr + 0x190#64) .full auth ∗
                     SpqrByteVecOwn m.Block (outPtr + 0x1c0#64) .full dk ∗
                     ptsToU64 (outPtr + 0x1d8#64) .full epoch ∗
                     PolyDecoderOwn m.Block (outPtr + 0x1e0#64) .full dec1 ∗
                     ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 0x188#64) 8 ∗
                     ptsToUninit (selfPtr + 0x190#64) 0x68 ∗
                     ChunkOwn chunkPtr dqChunk chunk) ⊢ tailPost [] := by
                  intro pa3 hpa3
                  dsimp only [tailPost, abiCallPost, keysSampledRecvCt1ChunkSpec,
                    ChunkedHeaderSentOwn, UnchunkedEkSentOwn, spqrPolyApi, spqrAuthApi]
                  refine Entails.trans ?_ (sepExists_intro _ pa3)
                  refine Entails.trans ?_ (sepExists_intro _ sa2)
                  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨by omega, by omega, hd_wf1⟩ Entails.rfl)
                  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hout_bnd Entails.rfl))
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono Entails.rfl (sepConj_mono_left _ (pure_sepConj_intro_left hout_190_bnd Entails.rfl))))
                  rw [← merge_self_1f8 selfPtr]
                  sep_perm
                have hTailDrop : ∀ (S : SepProp),
                    callees.hasCall 4 (abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 0x180 S pa2 sa2 deps.dropPoly16SN)) →
                    IRReaches (spqrKeysSampRecvCt1IR.markDeadBlocks []) callees ab
                      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 880 ∗ emp) 4 [.i64 selfPtr]
                      (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 0x188#64) 8 ∗ S ∗
                       PolyEncoderOwn m.Block outPtr .full sendingEk ∗ AuthenticatorOwn m.Block (outPtr + 0x190#64) .full auth ∗
                       SpqrByteVecOwn m.Block (outPtr + 0x1c0#64) .full dk ∗ ptsToU64 (outPtr + 0x1d8#64) .full epoch ∗
                       PolyDecoderOwn m.Block (outPtr + 0x1e0#64) .full dec1 ∗ ptsToUninit (selfPtr + 0x190#64) 0x68 ∗
                       ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap pa2 sa2 ∗ ptsToUninit (ab 0) 880) tailPost := by
                  intro S hmem; ir_enter
                  refine VDec.IR.wpTerm_tailCall_alloca_post_rw
                    (spec := abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 0x180 S pa2 sa2 deps.dropPoly16SN))
                    (R := PolyEncoderOwn m.Block outPtr .full sendingEk ∗ AuthenticatorOwn m.Block (outPtr + 0x190#64) .full auth ∗
                      SpqrByteVecOwn m.Block (outPtr + 0x1c0#64) .full dk ∗ ptsToU64 (outPtr + 0x1d8#64) .full epoch ∗
                      PolyDecoderOwn m.Block (outPtr + 0x1e0#64) .full dec1 ∗ ptsToUninit selfPtr 8 ∗
                      ptsToUninit (selfPtr + 0x188#64) 8 ∗ ptsToUninit (selfPtr + 0x190#64) 0x68 ∗ ChunkOwn chunkPtr dqChunk chunk)
                    hmem
                    (by ir_abi_simp; dsimp only [dropGlueSpec, VDec.IR.IRFn.markDeadBlocks, spqrKeysSampRecvCt1IR, VDec.IR.allocasUninit]
                        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hself_8_bnd⟩ Entails.rfl)))
                    (fun _ => rfl) fun rv => by
                      cases rv with
                      | nil =>
                        change (∃ₛ physAfter, ⌜pa2 ≤ physAfter⌝ ∗ ptsToUninit (selfPtr + 8#64) 384 ∗ m.Heap physAfter sa2) ∗ _ ⊢ tailPost []
                        rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa3
                        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpa3
                        exact Entails.trans (by sep_perm) (hfin pa3 hpa3)
                      | cons _ _ => exact pure_sepConj_elim_left False.elim
                cases hs : sendingHdr.s with
                | points pts =>
                  dsimp only; ir_pure_left h16
                  exact VDec.IR.IRReaches.conseq (by sep_perm) (hTailDrop _ (Or.inl ⟨selfPtr + 8#64, pts, pa2, sa2, h16, rfl⟩))
                | polys polys =>
                  dsimp only; ir_pure_left h16
                  exact VDec.IR.IRReaches.conseq (by sep_perm) (hTailDrop _ (Or.inr ⟨selfPtr + 8#64, polys, pa2, sa2, h16, rfl⟩))
              -- Branch on `ekCap == 0`: B4 directly vs B3 (dealloc ekPtr) -> B4
              ir_branch hek_z
              · ir_sep_rw [hout_auth, hout_dk, hself_auth, hself_dk]
                ir_sep_apply (henc_rec outPtr (by omega))
                ir_sep_apply (hauth_rec (outPtr + 0x190#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x190) (n2 := 48) (by omega)))
                ir_sep_apply (hdk_rec (outPtr + 0x1c0#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x1c0) (n2 := 24) (by omega)))
                ir_sep_apply (hdec_rec (outPtr + 0x1e0#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x1e0) (n2 := 0x190) hout_bnd))
                ir_alloca_reclaim (selfPtr + 0x190#64) [48, 8, 8, 8, 24, 8]
                ir_alloca_reclaim (ab 0) [400, 400, 16, 16, 16, 16, 8, 8]
                have hc0 := cap_eq_zero_of_bv hek_cap (by simpa using hek_z)
                subst hc0; have hnil : ek = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil
                simp only [↓reduceIte, ptsTo_nil]
                exact VDec.IR.IRReaches.conseq (by sep_perm) hB4
              · ir_sep_rw [hout_auth, hout_dk, hself_auth, hself_dk]
                ir_sep_apply (henc_rec outPtr (by omega))
                ir_sep_apply (hauth_rec (outPtr + 0x190#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x190) (n2 := 48) (by omega)))
                ir_sep_apply (hdk_rec (outPtr + 0x1c0#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x1c0) (n2 := 24) (by omega)))
                ir_sep_apply (hdec_rec (outPtr + 0x1e0#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x1e0) (n2 := 0x190) hout_bnd))
                ir_alloca_reclaim (selfPtr + 0x190#64) [48, 8, 8, 8, 24, 8]
                ir_alloca_reclaim (ab 0) [400, 400, 16, 16, 16, 16, 8, 8]
                have hcnz : ekCap ≠ 0 := by rintro rfl; simp at hek_z
                simp only [hcnz, ↓reduceIte]
                ir_sep_apply (reclaim_byteVec_buf m hek_le hek_cap)
                ir_enter
                ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ekPtr ekCap pa2 sa2 deps.deallocSN))
                · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hB4
                · exact ⟨ekPtr, ekCap, pa2, sa2, rfl⟩
            · exact ⟨decBs, rfl⟩
            · refine ⟨by simp [hdec_len],
                add_ofNat_bound (ptr := outPtr) (n1 := 0x1e0) (n2 := 400) hout_bnd,
                by change (ab 0).toNat + 400 ≤ 2 ^ 64; omega⟩
          · exact ⟨encBs, rfl⟩
          · refine ⟨by simp [henc_len], by change outPtr.toNat + 400 ≤ 2 ^ 64; omega,
              add_ofNat_bound (ptr := ab 0) (n1 := 400) (n2 := 400) (by omega)⟩
      · exact ⟨ab 0 + 400#64, ekPtr, .full, ek, .ok sendingEk, pa1, sa1, rfl⟩
      · refine ⟨rfl, rfl, rfl, henc,
          by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
          add_ofNat_bound (ptr := ab 0) (n1 := 400) (n2 := 400) (by omega),
          by omega, by omega, by omega⟩
    · exact ⟨ab 0, chunkPtr, dqChunk, emptyPolyDecoder 480, dec1, chunk, physAvail, slotsAvail, rfl⟩
    · refine ⟨rfl, rfl, hadd, emptyPolyDecoder_wf 480, hab_al8, by omega, hchk_bnd, by omega, by omega⟩

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple
