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
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase

/-!
# SPQR v1.6.0 `send_ek` Simple Chunked Receive Transitions (`ChunkedRecvEkSimple`)

Proves `0-sorry` `AbiCallOk` contracts for the three non-MAC-verifying `send_ek` chunked receive
transitions in [LibsignalBinary](../../../README.md):
1. `KeysSampled::recv_ct1_chunk` (`keys_sampled_recv_ct1_chunk_ok`),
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
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left
  bupd_mono
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyEncoder MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn ChunkOwn PolyEncoderOwn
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
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf
  keysSampledRecvCt1ChunkAtom ct1RecvRecvCt2ChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  polyEncoderEncodeBytesCallSpec_frameX16 polyEncoderEncodeBytesCallSpec_frameX30
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  keysSampledRecvCt1ChunkSpec ct1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  emptyPolyDecoder emptyPolyDecoder_wf
  unpack_keysSampled_ok unpack_ct1Recv_ok
  movw_1 movw_2 movw_80 movw_400 movw_480
  readSlice_leBytes128_pair reaches_pure_4th reaches_materialize_3rd
  sp_sub_add_bnd_al8 sp_sub_bnd_al8 memcpy_pure
  ptsToUninit_393_slots ptsTo_emptyPolyDecoderOwn
  relocatable_auth_dk_ct1 ptsTo_24_split_add
  ptsTo_48_split_add ptsTo_96_split ptsTo_96_split_add
  polyEncoder_prepare_drop merge_self_1f8 reaches_peek_polyEncoder_word0
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  polyEncoderEncodeBytesCallSpec_frameX16 polyEncoderEncodeBytesCallSpec_frameX30
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  readSlice_leBytes128_pair

/-! ## 1. Resource Budgets & `ek` Buffer Factoring -/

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

private theorem spqrByteVecOwn_eq (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr dq bs =
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
          bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              block bufPtr cap
            else emp)) := rfl

private theorem ek_ptsTo_factor (block : BitVec 64 → Nat → SepProp)
    (ekPtr : BitVec 64) (ek : List (BitVec 8)) (ekCap : Nat) (hle : ek.length ≤ ekCap) :
    (if ekCap = 0 then emp
     else ptsTo ekPtr .full ek ∗
       (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit (ekPtr + BitVec.ofNat 64 ek.length) (ekCap - ek.length) ∗
         block ekPtr ekCap
        else emp)) =
      (ptsTo ekPtr .full ek ∗
        if ekCap = 0 then emp
        else ptsToUninit (ekPtr + BitVec.ofNat 64 ek.length) (ekCap - ek.length) ∗
          block ekPtr ekCap) := by
  by_cases h0 : ekCap = 0
  · subst h0
    have hnil : ek = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [ptsTo_nil]
  · simp [h0]

private theorem reaches_reloc_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    {sz : Nat} {P : BitVec 64 → SepProp} (src : BitVec 64)
    (hrel : Relocatable sz P) (hbnd : src.toNat + sz ≤ 2 ^ 64)
    (hpull : pre ⊢ P src ∗ frame)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (ptsTo src .full bs ∗ H ∗ frame) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono (hrel src hbnd) Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bs
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hlen, hrec⟩
  exact Reaches.mono_pre (by sep_perm :
    ((ptsTo src .full bs ∗ H) ∗ frame) ⊢ (ptsTo src .full bs ∗ H ∗ frame)) (hk bs H hlen hrec)

private theorem reaches_materialize_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Carbon.Reaches.materialize_uninit addr len hk)

private theorem reaches_exists_pull {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {F : α → SepProp} {post : BitVec 64 → SepProp}
    (hpull : pre ⊢ (∃ₛ x : α, F x) ∗ frame)
    (hk : ∀ x : α, Reaches onExit pc (F x ∗ frame) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre hpull ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left hk

private theorem reaches_pure_pull {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (hpull : pre ⊢ ⌜φ⌝ ∗ frame)
    (hk : φ → Reaches onExit pc frame post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.pure_left hk)

private theorem reaches_peek_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (enc : PolyEncoder)
    (hpull : pre ⊢ PolyEncoderOwn block ptr .full enc ∗ frame)
    (hk : ∀ (w0 : BitVec 64) (EncRest : SepProp),
      w0 ≠ 2#64 →
      (ptsToU64 ptr .full w0 ∗ EncRest ⊢ PolyEncoderOwn block ptr .full enc) →
      Reaches onExit pc (ptsToU64 ptr .full w0 ∗ EncRest ∗ frame) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre (P' := emp ∗ emp ∗ emp ∗ PolyEncoderOwn block ptr .full enc ∗ frame)
    (Entails.trans hpull (by sep_perm)) ?_
  refine reaches_peek_polyEncoder_word0 block ptr enc fun w0 EncRest hw0 hfold => ?_
  exact Reaches.mono_pre (by sep_perm :
    (emp ∗ emp ∗ emp ∗ ptsToU64 ptr .full w0 ∗ EncRest ∗ frame) ⊢
    (ptsToU64 ptr .full w0 ∗ EncRest ∗ frame)) (hk w0 EncRest hw0 hfold)

private theorem entails_drop_tail {heap : Nat → Nat → SepProp}
    {Rest : SepProp} {F : Nat → Nat → SepProp}
    (ptr : BitVec 64) (pa sa : Nat)
    (hk : ∀ pa' : Nat, pa ≤ pa' →
      (ptsToUninit (ptr + 8#64) 384 ∗ heap pa' sa) ∗ Rest ⊢ F pa' sa) :
    (∃ₛ physAfter : Nat, ⌜pa ≤ physAfter⌝ ∗ ptsToUninit (ptr + 8#64) 384 ∗ heap physAfter sa) ∗ Rest ⊢
      ∃ₛ physAfter : Nat, ∃ₛ slotsAfter : Nat, F physAfter slotsAfter := by
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro pa'
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro hpa'
  exact Entails.trans (hk pa' hpa')
    (Entails.trans (sepExists_intro (fun y => F pa' y) sa)
      (sepExists_intro (fun x => ∃ₛ y : Nat, F x y) pa'))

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
  simp only [Carbon.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd]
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

/-! ## 3. `KeysSampled::recv_ct1_chunk` (`keys_sampled_recv_ct1_chunk_ok`) -/

set_option maxHeartbeats 400000 in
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
  have hven_add := hpl.ven_keys_sampled 0xb4 (by decide)
  have hven_eb  := hpl.ven_keys_sampled 0xe8 (by decide)
  have hven_mc1 := hpl.ven_keys_sampled 0x104 (by decide)
  have hven_mc2 := hpl.ven_keys_sampled 0x114 (by decide)
  have hven_da  := hpl.ven_keys_sampled 0x140 (by decide)
  have hven_dr  := hpl.ven_keys_sampled 0x160 (by decide)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [keysSampledRecvCt1ChunkSpec, keysSampledPhysNeed, keysSampledSlotsNeed, keysSampledStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hok, hout_al, hout_bnd,
      hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  obtain ⟨hep, dec1, sendingEk, hadd, henc, _hek_le, hres⟩ := unpack_keysSampled_ok hok
  subst hres hx0 hx1 hx3
  rcases self with ⟨⟨epSelf, auth, ek, dk⟩, sendingHdr⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep_x2 : epSelf = rb.x2 := hep.symm.trans hx2.symm
  subst hx2; subst hep_x2
  unfold ChunkedHeaderSentOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  have hpre_perm :
      (ctx ∗ regsOwn rb ∗
        StackBelow rb.sp
          (Nat.max (0x3d0 + Nat.max deps.addChunkSN (Nat.max deps.encodeBytesSN deps.deallocSN))
            deps.dropPoly16SN) ∗
        (ptsToUninit rb.x0 0x370 ∗
          PolyEncoderOwn m.Block rb.x1 .full sendingHdr ∗
          (⌜(rb.x1 + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗
            AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗
            SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x30#64) .full ek ∗
            SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x48#64) .full dk ∗
            ptsToU64 ((rb.x1 + 0x190#64) + 0x60#64) .full rb.x2) ∗
          ChunkOwn rb.x3 dqChunk chunk ∗
          m.Heap physAvail slotsAvail)) ⊢
      (⌜(rb.x1 + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗
          StackBelow rb.sp
            (Nat.max (0x3d0 + Nat.max deps.addChunkSN (Nat.max deps.encodeBytesSN deps.deallocSN))
              deps.dropPoly16SN) ∗
          AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗
          SpqrByteVecOwn m.Block (rb.x1 + 0x1d8#64) .full dk ∗
          (SpqrByteVecOwn m.Block (rb.x1 + 0x1c0#64) .full ek ∗
            ptsToU64 (rb.x1 + 0x1f0#64) .full rb.x2 ∗
            ptsToUninit rb.x0 0x370 ∗
            PolyEncoderOwn m.Block rb.x1 .full sendingHdr ∗
            ChunkOwn rb.x3 dqChunk chunk ∗
            m.Heap physAvail slotsAvail))) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  refine Reaches.mono_pre hpre_perm (Reaches.pure_left fun huc_bnd => ?_)
  refine reaches_reloc_pull (rb.x1 + 0x190#64) (relocatable_authenticatorOwn m.Block auth) (by omega)
    (by sep_cancel; exact Entails.rfl) fun authBs Hauth hauth_len hauth_rec => ?_
  have hdk_bnd := add_ofNat_bound (ptr := rb.x1) (n1 := 0x1d8) (n2 := 24) (by omega)
  refine reaches_reloc_pull (rb.x1 + 0x1d8#64) (relocatable_spqrByteVecOwn m.Block dk) hdk_bnd
    (by sep_cancel; exact Entails.rfl) fun dkBs Hdk hdk_len hdk_rec => ?_
  rw [spqrByteVecOwn_eq m.Block (rb.x1 + 0x1c0#64) .full ek]
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun ekCap => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro ekPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨hek_hdr_bnd, hek_le_cap, hek_cap_lt, hekPtr_nz, hekPtr_bnd⟩
  rw [ek_ptsTo_factor m.Block ekPtr ek ekCap hek_le_cap]
  sym_stack_alloc 0x3d0
  sym_steps 7
  have hsp_eq : rb.sp - 80#64 - 896#64 = rb.sp - 0x3d0#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq]
  rw [ptsToUninit_split2 (rb.sp - 0x3d0#64) 16 880 (by decide),
      ptsToUninit_split2 (rb.sp - 0x3d0#64) 8 8 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x3d0#64) + 0x10#64) 0x189 487 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x3d0#64) + 0x10#64) + 0x189#64) 7 480 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x3d0#64) + 0x10#64) + 0x189#64) + 7#64) 400 80 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine reaches_materialize_pull ((rb.sp - 0x3d0#64) + 0x199#64) 7 (by sep_cancel; exact Entails.rfl)
    fun pad7 hpad7 => ?_
  rw [ptsToUninit_393_slots ((rb.sp - 0x3d0#64) + 0x10#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sym_steps 45
  have hx24_eq : rb.sp - 80#64 - 80#64 = (rb.sp - 0x3d0#64) + 0x330#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [movw_2, movw_480, hx24_eq]
  obtain ⟨hsp_dec_bnd, hsp_dec_al⟩ :=
    sp_sub_add_bnd_al8 (frame := 0x3d0) (off := 0x10) (sz := 0x190)
      hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_eb_bnd, hsp_eb_al⟩ :=
    sp_sub_add_bnd_al8 (frame := 0x3d0) (off := 0x1a0) (sz := 0x190)
      hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  sep_rw [ptsTo_emptyPolyDecoderOwn m.Block ((rb.sp - 0x3d0#64) + 0x10#64) 480 pad7
    hsp_dec_bnd (by decide) hpad7]
  have hwf0 : PolyDecoderWf (emptyPolyDecoder 480) := emptyPolyDecoder_wf 480
  have hcall_add := deps.poly_add_chunk_ok ((rb.sp - 0x3d0#64) + 0x10#64) rb.x3 dqChunk
    (emptyPolyDecoder 480) dec1 chunk physAvail slotsAvail
  sym_call hcall_add
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa1 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after1, hs_after1, hwf_dec1, hpts_eq⟩
  refine reaches_reloc_pull ((rb.sp - 0x3d0#64) + 0x10#64)
    (relocatable_polyDecoderOwn m.Block dec1) hsp_dec_bnd
    (by sep_cancel; exact Entails.rfl) fun decBs Hdec hdec_len hdec_rec => ?_
  rw [ptsTo_48_split_add rb.x1 0x190#64 hauth_len,
      ptsTo_24_split_add rb.x1 0x1d8#64 hdk_len,
      ptsToUninit_split2 ((rb.sp - 0x3d0#64) + 0x330#64) 32 48 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x3d0#64) + 0x330#64) + 32#64) 32 16 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x3d0#64) + 0x330#64) + 32#64) + 32#64) 8 8 (by decide)]
  have hx29m10 : (rb.sp - 0x3d0#64) + 0x370#64 = rb.sp - 80#64 + 0xfffffffffffffff0#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hx29m10]
  sym_steps 15
  have hcall_eb := deps.poly_encode_bytes_ok ((rb.sp - 0x3d0#64) + 0x1a0#64) ekPtr .full
    ek (.ok sendingEk) pa1 sa1
  sym_call hcall_eb
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa2 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa2
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after2, hs_after2⟩
  unfold PolyEncoderEncodeResOwn; dsimp only
  refine reaches_peek_pull m.Block ((rb.sp - 0x3d0#64) + 0x1a0#64) sendingEk
    (by sep_cancel; exact Entails.rfl) fun w0 EncRest hw0_ne2 henc_fold => ?_
  sym_steps 2
  sym_branch hbr
  · exfalso; exact hw0_ne2 (by simpa using hbr)
  · sep_rw [henc_fold]
    refine reaches_reloc_pull ((rb.sp - 0x3d0#64) + 0x1a0#64)
      (relocatable_polyEncoderOwn m.Block sendingEk) hsp_eb_bnd
      (by sep_cancel; exact Entails.rfl) fun encBs Henc henc_len henc_rec => ?_
    rw [ptsToUninit_split2 rb.x0 0x190 0x1e0 (by decide),
        ptsToUninit_split2 (rb.x0 + 0x190#64) 0x50 0x190 (by decide),
        ptsToUninit_split2 (rb.x0 + 0x190#64) 32 48 (by decide),
        ptsToUninit_split2 ((rb.x0 + 0x190#64) + 32#64) 32 16 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps
    simp only [movw_400]
    have hpure_mc1 := memcpy_pure encBs rb.x0 ((rb.sp - 0x3d0#64) + 0x1a0#64) 400#64 400
      rfl henc_len (by omega) hsp_eb_bnd
    sym_call (deps.memcpy_ok .full encBs)
    sym_steps
    simp only [movw_400]
    have hout_dec_bnd := add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) hout_bnd
    have hpure_mc2 := memcpy_pure decBs (rb.x0 + 0x1e0#64) ((rb.sp - 0x3d0#64) + 0x10#64) 400#64 400
      rfl hdec_len hout_dec_bnd hsp_dec_bnd
    sym_call (deps.memcpy_ok .full decBs)
    sym_steps 6
    rw [ptsTo_append (addr := rb.x0 + 0x190#64) (bs1 := leBytes128 (word128OfBytesLE authBs 0)) (by simp),
        ptsTo_append (addr := rb.x0 + 0x1b0#64) (bs1 := leBytes128 (word128OfBytesLE authBs 32)) (by simp),
        ptsTo_append (addr := rb.x0 + 0x1d0#64) (bs1 := leBytes64 (word64OfBytesLE dkBs 16)) (by simp)]
    simp only [Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length,
      BitVec.add_assoc, BitVec.reduceAdd]
    have hout_auth_merge := (ptsTo_48_split_add rb.x0 0x190#64 hauth_len).symm
    have hout_dk_merge := (ptsTo_24_split_add rb.x0 0x1c0#64 hdk_len).symm
    have hout_auth_bnd := add_ofNat_bound (ptr := rb.x0) (n1 := 0x190) (n2 := 48) (by omega)
    have hout_dk_bnd := add_ofNat_bound (ptr := rb.x0) (n1 := 0x1c0) (n2 := 24) (by omega)
    have hout_190_bnd := add_ofNat_bound (ptr := rb.x0) (n1 := 0x190) (n2 := 0x50) (by omega)
    have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; decide⟩
    have hout_ep_u64 :
        ptsTo (rb.x0 + 0x1d8#64) .full (leBytes64 rb.x2) =
          ptsToU64 (rb.x0 + 0x1d8#64) .full rb.x2 := rfl
    have hstk_dec_uninit :
        ptsTo ((rb.sp - 0x3d0#64) + 0x10#64) .full decBs ⊢
          |==> ptsToUninit ((rb.sp - 0x3d0#64) + 0x10#64) 400 := by
      simpa only [hdec_len] using ptsTo_uninit_of_full ((rb.sp - 0x3d0#64) + 0x10#64) decBs
    have hstk_enc_uninit :
        ptsTo ((rb.sp - 0x3d0#64) + 0x1a0#64) .full encBs ⊢
          |==> ptsToUninit ((rb.sp - 0x3d0#64) + 0x1a0#64) 400 := by
      simpa only [henc_len] using ptsTo_uninit_of_full ((rb.sp - 0x3d0#64) + 0x1a0#64) encBs
    sep_rw [hout_auth_merge, hout_dk_merge, Entails.of_eq hout_ep_u64,
      hstk_dec_uninit, hstk_enc_uninit,
      henc_rec rb.x0 (by omega),
      hauth_rec (rb.x0 + 0x190#64) hout_auth_bnd,
      hdk_rec (rb.x0 + 0x1c0#64) hout_dk_bnd,
      hdec_rec (rb.x0 + 0x1e0#64) hout_dec_bnd]
    have hself_auth_merge := (ptsTo_48_split_add rb.x1 0x190#64 hauth_len).symm
    have hself_dk_merge := (ptsTo_24_split_add rb.x1 0x1d8#64 hdk_len).symm
    have hself_ek_uninit :
        (ptsToU64 (rb.x1 + 0x1c0#64) .full (BitVec.ofNat 64 ekCap) ∗
         ptsToU64 (rb.x1 + 0x1c8#64) .full ekPtr ∗
         ptsToU64 (rb.x1 + 0x1d0#64) .full (BitVec.ofNat 64 ek.length)) ⊢
          |==> ptsToUninit (rb.x1 + 0x1c0#64) 24 := by
      have heq :
          (ptsToU64 (rb.x1 + 0x1c0#64) .full (BitVec.ofNat 64 ekCap) ∗
           ptsToU64 (rb.x1 + 0x1c8#64) .full ekPtr ∗
           ptsToU64 (rb.x1 + 0x1d0#64) .full (BitVec.ofNat 64 ek.length)) =
            ptsTo (rb.x1 + 0x1c0#64) .full
              (leBytes64 (BitVec.ofNat 64 ekCap) ++
                (leBytes64 ekPtr ++ leBytes64 (BitVec.ofNat 64 ek.length))) := by
        change (ptsTo (rb.x1 + 0x1c0#64) .full (leBytes64 (BitVec.ofNat 64 ekCap)) ∗
          ptsTo (rb.x1 + 0x1c8#64) .full (leBytes64 ekPtr) ∗
          ptsTo (rb.x1 + 0x1d0#64) .full (leBytes64 (BitVec.ofNat 64 ek.length))) = _
        rw [ptsTo_append (addr := rb.x1 + 0x1c0#64) (by simp), Carbon.Pure.leBytes64_length,
            ptsTo_append (addr := (rb.x1 + 0x1c0#64) + 8#64) (by simp), Carbon.Pure.leBytes64_length]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [heq]
      simpa using ptsTo_uninit_of_full (rb.x1 + 0x1c0#64)
        (leBytes64 (BitVec.ofNat 64 ekCap) ++ (leBytes64 ekPtr ++ leBytes64 (BitVec.ofNat 64 ek.length)))
    have hself_auth_uninit :
        ptsTo (rb.x1 + 0x190#64) .full authBs ⊢ |==> ptsToUninit (rb.x1 + 0x190#64) 48 := by
      simpa only [hauth_len] using ptsTo_uninit_of_full (rb.x1 + 0x190#64) authBs
    have hself_dk_uninit :
        ptsTo (rb.x1 + 0x1d8#64) .full dkBs ⊢ |==> ptsToUninit (rb.x1 + 0x1d8#64) 24 := by
      simpa only [hdk_len] using ptsTo_uninit_of_full (rb.x1 + 0x1d8#64) dkBs
    have hself_ep_uninit :
        ptsToU64 (rb.x1 + 0x1f0#64) .full rb.x2 ⊢ |==> ptsToUninit (rb.x1 + 0x1f0#64) 8 :=
      ptsTo_uninit_of_full (rb.x1 + 0x1f0#64) (leBytes64 rb.x2)
    have hself_68_merge :
        (ptsToUninit (rb.x1 + 0x190#64) 48 ∗ ptsToUninit (rb.x1 + 0x1c0#64) 24 ∗
          ptsToUninit (rb.x1 + 0x1d8#64) 24 ∗ ptsToUninit (rb.x1 + 0x1f0#64) 8) =
          ptsToUninit (rb.x1 + 0x190#64) 0x68 := by
      have ha1 : rb.x1 + 0x1f0#64 = (rb.x1 + 0x1d8#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : rb.x1 + 0x1d8#64 = (rb.x1 + 0x1c0#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
      have ha3 : rb.x1 + 0x1c0#64 = (rb.x1 + 0x190#64) + 48#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1, ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64),
          ha2, ← ptsToUninit_add (by decide : 24 + (24 + 8) ≤ 2 ^ 64),
          ha3, ← ptsToUninit_add (by decide : 48 + (24 + (24 + 8)) ≤ 2 ^ 64)]
    sep_rw [hself_auth_merge, hself_dk_merge]
    sep_rw [hself_auth_uninit, hself_ek_uninit, hself_dk_uninit, hself_ep_uninit]
    sep_rw [Entails.of_eq hself_68_merge, polyEncoder_prepare_drop m.Block rb.x1 sendingHdr]
    have hpost_pure : ∀ pa3 : Nat, pa2 ≤ pa3 →
        physAvail - (deps.addChunkPhysNeed + deps.encodeBytesPhysNeed ek.length) ≤ pa3 ∧
        slotsAvail - (deps.addChunkSlotsNeed + deps.encodeBytesSlotsNeed ek.length) ≤ sa2 ∧
        DecoderRecvWf dec1 :=
      fun pa3 hp_after3 => ⟨by omega, by omega, hd_wf1⟩
    clear hpre_perm hpure_mc1 hpure_mc2 hout_auth_merge hout_dk_merge
      hstk_dec_uninit hstk_enc_uninit hself_auth_merge hself_dk_merge
      hself_ek_uninit hself_auth_uninit hself_dk_uninit hself_ep_uninit hself_68_merge
      hauth_rec hdk_rec hdec_rec henc_rec
    by_cases hek0 : ekCap = 0
    · subst hek0
      have hnil : ek = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [↓reduceIte, ptsTo_nil]
      sym_steps 8
      sym_stack_free
      cases hs : sendingHdr.s with
      | points pts =>
        dsimp only
        refine reaches_pure_pull (φ := pts.length = 16) (by sep_cancel; exact Entails.rfl) fun h16 => ?_
        have hdrop := deps.drop_poly16_pts_ok (rb.x1 + 8#64) pts pa2 sa2 h16
        sym_call hdrop
        refine entails_drop_tail rb.x1 pa2 sa2 fun pa3 hp_after3 => ?_
        rw [(merge_self_1f8 rb.x1).symm]
        sep_cancel
        all_goals first | exact hpost_pure pa3 hp_after3 | omega
      | polys polys =>
        dsimp only
        refine reaches_pure_pull (φ := polys.length = 16) (by sep_cancel; exact Entails.rfl) fun h16 => ?_
        have hdrop := deps.drop_poly16_polys_ok (rb.x1 + 8#64) polys pa2 sa2 h16
        sym_call hdrop
        refine entails_drop_tail rb.x1 pa2 sa2 fun pa3 hp_after3 => ?_
        rw [(merge_self_1f8 rb.x1).symm]
        sep_cancel
        all_goals first | exact hpost_pure pa3 hp_after3 | omega
    · simp only [hek0, ↓reduceIte]
      have hcap_nz : BitVec.ofNat 64 ekCap ≠ 0#64 := by
        intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
        exact hek0 ht
      sym_branch hbr_ek
      · exact absurd (by simpa using hbr_ek) hcap_nz
      · sym_steps 3
        simp only [movw_1]
        sep_rw [reclaim_byteVec_buf m hek_le_cap hek_cap_lt]
        have hda := deps.dealloc_no_refund_ok ekPtr ekCap pa2 sa2
        sym_call hda
        sym_steps 7
        sym_stack_free
        cases hs : sendingHdr.s with
        | points pts =>
          dsimp only
          refine reaches_pure_pull (φ := pts.length = 16) (by sep_cancel; exact Entails.rfl) fun h16 => ?_
          have hdrop := deps.drop_poly16_pts_ok (rb.x1 + 8#64) pts pa2 sa2 h16
          sym_call hdrop
          refine entails_drop_tail rb.x1 pa2 sa2 fun pa3 hp_after3 => ?_
          rw [(merge_self_1f8 rb.x1).symm]
          sep_cancel
          all_goals first | exact hpost_pure pa3 hp_after3 | omega
        | polys polys =>
          dsimp only
          refine reaches_pure_pull (φ := polys.length = 16) (by sep_cancel; exact Entails.rfl) fun h16 => ?_
          have hdrop := deps.drop_poly16_polys_ok (rb.x1 + 8#64) polys pa2 sa2 h16
          sym_call hdrop
          refine entails_drop_tail rb.x1 pa2 sa2 fun pa3 hp_after3 => ?_
          rw [(merge_self_1f8 rb.x1).symm]
          sep_cancel
          all_goals first | exact hpost_pure pa3 hp_after3 | omega

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple
