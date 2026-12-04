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
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase

/-!
# SPQR v1.6.0 `HeaderSent::recv_ct1_chunk` Contract (`ChunkedRecvEkHdrSent`)

Proves the `0-sorry` `AbiCallOk` contract `header_sent_recv_ct1_chunk_ok` for
`HeaderSent::recv_ct1_chunk` (`headerSentRecvCt1ChunkAtom`) in [LibsignalBinary](../../../README.md),
re-exported from
`ChunkedRecvEkSimple`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (HeaderSentRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn
  ChunkOwn SortedSetSliceOwn PolyEncoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
  ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf
  headerSentRecvCt1ChunkAtom cap_ne_niche_words
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  HeaderSentRecvCt1OutOwn headerSentRecvCt1ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  unpack_hdrSent_ok movw_2 movw_400 movw_496 movw_880
  readSlice_leBytes128_pair reaches_pure_4th
  sp_sub_add_bnd_al8 memcpy_pure
  ptsTo_24_split_add ptsTo_48_split_add
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
  readSlice_leBytes128_pair

/-! ## 1. Resource Budgets & Local Byte-Shuffle Helpers -/

@[expose] def hdrSentPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ct1.ptsNeeded

@[expose] def hdrSentSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ct1.ptsNeeded

@[expose] def hdrSentStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x620 + Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN deps.dropSortedSet16SN)

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi :=
  Carbon.Pure.leBytes128_append hi lo

private theorem leBytes128_quad64_hi (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
      leBytes64 c ++ leBytes64 d := by
  have ha : leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      leBytes128 (b ++ a) ++ (leBytes64 c ++ leBytes64 d) := by
    rw [leBytes128_append64 b a, List.append_assoc]
  rw [ha, Carbon.word128OfBytesLE_append_leBytes128_sixteen,
      Carbon.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]

private theorem bupd_exists2_intro {α β : Type} {P : SepProp} {F : α → β → SepProp}
    (a : α) (b : β) (h : P ⊢ |==> F a b) :
    P ⊢ |==> (∃ₛ x : α, ∃ₛ y : β, F x y) :=
  Entails.trans h (bupd_mono (Entails.trans (sepExists_intro (fun y => F a y) b)
    (sepExists_intro (fun x => ∃ₛ y : β, F x y) a)))

private theorem spqrOptByteVecOwn_some_elim (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrOptByteVecOwn block hdrPtr .full (some bs) ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full bs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
           block bufPtr cap) := by
  unfold SpqrOptByteVecOwn SpqrByteVecOwn
  simp only [↓reduceIte]
  exact Entails.rfl

private theorem spqrByteVecOwn_intro_ptsTo (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64)
    (hb1 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hb2 : bs.length ≤ cap) (hb3 : cap < 2 ^ 63)
    (hb4 : bufPtr ≠ 0#64) (hb5 : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (hdrPtr + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (hdrPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     (if cap = 0 then emp
      else ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap)) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  apply pure_sepConj_intro_left ⟨hb1, hb2, hb3, hb4, hb5⟩
  simp only [↓reduceIte]
  exact Entails.rfl

private theorem hdrSent_done_post_intro {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (sendingEk : spqrPolyApi.PolyEncoder) (auth : (spqrAuthApi F).Authenticator)
    (dk ct1 tail : List (BitVec 8)) (ep : Epoch) (cap : Nat) (bufPtr : BitVec 64)
    (hout_bnd : outPtr.toNat + 0x370 ≤ 2 ^ 64) (htail : tail.length = 368)
    (hb2 : ct1.length ≤ cap) (hb3 : cap < 2 ^ 63)
    (hb4 : bufPtr ≠ 0#64) (hb5 : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 outPtr .full 2#64 ∗
     PolyEncoderOwn block (outPtr + 8#64) .full sendingEk ∗
     AuthenticatorOwn block (outPtr + 0x198#64) .full auth ∗
     SpqrByteVecOwn block (outPtr + 0x1c8#64) .full dk ∗
     ptsTo (outPtr + 0x1e0#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (outPtr + 0x1e8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (outPtr + 0x1f0#64) .full (leBytes64 (BitVec.ofNat 64 ct1.length)) ∗
     (if cap = 0 then emp
      else ptsTo bufPtr .full ct1 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ct1.length) (cap - ct1.length) ∗
        block bufPtr cap) ∗
     ptsToU64 (outPtr + 0x1f8#64) .full ep ∗
     ptsTo (outPtr + 0x200#64) .full tail) ⊢
      HeaderSentRecvCt1OutOwn block outPtr .full
        (.done ⟨⟨ep, auth, dk, ct1⟩, sendingEk⟩) := by
  have h8 := add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1f8) (by omega)
  have h198 := add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 0x68) (by omega)
  have hb1 := add_ofNat_bound (ptr := outPtr) (n1 := 0x1e0) (n2 := 24) (by omega)
  have hct1 := spqrByteVecOwn_intro_ptsTo block (outPtr + 0x1e0#64) ct1 cap bufPtr
    hb1 hb2 hb3 hb4 hb5
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hct1
  unfold HeaderSentRecvCt1OutOwn ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  apply pure_sepConj_intro_left ⟨hout_bnd, htail⟩
  apply sepConj_mono_right
  apply pure_sepConj_intro_left h8
  apply sepConj_mono_right
  apply pure_sepConj_intro_left h198
  sep_cancel
  exact hct1

private theorem u64_pair_eq_ptsTo16 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h8 : (leBytes64 a).length = 8 := by simp
  change (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) = _
  rw [ptsTo_append (by simp), h8]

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

private theorem add_one_eq_zero_iff (w : BitVec 64) :
    w + 1#64 = 0#64 ↔ w = vecNoneNicheWord := by
  constructor
  · intro h
    have hsub := congrArg (· - 1#64) h
    simpa [BitVec.add_sub_cancel, vecNoneNicheWord] using hsub
  · rintro rfl; rfl

private theorem polyDecoder_prepare_drop (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      |==> (⌜dec.pts.length = 16⌝ ∗
            SortedSetSliceOwn block ptr .full dec.pts ∗
            ptsToUninit (ptr + 0x180#64) 16) := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; rintro ⟨_, h16, _, hpad7⟩
  let b1 : BitVec 8 := if dec.isComplete then 1#8 else 0#8
  have htail_eq :
      (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
       ptsToU8 (ptr + 0x188#64) .full b1 ∗
       ptsTo (ptr + 0x189#64) .full pad7) =
        ptsTo (ptr + 0x180#64) .full
          (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ ([b1] ++ pad7)) := by
    have h89 : (ptr + 0x188#64) + 1#64 = ptr + 0x189#64 := by rw [BitVec.add_assoc]; rfl
    have h88 : (ptr + 0x180#64) + 8#64 = ptr + 0x188#64 := by rw [BitVec.add_assoc]; rfl
    have h8L : (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)).length = 8 := by simp
    change (ptsTo (ptr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
      ptsTo (ptr + 0x188#64) .full [b1] ∗ ptsTo (ptr + 0x189#64) .full pad7) = _
    rw [ptsTo_append (bs1 := leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) (by simp [hpad7]),
        h8L, h88,
        ptsTo_append (bs1 := [b1]) (by simp [hpad7])]
    change _ =
      (ptsTo (ptr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
       ptsTo (ptr + 0x188#64) .full [b1] ∗
       ptsTo ((ptr + 0x188#64) + 1#64) .full pad7)
    rw [h89]
  have htail_uninit :
      (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
       ptsToU8 (ptr + 0x188#64) .full b1 ∗
       ptsTo (ptr + 0x189#64) .full pad7) ⊢ |==> ptsToUninit (ptr + 0x180#64) 16 := by
    have hlen16 : (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ ([b1] ++ pad7)).length = 16 := by
      simp [hpad7]
    rw [htail_eq]
    simpa only [hlen16] using
      ptsTo_uninit_of_full (ptr + 0x180#64)
        (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ ([b1] ++ pad7))
  change (SortedSetSliceOwn block ptr .full dec.pts ∗
    (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
     ptsToU8 (ptr + 0x188#64) .full b1 ∗
     ptsTo (ptr + 0x189#64) .full pad7)) ⊢ _
  sep_rw [htail_uninit]
  refine Entails.trans ?_ (bupd_intro _)
  apply pure_sepConj_intro_left h16
  sep_cancel

/-! ## 2. `HeaderSent::recv_ct1_chunk` (`header_sent_recv_ct1_chunk_ok`) -/

set_option maxHeartbeats 400000 in
/-- `AbiCallOk` for `HeaderSent::recv_ct1_chunk` (`headerSentRecvCt1ChunkAtom`). -/
theorem header_sent_recv_ct1_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr headerSentRecvCt1ChunkAtom.id) ctx
      (headerSentRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail
        (hdrSentPhysNeed deps self) (hdrSentSlotsNeed deps self) (hdrSentStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded headerSentRecvCt1ChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven_mc0  := hpl.ven_hdr_sent 0x64 (by decide)
  have hven_add  := hpl.ven_hdr_sent 0x70 (by decide)
  have hven_msg  := hpl.ven_hdr_sent 0x7c (by decide)
  have hven_mcd1 := hpl.ven_hdr_sent 0xe4 (by decide)
  have hven_mcd2 := hpl.ven_hdr_sent 0xf4 (by decide)
  have hven_drop := hpl.ven_hdr_sent 0x108 (by decide)
  have hven_mcs1 := hpl.ven_hdr_sent 0x134 (by decide)
  have hven_mcs2 := hpl.ven_hdr_sent 0x15c (by decide)
  have hven_mcs3 := hpl.ven_hdr_sent 0x16c (by decide)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [headerSentRecvCt1ChunkSpec, hdrSentPhysNeed, hdrSentSlotsNeed, hdrSentStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hok, hdec_wf, hout_al, hout_bnd,
      hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  obtain ⟨hep, dec1, optMsg, hadd, hmsg, hres⟩ := unpack_hdrSent_ok hok
  subst hx0 hx1 hx3
  rcases self with ⟨⟨epSelf, auth, dk⟩, sendingEk, receivingCt1⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep_x2 : epSelf = rb.x2 := hep.symm.trans hx2.symm
  subst hx2; subst hep_x2
  rcases hdec_wf with ⟨hwf_ct1, hpts_max⟩
  unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  have hpre_perm :
      (ctx ∗ regsOwn rb ∗
        StackBelow rb.sp (0x620 + Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN deps.dropSortedSet16SN)) ∗
        (ptsToUninit rb.x0 0x370 ∗
          (⌜rb.x1.toNat + 0x370 ≤ 2 ^ 64⌝ ∗
            PolyEncoderOwn m.Block rb.x1 .full sendingEk ∗
            (⌜(rb.x1 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
              AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗
              SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x30#64) .full dk ∗
              ptsToU64 ((rb.x1 + 0x190#64) + 0x48#64) .full rb.x2) ∗
            PolyDecoderOwn m.Block (rb.x1 + 0x1e0#64) .full receivingCt1) ∗
          ChunkOwn rb.x3 dqChunk chunk ∗
          m.Heap physAvail slotsAvail)) ⊢
      (⌜(rb.x1 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗
          StackBelow rb.sp (0x620 + Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN deps.dropSortedSet16SN)) ∗
          PolyEncoderOwn m.Block rb.x1 .full sendingEk ∗
          AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗
          (SpqrByteVecOwn m.Block (rb.x1 + 0x1c0#64) .full dk ∗
            PolyDecoderOwn m.Block (rb.x1 + 0x1e0#64) .full receivingCt1 ∗
            ptsToU64 (rb.x1 + 0x1d8#64) .full rb.x2 ∗
            ptsToUninit rb.x0 0x370 ∗
            ChunkOwn rb.x3 dqChunk chunk ∗
            m.Heap physAvail slotsAvail))) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  refine Reaches.mono_pre hpre_perm (Reaches.pure_left fun huc_bnd => ?_)
  refine reaches_reloc_pull rb.x1 (relocatable_polyEncoderOwn m.Block sendingEk) (by omega)
    (by sep_cancel; exact Entails.rfl) fun encBs Henc henc_len henc_rec => ?_
  refine reaches_reloc_pull (rb.x1 + 0x190#64) (relocatable_authenticatorOwn m.Block auth) (by omega)
    (by sep_cancel; exact Entails.rfl) fun authBs Hauth hauth_len hauth_rec => ?_
  have hself_dk_bnd := add_ofNat_bound (ptr := rb.x1) (n1 := 0x1c0) (n2 := 24) (by omega)
  refine reaches_reloc_pull (rb.x1 + 0x1c0#64) (relocatable_spqrByteVecOwn m.Block dk) hself_dk_bnd
    (by sep_cancel; exact Entails.rfl) fun dkBs Hdk hdk_len hdk_rec => ?_
  have hself_dec_bnd := add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) hself_bnd
  refine reaches_reloc_pull (rb.x1 + 0x1e0#64) (relocatable_polyDecoderOwn m.Block receivingCt1) hself_dec_bnd
    (by sep_cancel; exact Entails.rfl) fun dec0Bs Hdec0 hdec0_len hdec0_rec => ?_
  sym_stack_alloc 0x620
  sym_steps 7
  have hsp_eq : rb.sp - 64#64 - 1504#64 = rb.sp - 0x620#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq]
  have hsp0_uninit : ptsTo (rb.sp - 0x620#64) .full (leBytes64 0#64) ⊢ |==> ptsToUninit (rb.sp - 0x620#64) 8 := by
    simpa using ptsTo_uninit_of_full (rb.sp - 0x620#64) (leBytes64 0#64)
  sep_rw [hsp0_uninit]
  sep_rw [Entails.of_eq (ptsToUninit_split2 (rb.sp - 0x620#64) 8 1496 (by decide)).symm]
  rw [ptsToUninit_split2 (rb.sp - 0x620#64) 16 1488 (by decide),
      ptsToUninit_split2 (rb.sp - 0x620#64) 8 8 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x10#64) 88 1400 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x10#64) 80 8 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x10#64) 16 64 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x620#64) + 0x10#64) + 16#64) 32 32 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x68#64) 0x190 1000 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x620#64) + 0x68#64) + 0x190#64) 24 976 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 5
  rw [ptsTo_48_split_add rb.x1 0x190#64 hauth_len,
      ptsTo_24_split_add rb.x1 0x1c0#64 hdk_len]
  have hp_d0 := u64_pair_eq_ptsTo16 (rb.x1 + 0x1d0#64) (word64OfBytesLE dkBs 16) rb.x2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_d0
  sep_rw [Entails.of_eq hp_d0]
  sym_steps 14
  simp only [movw_400]
  obtain ⟨hsp_dec_bnd, hsp_dec_al⟩ :=
    sp_sub_add_bnd_al8 (frame := 0x620) (off := 0x68) (sz := 0x190)
      hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_sret_bnd, hsp_sret_al⟩ :=
    sp_sub_add_bnd_al8 (frame := 0x620) (off := 0x1f8) (sz := 24)
      hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  have hpure_mc0 := memcpy_pure dec0Bs ((rb.sp - 0x620#64) + 0x68#64) (rb.x1 + 0x1e0#64)
    400#64 400 rfl hdec0_len hsp_dec_bnd hself_dec_bnd
  sym_call (deps.memcpy_ok .full dec0Bs)
  sym_steps 2
  sep_rw [hdec0_rec ((rb.sp - 0x620#64) + 0x68#64) hsp_dec_bnd]
  have hcall_add := deps.poly_add_chunk_ok ((rb.sp - 0x620#64) + 0x68#64) rb.x3 dqChunk
    receivingCt1 dec1 chunk physAvail slotsAvail
  sym_call hcall_add
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa1 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after1, hs_after1, hwf_dec1, hpts_eq⟩
  have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by omega⟩
  sym_steps 3
  have hcall_msg := deps.poly_decoded_msg_ok ((rb.sp - 0x620#64) + 0x68#64)
    ((rb.sp - 0x620#64) + 0x1f8#64) .full dec1 optMsg pa1 sa1
  rw [hpts_eq] at hcall_msg
  sym_call hcall_msg
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa2 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa2
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after2, hs_after2⟩
  cases optMsg with
  | none =>
    subst hres
    unfold SpqrOptByteVecOwn HeaderSentRecvCt1OutOwn ChunkedHeaderSentOwn UnchunkedEkSentOwn
    dsimp only [spqrPolyApi, spqrAuthApi]
    refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun optTail => ?_
    rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, hoptTail⟩
    sym_steps 3
    refine reaches_reloc_pull ((rb.sp - 0x620#64) + 0x68#64)
      (relocatable_polyDecoderOwn m.Block dec1) hsp_dec_bnd
      (by sep_cancel; exact Entails.rfl) fun dec1Bs Hdec1 hdec1_len hdec1_rec => ?_
    rw [ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x210#64) 96 880 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x270#64) 400 480 (by decide),
        ptsToUninit_split2 (((rb.sp - 0x620#64) + 0x270#64) + 400#64) 80 400 (by decide),
        ptsToUninit_split2 (((rb.sp - 0x620#64) + 0x270#64) + 400#64) 32 48 (by decide),
        ptsToUninit_split2 ((((rb.sp - 0x620#64) + 0x270#64) + 400#64) + 32#64) 32 16 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 4
    simp only [movw_400]
    obtain ⟨hsp_450_bnd, _⟩ :=
      sp_sub_add_bnd_al8 (frame := 0x620) (off := 0x450) (sz := 0x190)
        hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hsp_270_bnd, _⟩ :=
      sp_sub_add_bnd_al8 (frame := 0x620) (off := 0x270) (sz := 0x370)
        hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
    have hpure_mcs1 := memcpy_pure dec1Bs ((rb.sp - 0x620#64) + 0x450#64)
      ((rb.sp - 0x620#64) + 0x68#64) 400#64 400 rfl hdec1_len hsp_450_bnd hsp_dec_bnd
    sym_call (deps.memcpy_ok .full dec1Bs)
    sym_steps 9
    simp only [movw_400]
    have hpure_mcs2 := memcpy_pure encBs ((rb.sp - 0x620#64) + 0x270#64) rb.x1 400#64 400
      rfl henc_len (by omega) (by omega)
    sym_call (deps.memcpy_ok .full encBs)
    rw [leBytes128_append64 rb.x2 (word64OfBytesLE dkBs 16),
        ptsTo_append (addr := (rb.sp - 0x620#64) + 0x400#64) (by simp),
        ptsTo_append (addr := (rb.sp - 0x620#64) + 0x420#64) (by simp),
        ptsTo_append (addr := (rb.sp - 0x620#64) + 0x440#64) (by simp)]
    simp only [Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length,
      BitVec.add_assoc, BitVec.reduceAdd]
    have hstk_auth := (ptsTo_48_split_add (rb.sp - 0x620#64) 0x400#64 hauth_len).symm
    have hstk_dk := (ptsTo_24_split_add (rb.sp - 0x620#64) 0x430#64 hdk_len).symm
    sep_rw [hstk_auth, hstk_dk]
    let uc80Bs := authBs ++ (dkBs ++ leBytes64 rb.x2)
    have huc80_len : uc80Bs.length = 80 := by simp [uc80Bs, hauth_len, hdk_len]
    have hstk_uc80 :
        (ptsTo ((rb.sp - 0x620#64) + 0x400#64) .full authBs ∗
         ptsTo ((rb.sp - 0x620#64) + 0x430#64) .full dkBs ∗
         ptsTo ((rb.sp - 0x620#64) + 0x448#64) .full (leBytes64 rb.x2)) =
          ptsTo ((rb.sp - 0x620#64) + 0x400#64) .full uc80Bs := by
      dsimp only [uc80Bs]
      rw [ptsTo_append (by simp [hauth_len, hdk_len]), hauth_len,
          ptsTo_append (by simp [hdk_len]), hdk_len]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hstk_880 :
        (ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full encBs ∗
         ptsTo ((rb.sp - 0x620#64) + 0x400#64) .full uc80Bs ∗
         ptsTo ((rb.sp - 0x620#64) + 0x450#64) .full dec1Bs) =
          ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full (encBs ++ (uc80Bs ++ dec1Bs)) := by
      rw [ptsTo_append (addr := (rb.sp - 0x620#64) + 0x270#64)
            (by simp [henc_len, huc80_len, hdec1_len]), henc_len,
          ptsTo_append (addr := ((rb.sp - 0x620#64) + 0x270#64) + 400#64)
            (by simp [huc80_len, hdec1_len]), huc80_len]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hstk_uc80, Entails.of_eq hstk_880]
    sym_steps 3
    simp only [movw_880]
    have hpure_mcs3 := memcpy_pure (encBs ++ (uc80Bs ++ dec1Bs)) rb.x0
      ((rb.sp - 0x620#64) + 0x270#64) 880#64 880 rfl
      (by simp [henc_len, huc80_len, hdec1_len]) hout_bnd hsp_270_bnd
    sym_call (deps.memcpy_ok .full (encBs ++ (uc80Bs ++ dec1Bs)))
    rw [ptsTo_append (addr := rb.x0) (bs1 := encBs) (bs2 := uc80Bs ++ dec1Bs)
          (by simp [henc_len, huc80_len, hdec1_len]), henc_len,
        ptsTo_append (addr := rb.x0 + 400#64) (bs1 := uc80Bs) (bs2 := dec1Bs)
          (by simp [huc80_len, hdec1_len]), huc80_len]
    dsimp only [uc80Bs]
    rw [ptsTo_append (addr := rb.x0 + 400#64) (bs1 := authBs) (bs2 := dkBs ++ leBytes64 rb.x2)
          (by simp [hauth_len, hdk_len]), hauth_len,
        ptsTo_append (addr := (rb.x0 + 400#64) + 48#64) (bs1 := dkBs) (bs2 := leBytes64 rb.x2)
          (by simp [hdk_len]), hdk_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hself_d0_back := (u64_pair_eq_ptsTo16 (rb.x1 + 0x1d0#64) (word64OfBytesLE dkBs 16) rb.x2).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hself_d0_back
    sep_rw [Entails.of_eq hself_d0_back,
      (ptsTo_48_split_add rb.x1 0x190#64 hauth_len).symm,
      (ptsTo_24_split_add rb.x1 0x1c0#64 hdk_len).symm]
    have hself_all :
        (ptsTo rb.x1 .full encBs ∗ ptsTo (rb.x1 + 0x190#64) .full authBs ∗
         ptsTo (rb.x1 + 0x1c0#64) .full dkBs ∗ ptsToU64 (rb.x1 + 0x1d8#64) .full rb.x2 ∗
         ptsTo (rb.x1 + 0x1e0#64) .full dec0Bs) ⊢ |==> ptsToUninit rb.x1 0x370 := by
      have heq_all :
          (ptsTo rb.x1 .full encBs ∗ ptsTo (rb.x1 + 0x190#64) .full authBs ∗
           ptsTo (rb.x1 + 0x1c0#64) .full dkBs ∗ ptsToU64 (rb.x1 + 0x1d8#64) .full rb.x2 ∗
           ptsTo (rb.x1 + 0x1e0#64) .full dec0Bs) =
            ptsTo rb.x1 .full (encBs ++ (authBs ++ (dkBs ++ (leBytes64 rb.x2 ++ dec0Bs)))) := by
        change (_ ∗ _ ∗ _ ∗ ptsTo (rb.x1 + 0x1d8#64) .full (leBytes64 rb.x2) ∗ _) = _
        rw [ptsTo_append (by simp [henc_len, hauth_len, hdk_len, hdec0_len]), henc_len,
            ptsTo_append (by simp [hauth_len, hdk_len, hdec0_len]), hauth_len,
            ptsTo_append (by simp [hdk_len, hdec0_len]), hdk_len,
            ptsTo_append (by simp [hdec0_len])]
        simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      have hlen_all :
          (encBs ++ (authBs ++ (dkBs ++ (leBytes64 rb.x2 ++ dec0Bs)))).length = 0x370 := by
        simp [henc_len, hauth_len, hdk_len, hdec0_len]
      rw [heq_all]
      simpa only [hlen_all] using
        ptsTo_uninit_of_full rb.x1 (encBs ++ (authBs ++ (dkBs ++ (leBytes64 rb.x2 ++ dec0Bs))))
    have hstk270_uninit :
        ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full (encBs ++ (uc80Bs ++ dec1Bs)) ⊢
          |==> ptsToUninit ((rb.sp - 0x620#64) + 0x270#64) 880 := by
      have h880 : (encBs ++ (uc80Bs ++ dec1Bs)).length = 880 := by
        simp [henc_len, huc80_len, hdec1_len]
      simpa only [h880] using
        ptsTo_uninit_of_full ((rb.sp - 0x620#64) + 0x270#64) (encBs ++ (uc80Bs ++ dec1Bs))
    have hout_ep_u64 :
        ptsTo (rb.x0 + 0x1d8#64) .full (leBytes64 rb.x2) =
          ptsToU64 (rb.x0 + 0x1d8#64) .full rb.x2 := rfl
    sep_rw [hself_all, hstk270_uninit, Entails.of_eq hout_ep_u64,
      henc_rec rb.x0 (by omega),
      hauth_rec (rb.x0 + 0x190#64) (add_ofNat_bound (ptr := rb.x0) (n1 := 0x190) (n2 := 48) (by omega)),
      hdk_rec (rb.x0 + 0x1c0#64) (add_ofNat_bound (ptr := rb.x0) (n1 := 0x1c0) (n2 := 24) (by omega)),
      hdec1_rec (rb.x0 + 0x1e0#64) (add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) hout_bnd)]
    have hout_400_bnd := add_ofNat_bound (ptr := rb.x0) (n1 := 0x190) (n2 := 0x50) (by omega)
    sym_steps
    sym_stack_free
    sym_ret
    refine bupd_exists2_intro pa2 sa2 ?_
    sep_frame
  | some ct1 =>
    subst hres
    sep_rw [spqrOptByteVecOwn_some_elim m.Block ((rb.sp - 0x620#64) + 0x1f8#64) ct1]
    refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun ct1Cap => ?_
    rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro ct1Ptr
    rw [sepConj_assoc]; apply Reaches.pure_left
    rintro ⟨hct1_hdr_bnd, hct1_le_cap, hct1_cap_lt, hct1Ptr_nz, hct1Ptr_bnd⟩
    have hcap_ne := (cap_ne_niche_words hct1_cap_lt).1
    rw [leBytes128_append64 rb.x2 (word64OfBytesLE dkBs 16),
        ptsTo_append (addr := (rb.sp - 0x620#64) + 0x40#64)
          (bs1 := leBytes128 (word128OfBytesLE dkBs 0)) (by simp),
        Carbon.Pure.leBytes128_length,
        ptsTo_append (addr := ((rb.sp - 0x620#64) + 0x40#64) + 16#64)
          (bs1 := leBytes64 (word64OfBytesLE dkBs 16)) (by simp)]
    simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_split2 rb.x0 0x200 368 (by decide),
        ptsToUninit_split2 rb.x0 8 0x1f8 (by decide),
        ptsToUninit_split2 (rb.x0 + 8#64) 0x1f0 8 (by decide),
        ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x210#64) 64 912 (by decide),
        ptsToUninit_split2 (((rb.sp - 0x620#64) + 0x210#64) + 64#64) 32 880 (by decide),
        ptsToUninit_split2 (((rb.sp - 0x620#64) + 0x210#64) + 64#64) 8 24 (by decide),
        ptsToUninit_split2 ((((rb.sp - 0x620#64) + 0x210#64) + 64#64) + 8#64) 16 8 (by decide),
        ptsToUninit_split2 ((rb.sp - 0x620#64) + 0x210#64) 32 32 (by decide),
        ptsToUninit_split2 ((((rb.sp - 0x620#64) + 0x210#64) + 64#64) + 32#64) 400 480 (by decide),
        ptsToUninit_split2 (((((rb.sp - 0x620#64) + 0x210#64) + 64#64) + 32#64) + 400#64) 96 384 (by decide),
        ptsToUninit_split2 (((((rb.sp - 0x620#64) + 0x210#64) + 64#64) + 32#64) + 400#64) 32 64 (by decide),
        ptsToUninit_split2 ((((((rb.sp - 0x620#64) + 0x210#64) + 64#64) + 32#64) + 400#64) + 32#64) 32 32 (by decide),
        ptsToUninit_split2 ((((rb.sp - 0x620#64) + 0x210#64) + 64#64) + 32#64) 8 392 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_materialize_pull (rb.x0 + 0x200#64) 368 (by sep_cancel; exact Entails.rfl)
      fun tail368 htail368 => ?_
    have hself_d0_back := (u64_pair_eq_ptsTo16 (rb.x1 + 0x1d0#64) (word64OfBytesLE dkBs 16) rb.x2).symm
    have hstk_1f8_pair := u64_pair_eq_ptsTo16 ((rb.sp - 0x620#64) + 0x1f8#64)
      (BitVec.ofNat 64 ct1Cap) ct1Ptr
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hself_d0_back hstk_1f8_pair
    sym_steps 2
    sym_branch hbr
    · exfalso
      have h0 : BitVec.ofNat 64 ct1Cap + 1#64 = 0#64 := by simpa using hbr
      exact hcap_ne ((add_one_eq_zero_iff _).mp h0)
    · sep_rw [Entails.of_eq hself_d0_back, Entails.of_eq hstk_1f8_pair]
      sym_steps 20
      simp only [movw_400]
      rw [leBytes128_append64 ct1Ptr (BitVec.ofNat 64 ct1Cap),
          ptsTo_append (addr := (rb.sp - 0x620#64) + 0x258#64) (by simp)]
      simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      have hstk_250_pair := u64_pair_eq_ptsTo16 ((rb.sp - 0x620#64) + 0x250#64)
        (word64OfBytesLE dkBs 16) (BitVec.ofNat 64 ct1Cap)
      have hstk_260_pair := u64_pair_eq_ptsTo16 ((rb.sp - 0x620#64) + 0x260#64)
        ct1Ptr (BitVec.ofNat 64 ct1.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hstk_250_pair hstk_260_pair
      sep_rw [Entails.of_eq hstk_250_pair, Entails.of_eq hstk_260_pair]
      sym_steps 2
      have h270_reclaim :
          (ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full (leBytes64 rb.x2) ∗
           ptsToUninit ((rb.sp - 0x620#64) + 0x278#64) 392) ⊢
            |==> ptsToUninit ((rb.sp - 0x620#64) + 0x270#64) 400 := by
        have hun : ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full (leBytes64 rb.x2) ⊢
            |==> ptsToUninit ((rb.sp - 0x620#64) + 0x270#64) 8 :=
          ptsTo_uninit_of_full ((rb.sp - 0x620#64) + 0x270#64) (leBytes64 rb.x2)
        have hadd400 : (ptsToUninit ((rb.sp - 0x620#64) + 0x270#64) 8 ∗
            ptsToUninit ((rb.sp - 0x620#64) + 0x278#64) 392) =
            ptsToUninit ((rb.sp - 0x620#64) + 0x270#64) 400 := by
          have ha : (rb.sp - 0x620#64) + 0x278#64 = ((rb.sp - 0x620#64) + 0x270#64) + 8#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [ha, ← ptsToUninit_add (by decide : 8 + 392 ≤ 2 ^ 64)]
        sep_rw [hun]; rw [hadd400]; exact bupd_intro _
      sep_rw [h270_reclaim]
      obtain ⟨hsp_270_496_bnd, _⟩ :=
        sp_sub_add_bnd_al8 (frame := 0x620) (off := 0x270) (sz := 496)
          hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
      have hpure_mcd1 := memcpy_pure encBs ((rb.sp - 0x620#64) + 0x270#64) rb.x1 400#64 400
        rfl henc_len (by omega) (by omega)
      sym_call (deps.memcpy_ok .full encBs)
      let ct1HdrBs := leBytes64 (BitVec.ofNat 64 ct1Cap) ++
        (leBytes64 ct1Ptr ++ leBytes64 (BitVec.ofNat 64 ct1.length))
      have hct1Hdr_len : ct1HdrBs.length = 24 := by simp [ct1HdrBs]
      rw [leBytes128_append64 (BitVec.ofNat 64 ct1Cap) (word64OfBytesLE dkBs 16),
          leBytes128_quad64_hi (word64OfBytesLE dkBs 16) (BitVec.ofNat 64 ct1Cap)
            ct1Ptr (BitVec.ofNat 64 ct1.length),
          ptsTo_append (addr := (rb.sp - 0x620#64) + 0x400#64) (by simp),
          ptsTo_append (addr := (rb.sp - 0x620#64) + 0x420#64) (by simp),
          ptsTo_append (addr := (rb.sp - 0x620#64) + 0x440#64)
            (bs1 := leBytes64 (word64OfBytesLE dkBs 16) ++ leBytes64 (BitVec.ofNat 64 ct1Cap))
            (by simp)]
      simp only [List.length_append, Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length,
        Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_append (addr := (rb.sp - 0x620#64) + 0x440#64) (by simp),
          ptsTo_append (addr := (rb.sp - 0x620#64) + 0x450#64) (by simp)]
      simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      have hstk_auth := (ptsTo_48_split_add (rb.sp - 0x620#64) 0x400#64 hauth_len).symm
      have hstk_dk := (ptsTo_24_split_add (rb.sp - 0x620#64) 0x430#64 hdk_len).symm
      have hstk_ct1 :
          (ptsTo ((rb.sp - 0x620#64) + 0x448#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap)) ∗
           ptsTo ((rb.sp - 0x620#64) + 0x450#64) .full (leBytes64 ct1Ptr) ∗
           ptsTo ((rb.sp - 0x620#64) + 0x458#64) .full (leBytes64 (BitVec.ofNat 64 ct1.length))) =
            ptsTo ((rb.sp - 0x620#64) + 0x448#64) .full ct1HdrBs := by
        dsimp only [ct1HdrBs]
        rw [ptsTo_append (bs1 := leBytes64 (BitVec.ofNat 64 ct1Cap)) (by simp),
            ptsTo_append (bs1 := leBytes64 ct1Ptr) (by simp)]
        simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [hstk_auth, hstk_dk, Entails.of_eq hstk_ct1]
      let all496Bs := encBs ++ (authBs ++ (dkBs ++ ct1HdrBs))
      have hall496_len : all496Bs.length = 496 := by
        simp [all496Bs, henc_len, hauth_len, hdk_len, hct1Hdr_len]
      have hstk_496 :
          (ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full encBs ∗
           ptsTo ((rb.sp - 0x620#64) + 0x400#64) .full authBs ∗
           ptsTo ((rb.sp - 0x620#64) + 0x430#64) .full dkBs ∗
           ptsTo ((rb.sp - 0x620#64) + 0x448#64) .full ct1HdrBs) =
            ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full all496Bs := by
        dsimp only [all496Bs]
        rw [ptsTo_append (bs1 := encBs) (by simp [henc_len, hauth_len, hdk_len, hct1Hdr_len]), henc_len,
            ptsTo_append (bs1 := authBs) (by simp [hauth_len, hdk_len, hct1Hdr_len]), hauth_len,
            ptsTo_append (bs1 := dkBs) (by simp [hdk_len, hct1Hdr_len]), hdk_len]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hstk_496]
      sym_steps 3
      simp only [movw_496]
      have hout8_bnd := add_ofNat_bound (ptr := rb.x0) (n1 := 8) (n2 := 496) (by omega)
      have hpure_mcd2 := memcpy_pure all496Bs (rb.x0 + 8#64) ((rb.sp - 0x620#64) + 0x270#64)
        496#64 496 rfl hall496_len hout8_bnd hsp_270_496_bnd
      sym_call (deps.memcpy_ok .full all496Bs)
      sep_rw [polyDecoder_prepare_drop m.Block ((rb.sp - 0x620#64) + 0x68#64) dec1]
      refine reaches_pure_pull (φ := dec1.pts.length = 16) (by sep_cancel; exact Entails.rfl)
        fun hpts16 => ?_
      sym_steps 4
      simp only [movw_2]
      have hdrop := deps.drop_sorted_set16_ok ((rb.sp - 0x620#64) + 0x68#64) dec1.pts pa2 sa2 hpts16
      sym_call hdrop
      refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa3 => ?_
      rw [sepConj_assoc]; apply Reaches.pure_left; intro hp_after3
      dsimp only [all496Bs]
      rw [ptsTo_append (addr := rb.x0 + 8#64) (bs1 := encBs) (bs2 := authBs ++ (dkBs ++ ct1HdrBs))
            (by simp [henc_len, hauth_len, hdk_len, hct1Hdr_len]), henc_len,
          ptsTo_append (addr := (rb.x0 + 8#64) + 400#64) (bs1 := authBs) (bs2 := dkBs ++ ct1HdrBs)
            (by simp [hauth_len, hdk_len, hct1Hdr_len]), hauth_len,
          ptsTo_append (addr := ((rb.x0 + 8#64) + 400#64) + 48#64) (bs1 := dkBs) (bs2 := ct1HdrBs)
            (by simp [hdk_len, hct1Hdr_len]), hdk_len]
      dsimp only [ct1HdrBs]
      rw [ptsTo_append (addr := (((rb.x0 + 8#64) + 400#64) + 48#64) + 24#64)
            (bs1 := leBytes64 (BitVec.ofNat 64 ct1Cap)) (by simp),
          Carbon.Pure.leBytes64_length,
          ptsTo_append (addr := ((((rb.x0 + 8#64) + 400#64) + 48#64) + 24#64) + 8#64)
            (bs1 := leBytes64 ct1Ptr) (by simp)]
      simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [(ptsTo_48_split_add rb.x1 0x190#64 hauth_len).symm,
        (ptsTo_24_split_add rb.x1 0x1c0#64 hdk_len).symm]
      have hself_all :
          (ptsTo rb.x1 .full encBs ∗ ptsTo (rb.x1 + 0x190#64) .full authBs ∗
           ptsTo (rb.x1 + 0x1c0#64) .full dkBs ∗ ptsToU64 (rb.x1 + 0x1d8#64) .full rb.x2 ∗
           ptsTo (rb.x1 + 0x1e0#64) .full dec0Bs) ⊢ |==> ptsToUninit rb.x1 0x370 := by
        have heq_all :
            (ptsTo rb.x1 .full encBs ∗ ptsTo (rb.x1 + 0x190#64) .full authBs ∗
             ptsTo (rb.x1 + 0x1c0#64) .full dkBs ∗ ptsToU64 (rb.x1 + 0x1d8#64) .full rb.x2 ∗
             ptsTo (rb.x1 + 0x1e0#64) .full dec0Bs) =
              ptsTo rb.x1 .full (encBs ++ (authBs ++ (dkBs ++ (leBytes64 rb.x2 ++ dec0Bs)))) := by
          change (_ ∗ _ ∗ _ ∗ ptsTo (rb.x1 + 0x1d8#64) .full (leBytes64 rb.x2) ∗ _) = _
          rw [ptsTo_append (bs1 := encBs) (by simp [henc_len, hauth_len, hdk_len, hdec0_len]), henc_len,
              ptsTo_append (bs1 := authBs) (by simp [hauth_len, hdk_len, hdec0_len]), hauth_len,
              ptsTo_append (bs1 := dkBs) (by simp [hdk_len, hdec0_len]), hdk_len,
              ptsTo_append (bs1 := leBytes64 rb.x2) (by simp [hdec0_len])]
          simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
        have hlen_all :
            (encBs ++ (authBs ++ (dkBs ++ (leBytes64 rb.x2 ++ dec0Bs)))).length = 0x370 := by
          simp [henc_len, hauth_len, hdk_len, hdec0_len]
        rw [heq_all]
        simpa only [hlen_all] using
          ptsTo_uninit_of_full rb.x1 (encBs ++ (authBs ++ (dkBs ++ (leBytes64 rb.x2 ++ dec0Bs))))
      have hstk496_uninit :
          ptsTo ((rb.sp - 0x620#64) + 0x270#64) .full all496Bs ⊢
            |==> ptsToUninit ((rb.sp - 0x620#64) + 0x270#64) 496 := by
        simpa only [hall496_len] using
          ptsTo_uninit_of_full ((rb.sp - 0x620#64) + 0x270#64) all496Bs
      have hout_tag_u64 : ptsTo rb.x0 .full (leBytes64 2#64) = ptsToU64 rb.x0 .full 2#64 := rfl
      have hout_ep2_u64 :
          ptsTo (rb.x0 + 0x1f8#64) .full (leBytes64 rb.x2) =
            ptsToU64 (rb.x0 + 0x1f8#64) .full rb.x2 := rfl
      sep_rw [hself_all, hstk496_uninit,
        Entails.of_eq hout_tag_u64, Entails.of_eq hout_ep2_u64,
        henc_rec (rb.x0 + 8#64) (add_ofNat_bound (ptr := rb.x0) (n1 := 8) (n2 := 0x190) (by omega)),
        hauth_rec (rb.x0 + 0x198#64) (add_ofNat_bound (ptr := rb.x0) (n1 := 0x198) (n2 := 48) (by omega)),
        hdk_rec (rb.x0 + 0x1c8#64) (add_ofNat_bound (ptr := rb.x0) (n1 := 0x1c8) (n2 := 24) (by omega))]
      have hdone_intro := hdrSent_done_post_intro m.Block rb.x0 sendingEk auth dk ct1 tail368 rb.x2
        ct1Cap ct1Ptr hout_bnd htail368 hct1_le_cap hct1_cap_lt hct1Ptr_nz hct1Ptr_bnd
      sym_steps
      sym_stack_free
      sym_ret
      refine bupd_exists2_intro pa3 sa2 ?_
      refine Entails.trans ?_
        (bupd_mono (sepConj_mono Entails.rfl (sepConj_mono hdone_intro Entails.rfl)))
      sep_frame

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent
