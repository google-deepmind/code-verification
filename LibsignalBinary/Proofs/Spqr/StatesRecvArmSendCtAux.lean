/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom

/-!
# SPQR v1.6.0 `States::recv` `SendCt` Shared Helpers & `noHeaderReceived` Arm (`StatesRecvArmSendCtAux`)

Shared 64-bit word-slice decomposition helpers, `MessageOwn` tag-dispatch projections, inline
`DropVecSlot` deallocation combinators, and the `States.noHeaderReceived` (`tagWord = 7#64`,
`0x05f0`) arm proof for `statesRecvAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn
  ptsTo_append ptsTo_nil ptsToUninit_add
  sepConj_assoc sepConj_comm sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight
)
open Carbon.Pure (leBytes64_word64OfBytesLE)
open Carbon.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Epoch Error Message MessagePayload MlKem PolyDecoder SortedSetPt States V1Recv
  spqrAuthApi spqrPolyApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  Ct1Sent HeaderReceived NoHeaderReceived
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym extMemcpySym vecNoneNicheWord
  AuthenticatorOwn ChunkOwn MessageOwn PolyDecoderOwn SortedSetSliceOwn
  SpqrByteVecOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_authenticatorOwn relocatable_polyDecoderOwn
  relocatable_ptsToU64 relocatable_spqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedCt2SampledOwn StatesOwn UnchunkedCt1SentOwn
  UnchunkedHeaderReceivedOwn UnchunkedNoHeaderReceivedOwn
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  OptEpochSecretOwn StatesRecvResultOwn statesRecvAtom statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf LogFilterOff SpqrRecvCodeCtx SpqrRecvPlacement StatesWf
  cap_ne_niche_words dropGlueSortedSet16Atom noHdrRecvHdrChunkAtom
  relocatable_chunkedCt2SampledOwn resultErrNicheWord statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  NoHdrRecvHdrResOwn SpqrChunkedRecvContracts
  noHdrRecvHdrChunkSpec noHdrRecvHdrChunkSpec_frameX16 noHdrRecvHdrChunkSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  DropVecSlot
  bupd_uninit_join_off bupd_uninit_join_zero bupd_uninit_ptsTo bupd_uninit_u64
  epoch_gt_decide epoch_lt_decide epoch_trichotomy
  extractLsb'_append64_hi extractLsb'_append64_lo leBytes128_append64_simp
  leBytes64_length leBytes64_word64_exact memcpy_pure
  pack_epochOutOfRange_result pack_optEpochSecret_none pack_tagged_statesOwn
  ptsTo_merge_off ptsTo_merge_zero
  reaches_bupd_focus reaches_mat_uninit_focus reaches_open_exists
  reaches_prep_epochOutOfRange_out reaches_pure_focus reaches_reloc_focus
  reaches_split_uninit_focus reaches_to_uninit
  relocatable_spqrErrorOwn relocatable_unchunkedHeaderReceivedOwn
  sp_sub_add_bnd_al8 sp_sub_toNat spqrByteVecOwn_to_dropVecSlot
  statesRecvMaxCalleeSN statesRecvPhysNeed statesRecvSlotsNeed statesRecvStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  checkSubCodeAtom reaches_with_subAtom shiftAtomPl shiftAtomPl_atomAddr_self
  shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  EpilogueStageOwn FrameSavedOwn SavedRegsOwn ValidRecvTagEntry
  epilogueStage_reclaim epilogueStateBytes frameSaved_reclaim
  prologue_dispatch_ok spF_mod16 states_recv_apply_ret
  states_recv_err_epilogue states_recv_ok_epilogue
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  noHdrRecvHdrChunkSpec_frameX16 noHdrRecvHdrChunkSpec_frameX30

/-! ## 1. Shared Code-Context, Budget, `Relocatable`, & `WordsOwn` Combinators -/

@[simp] theorem readSlice_pair64 (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [Carbon.Pure.readSlice]

theorem codeCtx_statesRecv {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
  Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)

theorem codeCtx_statesRecvJt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
  Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)

private theorem le_max_l {a b c : Nat} (h : a ≤ b) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_left b c)

private theorem le_max_r {a b c : Nat} (h : a ≤ c) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem stackNeed_bounds {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m) :
    let sn := statesRecvStackNeed deps contracts
    0x10a0 ≤ sn ∧
    deps.deallocSN ≤ sn - 0x10a0 ∧
    deps.dropSortedSet16SN ≤ sn - 0x10a0 ∧
    contracts.noHdrSN ≤ sn - 0x10a0 ∧
    contracts.ct1AckSN ≤ sn - 0x10a0 := by
  dsimp only [statesRecvStackNeed, statesRecvMaxCalleeSN]
  rw [Nat.add_sub_cancel_left]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · exact le_max_r (le_max_l (Nat.le_refl _))
  · iterate 5 apply le_max_r
    exact le_max_l (Nat.le_refl _)
  · iterate 17 apply le_max_r
    exact le_max_l (Nat.le_refl _)
  · iterate 16 apply le_max_r
    exact le_max_l (Nat.le_refl _)

theorem logFilter_lt3 {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    decide (logVal < 3#64) = true := by
  simp [BitVec.lt_def]; omega

theorem logFilter_le2 {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    decide (logVal ≤ 2#64) = true := by
  simp [BitVec.le_def]; omega

/-- `0x78`-byte (`120` B) prefix of `UnchunkedCt1SentOwn` (`auth`, `hdr`, `es`, `ct1` before `epoch`). -/
@[expose] def Ct1SentVecs78 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (u : Ct1Sent (spqrAuthApi F)) :
    SepProp :=
  AuthenticatorOwn block ptr .full u.auth ∗
  SpqrByteVecOwn block (ptr + 0x30#64) .full u.hdr ∗
  SpqrByteVecOwn block (ptr + 0x48#64) .full u.es ∗
  SpqrByteVecOwn block (ptr + 0x60#64) .full u.ct1

theorem relocatable_ct1SentVecs78 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct1Sent (spqrAuthApi F)) :
    Relocatable 0x78 (fun p => Ct1SentVecs78 block p u) := by
  unfold Ct1SentVecs78
  have h := Relocatable.seq (Relocatable.seq (Relocatable.seq
    (relocatable_authenticatorOwn block u.auth) (relocatable_spqrByteVecOwn block u.hdr))
    (relocatable_spqrByteVecOwn block u.es)) (relocatable_spqrByteVecOwn block u.ct1)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h
  · change (((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.hdr) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.es) ∗
      SpqrByteVecOwn block (p + 0x60#64) .full u.ct1) ⊢ _; sep_perm
  · change _ ⊢ (((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.hdr) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.es) ∗
      SpqrByteVecOwn block (p + 0x60#64) .full u.ct1); sep_perm

theorem relocatable_unchunkedCt1SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct1Sent (spqrAuthApi F)) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentOwn block p .full u) := by
  unfold UnchunkedCt1SentOwn; refine Relocatable.bound_left ?_
  have h := Relocatable.seq (relocatable_ct1SentVecs78 block u) (relocatable_ptsToU64 u.epoch)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h
  · unfold Ct1SentVecs78; sep_perm
  · unfold Ct1SentVecs78; sep_perm

theorem polyDecoderOwn_drop_prep (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      |==> (⌜dec.pts.length = 16 ∧ ptr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗
        SortedSetSliceOwn block ptr .full dec.pts ∗
        ptsToUninit (ptr + 0x180#64) 16) := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hpts, _, hpad⟩
  have htail8 :
      (ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
       ptsTo (ptr + 0x189#64) .full pad) ⊢
      |==> ptsToUninit (ptr + 0x188#64) 8 :=
    bupd_uninit_join_off (o1 := 0x188) (o2 := 0x189) (n1 := 1) (n2 := 7) (n := 8) ptr
      (bupd_uninit_ptsTo _ _ rfl) (bupd_uninit_ptsTo _ _ hpad)
  have htail :
      (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
       (ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (ptr + 0x189#64) .full pad)) ⊢
      |==> ptsToUninit (ptr + 0x180#64) 16 :=
    bupd_uninit_join_off (o1 := 0x180) (o2 := 0x188) (n1 := 8) (n2 := 8) (n := 16) ptr
      (bupd_uninit_u64 _ _) htail8
  have hperm :
      (SortedSetSliceOwn block ptr .full dec.pts ∗
       ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
       ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
       ptsTo (ptr + 0x189#64) .full pad) ⊢
      (SortedSetSliceOwn block ptr .full dec.pts ∗
       (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        (ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
         ptsTo (ptr + 0x189#64) .full pad))) := by sep_perm
  refine Entails.trans hperm
    (Entails.trans (sepConj_mono Entails.rfl htail)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)))
  exact pure_sepConj_intro_left ⟨hpts, hbnd⟩ Entails.rfl

theorem word64OfBytesLE_drop_eq (bs : List (BitVec 8)) (a b : Nat) :
    word64OfBytesLE (bs.drop a) b = word64OfBytesLE bs (a + b) := by
  unfold word64OfBytesLE word32OfBytesLE
  simp [List.getD, List.getElem?_drop, Nat.add_assoc]

theorem word64OfBytesLE_mid {b1 b2 : List (BitVec 8)} {w : BitVec 64} {off : Nat}
    (h1 : b1.length = off) :
    word64OfBytesLE (b1 ++ (leBytes64 w ++ b2)) off = w := by
  have hd : ((b1 ++ (leBytes64 w ++ b2)).drop off) = leBytes64 w ++ b2 := by
    subst h1; exact List.drop_left
  have hw := word64OfBytesLE_drop_eq (b1 ++ (leBytes64 w ++ b2)) off 0
  rw [Nat.add_zero, hd] at hw
  rw [← hw]
  exact word64OfBytesLE_append_leBytes64_zero w b2

theorem word64OfBytesLE_append_left {b1 b2 : List (BitVec 8)} (h1 : 8 ≤ b1.length) :
    word64OfBytesLE (b1 ++ b2) 0 = word64OfBytesLE b1 0 := by
  have htake : (b1 ++ b2).take 8 = b1.take 8 := by
    rw [List.take_append_of_le_length h1]
  have heq1 := leBytes64_word64OfBytesLE (xs := b1 ++ b2) (off := 0) (by simp; omega)
  have heq2 := leBytes64_word64OfBytesLE (xs := b1) (off := 0) (by omega)
  simp only [List.drop_zero] at heq1 heq2
  have hbytes : leBytes64 (word64OfBytesLE (b1 ++ b2) 0) = leBytes64 (word64OfBytesLE b1 0) := by
    rw [heq1, htake, ← heq2]
  have hw := congrArg (fun l => word64OfBytesLE l 0) hbytes
  simpa [Carbon.Pure.word64OfBytesLE_leBytes64] using hw

theorem spqrByteVecOwn_reloc_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full v ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 24 ∧
          word64OfBytesLE bs 0 ≠ vecNoneNicheWord ∧
          word64OfBytesLE bs 0 ≠ resultErrNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ SpqrByteVecOwn block dst .full v)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  unfold SpqrByteVecOwn
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hcap, hnz, hbnd_buf⟩
  let w0 := BitVec.ofNat 64 cap
  let w2 := BitVec.ofNat 64 v.length
  let bs := leBytes64 w0 ++ (leBytes64 bufPtr ++ leBytes64 w2)
  let H : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full v ∗
      (if (.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
       else emp)
  have hniche := cap_ne_niche_words hcap
  have hw0 : word64OfBytesLE bs 0 = w0 :=
    word64OfBytesLE_append_leBytes64_zero w0 _
  have hm1 :
      (ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full w2) =
        ptsTo (ptr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 w2) :=
    ptsTo_merge_off ptr 8 16 (leBytes64 bufPtr) (leBytes64 w2) rfl (by simp)
  have hm0 :
      (ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 w2)) =
        ptsTo ptr .full bs :=
    ptsTo_merge_zero ptr 8 (leBytes64 w0) (leBytes64 bufPtr ++ leBytes64 w2) rfl (by simp)
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨rfl, by rw [hw0]; exact hniche.1, by rw [hw0]; exact hniche.2, ?_⟩ ?_
  · intro dst hdst
    have hd0 :
        ptsTo dst .full bs =
          (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full (leBytes64 bufPtr ++ leBytes64 w2)) :=
      (ptsTo_merge_zero dst 8 (leBytes64 w0) (leBytes64 bufPtr ++ leBytes64 w2) rfl (by simp)).symm
    have hd1 :
        ptsTo (dst + 8#64) .full (leBytes64 bufPtr ++ leBytes64 w2) =
          (ptsToU64 (dst + 8#64) .full bufPtr ∗ ptsToU64 (dst + 16#64) .full w2) :=
      (ptsTo_merge_off dst 8 16 (leBytes64 bufPtr) (leBytes64 w2) rfl (by simp)).symm
    rw [hd0, hd1]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdst, hlen, hcap, hnz, hbnd_buf⟩ (by sep_perm)
  · change (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full w2 ∗ H) ⊢ ptsTo ptr .full bs ∗ H
    rw [← sepConj_assoc (ptsToU64 (ptr + 8#64) .full bufPtr), hm1, ← sepConj_assoc, hm0]
    exact Entails.rfl

/-- Concatenate `n` consecutive 64-bit words of `bs` starting at byte offset `off`. -/
@[expose] def wordsBytes (bs : List (BitVec 8)) (off : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => leBytes64 (word64OfBytesLE bs off) ++ wordsBytes bs (off + 8) n

/-- `n` consecutive `ptsToU64` slots at `base + off, base + (off + 8), ...` reading `bs`. -/
@[expose] def WordsOwn (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : Nat → SepProp
  | 0 => emp
  | 1 => ptsToU64 (base + BitVec.ofNat 64 off) .full (word64OfBytesLE bs off)
  | n + 2 =>
    ptsToU64 (base + BitVec.ofNat 64 off) .full (word64OfBytesLE bs off) ∗
    WordsOwn base bs (off + 8) (n + 1)

theorem wordsBytes_eq_drop (bs : List (BitVec 8)) :
    ∀ (n off : Nat), off + 8 * n = bs.length → wordsBytes bs off n = bs.drop off
  | 0, off, h => by
    have hoff : bs.length ≤ off := by omega
    simp [wordsBytes, List.drop_eq_nil_of_le hoff]
  | n + 1, off, h => by
    unfold wordsBytes
    rw [leBytes64_word64OfBytesLE (by omega),
        wordsBytes_eq_drop bs n (off + 8) (by omega),
        ← List.drop_drop, List.take_append_drop]

theorem wordsBytes_eq_zero {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 * n) :
    wordsBytes bs 0 n = bs := by
  simpa using wordsBytes_eq_drop bs n 0 (by omega)

theorem ptsTo_eq_wordsOwn (base : BitVec 64) (bs : List (BitVec 8)) (h64 : bs.length ≤ 2 ^ 64) :
    ∀ (n off : Nat), 1 ≤ n → off + 8 * n = bs.length →
      ptsTo (base + BitVec.ofNat 64 off) .full (bs.drop off) = WordsOwn base bs off n
  | 1, off, _, h => by
    have hd : bs.drop off = leBytes64 (word64OfBytesLE bs off) := by
      have hlen : (bs.drop off).length = 8 := by simp; omega
      have h1 := leBytes64_word64_exact hlen
      rw [word64OfBytesLE_drop_eq, Nat.add_zero] at h1
      exact h1.symm
    rw [hd]; rfl
  | n + 2, off, _, h => by
    have hd : bs.drop off = leBytes64 (word64OfBytesLE bs off) ++ bs.drop (off + 8) := by
      rw [leBytes64_word64OfBytesLE (by omega), ← List.drop_drop, List.take_append_drop]
    have hlen_rem : (leBytes64 (word64OfBytesLE bs off)).length + (bs.drop (off + 8)).length ≤ 2 ^ 64 := by
      rw [leBytes64_length, List.length_drop]; omega
    have hadd : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs off)).length =
        base + BitVec.ofNat 64 (off + 8) := by
      rw [leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hd, ptsTo_append hlen_rem, hadd, ptsTo_eq_wordsOwn base bs h64 (n + 1) (off + 8) (by omega) (by omega)]
    rfl

theorem ptsTo_eq_wordsOwn_zero (base : BitVec 64) {bs : List (BitVec 8)} (n : Nat)
    (hn : 1 ≤ n := by decide) (hlen : bs.length = 8 * n) (h64 : 8 * n ≤ 2 ^ 64 := by decide) :
    ptsTo base .full bs = WordsOwn base bs 0 n := by
  have h := ptsTo_eq_wordsOwn base bs (by omega) n 0 hn (by omega)
  simpa using h

theorem wordsOwn_bupd_uninit (base : BitVec 64) (bs : List (BitVec 8)) (h64 : bs.length ≤ 2 ^ 64) :
    ∀ (n off : Nat), 1 ≤ n → off + 8 * n = bs.length →
      WordsOwn base bs off n ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) (8 * n)
  | 1, off, _, _ => by
    simpa [WordsOwn] using bupd_uninit_u64 (base + BitVec.ofNat 64 off) (word64OfBytesLE bs off)
  | n + 2, off, _, h => by
    unfold WordsOwn
    refine bupd_uninit_join_off base (bupd_uninit_u64 _ _)
      (wordsOwn_bupd_uninit base bs h64 (n + 1) (off + 8) (by omega) (by omega))
      rfl (by omega) (by omega)

theorem wordsOwn_bupd_uninit_zero (base : BitVec 64) {bs : List (BitVec 8)} (n : Nat)
    (hn : 1 ≤ n := by decide) (hlen : bs.length = 8 * n) (h64 : 8 * n ≤ 2 ^ 64 := by decide) :
    WordsOwn base bs 0 n ⊢ |==> ptsToUninit base (8 * n) := by
  have h := wordsOwn_bupd_uninit base bs (by omega) n 0 hn (by omega)
  simpa using h

theorem take_append_exact {α : Type} {xs ys : List α} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  subst h; exact List.take_left

theorem epilogue_take_456 (r : MachineRegs) (bs : List (BitVec 8)) (tag : BitVec 64)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hbs : bs.length = 456)
    (hx21 : r.x21 = tag)
    (hx15 : r.x15 = word64OfBytesLE bs 0)
    (hw1c8 : w1c8 = word64OfBytesLE bs 8)
    (hx14 : r.x14 = word64OfBytesLE bs 16)
    (hx17 : r.x17 = word64OfBytesLE bs 24)
    (hv9 : r.simd.v9 = word64OfBytesLE bs 40 ++ word64OfBytesLE bs 32)
    (hx16 : r.x16 = word64OfBytesLE bs 48)
    (hv10 : r.simd.v10 = word64OfBytesLE bs 64 ++ word64OfBytesLE bs 56)
    (hw1b8 : w1b8 = word64OfBytesLE bs 72)
    (hv11 : r.simd.v11 = word64OfBytesLE bs 88 ++ word64OfBytesLE bs 80)
    (hx18 : r.x18 = word64OfBytesLE bs 96)
    (hv12 : r.simd.v12 = word64OfBytesLE bs 112 ++ word64OfBytesLE bs 104)
    (hx26 : r.x26 = word64OfBytesLE bs 120)
    (hv13 : r.simd.v13 = word64OfBytesLE bs 136 ++ word64OfBytesLE bs 128)
    (hv14 : r.simd.v14 = word64OfBytesLE bs 152 ++ word64OfBytesLE bs 144)
    (hv15 : r.simd.v15 = word64OfBytesLE bs 168 ++ word64OfBytesLE bs 160)
    (hv8 : r.simd.v8 = word64OfBytesLE bs 184 ++ word64OfBytesLE bs 176)
    (hv20 : r.simd.v20 = word64OfBytesLE bs 200 ++ word64OfBytesLE bs 192)
    (hv21 : r.simd.v21 = word64OfBytesLE bs 216 ++ word64OfBytesLE bs 208)
    (hv22 : r.simd.v22 = word64OfBytesLE bs 232 ++ word64OfBytesLE bs 224)
    (hv23 : r.simd.v23 = word64OfBytesLE bs 248 ++ word64OfBytesLE bs 240)
    (hv26 : r.simd.v26 = word64OfBytesLE bs 264 ++ word64OfBytesLE bs 256)
    (hv16 : r.simd.v16 = word64OfBytesLE bs 280 ++ word64OfBytesLE bs 272)
    (hv27 : r.simd.v27 = word64OfBytesLE bs 296 ++ word64OfBytesLE bs 288)
    (hv17 : r.simd.v17 = word64OfBytesLE bs 312 ++ word64OfBytesLE bs 304)
    (hv28 : r.simd.v28 = word64OfBytesLE bs 328 ++ word64OfBytesLE bs 320)
    (hv18 : r.simd.v18 = word64OfBytesLE bs 344 ++ word64OfBytesLE bs 336)
    (hv29 : r.simd.v29 = word64OfBytesLE bs 360 ++ word64OfBytesLE bs 352)
    (hv19 : r.simd.v19 = word64OfBytesLE bs 376 ++ word64OfBytesLE bs 368)
    (hv30 : r.simd.v30 = word64OfBytesLE bs 392 ++ word64OfBytesLE bs 384)
    (hv2 : r.simd.v2 = word64OfBytesLE bs 408 ++ word64OfBytesLE bs 400)
    (hv31 : r.simd.v31 = word64OfBytesLE bs 424 ++ word64OfBytesLE bs 416)
    (hv3 : r.simd.v3 = word64OfBytesLE bs 440 ++ word64OfBytesLE bs 432)
    (hw1c0 : w1c0 = word64OfBytesLE bs 448) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390).take 464 =
      leBytes64 tag ++ bs := by
  have hsplit :
      epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
        (leBytes64 tag ++ wordsBytes bs 0 57) ++
          (leBytes64 w1b0 ++ ((leBytes64 r.x28 ++ leBytes64 r.x20) ++
            (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))) := by
    unfold epilogueStateBytes
    rw [hx21, hx15, hw1c8, hx14, hx17, hv9, hx16, hv10, hw1b8, hv11, hx18, hv12, hx26,
        hv13, hv14, hv15, hv8, hv20, hv21, hv22, hv23, hv26, hv16, hv27, hv17, hv28, hv18,
        hv29, hv19, hv30, hv2, hv31, hv3, hw1c0]
    simp only [wordsBytes, Nat.reduceAdd, leBytes128_append64_simp, List.append_assoc,
      List.nil_append]
  rw [hsplit, wordsBytes_eq_zero hbs]
  exact take_append_exact (by rw [List.length_append, leBytes64_length, hbs])

theorem epilogue_take_480 (r : MachineRegs) (bs : List (BitVec 8)) (tag : BitVec 64)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hbs : bs.length = 480)
    (hx21 : r.x21 = tag)
    (hx15 : r.x15 = word64OfBytesLE bs 0)
    (hw1c8 : w1c8 = word64OfBytesLE bs 8)
    (hx14 : r.x14 = word64OfBytesLE bs 16)
    (hx17 : r.x17 = word64OfBytesLE bs 24)
    (hv9 : r.simd.v9 = word64OfBytesLE bs 40 ++ word64OfBytesLE bs 32)
    (hx16 : r.x16 = word64OfBytesLE bs 48)
    (hv10 : r.simd.v10 = word64OfBytesLE bs 64 ++ word64OfBytesLE bs 56)
    (hw1b8 : w1b8 = word64OfBytesLE bs 72)
    (hv11 : r.simd.v11 = word64OfBytesLE bs 88 ++ word64OfBytesLE bs 80)
    (hx18 : r.x18 = word64OfBytesLE bs 96)
    (hv12 : r.simd.v12 = word64OfBytesLE bs 112 ++ word64OfBytesLE bs 104)
    (hx26 : r.x26 = word64OfBytesLE bs 120)
    (hv13 : r.simd.v13 = word64OfBytesLE bs 136 ++ word64OfBytesLE bs 128)
    (hv14 : r.simd.v14 = word64OfBytesLE bs 152 ++ word64OfBytesLE bs 144)
    (hv15 : r.simd.v15 = word64OfBytesLE bs 168 ++ word64OfBytesLE bs 160)
    (hv8 : r.simd.v8 = word64OfBytesLE bs 184 ++ word64OfBytesLE bs 176)
    (hv20 : r.simd.v20 = word64OfBytesLE bs 200 ++ word64OfBytesLE bs 192)
    (hv21 : r.simd.v21 = word64OfBytesLE bs 216 ++ word64OfBytesLE bs 208)
    (hv22 : r.simd.v22 = word64OfBytesLE bs 232 ++ word64OfBytesLE bs 224)
    (hv23 : r.simd.v23 = word64OfBytesLE bs 248 ++ word64OfBytesLE bs 240)
    (hv26 : r.simd.v26 = word64OfBytesLE bs 264 ++ word64OfBytesLE bs 256)
    (hv16 : r.simd.v16 = word64OfBytesLE bs 280 ++ word64OfBytesLE bs 272)
    (hv27 : r.simd.v27 = word64OfBytesLE bs 296 ++ word64OfBytesLE bs 288)
    (hv17 : r.simd.v17 = word64OfBytesLE bs 312 ++ word64OfBytesLE bs 304)
    (hv28 : r.simd.v28 = word64OfBytesLE bs 328 ++ word64OfBytesLE bs 320)
    (hv18 : r.simd.v18 = word64OfBytesLE bs 344 ++ word64OfBytesLE bs 336)
    (hv29 : r.simd.v29 = word64OfBytesLE bs 360 ++ word64OfBytesLE bs 352)
    (hv19 : r.simd.v19 = word64OfBytesLE bs 376 ++ word64OfBytesLE bs 368)
    (hv30 : r.simd.v30 = word64OfBytesLE bs 392 ++ word64OfBytesLE bs 384)
    (hv2 : r.simd.v2 = word64OfBytesLE bs 408 ++ word64OfBytesLE bs 400)
    (hv31 : r.simd.v31 = word64OfBytesLE bs 424 ++ word64OfBytesLE bs 416)
    (hv3 : r.simd.v3 = word64OfBytesLE bs 440 ++ word64OfBytesLE bs 432)
    (hw1c0 : w1c0 = word64OfBytesLE bs 448)
    (hw1b0 : w1b0 = word64OfBytesLE bs 456)
    (hx28 : r.x28 = word64OfBytesLE bs 464)
    (hx20 : r.x20 = word64OfBytesLE bs 472) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390).take 488 =
      leBytes64 tag ++ bs := by
  have hsplit :
      epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
        (leBytes64 tag ++ wordsBytes bs 0 60) ++
          (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))) := by
    unfold epilogueStateBytes
    rw [hx21, hx15, hw1c8, hx14, hx17, hv9, hx16, hv10, hw1b8, hv11, hx18, hv12, hx26,
        hv13, hv14, hv15, hv8, hv20, hv21, hv22, hv23, hv26, hv16, hv27, hv17, hv28, hv18,
        hv29, hv19, hv30, hv2, hv31, hv3, hw1c0, hw1b0, hx28, hx20]
    simp only [wordsBytes, Nat.reduceAdd, leBytes128_append64_simp, List.append_assoc,
      List.nil_append]
  rw [hsplit, wordsBytes_eq_zero hbs]
  exact take_append_exact (by rw [List.length_append, leBytes64_length, hbs])

theorem epilogue_take_528 (r : MachineRegs) (bs : List (BitVec 8)) (tag : BitVec 64)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210Tail b390 : List (BitVec 8))
    (hbs : bs.length = 528)
    (hx21 : r.x21 = tag)
    (hx15 : r.x15 = word64OfBytesLE bs 0)
    (hw1c8 : w1c8 = word64OfBytesLE bs 8)
    (hx14 : r.x14 = word64OfBytesLE bs 16)
    (hx17 : r.x17 = word64OfBytesLE bs 24)
    (hv9 : r.simd.v9 = word64OfBytesLE bs 40 ++ word64OfBytesLE bs 32)
    (hx16 : r.x16 = word64OfBytesLE bs 48)
    (hv10 : r.simd.v10 = word64OfBytesLE bs 64 ++ word64OfBytesLE bs 56)
    (hw1b8 : w1b8 = word64OfBytesLE bs 72)
    (hv11 : r.simd.v11 = word64OfBytesLE bs 88 ++ word64OfBytesLE bs 80)
    (hx18 : r.x18 = word64OfBytesLE bs 96)
    (hv12 : r.simd.v12 = word64OfBytesLE bs 112 ++ word64OfBytesLE bs 104)
    (hx26 : r.x26 = word64OfBytesLE bs 120)
    (hv13 : r.simd.v13 = word64OfBytesLE bs 136 ++ word64OfBytesLE bs 128)
    (hv14 : r.simd.v14 = word64OfBytesLE bs 152 ++ word64OfBytesLE bs 144)
    (hv15 : r.simd.v15 = word64OfBytesLE bs 168 ++ word64OfBytesLE bs 160)
    (hv8 : r.simd.v8 = word64OfBytesLE bs 184 ++ word64OfBytesLE bs 176)
    (hv20 : r.simd.v20 = word64OfBytesLE bs 200 ++ word64OfBytesLE bs 192)
    (hv21 : r.simd.v21 = word64OfBytesLE bs 216 ++ word64OfBytesLE bs 208)
    (hv22 : r.simd.v22 = word64OfBytesLE bs 232 ++ word64OfBytesLE bs 224)
    (hv23 : r.simd.v23 = word64OfBytesLE bs 248 ++ word64OfBytesLE bs 240)
    (hv26 : r.simd.v26 = word64OfBytesLE bs 264 ++ word64OfBytesLE bs 256)
    (hv16 : r.simd.v16 = word64OfBytesLE bs 280 ++ word64OfBytesLE bs 272)
    (hv27 : r.simd.v27 = word64OfBytesLE bs 296 ++ word64OfBytesLE bs 288)
    (hv17 : r.simd.v17 = word64OfBytesLE bs 312 ++ word64OfBytesLE bs 304)
    (hv28 : r.simd.v28 = word64OfBytesLE bs 328 ++ word64OfBytesLE bs 320)
    (hv18 : r.simd.v18 = word64OfBytesLE bs 344 ++ word64OfBytesLE bs 336)
    (hv29 : r.simd.v29 = word64OfBytesLE bs 360 ++ word64OfBytesLE bs 352)
    (hv19 : r.simd.v19 = word64OfBytesLE bs 376 ++ word64OfBytesLE bs 368)
    (hv30 : r.simd.v30 = word64OfBytesLE bs 392 ++ word64OfBytesLE bs 384)
    (hv2 : r.simd.v2 = word64OfBytesLE bs 408 ++ word64OfBytesLE bs 400)
    (hv31 : r.simd.v31 = word64OfBytesLE bs 424 ++ word64OfBytesLE bs 416)
    (hv3 : r.simd.v3 = word64OfBytesLE bs 440 ++ word64OfBytesLE bs 432)
    (hw1c0 : w1c0 = word64OfBytesLE bs 448)
    (hw1b0 : w1b0 = word64OfBytesLE bs 456)
    (hx28 : r.x28 = word64OfBytesLE bs 464)
    (hx20 : r.x20 = word64OfBytesLE bs 472)
    (hb390 : b390 = leBytes64 (word64OfBytesLE bs 480) ++ leBytes64 (word64OfBytesLE bs 488))
    (hx2 : r.x2 = word64OfBytesLE bs 496) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200
      ((leBytes64 (word64OfBytesLE bs 504) ++ leBytes64 (word64OfBytesLE bs 512)) ++
        (leBytes64 (word64OfBytesLE bs 520) ++ b210Tail)) b390).take 536 =
      leBytes64 tag ++ bs := by
  have hsplit :
      epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200
        ((leBytes64 (word64OfBytesLE bs 504) ++ leBytes64 (word64OfBytesLE bs 512)) ++
          (leBytes64 (word64OfBytesLE bs 520) ++ b210Tail)) b390 =
        (leBytes64 tag ++ wordsBytes bs 0 66) ++
          (b210Tail ++ (b1e0 ++ leBytes64 w200)) := by
    unfold epilogueStateBytes
    rw [hx21, hx15, hw1c8, hx14, hx17, hv9, hx16, hv10, hw1b8, hv11, hx18, hv12, hx26,
        hv13, hv14, hv15, hv8, hv20, hv21, hv22, hv23, hv26, hv16, hv27, hv17, hv28, hv18,
        hv29, hv19, hv30, hv2, hv31, hv3, hw1c0, hw1b0, hx28, hx20, hb390, hx2]
    simp only [wordsBytes, Nat.reduceAdd, leBytes128_append64_simp, List.append_assoc,
      List.nil_append]
  rw [hsplit, wordsBytes_eq_zero hbs]
  exact take_append_exact (by rw [List.length_append, leBytes64_length, hbs])

/-- Discriminant byte at `msgPtr + 8` for each `MessagePayload` variant. -/
@[expose] def msgTagByte : MessagePayload spqrPolyApi → BitVec 8
  | .none => 0#8
  | .hdr _ => 1#8
  | .ek _ => 2#8
  | .ekCt1Ack _ => 3#8
  | .ct1Ack _ => 4#8
  | .ct1 _ => 5#8
  | .ct2 _ => 6#8

theorem msgTagByte_ne_hdr {p : MessagePayload spqrPolyApi} (h : ∀ c, p ≠ .hdr c) :
    (BitVec.zeroExtend 32 (msgTagByte p) == 1#32) = false := by
  cases p with
  | hdr c => exact False.elim (h c rfl)
  | _ => dsimp only [msgTagByte]; decide

theorem msgTagByte_ne_ek {p : MessagePayload spqrPolyApi}
    (h1 : ∀ c, p ≠ .ek c) (h2 : ∀ c, p ≠ .ekCt1Ack c) :
    (BitVec.zeroExtend 32 (msgTagByte p) &&& 6#32 == 2#32) = false := by
  cases p with
  | ek c => exact False.elim (h1 c rfl)
  | ekCt1Ack c => exact False.elim (h2 c rfl)
  | _ => dsimp only [msgTagByte]; decide

theorem msgTagByte_ek {p : MessagePayload spqrPolyApi} {c : Chunk}
    (h : p = .ek c ∨ p = .ekCt1Ack c) :
    (BitVec.zeroExtend 32 (msgTagByte p) &&& 6#32 == 2#32) = true := by
  rcases h with rfl | rfl <;> (dsimp only [msgTagByte]; decide)

/-- Expose `(epoch, msgTagByte)` of `MessageOwn` together with a reconstruction fact. -/
theorem messageOwn_expose_tag (msgPtr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) :
    MessageOwn msgPtr dq msg ⊢
      ∃ₛ restMsg : SepProp,
        ⌜(ptsToU64 msgPtr dq msg.epoch ∗
          ptsToU8 (msgPtr + 8#64) dq (msgTagByte msg.payload) ∗ restMsg) ⊢
          MessageOwn msgPtr dq msg⌝ ∗
        ptsToU64 msgPtr dq msg.epoch ∗
        ptsToU8 (msgPtr + 8#64) dq (msgTagByte msg.payload) ∗
        restMsg := by
  conv_lhs => unfold MessageOwn
  apply pure_sepConj_elim_left; intro hbnd
  cases hp : msg.payload with
  | none | ct1Ack _ =>
    dsimp only [msgTagByte]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro tail
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _) ⌜_⌝, sepConj_assoc]
    apply pure_sepConj_elim_left; intro htl
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dq tail))
    refine pure_sepConj_intro_left ?_ Entails.rfl
    unfold MessageOwn; rw [hp]; dsimp only [msgTagByte]
    apply pure_sepConj_intro_left hbnd
    refine sepConj_mono Entails.rfl (Entails.trans ?_ (sepExists_intro _ tail))
    exact pure_sepConj_intro_left htl Entails.rfl
  | hdr c | ek c | ekCt1Ack c | ct1 c | ct2 c =>
    dsimp only [msgTagByte]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _) ⌜_⌝, sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dq p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dq c ∗ ptsTo (msgPtr + 0x2c#64) dq p1))
    refine pure_sepConj_intro_left ?_ Entails.rfl
    unfold MessageOwn; rw [hp]; dsimp only [msgTagByte]
    apply pure_sepConj_intro_left hbnd
    refine sepConj_mono Entails.rfl (Entails.trans ?_ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 Entails.rfl

/-- Expose `(epoch, msgTagByte, ChunkOwn (msgPtr + 0x0a))` for `.hdr`, `.ek`, or `.ekCt1Ack`. -/
theorem messageOwn_expose_chunk (msgPtr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi)
    {c : Chunk} (hc : msg.payload = .hdr c ∨ msg.payload = .ek c ∨ msg.payload = .ekCt1Ack c) :
    MessageOwn msgPtr dq msg ⊢
      ∃ₛ restMsg : SepProp,
        ⌜(msgPtr + 0x0a#64).toNat + 34 ≤ 2 ^ 64 ∧
          ((ptsToU64 msgPtr dq msg.epoch ∗
            ptsToU8 (msgPtr + 8#64) dq (msgTagByte msg.payload) ∗
            ChunkOwn (msgPtr + 0x0a#64) dq c ∗ restMsg) ⊢
            MessageOwn msgPtr dq msg)⌝ ∗
        ptsToU64 msgPtr dq msg.epoch ∗
        ptsToU8 (msgPtr + 8#64) dq (msgTagByte msg.payload) ∗
        ChunkOwn (msgPtr + 0x0a#64) dq c ∗
        restMsg := by
  conv_lhs => unfold MessageOwn
  apply pure_sepConj_elim_left; intro hbnd
  have hcbnd : (msgPtr + 0x0a#64).toNat + 34 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x0a) (n2 := 34) (by omega)
  rcases hc with hp | hp | hp
  all_goals
    rw [hp]; dsimp only [msgTagByte]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _) ⌜_⌝, sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dq p0 ∗ ptsTo (msgPtr + 0x2c#64) dq p1))
    refine pure_sepConj_intro_left ⟨hcbnd, ?_⟩ (by sep_perm)
    unfold MessageOwn; rw [hp]; dsimp only [msgTagByte]
    apply pure_sepConj_intro_left hbnd
    refine sepConj_mono Entails.rfl (Entails.trans ?_ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux
