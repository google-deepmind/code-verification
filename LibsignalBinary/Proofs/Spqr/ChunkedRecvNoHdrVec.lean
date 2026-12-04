/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` `Vec<u8>` & Cleanup Helpers (`ChunkedRecvNoHdrVec`)

Proves `vecHdrBytes` / `SpqrByteVecBufOwn` decomposition, word-extraction lemmas, and shared
`0x4ac..0x4dc` deallocation & `SortedSet<Pt>` drop cleanup for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append ptsToUninit_remerge_eq ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_frame_l bupd_frame_r goal_bupd_trans
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (PolyDecoder MlKem)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SortedSetSliceOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement cap_ne_niche_words noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (SimdEq)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (reaches_perm_tail)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

theorem bupd_sep {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  goal_bupd_trans _ (Q1 ∗ P2) _
    (Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2))
    (Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2))

/-! ## 1. `Vec<u8>` Header Bytes, `SpqrByteVecBufOwn`, & Stack Residue Bundle -/

/-- Flat 24-byte Rust `Vec<u8>` header `[cap @ +0x00, ptr @ +0x08, len @ +0x10]`. -/
@[expose] def vecHdrBytes (cap : Nat) (ptr : BitVec 64) (len : Nat) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 len)

theorem vecHdrBytes_length (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    (vecHdrBytes cap ptr len).length = 24 := rfl

/-- Heap backing buffer of a `.full` `SpqrByteVecOwn` separated from its 24-byte stack/struct header. -/
@[expose] def SpqrByteVecBufOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo bufPtr .full bs ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
    block bufPtr cap

/-- Uninitialized stack-slot bundle returned at `0x4dc` by both `Err` and `Ok(Done)`. -/
@[expose] def NoHdrExitStackOwn (sp0 : BitVec 64) : SepProp :=
  ptsToUninit (sp0 + 0x8#64) 8 ∗
  ptsToUninit (sp0 + 0x10#64) 8 ∗
  ptsToUninit (sp0 + 0x20#64) 48 ∗
  ptsToUninit (sp0 + 0x58#64) 0x190 ∗
  ptsToUninit (sp0 + 0x200#64) 0x190 ∗
  ptsToUninit (sp0 + 0x390#64) 0x50

theorem ptsTo_vecHdrBytes (hdrPtr : BitVec 64) (dq : Dfrac)
    (cap : Nat) (bufPtr : BitVec 64) (len : Nat) :
    ptsTo hdrPtr dq (vecHdrBytes cap bufPtr len) =
      (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 len)) := by
  unfold vecHdrBytes ptsToU64
  have h1 : (leBytes64 (BitVec.ofNat 64 cap)).length +
      (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)).length ≤ 2 ^ 64 := by
    rw [List.length_append, leBytes64_len, leBytes64_len, leBytes64_len]; decide
  have h2 : (leBytes64 bufPtr).length + (leBytes64 (BitVec.ofNat 64 len)).length ≤ 2 ^ 64 := by
    rw [leBytes64_len, leBytes64_len]; decide
  rw [List.append_assoc, ptsTo_append h1, ptsTo_append h2]
  change (ptsTo hdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
    (ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
      ptsTo ((hdrPtr + 8#64) + 8#64) dq (leBytes64 (BitVec.ofNat 64 len)))) = _
  simp only [BitVec.add_assoc]
  rfl

theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗
        SpqrByteVecBufOwn block cap bufPtr bs := by
  unfold SpqrByteVecOwn SpqrByteVecBufOwn
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hpure
  rcases hpure with ⟨hbnd, hle, hcap, hnz, hbuf⟩
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hle, hcap, hnz, hbuf⟩)
  rw [ptsTo_vecHdrBytes hdrPtr .full cap bufPtr bs.length]
  simp only [↓reduceIte]
  by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte] <;> sep_perm

theorem spqrByteVecOwn_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hnz : bufPtr ≠ 0#64) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗
      SpqrByteVecBufOwn block cap bufPtr bs) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn SpqrByteVecBufOwn
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hle, hcap, hnz, hbuf⟩)
  rw [ptsTo_vecHdrBytes hdrPtr .full cap bufPtr bs.length]
  simp only [↓reduceIte]
  by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte] <;> sep_perm

/-- Borrow/restore `ptsTo bufPtr .full bs` from `SpqrByteVecBufOwn` uniformly even when `cap = 0`. -/
theorem spqrByteVecBufOwn_split (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    SpqrByteVecBufOwn block cap bufPtr bs =
      (ptsTo bufPtr .full bs ∗
        if cap = 0 then emp
        else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap) := by
  unfold SpqrByteVecBufOwn
  by_cases hc0 : cap = 0
  · subst hc0
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [ptsTo_nil]
  · simp [hc0]

theorem spqrByteVecBufOwn_dealloc_bupd (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hcap_nz : cap ≠ 0) (hle : bs.length ≤ cap) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    SpqrByteVecBufOwn block cap bufPtr bs ⊢ |==> (ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold SpqrByteVecBufOwn
  simp only [hcap_nz, ↓reduceIte]
  let rem := ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
  have hb1 : (ptsTo bufPtr .full bs ∗ rem) ⊢ |==> (ptsToUninit bufPtr bs.length ∗ rem) :=
    Entails.trans (sepConj_mono_left rem (ptsTo_uninit_of_full bufPtr bs)) (bupd_frame_r _ rem)
  have hmerge :
      (ptsToUninit bufPtr bs.length ∗ rem) = (ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
    dsimp only [rem]
    rw [← Carbon.sepConj_assoc,
        ptsToUninit_remerge_eq (outCap := cap) (by omega) rfl (by omega)]
  rw [← hmerge]
  exact hb1

/-- Lift `P ⊢ |==> Q` into the tail of `Reaches` with explicit residual frame `R`. -/
theorem reaches_bupd_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P Q : SepProp} (R : SepProp)
    {post : BitVec 64 → SepProp}
    (hb : P ⊢ |==> Q)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P ∗ R) post := by
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb ∗ Q ∗ R) ?_ hk
  have h1 : (P ∗ R) ⊢ |==> (Q ∗ R) := Entails.trans (sepConj_mono_left R hb) (bupd_frame_r _ R)
  have h2 : (regsOwn rb ∗ P ∗ R) ⊢ |==> (regsOwn rb ∗ Q ∗ R) :=
    Entails.trans (sepConj_mono_right _ h1) (bupd_frame_l _ _)
  exact Entails.trans (sepConj_mono_right _ h2) (bupd_frame_l _ _)

/-- Unpack `∃ₛ x, ⌜φ x⌝ ∗ Q x` left by `sym_call` at the 4th spatial position. -/
theorem reaches_unpack_call_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {sb : SepProp} {φ : α → Prop} {Q : α → SepProp}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (x : α), φ x → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ Q x ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ x, ⌜φ x⌝ ∗ Q x) ∗ R) post := by
  have hpulled :
      (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ x, ⌜φ x⌝ ∗ Q x) ∗ R) ⊢
        ∃ₛ x, ⌜φ x⌝ ∗ (ctx ∗ regsOwn rb ∗ sb ∗ Q x ∗ R) := by
    simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    apply sepExists_elim; intro x
    apply Entails.trans _ (sepExists_intro _ x)
    sep_perm
  exact Reaches.mono_pre hpulled (Reaches.exists_left fun x => Reaches.pure_left (hk x))

/-- Unpack `⌜φ⌝ ∗ Q` left by `sym_call` at the 4th spatial position. -/
theorem reaches_unpack_call_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {sb : SepProp} {φ : Prop} {Q R : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ Q ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ (⌜φ⌝ ∗ Q) ∗ R) post := by
  have hpulled :
      (ctx ∗ regsOwn rb ∗ sb ∗ (⌜φ⌝ ∗ Q) ∗ R) ⊢
        ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ sb ∗ Q ∗ R) := by
    sep_perm
  exact Reaches.mono_pre hpulled (Reaches.pure_left hk)

/-! ## 2. Word-Extraction Lemmas on `vecHdrBytes` & `auth48` -/

theorem readSlice_vecHdr_0 (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 0 8) 0 = BitVec.ofNat 64 cap := by
  unfold vecHdrBytes readSlice
  simp only [List.drop_zero, List.append_assoc]
  rw [List.take_append_of_le_length (by rw [leBytes64_len]),
      List.take_of_length_le (by rw [leBytes64_len]),
      Carbon.word64OfBytesLE_leBytes64]

theorem readSlice_vecHdr_8 (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 8) 0 = ptr := by
  unfold vecHdrBytes readSlice
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by rw [leBytes64_len])]
  have hdrop : (leBytes64 (BitVec.ofNat 64 cap)).drop 8 = [] :=
    List.drop_eq_nil_of_le (by rw [leBytes64_len])
  rw [hdrop, List.nil_append,
      List.take_append_of_le_length (by rw [leBytes64_len]),
      List.take_of_length_le (by rw [leBytes64_len]),
      Carbon.word64OfBytesLE_leBytes64]

theorem readSlice_vecHdr_16 (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 16 8) 0 = BitVec.ofNat 64 len := by
  unfold vecHdrBytes readSlice
  have h16 : (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr).length = 16 := by
    rw [List.length_append, leBytes64_len, leBytes64_len]
  rw [List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_of_length_le (by rw [leBytes64_len]),
      Carbon.word64OfBytesLE_leBytes64]

theorem readSlice_auth48_0 (rCap : Nat) (rPtr : BitVec 64) (rLen : Nat) (mBs : List (BitVec 8)) :
    word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ mBs) 0 8) 0 =
      BitVec.ofNat 64 rCap := by
  unfold vecHdrBytes readSlice
  simp only [List.drop_zero, List.append_assoc]
  rw [List.take_append_of_le_length (by rw [leBytes64_len]),
      List.take_of_length_le (by rw [leBytes64_len]),
      Carbon.word64OfBytesLE_leBytes64]

theorem readSlice_auth48_8 (rCap : Nat) (rPtr : BitVec 64) (rLen : Nat) (mBs : List (BitVec 8)) :
    word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ mBs) 8 8) 0 = rPtr := by
  unfold vecHdrBytes readSlice
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by rw [leBytes64_len]),
      List.drop_eq_nil_of_le (by rw [leBytes64_len]), List.nil_append,
      List.take_append_of_le_length (by rw [leBytes64_len]),
      List.take_of_length_le (by rw [leBytes64_len]),
      Carbon.word64OfBytesLE_leBytes64]

theorem readSlice_auth48_24 (rCap : Nat) (rPtr : BitVec 64) (rLen : Nat)
    (mCap : Nat) (mPtr : BitVec 64) (mLen : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ vecHdrBytes mCap mPtr mLen) 24 8) 0 =
      BitVec.ofNat 64 mCap := by
  unfold readSlice
  rw [List.drop_append_of_le_length (by rw [vecHdrBytes_length]),
      List.drop_eq_nil_of_le (by rw [vecHdrBytes_length]), List.nil_append]
  exact readSlice_vecHdr_0 mCap mPtr mLen

theorem readSlice_auth48_32_pair (rCap : Nat) (rPtr : BitVec 64) (rLen : Nat)
    (mCap : Nat) (mPtr : BitVec 64) (mLen : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ vecHdrBytes mCap mPtr mLen) 32 16) 0 = mPtr ∧
      word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ vecHdrBytes mCap mPtr mLen) 32 16) 8 =
        BitVec.ofNat 64 mLen := by
  have hr :
      readSlice (vecHdrBytes rCap rPtr rLen ++ vecHdrBytes mCap mPtr mLen) 32 16 =
        leBytes64 mPtr ++ leBytes64 (BitVec.ofNat 64 mLen) := by
    unfold readSlice
    have h1 : (vecHdrBytes rCap rPtr rLen ++ leBytes64 (BitVec.ofNat 64 mCap)).length = 32 := by
      rw [List.length_append, vecHdrBytes_length, leBytes64_len]
    have hsplit :
        vecHdrBytes rCap rPtr rLen ++ vecHdrBytes mCap mPtr mLen =
          (vecHdrBytes rCap rPtr rLen ++ leBytes64 (BitVec.ofNat 64 mCap)) ++
            (leBytes64 mPtr ++ leBytes64 (BitVec.ofNat 64 mLen)) := by
      unfold vecHdrBytes; simp only [List.append_assoc]
    rw [hsplit, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_of_length_le (by rw [List.length_append, leBytes64_len, leBytes64_len])]
  rw [hr]
  exact ⟨Carbon.word64OfBytesLE_append_leBytes64_zero _ _,
    (Carbon.word64OfBytesLE_append_leBytes64_eight mPtr _).trans
      (Carbon.word64OfBytesLE_leBytes64 _)⟩

theorem cap_cmn_one_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ vecNoneNicheWord ∧ BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  have hne := (cap_ne_niche_words hcap).1
  refine ⟨hne, fun h0 => hne ?_⟩
  change BitVec.ofNat 64 cap = 0xffffffffffffffff#64
  bv_omega

/-! ## 3. Shared Cleanup `0x4c0..0x4dc`, `0x4b0..0x4dc`, & `0x4ac..0x4dc` -/

private theorem polyDecoder_tail_bupd_uninit (ptr : BitVec 64) (ptsNeeded : Nat) (isComp : Bool)
    {pad7 : List (BitVec 8)} (hp7 : pad7.length = 7) :
    (ptsToUninit ptr 0x180 ∗
      ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToU8 (ptr + 0x188#64) .full (if isComp then 1#8 else 0#8) ∗
      ptsTo (ptr + 0x189#64) .full pad7) ⊢
      |==> ptsToUninit ptr 0x190 := by
  unfold ptsToU64 ptsToU8
  let b16 := leBytes64 (BitVec.ofNat 64 ptsNeeded) ++ ([if isComp then 1#8 else 0#8] ++ pad7)
  have hb16_len : b16.length = 16 := by
    dsimp only [b16]
    rw [List.length_append, List.length_append, leBytes64_len, List.length_singleton, hp7]
  have h1 : (leBytes64 (BitVec.ofNat 64 ptsNeeded)).length +
      ([if isComp then 1#8 else 0#8] ++ pad7).length ≤ 2 ^ 64 := by
    rw [List.length_append, leBytes64_len, List.length_singleton, hp7]; decide
  have h2 : ([if isComp then 1#8 else 0#8]).length + pad7.length ≤ 2 ^ 64 := by
    rw [List.length_singleton, hp7]; decide
  have hmerge16 :
      (ptsTo (ptr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 ptsNeeded)) ∗
        ptsTo (ptr + 0x188#64) .full [if isComp then 1#8 else 0#8] ∗
        ptsTo (ptr + 0x189#64) .full pad7) =
      ptsTo (ptr + 0x180#64) .full b16 := by
    dsimp only [b16]
    rw [ptsTo_append h1, ptsTo_append h2]
    change _ = (ptsTo (ptr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 ptsNeeded)) ∗
      (ptsTo ((ptr + 0x180#64) + 8#64) .full [if isComp then 1#8 else 0#8] ∗
        ptsTo (((ptr + 0x180#64) + 8#64) + 1#64) .full pad7))
    simp only [BitVec.add_assoc]
    rfl
  rw [hmerge16]
  have hb := Entails.trans
    (sepConj_mono_right _ (ptsTo_uninit_of_full (ptr + 0x180#64) b16))
    (bupd_frame_l (ptsToUninit ptr 0x180) _)
  rw [hb16_len, ptsToUninit_remerge_eq (outCap := 0x190) (by decide) rfl (by decide)] at hb
  exact hb

private theorem polyDecoderOwn_unpack_for_drop (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      ∃ₛ pad7 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ dec.pts.length = 16 ∧ pad7.length = 7⌝ ∗
        SortedSetSliceOwn block ptr .full dec.pts ∗
        ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (ptr + 0x189#64) .full pad7 := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; rintro ⟨hbnd, h16, _, hp7⟩
  apply Entails.trans _ (sepExists_intro _ pad7)
  exact pure_intro_left ⟨hbnd, h16, hp7⟩

/-- Shared `0x4c0..0x4dc` cleanup: frees `hdrFull` (`x20 = cap, x21 = ptr`) if `cap ≠ 0`, drops
`dec'.pts` at `sp + 0x58`, and yields `ptsToUninit (sp0 + 0x58#64) 0x190` at `0x4dc`. -/
theorem no_hdr_cleanup_4c0_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sp0 hdrFullPtr : BitVec 64) (hdrFullCap : Nat) (hdrFull : List (BitVec 8))
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hsp_al : sp0.toNat % 16 = 0)
    (hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64)
    (hhdr_le : hdrFull.length ≤ hdrFullCap) (hhdr_cap : hdrFullCap < 2 ^ 63)
    (hhdr_nz : hdrFullPtr ≠ 0#64) (hhdr_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = hdrFullPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          ptsToUninit (sp0 + 0x58#64) 0x190 ∗ m.Heap pa' sa ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4c0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa sa ∗ R)
      post := by
  have hven4d0 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x4d0 = none :=
    hpl.ven_no_hdr 0x4d0 (by decide)
  have hven4d8 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x4d8 = none :=
    hpl.ven_no_hdr 0x4d8 (by decide)
  have hat4d4 :
      ∀ rb1 : MachineRegs, rb1.sp = sp0 → SimdEq rb rb1 →
        Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4d4#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow sp0 stackCap ∗
            PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
            m.Heap pa sa ∗ R)
          post := by
    intro rb1 hsp1 hsimd1
    have hrb1 : rb1 = { rb1 with sp := sp0 } := by cases rb1; dsimp only at hsp1; subst hsp1; rfl
    rw [hrb1]
    have hunp :
        (ctx ∗ regsOwn { rb1 with sp := sp0 } ∗ StackBelow sp0 stackCap ∗
          PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗ m.Heap pa sa ∗ R) ⊢
        ∃ₛ pad7 : List (BitVec 8),
          ⌜(sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 ∧ dec'.pts.length = 16 ∧ pad7.length = 7⌝ ∗
          (ctx ∗ regsOwn { rb1 with sp := sp0 } ∗ StackBelow sp0 stackCap ∗
            SortedSetSliceOwn m.Block (sp0 + 0x58#64) .full dec'.pts ∗
            ptsToU64 ((sp0 + 0x58#64) + 0x180#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
            ptsToU8 ((sp0 + 0x58#64) + 0x188#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
            ptsTo ((sp0 + 0x58#64) + 0x189#64) .full pad7 ∗
            m.Heap pa sa ∗ R) := by
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (polyDecoderOwn_unpack_for_drop m.Block (sp0 + 0x58#64) dec'))))) ?_
      simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
      apply sepExists_elim; intro pad7
      apply Entails.trans _ (sepExists_intro _ pad7)
      sep_perm
    refine Reaches.mono_pre hunp (Reaches.exists_left fun pad7 =>
      Reaches.pure_left fun ⟨_, hpts16, hpad7⟩ => ?_)
    sym_steps
    have hdrop := deps.drop_sorted_set16_ok (sp0 + 0x58#64) dec'.pts pa sa hpts16
    have hpure_drop : sp0 + 0x58#64 = sp0 + 0x58#64 ∧ (sp0 + 0x58#64).toNat + 0x180 ≤ 2 ^ 64 :=
      ⟨rfl, by omega⟩
    sym_call hdrop
    let hc_drop := hcs
    refine reaches_unpack_call_exists fun pa' hpa' => ?_
    apply reaches_perm_tail
    · refine reaches_bupd_tail
        (StackBelow sp0 stackCap ∗ m.Heap pa' sa ∗ R)
        (polyDecoder_tail_bupd_uninit (sp0 + 0x58#64) dec'.ptsNeeded dec'.isComplete hpad7) ?_
      apply reaches_perm_tail
      · apply hcont _ pa'
        · rfl
        · exact (hsimd1.step_cs hc_drop).trans_rfl
        · exact hpa'
      · sep_perm
    · sep_perm
  by_cases hc0 : hdrFullCap = 0
  · subst hc0
    have hx20_0 : rb.x20 = 0#64 := by simpa using hx20
    sym_branch hbr
    · unfold SpqrByteVecBufOwn
      simp only [↓reduceIte]
      apply reaches_perm_tail
      · apply hat4d4 _
        · exact hsp
        · exact (SimdEq.refl rb).trans_rfl
      · sep_perm
    · exfalso; rw [hx20_0] at hbr; simp at hbr
  · have hx20_nz : rb.x20 ≠ 0#64 := by
      rw [hx20]; intro hz
      have hto := congrArg BitVec.toNat hz
      rw [toNat_ofNat_lt (by omega)] at hto
      change hdrFullCap = 0 at hto; omega
    sym_branch hbr
    · exfalso; exact hx20_nz (beq_iff_eq.mp hbr)
    · apply reaches_perm_tail
      · refine reaches_bupd_tail
          (StackBelow sp0 stackCap ∗ PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
            m.Heap pa sa ∗ R)
          (spqrByteVecBufOwn_dealloc_bupd m.Block hc0 hhdr_le hhdr_bnd) ?_
        have hrb_sp : rb = { rb with sp := sp0 } := by cases rb; dsimp only at hsp; subst hsp; rfl
        rw [hrb_sp]
        sym_steps
        have hdealloc := deps.dealloc_no_refund_ok hdrFullPtr hdrFullCap pa sa
        have hpure_free : rb.x21 = hdrFullPtr ∧ hdrFullPtr ≠ 0#64 := ⟨hx21, hhdr_nz⟩
        sym_call hdealloc
        let hc_free := hcs
        apply reaches_perm_tail
        · apply hat4d4 _
          · rfl
          · exact ((SimdEq.refl rb).step_cs hc_free).trans_rfl
        · sep_perm
      · sep_perm

/-- Shared `0x4b0..0x4dc` cleanup when `mac.length ≠ 0`: frees `mac` (`x23 = macPtr`), then runs
`no_hdr_cleanup_4c0_reaches`. -/
theorem no_hdr_cleanup_4b0_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sp0 macPtr hdrFullPtr : BitVec 64) (mac hdrFull : List (BitVec 8)) (hdrFullCap : Nat)
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hsp_al : sp0.toNat % 16 = 0)
    (hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64)
    (hmac_nz : macPtr ≠ 0#64)
    (hhdr_le : hdrFull.length ≤ hdrFullCap) (hhdr_cap : hdrFullCap < 2 ^ 63)
    (hhdr_nz : hdrFullPtr ≠ 0#64) (hhdr_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx23 : rb.x23 = macPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = hdrFullPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          ptsToUninit (sp0 + 0x58#64) 0x190 ∗ m.Heap pa' sa ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        ptsTo macPtr .full mac ∗ m.Block macPtr mac.length ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa sa ∗ R)
      post := by
  have hven4bc : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x4bc = none :=
    hpl.ven_no_hdr 0x4bc (by decide)
  apply reaches_perm_tail
  · refine reaches_bupd_tail
      (StackBelow sp0 stackCap ∗ m.Block macPtr mac.length ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗ m.Heap pa sa ∗ R)
      (ptsTo_uninit_of_full macPtr mac) ?_
    have hrb_sp : rb = { rb with sp := sp0 } := by cases rb; dsimp only at hsp; subst hsp; rfl
    rw [hrb_sp]
    sym_steps
    have hdealloc := deps.dealloc_no_refund_ok macPtr mac.length pa sa
    have hpure_free : rb.x23 = macPtr ∧ macPtr ≠ 0#64 := ⟨hx23, hmac_nz⟩
    sym_call hdealloc
    let hc_free := hcs
    apply reaches_perm_tail
    · apply no_hdr_cleanup_4c0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull
        dec' pa sa stackCap hsp_al hdec_bnd hhdr_le hhdr_cap hhdr_nz hhdr_bnd
        hsn_dealloc hsn_drop R
      · rfl
      · exact hx20
      · exact hx21
      · intro rb' pa' hsp' hsimd' hpa'
        exact hcont rb' pa' hsp' (((SimdEq.refl rb).step_cs hc_free).step_simd hsimd') hpa'
    · sep_perm
  · sep_perm

/-- Combined `0x4ac: cbz x22, 0x4c0` dispatch over `mac.length = 0` vs `≠ 0`. -/
theorem no_hdr_cleanup_4ac_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sp0 macPtr hdrFullPtr : BitVec 64) (mac hdrFull : List (BitVec 8)) (hdrFullCap : Nat)
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hsp_al : sp0.toNat % 16 = 0)
    (hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64)
    (hmac_le : mac.length ≤ 32) (hmac_nz : macPtr ≠ 0#64)
    (hhdr_le : hdrFull.length ≤ hdrFullCap) (hhdr_cap : hdrFullCap < 2 ^ 63)
    (hhdr_nz : hdrFullPtr ≠ 0#64) (hhdr_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx22 : rb.x22 = BitVec.ofNat 64 mac.length) (hx23 : rb.x23 = macPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = hdrFullPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          ptsToUninit (sp0 + 0x58#64) 0x190 ∗ m.Heap pa' sa ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa sa ∗ R)
      post := by
  by_cases hm0 : mac.length = 0
  · have hx22_0 : rb.x22 = 0#64 := by simp [hx22, hm0]
    simp only [hm0, ↓reduceIte]
    sym_branch hbr
    · apply reaches_perm_tail
      · apply no_hdr_cleanup_4c0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull
          dec' pa sa stackCap hsp_al hdec_bnd hhdr_le hhdr_cap hhdr_nz hhdr_bnd
          hsn_dealloc hsn_drop R
        · exact hsp
        · exact hx20
        · exact hx21
        · intro rb' pa' hsp' hsimd' hpa'
          exact hcont rb' pa' hsp' ((SimdEq.refl rb).step_simd hsimd') hpa'
      · sep_perm
    · exfalso; rw [hx22_0] at hbr; simp at hbr
  · have hx22_nz : rb.x22 ≠ 0#64 := by
      rw [hx22]; intro hz
      have hto := congrArg BitVec.toNat hz
      rw [toNat_ofNat_lt (by omega)] at hto
      change mac.length = 0 at hto; omega
    simp only [hm0, ↓reduceIte]
    sym_branch hbr
    · exfalso; exact hx22_nz (beq_iff_eq.mp hbr)
    · apply reaches_perm_tail
      · apply no_hdr_cleanup_4b0_reaches hpl hcode deps sp0 macPtr hdrFullPtr mac hdrFull hdrFullCap
          dec' pa sa stackCap hsp_al hdec_bnd hmac_nz hhdr_le hhdr_cap hhdr_nz hhdr_bnd
          hsn_dealloc hsn_drop R
        · exact hsp
        · exact hx23
        · exact hx20
        · exact hx21
        · intro rb' pa' hsp' hsimd' hpa'
          exact hcont rb' pa' hsp' ((SimdEq.refl rb).step_simd hsimd') hpa'
      · sep_perm

theorem stack5_bupd_exit (sp0 : BitVec 64)
    {b8 b10 b20 b390 : List (BitVec 8)}
    (h8 : b8.length = 8) (h10 : b10.length = 8) (h20 : b20.length = 48) (h390 : b390.length = 0x50) :
    (ptsTo (sp0 + 0x8#64) .full b8 ∗
      ptsTo (sp0 + 0x10#64) .full b10 ∗
      ptsTo (sp0 + 0x20#64) .full b20 ∗
      ptsToUninit (sp0 + 0x58#64) 0x190 ∗
      ptsToUninit (sp0 + 0x200#64) 0x190 ∗
      ptsTo (sp0 + 0x390#64) .full b390) ⊢
      |==> NoHdrExitStackOwn sp0 := by
  unfold NoHdrExitStackOwn
  have u8 : ptsTo (sp0 + 0x8#64) .full b8 ⊢ |==> ptsToUninit (sp0 + 0x8#64) 8 := by
    rw [← h8]; exact ptsTo_uninit_of_full _ _
  have u10 : ptsTo (sp0 + 0x10#64) .full b10 ⊢ |==> ptsToUninit (sp0 + 0x10#64) 8 := by
    rw [← h10]; exact ptsTo_uninit_of_full _ _
  have u20 : ptsTo (sp0 + 0x20#64) .full b20 ⊢ |==> ptsToUninit (sp0 + 0x20#64) 48 := by
    rw [← h20]; exact ptsTo_uninit_of_full _ _
  have u390 : ptsTo (sp0 + 0x390#64) .full b390 ⊢ |==> ptsToUninit (sp0 + 0x390#64) 0x50 := by
    rw [← h390]; exact ptsTo_uninit_of_full _ _
  exact bupd_sep u8 (bupd_sep u10 (bupd_sep u20
    (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _) u390))))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec
