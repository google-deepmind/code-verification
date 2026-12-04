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
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import

/-!
# Separation-Logic Relocation & Deallocation Helpers (`Cli.SpqrSendEncryptLayout`)

Proves byte-level relocation, materialization, and deallocation lemmas for `SpqrErrorOwn`,
`OptVecU8Own`, `SignalMessageOwn`, `SignalMessageResultOwn`, and `SampleNttStuckPost` used by
`otrEncryptCoinsAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_r
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right
  sepOr_elim sepOr_intro_left sepOr_intro_right sepOr_sepConj_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (Error)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord SpeMatchesModel
  RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt
  SignalProtocolErrorValOwn SignalProtocolErrorOwn
  SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrErrorOwn SpqrErrorBytesMatch)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SampleNttStuckPost sampleNttStuckPost_absorb)

private theorem pull_pure_2 (A B : SepProp) (φ : Prop) (C : SepProp) :
    (A ∗ B ∗ ⌜φ⌝ ∗ C) = (⌜φ⌝ ∗ A ∗ B ∗ C) := by sep_perm

private theorem pull_pure_end2 (A B : SepProp) (φ : Prop) :
    (A ∗ B ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A ∗ B) := by sep_perm

private theorem pull_pure_end1 (A : SepProp) (φ : Prop) :
    (A ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A) := by sep_perm

/-! ## 1. Deallocation & Uninit Materialization Helpers -/

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dealloc_block_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rt : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rt.rust_dealloc_block_ok m ptr req pa sa hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem reaches_materialize_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.materialize_uninit addr len hk)

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat)
    (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs))
      (bupd_frame_r _ R))) hk

theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_)
  refine reaches_merge_uninit bufPtr bs.length (cap - bs.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rwa [show bs.length + (cap - bs.length) = cap by omega]

/-! ## 2. `SpqrErrorOwn`, `OptVecU8Own`, & `Vec<u8>` Relocation Helpers -/

/-- Address-independent backing of `SpqrErrorOwn` for `24`-byte stack copies. -/
@[expose] def SpqrErrorRest (err : Error) (bs : List (BitVec 8)) : SepProp :=
  ⌜SpqrErrorBytesMatch bs err⌝ ∗
  match err with
  | .invalidParams msg =>
    ∃ₛ sPtr : BitVec 64,
      let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
      ⌜bs.extract 8 16 = leBytes64 sPtr ∧
        bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr .discarded msgBytes
  | _ => emp

theorem spqrErrorOwn_to_chunks (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢
      ∃ₛ c0 : List (BitVec 8), ∃ₛ c1 : List (BitVec 8),
        ⌜c0.length = 16 ∧ c1.length = 8⌝ ∗
        ptsTo ptr .full c0 ∗
        ptsTo (ptr + 16#64) .full c1 ∗
        SpqrErrorRest err (c0 ++ c1) := by
  unfold SpqrErrorOwn SpqrErrorRest
  apply sepExists_elim; intro bs
  apply pure_sepConj_elim_left; intro ⟨_, hmatch⟩
  have h24 : bs.length = 24 := hmatch.1
  have hsplit : ptsTo ptr .full bs =
      (ptsTo ptr .full (bs.take 16) ∗ ptsTo (ptr + 16#64) .full (bs.drop 16)) := by
    conv_lhs => rw [← List.take_append_drop 16 bs]
    have h := ptsTo_append (addr := ptr) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16)
      (by simp [h24])
    rwa [show (bs.take 16).length = 16 by simp [h24]] at h
  refine Entails.trans ?_ (sepExists_intro _ (bs.take 16))
  refine Entails.trans ?_ (sepExists_intro _ (bs.drop 16))
  rw [List.take_append_drop 16 bs, hsplit]
  cases err <;> (dsimp only; sep_cancel; exact ⟨by simp [h24], by simp [h24]⟩)

theorem spqrErrorOwn_of_chunks (dst : BitVec 64) (err : Error) (c0 c1 : List (BitVec 8))
    (hdst : dst.toNat + 0x18 ≤ 2 ^ 64) (hc0 : c0.length = 16) (hc1 : c1.length = 8) :
    (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗ SpqrErrorRest err (c0 ++ c1)) ⊢
      SpqrErrorOwn dst .full err := by
  unfold SpqrErrorOwn SpqrErrorRest
  refine Entails.trans ?_ (sepExists_intro _ (c0 ++ c1))
  have hmerge : (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1) =
      ptsTo dst .full (c0 ++ c1) := by
    have h := ptsTo_append (addr := dst) (dq := .full) (bs1 := c0) (bs2 := c1)
      (by rw [hc0, hc1]; decide)
    rw [hc0] at h; exact h.symm
  sep_rw [hmerge]
  cases err <;> (dsimp only; sep_cancel)

theorem spqrErrorOwn_to_raw24 (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢
      ∃ₛ bs : List (BitVec 8), ⌜bs.length = 24⌝ ∗ ptsTo ptr .full bs := by
  unfold SpqrErrorOwn
  apply sepExists_elim; intro bs
  apply pure_sepConj_elim_left; intro ⟨_, hmatch⟩
  refine Entails.trans ?_ (sepExists_intro _ bs)
  cases err with
  | invalidParams msg =>
    dsimp only
    rw [sepExists_sepConj_right]
    apply sepExists_elim; intro sPtr
    sep_cancel
    exact hmatch.1
  | _ =>
    dsimp only
    sep_cancel
    exact hmatch.1

/-- Address-independent backing of `OptVecU8Own` for `24`-byte stack moves (`u64 + 16B`). -/
@[expose] def OptVecU8Rest (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) (w0 : BitVec 64) (bs16 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord ∧ bs16.length = 16⌝
  | some bs =>
    ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜w0 = BitVec.ofNat 64 cap ∧
        bs16 = leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length) ∧
        bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block bufPtr cap)

theorem optVecU8Own_to_u64_q0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecU8Own block ptr .full opt ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ bs16 : List (BitVec 8),
        ⌜bs16.length = 16⌝ ∗
        ptsToU64 ptr .full w0 ∗
        ptsTo (ptr + 8#64) .full bs16 ∗
        OptVecU8Rest block opt w0 bs16 := by
  cases opt with
  | none =>
    unfold OptVecU8Own OptVecU8Rest
    dsimp only
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; intro ⟨_, hlen⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    sep_cancel
  | some bs =>
    unfold OptVecU8Own RustVecU8Own OptVecU8Rest
    simp only [↓reduceIte]
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    apply pure_sepConj_elim_left; intro ⟨_, hle, hlt, hne, hbnd⟩
    let bs16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)
    have h16 : (ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length)) =
        ptsTo (ptr + 8#64) .full bs16 := by
      have h := ptsTo_append (addr := ptr + 8#64) (dq := .full)
        (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp)
      rw [show (leBytes64 bufPtr).length = 8 by simp,
        show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega] at h
      exact h.symm
    sep_rw [h16]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ bs16)
    simp only [sepExists_sepConj_right]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    sep_cancel
    · simp [bs16]
    · exact ⟨rfl, rfl, hle, hlt, hne, hbnd⟩

theorem optVecU8Own_of_u64_q0 (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option (List (BitVec 8))) (w0 : BitVec 64) (bs16 : List (BitVec 8))
    (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs16 ∗ OptVecU8Rest block opt w0 bs16) ⊢
      OptVecU8Own block dst .full opt := by
  cases opt with
  | none =>
    unfold OptVecU8Own OptVecU8Rest
    dsimp only
    rw [pull_pure_end2]
    apply pure_sepConj_elim_left; rintro ⟨rfl, hlen⟩
    refine Entails.trans ?_ (sepExists_intro _ bs16)
    exact pure_sepConj_intro_left ⟨hdst, hlen⟩ Entails.rfl
  | some bs =>
    unfold OptVecU8Own RustVecU8Own OptVecU8Rest
    simp only [↓reduceIte, sepExists_sepConj_right]
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    rw [pull_pure_2]
    apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hle, hlt, hne, hbnd⟩
    have hsplit : ptsTo (dst + 8#64) .full
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) =
        (ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
      have h := ptsTo_append (addr := dst + 8#64) (dq := .full)
        (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp)
      rwa [show (leBytes64 bufPtr).length = 8 by simp,
        show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at h
    sep_rw [hsplit]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    sep_cancel

/-- Unconditional `ptsTo bufPtr .full bs` view on a `Vec<u8>` backing (handling `cap = 0` via `bs = []`). -/
@[expose] def VecU8TailOwn (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap len : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

theorem vecU8_backing_split_read (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
       block bufPtr cap) ⊢
      ptsTo bufPtr .full bs ∗ VecU8TailOwn block bufPtr cap bs.length := by
  unfold VecU8TailOwn
  by_cases hc : cap = 0
  · have hbs : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hc; subst hbs; simp; exact Entails.rfl
  · simp [hc]; sep_perm

/-! ## 3. `SignalMessageOwn` 120-Byte Relocation & Error Envelope Packing -/

/-- Address-independent backing of `OptBoxSliceOwn` (`16` B header `c5`). -/
@[expose] def OptBoxSliceBacking (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) (c5 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ∃ₛ tail8 : List (BitVec 8), ⌜tail8.length = 8 ∧ c5 = leBytes64 0#64 ++ tail8⌝
  | some ab =>
    ∃ₛ aPtr : BitVec 64,
      ⌜ab.length < 2 ^ 63 ∧ aPtr ≠ 0#64 ∧ aPtr.toNat + ab.length ≤ 2 ^ 64 ∧
        c5 = leBytes64 aPtr ++ leBytes64 (BitVec.ofNat 64 ab.length)⌝ ∗
      (if ab.length = 0 then emp else ptsTo aPtr .full ab ∗ block aPtr ab.length)

/-- Address-independent heap backings for a `120`-byte `SignalMessageOwn` split into `w0` (`8` B)
and seven `16`-byte chunks `c0..c6` (`112` B). -/
@[expose] def SignalMessageBackings (block : BitVec 64 → Nat → SepProp)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (smCap : Nat) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)) : SepProp :=
  ∃ₛ pqPtr ctPtr serPtr : BitVec 64, ∃ₛ pad7 : List (BitVec 8),
    ⌜pad7.length = 7 ∧
      sm.pqRatchet.length ≤ smCap ∧ smCap < 2 ^ 63 ∧
      pqPtr ≠ 0#64 ∧ pqPtr.toNat + smCap ≤ 2 ^ 64 ∧
      c0 = leBytes64 pqPtr ++ leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length) ∧
      sm.ciphertext.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧
      ctPtr.toNat + sm.ciphertext.length ≤ 2 ^ 64 ∧
      c1 = leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ∧
      sm.serialized.length < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧
      serPtr.toNat + sm.serialized.length ≤ 2 ^ 64 ∧
      c2 = leBytes64 serPtr ++ leBytes64 (BitVec.ofNat 64 sm.serialized.length) ∧
      c3 ++ c4 = sm.senderRatchetKey.bytes.toList ∧
      c6 = leBytes32 sm.counter ++ leBytes32 sm.previousCounter ++ [sm.messageVersion] ++ pad7⌝ ∗
    (if smCap = 0 then emp
     else ptsTo pqPtr .full sm.pqRatchet ∗
       ptsToUninit (pqPtr + BitVec.ofNat 64 sm.pqRatchet.length) (smCap - sm.pqRatchet.length) ∗
       block pqPtr smCap) ∗
    (if sm.ciphertext.length = 0 then emp
     else ptsTo ctPtr .full sm.ciphertext ∗ block ctPtr sm.ciphertext.length) ∗
    (if sm.serialized.length = 0 then emp
     else ptsTo serPtr .full sm.serialized ∗ block serPtr sm.serialized.length) ∗
    OptBoxSliceBacking block addrs c5

private theorem optBoxSlice_to_chunk16 (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptBoxSliceOwn block p .full opt ⊢
      ∃ₛ c5 : List (BitVec 8),
        ⌜c5.length = 16⌝ ∗
        ptsTo p .full c5 ∗
        OptBoxSliceBacking block opt c5 := by
  cases opt with
  | none =>
    unfold OptBoxSliceOwn OptBoxSliceBacking
    dsimp only
    apply sepExists_elim; intro tail8
    apply pure_sepConj_elim_left; intro ⟨_, ht8⟩
    let c5 := leBytes64 0#64 ++ tail8
    have h16 : (ptsToU64 p .full 0#64 ∗ ptsTo (p + 8#64) .full tail8) = ptsTo p .full c5 := by
      have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := tail8)
        (by simp [ht8])
      rw [show (leBytes64 0#64).length = 8 by simp] at h
      exact h.symm
    rw [h16]
    refine Entails.trans ?_ (sepExists_intro _ c5)
    simp only [sepExists_sepConj_right]
    refine Entails.trans ?_ (sepExists_intro _ tail8)
    sep_cancel; simp [c5, ht8]
  | some ab =>
    unfold OptBoxSliceOwn RustBoxSliceOwn OptBoxSliceBacking
    simp only [↓reduceIte]
    apply sepExists_elim; intro aPtr
    apply pure_sepConj_elim_left; intro ⟨_, hlt, hne, hbnd⟩
    let c5 := leBytes64 aPtr ++ leBytes64 (BitVec.ofNat 64 ab.length)
    have h16 : (ptsToU64 p .full aPtr ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 ab.length)) =
        ptsTo p .full c5 := by
      have h := ptsTo_append (addr := p) (dq := .full)
        (bs1 := leBytes64 aPtr) (bs2 := leBytes64 (BitVec.ofNat 64 ab.length)) (by simp)
      rw [show (leBytes64 aPtr).length = 8 by simp] at h
      exact h.symm
    sep_rw [h16]
    refine Entails.trans ?_ (sepExists_intro _ c5)
    simp only [sepExists_sepConj_right]
    refine Entails.trans ?_ (sepExists_intro _ aPtr)
    sep_cancel; simp [c5]

private theorem optBoxSlice_of_chunk16 (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (opt : Option (List (BitVec 8))) (c5 : List (BitVec 8))
    (hp : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsTo p .full c5 ∗ OptBoxSliceBacking block opt c5) ⊢
      OptBoxSliceOwn block p .full opt := by
  cases opt with
  | none =>
    unfold OptBoxSliceOwn OptBoxSliceBacking
    dsimp only
    rw [sepExists_sepConj_right]
    apply sepExists_elim; intro tail8
    rw [pull_pure_end1]
    apply pure_sepConj_elim_left; rintro ⟨ht8, rfl⟩
    have h16 : ptsTo p .full (leBytes64 0#64 ++ tail8) =
        (ptsToU64 p .full 0#64 ∗ ptsTo (p + 8#64) .full tail8) := by
      have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := tail8)
        (by simp [ht8])
      rwa [show (leBytes64 0#64).length = 8 by simp] at h
    rw [h16]
    refine Entails.trans ?_ (sepExists_intro _ tail8)
    exact pure_sepConj_intro_left ⟨hp, ht8⟩ Entails.rfl
  | some ab =>
    unfold OptBoxSliceOwn RustBoxSliceOwn OptBoxSliceBacking
    simp only [↓reduceIte, sepExists_sepConj_right]
    apply sepExists_elim; intro aPtr
    rw [← Carbon.sepConj_assoc, pull_pure_end1, Carbon.sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨hlt, hne, hbnd, rfl⟩
    have h16 : ptsTo p .full (leBytes64 aPtr ++ leBytes64 (BitVec.ofNat 64 ab.length)) =
        (ptsToU64 p .full aPtr ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 ab.length)) := by
      have h := ptsTo_append (addr := p) (dq := .full)
        (bs1 := leBytes64 aPtr) (bs2 := leBytes64 (BitVec.ofNat 64 ab.length)) (by simp)
      rwa [show (leBytes64 aPtr).length = 8 by simp] at h
    sep_rw [h16]
    refine Entails.trans ?_ (sepExists_intro _ aPtr)
    sep_cancel

theorem signalMessageOwn_to_chunks (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block src .full sm addrs ⊢
      ∃ₛ smCap : Nat, ∃ₛ c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8),
        ⌜smCap < 2 ^ 63 ∧
          c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧
          c4.length = 16 ∧ c5.length = 16 ∧ c6.length = 16⌝ ∗
        ptsToU64 src .full (BitVec.ofNat 64 smCap) ∗
        ptsTo (src + 0x08#64) .full c0 ∗
        ptsTo (src + 0x18#64) .full c1 ∗
        ptsTo (src + 0x28#64) .full c2 ∗
        ptsTo (src + 0x38#64) .full c3 ∗
        ptsTo (src + 0x48#64) .full c4 ∗
        ptsTo (src + 0x58#64) .full c5 ∗
        ptsTo (src + 0x68#64) .full c6 ∗
        SignalMessageBackings block sm addrs smCap c0 c1 c2 c3 c4 c5 c6 := by
  unfold SignalMessageOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; intro ⟨_, hpad7⟩
  sep_rw [optBoxSlice_to_chunk16 block (src + 0x58#64) addrs]
  unfold RustVecU8Own RustBoxSliceOwn PublicKeyAt
  simp only [↓reduceIte, sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro (serPtr : BitVec 64)
  apply sepExists_elim; intro (ctPtr : BitVec 64)
  apply sepExists_elim; intro (smCap : Nat)
  apply sepExists_elim; intro (pqPtr : BitVec 64)
  apply sepExists_elim; intro (c5 : List (BitVec 8))
  let c0 := leBytes64 pqPtr ++ leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length)
  let c1 := leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)
  let c2 := leBytes64 serPtr ++ leBytes64 (BitVec.ofNat 64 sm.serialized.length)
  let srkBs := sm.senderRatchetKey.bytes.toList
  have hsrk32 : srkBs.length = 32 := sm.senderRatchetKey.bytes.2
  let c3 := srkBs.take 16
  let c4 := srkBs.drop 16
  let c6 := leBytes32 sm.counter ++ leBytes32 sm.previousCounter ++ [sm.messageVersion] ++ pad7
  have hc0_eq : (ptsToU64 (src + 8#64) .full pqPtr ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length)) =
      ptsTo (src + 0x08#64) .full c0 := by
    have h := ptsTo_append (addr := src + 8#64) (dq := .full)
      (bs1 := leBytes64 pqPtr) (bs2 := leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length)) (by simp)
    rw [show (leBytes64 pqPtr).length = 8 by simp,
      show (src + 8#64) + 8#64 = src + 16#64 by bv_omega] at h
    exact h.symm
  have hc1_eq : (ptsToU64 (src + 0x18#64) .full ctPtr ∗
      ptsToU64 ((src + 0x18#64) + 8#64) .full (BitVec.ofNat 64 sm.ciphertext.length)) =
      ptsTo (src + 0x18#64) .full c1 := by
    have h := ptsTo_append (addr := src + 0x18#64) (dq := .full)
      (bs1 := leBytes64 ctPtr) (bs2 := leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) (by simp)
    rw [show (leBytes64 ctPtr).length = 8 by simp] at h
    exact h.symm
  have hc2_eq : (ptsToU64 (src + 0x28#64) .full serPtr ∗
      ptsToU64 ((src + 0x28#64) + 8#64) .full (BitVec.ofNat 64 sm.serialized.length)) =
      ptsTo (src + 0x28#64) .full c2 := by
    have h := ptsTo_append (addr := src + 0x28#64) (dq := .full)
      (bs1 := leBytes64 serPtr) (bs2 := leBytes64 (BitVec.ofNat 64 sm.serialized.length)) (by simp)
    rw [show (leBytes64 serPtr).length = 8 by simp] at h
    exact h.symm
  have hsrk_eq : ptsTo (src + 0x38#64) .full srkBs =
      (ptsTo (src + 0x38#64) .full c3 ∗ ptsTo (src + 0x48#64) .full c4) := by
    conv_lhs => rw [← List.take_append_drop 16 srkBs]
    have h := ptsTo_append (addr := src + 0x38#64) (dq := .full) (bs1 := c3) (bs2 := c4)
      (by simp [c3, c4, hsrk32])
    rwa [show c3.length = 16 by simp [c3, hsrk32],
      show (src + 0x38#64) + 16#64 = src + 0x48#64 by bv_omega] at h
  have h71_eq : (ptsToU8 (src + 0x70#64) .full sm.messageVersion ∗
      ptsTo (src + 0x71#64) .full pad7) =
      ptsTo (src + 0x70#64) .full ([sm.messageVersion] ++ pad7) := by
    have h := ptsTo_append (addr := src + 0x70#64) (dq := .full)
      (bs1 := [sm.messageVersion]) (bs2 := pad7) (by simp [hpad7])
    rw [show ([sm.messageVersion] : List (BitVec 8)).length = 1 from rfl,
      show (src + 0x70#64) + 1#64 = src + 0x71#64 by bv_omega] at h
    exact h.symm
  have h6c_eq : (ptsToU32 (src + 0x6c#64) .full sm.previousCounter ∗
      ptsTo (src + 0x70#64) .full ([sm.messageVersion] ++ pad7)) =
      ptsTo (src + 0x6c#64) .full (leBytes32 sm.previousCounter ++ ([sm.messageVersion] ++ pad7)) := by
    have h := ptsTo_append (addr := src + 0x6c#64) (dq := .full)
      (bs1 := leBytes32 sm.previousCounter) (bs2 := [sm.messageVersion] ++ pad7) (by simp [hpad7])
    rw [show (leBytes32 sm.previousCounter).length = 4 by simp,
      show (src + 0x6c#64) + 4#64 = src + 0x70#64 by bv_omega] at h
    exact h.symm
  have h68_eq : (ptsToU32 (src + 0x68#64) .full sm.counter ∗
      ptsTo (src + 0x6c#64) .full (leBytes32 sm.previousCounter ++ ([sm.messageVersion] ++ pad7))) =
      ptsTo (src + 0x68#64) .full c6 := by
    have h := ptsTo_append (addr := src + 0x68#64) (dq := .full)
      (bs1 := leBytes32 sm.counter)
      (bs2 := leBytes32 sm.previousCounter ++ ([sm.messageVersion] ++ pad7)) (by simp [hpad7])
    rw [show (leBytes32 sm.counter).length = 4 by simp,
      show (src + 0x68#64) + 4#64 = src + 0x6c#64 by bv_omega] at h
    dsimp only [c6]
    rw [List.append_assoc, List.append_assoc]
    exact h.symm
  sep_rw [hc0_eq, hc1_eq, hc2_eq, hsrk_eq, h71_eq, h6c_eq, h68_eq]
  refine Entails.trans ?_ (sepExists_intro _ smCap)
  refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1)
  refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ c3)
  refine Entails.trans ?_ (sepExists_intro _ c4)
  refine Entails.trans ?_ (sepExists_intro _ c5)
  refine Entails.trans ?_ (sepExists_intro _ c6)
  unfold SignalMessageBackings
  simp only [sepExists_sepConj_right]
  refine Entails.trans ?_ (sepExists_intro _ pqPtr)
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  refine Entails.trans ?_ (sepExists_intro _ serPtr)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  sep_cancel
  · rcases ‹src.toNat + 24 ≤ 2 ^ 64 ∧ _› with ⟨_, _, hpqLt, _, _⟩
    exact ⟨hpqLt, by simp [c0], by simp [c1], by simp [c2], by simp [c3, hsrk32],
      by simp [c4, hsrk32], ‹c5.length = 16›, by simp [c6, hpad7]⟩
  · rcases ‹src.toNat + 24 ≤ 2 ^ 64 ∧ _› with ⟨_, hpqLe, hpqLt, hpqNe, hpqBnd⟩
    rcases ‹(src + 0x18#64).toNat + 16 ≤ 2 ^ 64 ∧ _› with ⟨_, hctLt, hctNe, hctBnd⟩
    rcases ‹(src + 0x28#64).toNat + 16 ≤ 2 ^ 64 ∧ _› with ⟨_, hserLt, hserNe, hserBnd⟩
    exact ⟨hpad7, hpqLe, hpqLt, hpqNe, hpqBnd, rfl, hctLt, hctNe, hctBnd, rfl,
      hserLt, hserNe, hserBnd, rfl, List.take_append_drop 16 srkBs, rfl⟩

theorem signalMessageOwn_of_chunks (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (smCap : Nat) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (hdst : dst.toNat + 120 ≤ 2 ^ 64) (hc3 : c3.length = 16) (hc4 : c4.length = 16) :
    (ptsToU64 dst .full (BitVec.ofNat 64 smCap) ∗
      ptsTo (dst + 0x08#64) .full c0 ∗
      ptsTo (dst + 0x18#64) .full c1 ∗
      ptsTo (dst + 0x28#64) .full c2 ∗
      ptsTo (dst + 0x38#64) .full c3 ∗
      ptsTo (dst + 0x48#64) .full c4 ∗
      ptsTo (dst + 0x58#64) .full c5 ∗
      ptsTo (dst + 0x68#64) .full c6 ∗
      SignalMessageBackings block sm addrs smCap c0 c1 c2 c3 c4 c5 c6) ⊢
      SignalMessageOwn block dst .full sm addrs := by
  have hdst58 : (dst + 0x58#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  unfold SignalMessageBackings
  simp only [sepExists_sepConj_right]
  apply sepExists_elim; intro pqPtr
  apply sepExists_elim; intro ctPtr
  apply sepExists_elim; intro serPtr
  apply sepExists_elim; intro pad7
  sep_rw [optBoxSlice_of_chunk16 block (dst + 0x58#64) addrs c5 hdst58]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜pad7.length = 7 ∧
      sm.pqRatchet.length ≤ smCap ∧ smCap < 2 ^ 63 ∧
      pqPtr ≠ 0#64 ∧ pqPtr.toNat + smCap ≤ 2 ^ 64 ∧
      c0 = leBytes64 pqPtr ++ leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length) ∧
      sm.ciphertext.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧
      ctPtr.toNat + sm.ciphertext.length ≤ 2 ^ 64 ∧
      c1 = leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ∧
      sm.serialized.length < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧
      serPtr.toNat + sm.serialized.length ≤ 2 ^ 64 ∧
      c2 = leBytes64 serPtr ++ leBytes64 (BitVec.ofNat 64 sm.serialized.length) ∧
      c3 ++ c4 = sm.senderRatchetKey.bytes.toList ∧
      c6 = leBytes32 sm.counter ++ leBytes32 sm.previousCounter ++ [sm.messageVersion] ++ pad7⌝ ∗
    (OptBoxSliceOwn block (dst + 0x58#64) .full addrs ∗
     ptsToU64 dst .full (BitVec.ofNat 64 smCap) ∗
     ptsTo (dst + 0x08#64) .full c0 ∗
     ptsTo (dst + 0x18#64) .full c1 ∗
     ptsTo (dst + 0x28#64) .full c2 ∗
     ptsTo (dst + 0x38#64) .full c3 ∗
     ptsTo (dst + 0x48#64) .full c4 ∗
     ptsTo (dst + 0x68#64) .full c6 ∗
     (if smCap = 0 then emp
      else ptsTo pqPtr .full sm.pqRatchet ∗
        ptsToUninit (pqPtr + BitVec.ofNat 64 sm.pqRatchet.length) (smCap - sm.pqRatchet.length) ∗
        block pqPtr smCap) ∗
     (if sm.ciphertext.length = 0 then emp
      else ptsTo ctPtr .full sm.ciphertext ∗ block ctPtr sm.ciphertext.length) ∗
     (if sm.serialized.length = 0 then emp
      else ptsTo serPtr .full sm.serialized ∗ block serPtr sm.serialized.length))) ?_
  apply pure_sepConj_elim_left
  rintro ⟨hpad7, hle, hlt, hpqNe, hpqBnd, rfl, hctLt, hctNe, hctBnd, rfl,
    hserLt, hserNe, hserBnd, rfl, hsrk, rfl⟩
  have hc0_split : ptsTo (dst + 0x08#64) .full
      (leBytes64 pqPtr ++ leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length)) =
      (ptsToU64 (dst + 8#64) .full pqPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length)) := by
    have h := ptsTo_append (addr := dst + 8#64) (dq := .full)
      (bs1 := leBytes64 pqPtr) (bs2 := leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length)) (by simp)
    rwa [show (leBytes64 pqPtr).length = 8 by simp,
      show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at h
  have hc1_split : ptsTo (dst + 0x18#64) .full
      (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) =
      (ptsToU64 (dst + 0x18#64) .full ctPtr ∗
        ptsToU64 ((dst + 0x18#64) + 8#64) .full (BitVec.ofNat 64 sm.ciphertext.length)) := by
    have h := ptsTo_append (addr := dst + 0x18#64) (dq := .full)
      (bs1 := leBytes64 ctPtr) (bs2 := leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) (by simp)
    rwa [show (leBytes64 ctPtr).length = 8 by simp] at h
  have hc2_split : ptsTo (dst + 0x28#64) .full
      (leBytes64 serPtr ++ leBytes64 (BitVec.ofNat 64 sm.serialized.length)) =
      (ptsToU64 (dst + 0x28#64) .full serPtr ∗
        ptsToU64 ((dst + 0x28#64) + 8#64) .full (BitVec.ofNat 64 sm.serialized.length)) := by
    have h := ptsTo_append (addr := dst + 0x28#64) (dq := .full)
      (bs1 := leBytes64 serPtr) (bs2 := leBytes64 (BitVec.ofNat 64 sm.serialized.length)) (by simp)
    rwa [show (leBytes64 serPtr).length = 8 by simp] at h
  have hsrk_merge : (ptsTo (dst + 0x38#64) .full c3 ∗ ptsTo (dst + 0x48#64) .full c4) =
      ptsTo (dst + 0x38#64) .full sm.senderRatchetKey.bytes.toList := by
    have h := ptsTo_append (addr := dst + 0x38#64) (dq := .full) (bs1 := c3) (bs2 := c4)
      (by rw [hc3, hc4]; decide)
    rw [hc3, show (dst + 0x38#64) + 16#64 = dst + 0x48#64 by bv_omega, hsrk] at h
    exact h.symm
  have hc6_split : ptsTo (dst + 0x68#64) .full
      (leBytes32 sm.counter ++ leBytes32 sm.previousCounter ++ [sm.messageVersion] ++ pad7) =
      (ptsToU32 (dst + 0x68#64) .full sm.counter ∗
        ptsToU32 (dst + 0x6c#64) .full sm.previousCounter ∗
        ptsToU8 (dst + 0x70#64) .full sm.messageVersion ∗
        ptsTo (dst + 0x71#64) .full pad7) := by
    rw [List.append_assoc, List.append_assoc]
    have h1 := ptsTo_append (addr := dst + 0x68#64) (dq := .full)
      (bs1 := leBytes32 sm.counter)
      (bs2 := leBytes32 sm.previousCounter ++ ([sm.messageVersion] ++ pad7)) (by simp [hpad7])
    rw [show (leBytes32 sm.counter).length = 4 by simp,
      show (dst + 0x68#64) + 4#64 = dst + 0x6c#64 by bv_omega] at h1
    have h2 := ptsTo_append (addr := dst + 0x6c#64) (dq := .full)
      (bs1 := leBytes32 sm.previousCounter) (bs2 := [sm.messageVersion] ++ pad7) (by simp [hpad7])
    rw [show (leBytes32 sm.previousCounter).length = 4 by simp,
      show (dst + 0x6c#64) + 4#64 = dst + 0x70#64 by bv_omega] at h2
    have h3 := ptsTo_append (addr := dst + 0x70#64) (dq := .full)
      (bs1 := [sm.messageVersion]) (bs2 := pad7) (by simp [hpad7])
    rw [show ([sm.messageVersion] : List (BitVec 8)).length = 1 from rfl,
      show (dst + 0x70#64) + 1#64 = dst + 0x71#64 by bv_omega] at h3
    rw [h1, h2, h3]; sep_perm
  sep_rw [hc0_split, hc1_split, hc2_split, hsrk_merge, hc6_split]
  unfold SignalMessageOwn RustVecU8Own RustBoxSliceOwn PublicKeyAt
  simp only [↓reduceIte, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine Entails.trans ?_ (sepExists_intro _ serPtr)
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  refine Entails.trans ?_ (sepExists_intro _ smCap)
  refine Entails.trans ?_ (sepExists_intro _ pqPtr)
  sep_cancel
  all_goals bv_omega

theorem signalMessageResultOwn_error_invalidState (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (fmtBytes tail16 tail64 : List (BitVec 8))
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (ht16 : tail16.length = 16) (ht64 : tail64.length = 64) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU64 (sretPtr + 8#64) .full 0x8000000000000001#64 ∗
      RustVecU8Own block (sretPtr + 0x10#64) .full fmtBytes ∗
      ptsTo (sretPtr + 0x28#64) .full tail16 ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ⊢
      SignalMessageResultOwn block sretPtr .full (.error .invalidState) := by
  unfold SignalMessageResultOwn SignalProtocolErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ tail64)
  refine pure_sepConj_intro_left ⟨hsret, ht64⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    (ptsToU64 (sretPtr + 8#64) .full 0x8000000000000001#64 ∗
      RustVecU8Own block (sretPtr + 0x10#64) .full fmtBytes ∗
      ptsTo (sretPtr + 0x28#64) .full tail16) ∗
    ptsTo (sretPtr + 0x38#64) .full tail64) ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ (.withString 1 fmtBytes tail16))
  have hmatch : SpeMatchesModel (.withString 1 fmtBytes tail16) .invalidState := by
    intro _ h; cases h
  refine pure_sepConj_intro_left hmatch ?_
  unfold SignalProtocolErrorValOwn
  have hsret8 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have h10 : (sretPtr + 8#64) + 8#64 = sretPtr + 0x10#64 := by bv_omega
  have h28 : (sretPtr + 8#64) + 32#64 = sretPtr + 0x28#64 := by bv_omega
  rw [h10, h28]
  exact pure_sepConj_intro_left ⟨hsret8, rfl, ht16⟩ Entails.rfl

theorem sampleNttStuckPost_absorb_frame (pl : LinkPlacement) (Frame : SepProp) (pc' : BitVec 64) :
    (SampleNttStuckPost pl pc' ∗ Frame) ⊢ SampleNttStuckPost pl pc' :=
  sampleNttStuckPost_absorb pl pc' Frame

end LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
