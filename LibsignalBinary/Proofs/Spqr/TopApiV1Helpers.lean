/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiV1Pure -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` V1 Fractional `OptVnRef` & VN Dealloc Helpers (`TopApiV1Helpers`)

Proves fractional `Qp.half + Qp.half` splitting and rejoining between `OptVnWordOwn` and
`OptVnRefOwn` across `chain_from`, plus `OptVnWordOwn` signed-`< 1` drop and deallocation
preparation in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1Helpers

open Arm64
open AtomSep (
  SepProp Dfrac Qp Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full ptsTo_split_own ptsTo_agree
  sepConj_assoc sepConj_comm sepConj_mono sepImp_intro
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open AtomSep.Pure (word64OfBytesLE_leBytes64)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB VersionNegotiationPB
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn VersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (OptVnRefOwn)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (ofNat64_ne_niche)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (pure_intro_left vecBuf_to_uninit)

private theorem bupd_sep {P Q : SepProp} : ((|==> P) ∗ (|==> Q)) ⊢ |==> (P ∗ Q) :=
  Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _)))

private theorem ptsTo_split_halves (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs =
      (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _
  rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem ptsTo_join_halves (addr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) =
      ptsTo addr .full bs :=
  (ptsTo_split_halves addr bs).symm

private theorem agree_and_join {addr : BitVec 64} {b1 b2 : List (BitVec 8)} {R Q : SepProp}
    (hlen : b1.length = b2.length)
    (hk : b1 = b2 → (ptsTo addr .full b1 ∗ R) ⊢ Q) :
    ((ptsTo addr (.own Qp.half) b1 ∗ ptsTo addr (.own Qp.half) b2) ∗ R) ⊢ Q := by
  by_cases heq : b1 = b2
  · subst heq; rw [ptsTo_join_halves]; exact hk rfl
  · refine Entails.trans (sepConj_mono (ptsTo_agree hlen) Entails.rfl) ?_
    exact pure_sepConj_elim_left fun h => False.elim (heq h)

private theorem half_not_full : (Dfrac.own Qp.half : Dfrac) ≠ Dfrac.full := by
  intro h
  have hv : Qp.half.val = Qp.full.val := congrArg Qp.val (Dfrac.own.inj h)
  dsimp only [Qp.half, Qp.full] at hv
  grind

private theorem leBytes64_inj {x y : BitVec 64} (h : leBytes64 x = leBytes64 y) : x = y := by
  have hx := word64OfBytesLE_leBytes64 x
  have hy := word64OfBytesLE_leBytes64 y
  rw [h] at hx
  exact hx.symm.trans hy

/-! ## 1. Fractional `OptVnWordOwn` <-> `OptVnRefOwn` Splitting & Rejoining -/

@[expose] def OptVnHalfResidualOwn (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB) : SepProp :=
  let hq : Dfrac := .own Qp.half
  match optVn with
  | none => OptVnWordOwn block ptr vnWord none
  | some vn =>
    ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (pad : List (BitVec 8)),
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
        vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) hq bufPtr ∗
      ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr hq vn.authKey ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
         block bufPtr cap) ∗
      OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
      ptsToU32 (ptr + 36#64) hq vn.direction ∗
      ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
      ptsTo (ptr + 44#64) hq pad

private theorem optChainParams_halve (ptr : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn ptr .full opt ⊢
      OptChainParamsPBOwn ptr (.own Qp.half) opt ∗
      OptChainParamsPBOwn ptr (.own Qp.half) opt := by
  unfold OptChainParamsPBOwn
  cases opt with
  | none =>
    simp only []
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
    change (ptsTo ptr .full (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) .full tail) ⊢ _
    rw [ptsTo_split_halves ptr (leBytes32 0#32), ptsTo_split_halves (ptr + 4#64) tail]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 ptr (.own Qp.half) 0#32 ∗ ptsTo (ptr + 4#64) (.own Qp.half) tail) ∗
      (ptsToU32 ptr (.own Qp.half) 0#32 ∗ ptsTo (ptr + 4#64) (.own Qp.half) tail)) ?_
    have hex : (ptsToU32 ptr (.own Qp.half) 0#32 ∗ ptsTo (ptr + 4#64) (.own Qp.half) tail) ⊢
        ∃ₛ t : List (BitVec 8),
          ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
          ptsToU32 ptr (.own Qp.half) 0#32 ∗ ptsTo (ptr + 4#64) (.own Qp.half) t :=
      Entails.trans (pure_intro_left ⟨hb, ht⟩)
        (sepExists_intro (fun t =>
          ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
          ptsToU32 ptr (.own Qp.half) 0#32 ∗ ptsTo (ptr + 4#64) (.own Qp.half) t) tail)
    exact sepConj_mono hex hex
  | some p =>
    simp only []
    apply pure_sepConj_elim_left; intro hb
    change (ptsTo ptr .full (leBytes32 1#32) ∗
      ptsTo (ptr + 4#64) .full (leBytes32 p.maxJump) ∗
      ptsTo (ptr + 8#64) .full (leBytes32 p.maxOooKeys)) ⊢ _
    rw [ptsTo_split_halves ptr, ptsTo_split_halves (ptr + 4#64), ptsTo_split_halves (ptr + 8#64)]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 ptr (.own Qp.half) 1#32 ∗
        ptsToU32 (ptr + 4#64) (.own Qp.half) p.maxJump ∗
        ptsToU32 (ptr + 8#64) (.own Qp.half) p.maxOooKeys) ∗
      (ptsToU32 ptr (.own Qp.half) 1#32 ∗
        ptsToU32 (ptr + 4#64) (.own Qp.half) p.maxJump ∗
        ptsToU32 (ptr + 8#64) (.own Qp.half) p.maxOooKeys)) ?_
    exact sepConj_mono (pure_intro_left hb) (pure_intro_left hb)

private theorem optChainParams_rejoin (ptr : BitVec 64) (opt : Option ChainParamsPB) :
    (OptChainParamsPBOwn ptr (.own Qp.half) opt ∗
      OptChainParamsPBOwn ptr (.own Qp.half) opt) ⊢
    OptChainParamsPBOwn ptr .full opt := by
  unfold OptChainParamsPBOwn
  cases opt with
  | none =>
    simp only []
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro t1
    rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro t2
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t1.length = 8⌝ ∗
      ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t2.length = 8⌝ ∗
      ((ptsTo (ptr + 4#64) (.own Qp.half) t1 ∗ ptsTo (ptr + 4#64) (.own Qp.half) t2) ∗
       (ptsTo ptr (.own Qp.half) (leBytes32 0#32) ∗
        ptsTo ptr (.own Qp.half) (leBytes32 0#32)))) ?_
    apply pure_sepConj_elim_left; rintro ⟨hb, ht1⟩
    apply pure_sepConj_elim_left; rintro ⟨_, ht2⟩
    refine agree_and_join (ht1.trans ht2.symm) fun _ => ?_
    rw [ptsTo_join_halves ptr (leBytes32 0#32), sepConj_comm]
    exact Entails.trans (pure_intro_left ⟨hb, ht1⟩)
      (sepExists_intro (fun t =>
        ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
        ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full t) t1)
  | some p =>
    simp only []
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ptr.toNat + 12 ≤ 2 ^ 64⌝ ∗ ⌜ptr.toNat + 12 ≤ 2 ^ 64⌝ ∗
      (ptsTo ptr (.own Qp.half) (leBytes32 1#32) ∗
       ptsTo ptr (.own Qp.half) (leBytes32 1#32)) ∗
      (ptsTo (ptr + 4#64) (.own Qp.half) (leBytes32 p.maxJump) ∗
       ptsTo (ptr + 4#64) (.own Qp.half) (leBytes32 p.maxJump)) ∗
      (ptsTo (ptr + 8#64) (.own Qp.half) (leBytes32 p.maxOooKeys) ∗
       ptsTo (ptr + 8#64) (.own Qp.half) (leBytes32 p.maxOooKeys))) ?_
    apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; intro _
    rw [ptsTo_join_halves, ptsTo_join_halves, ptsTo_join_halves]
    exact pure_intro_left hb

theorem optVnWordOwn_split_ref (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB)
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 8 = 0) :
    OptVnWordOwn block ptr vnWord optVn ⊢
      ∃ₛ (optVnPtr : BitVec 64),
        ⌜(vnWord = vecNoneNicheWord ↔ optVn = none) ∧
          optVnPtr = (if vnWord = vecNoneNicheWord then 0#64 else ptr)⌝ ∗
        ptsToU64 ptr (.own Qp.half) vnWord ∗
        (ptsToU64 ptr (.own Qp.half) vnWord -∗
          (OptVnRefOwn block optVnPtr (.own Qp.half) optVn ∗
            OptVnHalfResidualOwn block ptr vnWord optVn)) := by
  unfold OptVnWordOwn OptVnHalfResidualOwn
  cases optVn with
  | none =>
    simp only []
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; rintro ⟨hb, ht, hw⟩
    subst hw
    change (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢ _
    rw [ptsTo_split_halves ptr (leBytes64 vecNoneNicheWord)]
    apply Entails.trans _ (sepExists_intro _ 0#64)
    refine pure_sepConj_intro_left ⟨⟨fun _ => trivial, fun _ => rfl⟩, rfl⟩ ?_
    rw [sepConj_assoc]
    refine sepConj_mono Entails.rfl ?_
    apply sepImp_intro
    dsimp only [ptsToU64]
    rw [sepConj_comm, ← sepConj_assoc, ptsTo_join_halves ptr (leBytes64 vecNoneNicheWord)]
    dsimp only [OptVnRefOwn]
    refine Entails.trans ?_ (pure_intro_left rfl)
    exact Entails.trans (pure_intro_left ⟨hb, ht, rfl⟩)
      (sepExists_intro (fun t =>
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ t.length = 40 ∧ vecNoneNicheWord = vecNoneNicheWord⌝ ∗
        ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full t) tail)
  | some vn =>
    simp only []
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left
    rintro ⟨hb, hpad, hw, hle, hcap, hbnz, hbbnd⟩
    have hw_ne : vnWord ≠ vecNoneNicheWord := hw ▸ ofNat64_ne_niche hcap
    subst hw
    let hq : Dfrac := .own Qp.half
    change (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
      _ ∗ OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
      ptsTo (ptr + 36#64) .full (leBytes32 vn.direction) ∗
      ptsTo (ptr + 40#64) .full (leBytes32 vn.minVersion) ∗
      ptsTo (ptr + 44#64) .full pad) ⊢ _
    rw [ptsTo_split_halves ptr, ptsTo_split_halves (ptr + 8#64), ptsTo_split_halves (ptr + 16#64),
        ptsTo_split_halves (ptr + 36#64), ptsTo_split_halves (ptr + 40#64),
        ptsTo_split_halves (ptr + 44#64)]
    have hbuf_split :
        (if cap = 0 then emp
         else ptsTo bufPtr .full vn.authKey ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
           block bufPtr cap) ⊢
        (if cap = 0 then emp
         else ptsTo bufPtr hq vn.authKey ∗
           (if hq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
              block bufPtr cap
            else emp)) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr hq vn.authKey ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
           block bufPtr cap) := by
      by_cases hc0 : cap = 0
      · simp only [hc0, ↓reduceIte, AtomSep.emp_sepConj]; exact Entails.rfl
      · dsimp only [hq]
        simp only [hc0, ↓reduceIte, half_not_full, AtomSep.sepConj_emp]
        rw [ptsTo_split_halves bufPtr vn.authKey]
        sep_perm
    apply Entails.trans _ (sepExists_intro _ ptr)
    refine pure_sepConj_intro_left ⟨⟨fun h => False.elim (hw_ne h), fun h => nomatch h⟩, by simp [hw_ne]⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
      ((if cap = 0 then emp
        else ptsTo bufPtr .full vn.authKey ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
          block bufPtr cap) ∗
       OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
       ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ptr + 8#64) hq bufPtr ∗ ptsToU64 (ptr + 8#64) hq bufPtr ∗
       ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
       ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
       ptsToU32 (ptr + 36#64) hq vn.direction ∗ ptsToU32 (ptr + 36#64) hq vn.direction ∗
       ptsToU32 (ptr + 40#64) hq vn.minVersion ∗ ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
       ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq pad)) ?_
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans (sepConj_mono hbuf_split
      (sepConj_mono (optChainParams_halve (ptr + 24#64) vn.chainParams) Entails.rfl)) ?_
    apply sepImp_intro
    let bHalf1 := if cap = 0 then emp
      else ptsTo bufPtr hq vn.authKey ∗
        (if hq = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
           block bufPtr cap
         else emp)
    let bHalf2 := if cap = 0 then emp
      else ptsTo bufPtr hq vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        block bufPtr cap
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) hq bufPtr ∗
        ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
        bHalf1) ∗
       OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
       ptsToU32 (ptr + 36#64) hq vn.direction ∗
       ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
       ptsTo (ptr + 44#64) hq pad) ∗
      (ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ptr + 8#64) hq bufPtr ∗
       ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
       bHalf2 ∗
       OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
       ptsToU32 (ptr + 36#64) hq vn.direction ∗
       ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
       ptsTo (ptr + 44#64) hq pad)) ?_
    refine sepConj_mono ?_ ?_
    · dsimp only [OptVnRefOwn, VersionNegotiationPBOwn, SpqrByteVecOwn]
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_al⟩ ?_
      apply Entails.trans _ (sepExists_intro _ pad)
      refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
      refine sepConj_mono ?_ Entails.rfl
      apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      exact pure_intro_left ⟨by omega, hle, hcap, hbnz, hbbnd⟩
    · apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      apply Entails.trans _ (sepExists_intro _ pad)
      exact pure_intro_left ⟨hb, hpad, rfl, hle, hcap, hbnz, hbbnd⟩

theorem optVnWordOwn_rejoin_ref (block : BitVec 64 → Nat → SepProp)
    (ptr optVnPtr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB)
    (hptr_eq : optVnPtr = (if vnWord = vecNoneNicheWord then 0#64 else ptr)) :
    (OptVnRefOwn block optVnPtr (.own Qp.half) optVn ∗
      OptVnHalfResidualOwn block ptr vnWord optVn) ⊢
    OptVnWordOwn block ptr vnWord optVn := by
  unfold OptVnRefOwn OptVnHalfResidualOwn OptVnWordOwn
  cases optVn with
  | none =>
    simp only []
    apply pure_sepConj_elim_left; intro _; exact Entails.rfl
  | some vn =>
    let hq : Dfrac := .own Qp.half
    simp only [VersionNegotiationPBOwn, SpqrByteVecOwn]
    rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro cap
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pad
    let rPure := ptr.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
      vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
    let rBody := ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) hq bufPtr ∗
      ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr hq vn.authKey ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
         block bufPtr cap) ∗
      OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
      ptsToU32 (ptr + 36#64) hq vn.direction ∗
      ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
      ptsTo (ptr + 44#64) hq pad
    let lRef : BitVec 64 → SepProp := fun q => ∃ₛ p2 : List (BitVec 8),
      ⌜q.toNat + 48 ≤ 2 ^ 64 ∧ p2.length = 4⌝ ∗
      (∃ₛ c2 : Nat, ∃ₛ b2 : BitVec 64,
        ⌜q.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
          b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64⌝ ∗
        ptsToU64 q hq (BitVec.ofNat 64 c2) ∗
        ptsToU64 (q + 8#64) hq b2 ∗
        ptsToU64 (q + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
        (if c2 = 0 then emp
         else ptsTo b2 hq vn.authKey ∗
           (if hq = .full then
              ptsToUninit (b2 + BitVec.ofNat 64 vn.authKey.length) (c2 - vn.authKey.length) ∗
              block b2 c2
            else emp))) ∗
      OptChainParamsPBOwn (q + 24#64) hq vn.chainParams ∗
      ptsToU32 (q + 36#64) hq vn.direction ∗
      ptsToU32 (q + 40#64) hq vn.minVersion ∗
      ptsTo (q + 44#64) hq p2
    refine Entails.trans (by sep_perm :
      ((⌜rPure⌝ ∗ rBody) ∗ (⌜optVnPtr ≠ 0#64 ∧ optVnPtr.toNat % 8 = 0⌝ ∗ lRef optVnPtr)) ⊢
      ⌜rPure⌝ ∗ ⌜optVnPtr ≠ 0#64 ∧ optVnPtr.toNat % 8 = 0⌝ ∗ (lRef optVnPtr ∗ rBody)) ?_
    apply pure_sepConj_elim_left; rintro ⟨hb, hpad, hw, hle, hcap, hbnz, hbbnd⟩
    apply pure_sepConj_elim_left; intro _
    have hw_ne : vnWord ≠ vecNoneNicheWord := hw ▸ ofNat64_ne_niche hcap
    have hopt_eq : optVnPtr = ptr := by simpa [hw_ne] using hptr_eq
    rw [hopt_eq]
    dsimp only [lRef]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro p2
    let p2Rest := (∃ₛ c2 : Nat, ∃ₛ b2 : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
          b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr hq (BitVec.ofNat 64 c2) ∗
        ptsToU64 (ptr + 8#64) hq b2 ∗
        ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
        (if c2 = 0 then emp
         else ptsTo b2 hq vn.authKey ∗
           (if hq = .full then
              ptsToUninit (b2 + BitVec.ofNat 64 vn.authKey.length) (c2 - vn.authKey.length) ∗
              block b2 c2
            else emp))) ∗
      OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
      ptsToU32 (ptr + 36#64) hq vn.direction ∗
      ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
      ptsTo (ptr + 44#64) hq p2
    refine Entails.trans (by sep_perm :
      ((⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ p2.length = 4⌝ ∗ p2Rest) ∗ rBody) ⊢
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ p2.length = 4⌝ ∗ (p2Rest ∗ rBody)) ?_
    apply pure_sepConj_elim_left; rintro ⟨_, hp2⟩
    dsimp only [p2Rest, rBody]
    simp only [sepConj_assoc]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro c2
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro b2
    let c2Pure := ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
      b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64
    let bHalf1 := if c2 = 0 then emp
      else ptsTo b2 hq vn.authKey ∗
        (if hq = .full then
           ptsToUninit (b2 + BitVec.ofNat 64 vn.authKey.length) (c2 - vn.authKey.length) ∗
           block b2 c2
         else emp)
    let bHalf2 := if cap = 0 then emp
      else ptsTo bufPtr hq vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        block bufPtr cap
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜c2Pure⌝ ∗
      ((ptsTo ptr hq (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo ptr hq (leBytes64 (BitVec.ofNat 64 c2))) ∗
       (ptsTo (ptr + 8#64) hq (leBytes64 bufPtr) ∗
        ptsTo (ptr + 8#64) hq (leBytes64 b2)) ∗
       (ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq p2) ∗
       (ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
        ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) ∗
       (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
        OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
       (ptsTo (ptr + 36#64) hq (leBytes32 vn.direction) ∗
        ptsTo (ptr + 36#64) hq (leBytes32 vn.direction)) ∗
       (ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion) ∗
        ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion)) ∗
       bHalf1 ∗ bHalf2)) ?_
    apply pure_sepConj_elim_left; rintro ⟨_, _, hc2_lt, _, _⟩
    refine agree_and_join (by simp [leBytes64]) fun hcap_b => ?_
    have hc_eq : cap = c2 := by
      have hv := congrArg BitVec.toNat (leBytes64_inj hcap_b)
      simp only [BitVec.toNat_ofNat] at hv; omega
    subst hc_eq
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ptr + 8#64) hq (leBytes64 bufPtr) ∗ ptsTo (ptr + 8#64) hq (leBytes64 b2)) ∗
      (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
       (ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq p2) ∗
       (ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
        ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) ∗
       (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
        OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
       (ptsTo (ptr + 36#64) hq (leBytes32 vn.direction) ∗
        ptsTo (ptr + 36#64) hq (leBytes32 vn.direction)) ∗
       (ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion) ∗
        ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion)) ∗
       bHalf1 ∗ bHalf2)) ?_
    refine agree_and_join (by simp [leBytes64]) fun hbuf_b => ?_
    have hb_eq : bufPtr = b2 := leBytes64_inj hbuf_b
    subst hb_eq
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq p2) ∗
      (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
       ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
       (ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
        ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) ∗
       (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
        OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
       (ptsTo (ptr + 36#64) hq (leBytes32 vn.direction) ∗
        ptsTo (ptr + 36#64) hq (leBytes32 vn.direction)) ∗
       (ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion) ∗
        ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion)) ∗
       (bHalf1 ∗ bHalf2))) ?_
    refine agree_and_join (hpad.trans hp2.symm) fun _ => ?_
    rw [ptsTo_join_halves (ptr + 16#64), ptsTo_join_halves (ptr + 36#64),
        ptsTo_join_halves (ptr + 40#64)]
    have hbuf_join :
        (bHalf1 ∗ bHalf2) ⊢
        (if cap = 0 then emp
         else ptsTo bufPtr .full vn.authKey ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
           block bufPtr cap) := by
      dsimp only [bHalf1, bHalf2]
      by_cases hc0 : cap = 0
      · simp only [hc0, ↓reduceIte, AtomSep.emp_sepConj]; exact Entails.rfl
      · dsimp only [hq]
        simp only [hc0, ↓reduceIte, half_not_full, AtomSep.sepConj_emp]
        rw [← sepConj_assoc, ptsTo_join_halves]
        exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
       OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
      (bHalf1 ∗ bHalf2) ∗
      ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      ptsToU32 (ptr + 36#64) .full vn.direction ∗
      ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
      ptsTo (ptr + 44#64) .full pad) ?_
    refine Entails.trans (sepConj_mono (optChainParams_rejoin (ptr + 24#64) vn.chainParams)
      (sepConj_mono hbuf_join Entails.rfl)) ?_
    apply Entails.trans _ (sepExists_intro _ cap)
    apply Entails.trans _ (sepExists_intro _ bufPtr)
    apply Entails.trans _ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left ⟨hb, hpad, hw, hle, hcap, hbnz, hbbnd⟩ ?_
    sep_perm

/-! ## 2. `OptVnWordOwn` Signed-`< 1` Drop & Dealloc Preparation -/

private theorem ptsTo_to_uninit_eq {ptr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo ptr .full bs ⊢ |==> ptsToUninit ptr n := by
  subst h; exact ptsTo_uninit_of_full ptr bs

private theorem optChainParams_to_uninit (ptr : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn ptr .full opt ⊢ |==> ptsToUninit ptr 12 := by
  unfold OptChainParamsPBOwn
  cases opt with
  | none =>
    simp only []
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; rintro ⟨_, ht⟩
    change (ptsTo ptr .full (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) .full tail) ⊢ _
    have h4 : (leBytes32 0#32).length = 4 := by simp [leBytes32]
    have hj : (ptsTo ptr .full (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) .full tail) =
        ptsTo ptr .full (leBytes32 0#32 ++ tail) := by
      rw [ptsTo_append (by simp [h4, ht]), h4]
    rw [hj]
    exact ptsTo_to_uninit_eq (by simp [h4, ht])
  | some p =>
    simp only []
    apply pure_sepConj_elim_left; intro _
    change (ptsTo ptr .full (leBytes32 1#32) ∗ ptsTo (ptr + 4#64) .full (leBytes32 p.maxJump) ∗
      ptsTo (ptr + 8#64) .full (leBytes32 p.maxOooKeys)) ⊢ _
    have ha8 : (ptr + 4#64) + 4#64 = ptr + 8#64 := by rw [BitVec.add_assoc]; rfl
    have hj : (ptsTo ptr .full (leBytes32 1#32) ∗ ptsTo (ptr + 4#64) .full (leBytes32 p.maxJump) ∗
        ptsTo (ptr + 8#64) .full (leBytes32 p.maxOooKeys)) =
        ptsTo ptr .full (leBytes32 1#32 ++ (leBytes32 p.maxJump ++ leBytes32 p.maxOooKeys)) := by
      rw [ptsTo_append (by simp [leBytes32]), (by simp [leBytes32] : (leBytes32 1#32).length = 4),
          ptsTo_append (by simp [leBytes32]), (by simp [leBytes32] : (leBytes32 p.maxJump).length = 4), ha8]
    rw [hj]
    exact ptsTo_to_uninit_eq (by simp [leBytes32])

private theorem vnTail24_to_uninit (ptr : BitVec 64) (vn : VersionNegotiationPB)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
      ptsToU32 (ptr + 36#64) .full vn.direction ∗
      ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
      ptsTo (ptr + 44#64) .full pad) ⊢
    |==> ptsToUninit (ptr + 24#64) 24 := by
  have ha40 : (ptr + 36#64) + 4#64 = ptr + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha44 : (ptr + 40#64) + 4#64 = ptr + 44#64 := by rw [BitVec.add_assoc]; rfl
  have h12_eq : (ptsToU32 (ptr + 36#64) .full vn.direction ∗
      ptsToU32 (ptr + 40#64) .full vn.minVersion ∗ ptsTo (ptr + 44#64) .full pad) =
      ptsTo (ptr + 36#64) .full (leBytes32 vn.direction ++ (leBytes32 vn.minVersion ++ pad)) := by
    change (ptsTo (ptr + 36#64) .full (leBytes32 vn.direction) ∗
      ptsTo (ptr + 40#64) .full (leBytes32 vn.minVersion) ∗ ptsTo (ptr + 44#64) .full pad) = _
    rw [ptsTo_append (by simp [leBytes32, hpad]), (by simp [leBytes32] : (leBytes32 vn.direction).length = 4),
        ptsTo_append (by simp [leBytes32, hpad]), (by simp [leBytes32] : (leBytes32 vn.minVersion).length = 4),
        ha40, ha44]
  rw [h12_eq]
  refine Entails.trans (sepConj_mono (optChainParams_to_uninit (ptr + 24#64) vn.chainParams)
    (ptsTo_to_uninit_eq (n := 12) (by simp [leBytes32, hpad]))) ?_
  refine Entails.trans bupd_sep (bupd_mono ?_)
  have ha36 : (ptr + 24#64) + 12#64 = ptr + 36#64 := by rw [BitVec.add_assoc]; rfl
  rw [← ha36, ← ptsToUninit_add (by decide : 12 + 12 ≤ 2 ^ 64)]
  exact Entails.rfl

private theorem toInt_ofNat64_of_lt {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
  unfold BitVec.toInt
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [htn]
  split <;> omega

theorem optVnWordOwn_drop_lt1 (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB)
    (hlt : BitVec.slt vnWord 1#64 = true) :
    OptVnWordOwn block ptr vnWord optVn ⊢ |==> ptsToUninit ptr 0x30 := by
  unfold OptVnWordOwn
  cases optVn with
  | none =>
    simp only []
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; rintro ⟨_, ht, _⟩
    have hj : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) =
        ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail) := by
      change (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) = _
      rw [ptsTo_append (by simp [leBytes64, ht]),
          (by simp [leBytes64] : (leBytes64 vecNoneNicheWord).length = 8)]
    rw [hj]
    exact ptsTo_to_uninit_eq (by simp [leBytes64, ht])
  | some vn =>
    simp only []
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨_, hpad, hw, _, hcap, _, _⟩
    have hc0 : cap = 0 := by
      subst hw
      rw [BitVec.slt_iff_toInt_lt] at hlt
      have hi := toInt_ofNat64_of_lt hcap
      have h1i : (1#64 : BitVec 64).toInt = 1 := rfl
      omega
    subst hc0
    simp only [↓reduceIte, sepConj_comm emp, AtomSep.sepConj_emp]
    have ha16 : (ptr + 8#64) + 8#64 = ptr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have h24 : (ptsToU64 ptr .full (BitVec.ofNat 64 0) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) =
        ptsTo ptr .full (leBytes64 0#64 ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length))) := by
      change (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) = _
      rw [ptsTo_append (by simp [leBytes64]), (by simp [leBytes64] : (leBytes64 0#64).length = 8),
          ptsTo_append (by simp [leBytes64]), (by simp [leBytes64] : (leBytes64 bufPtr).length = 8), ha16]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 0) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) ∗
      (OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
        ptsToU32 (ptr + 36#64) .full vn.direction ∗
        ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
        ptsTo (ptr + 44#64) .full pad)) ?_
    rw [h24]
    refine Entails.trans (sepConj_mono (ptsTo_to_uninit_eq (n := 24) (by simp [leBytes64]))
      (vnTail24_to_uninit ptr vn pad hpad)) ?_
    refine Entails.trans bupd_sep (bupd_mono ?_)
    rw [← ptsToUninit_add (by decide : 24 + 24 ≤ 2 ^ 64)]
    exact Entails.rfl

theorem optVnWordOwn_prep_dealloc (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB)
    (hge : BitVec.slt vnWord 1#64 = false) :
    OptVnWordOwn block ptr vnWord optVn ⊢
      |==> ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜vnWord = BitVec.ofNat 64 cap ∧ 1 ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 ptr .full vnWord ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToUninit (ptr + 16#64) 32 ∗
        ptsToUninit bufPtr cap ∗
        block bufPtr cap := by
  unfold OptVnWordOwn
  cases optVn with
  | none =>
    simp only []
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; rintro ⟨_, _, hw⟩
    subst hw
    have hfalse : BitVec.slt vecNoneNicheWord 1#64 = true := rfl
    rw [hfalse] at hge; cases hge
  | some vn =>
    simp only []
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨_, hpad, hw, hle, hcap, hbnz, hbbnd⟩
    have hpos : 1 ≤ cap := by
      subst hw
      have hnlt : ¬(BitVec.ofNat 64 cap).toInt < (1#64 : BitVec 64).toInt := by
        rw [← BitVec.slt_iff_toInt_lt, hge]; decide
      have hi := toInt_ofNat64_of_lt hcap
      have h1i : (1#64 : BitVec 64).toInt = 1 := rfl
      omega
    have hc_nz : cap ≠ 0 := by omega
    simp only [hc_nz, ↓reduceIte]
    have hu8 : ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ⊢
        |==> ptsToUninit (ptr + 16#64) 8 :=
      ptsTo_to_uninit_eq (by simp [leBytes64])
    have htail32 :
        (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
          OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
          ptsToU32 (ptr + 36#64) .full vn.direction ∗
          ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
          ptsTo (ptr + 44#64) .full pad) ⊢ |==> ptsToUninit (ptr + 16#64) 32 := by
      refine Entails.trans (sepConj_mono hu8 (vnTail24_to_uninit ptr vn pad hpad)) ?_
      refine Entails.trans bupd_sep (bupd_mono ?_)
      have ha24 : (ptr + 16#64) + 8#64 = ptr + 24#64 := by rw [BitVec.add_assoc]; rfl
      rw [← ha24, ← ptsToUninit_add (by decide : 8 + 24 ≤ 2 ^ 64)]
      exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗ block bufPtr cap) ∗
      ((ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
        ptsToU32 (ptr + 36#64) .full vn.direction ∗
        ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
        ptsTo (ptr + 44#64) .full pad) ∗
       (ptsTo bufPtr .full vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono htail32 (vecBuf_to_uninit hle hbbnd))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl bupd_sep) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    rw [← hw]
    apply Entails.trans _ (sepExists_intro _ cap)
    apply Entails.trans _ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hw, hpos, hcap, hbnz⟩ ?_
    sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiV1Helpers
