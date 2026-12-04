/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Chain::add_epoch` Pure & Spatial Helpers (`LibsignalBinary.Proofs.Spqr.ChainAddEpochPure`)

Defines `chainAddEpochSpec` and proves the pure `BitVec 64` wrap-around slot index identity and
`VecDeque<ChainEpoch>::push_back` spatial extraction/repacking lemmas for `ChainAddEpoch` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainAddEpochPure

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec Dfrac SepProp Entails Reaches
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left bupd_frame_r
  ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  EpochSecret ChainEpoch Chain chainAddEpochInfo spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochOwn ChainEpochSliceOwn VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  EpochSecretOwn VecDequeChainEpochWithCapOwn vecDequeChainEpochOwn_eq_exists_cap
  addr_add_nat_add chainEpochSliceOwn_append
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  vecDequeGrowPhysCost vecDequeGrowSlotsCost
)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (madd_112_eq)

/-! ## 1. Cost Model & `AbiSpec` for `spqrChainAddEpochSym` -/

/-- Physical heap budget required by `Chain::add_epoch` at current `linksLen`. -/
@[expose] def chainAddEpochPhysCost (linksLen : Nat) : Nat :=
  3 * mallocPhysCost 32 + 2 * mallocPhysCost 72 + vecDequeGrowPhysCost linksLen

/-- Slot heap budget required by `Chain::add_epoch` at current `linksLen`. -/
@[expose] def chainAddEpochSlotsCost (linksLen : Nat) : Nat :=
  3 * mallocSlotsCost 32 + 2 * mallocSlotsCost 72 + vecDequeGrowSlotsCost linksLen

/-- AAPCS64 contract for `spqrChainAddEpochSym`
(`Chain::add_epoch(&mut self @ x0, epochSecret @ x1)`). -/
@[expose] def chainAddEpochSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat) :
    AbiSpec where
  stackNeed := 256 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = esPtr ∧
      ch.currentEpoch ≠ 0xffffffffffffffff#64 ∧
      es.epoch = ch.currentEpoch + 1#64 ∧
      ch.nextRoot.length < 2 ^ 60 ∧
      es.secret.length < 2 ^ 60 ∧
      112 * rawVecGrowOneCap ch.links.length ≤ MAX_MALLOC_REQ ∧
      chainAddEpochPhysCost ch.links.length ≤ physAvail ∧
      chainAddEpochSlotsCost ch.links.length ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    EpochSecretOwn block esPtr .full es ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
    let newLink : ChainEpoch :=
      { send := Chain.cedForDirection genr8r ch.dir
        recv := Chain.cedForDirection genr8r ch.dir.switch }
    let ch' : Chain :=
      { ch with
        currentEpoch := es.epoch
        nextRoot := genr8r.take 32
        links := ch.links ++ [newLink] }
    ⌜ch.addEpoch (spqrHkdfWith F) es = .ok ch'⌝ ∗
    ChainOwn block selfPtr .full ch' ∗
    ptsToUninit esPtr 0x20 ∗
    heap (physAvail - chainAddEpochPhysCost ch.links.length)
      (slotsAvail - chainAddEpochSlotsCost ch.links.length)

theorem chainAddEpochSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat) :
    (chainAddEpochSpec F heap block selfPtr esPtr ch es
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainAddEpochSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat) :
    (chainAddEpochSpec F heap block selfPtr esPtr ch es
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Arithmetic, Byte-Vector, & `VecDeque::push_back` Spatial Lemmas -/

theorem beq_false_of_ne {w : Nat} {a b : BitVec w} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.mpr fun heq => h (beq_iff_eq.mp heq)

theorem cmn1_false_of_ne_max {x : BitVec 64} (h : x ≠ 0xffffffffffffffff#64) :
    (x + BitVec.zeroExtend 64 1#12 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq
  apply h
  have hx := beq_iff_eq.mp heq
  bv_omega

@[expose] def VecTail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (len : Nat) : SepProp :=
  if cap = 0 then emp else ptsToUninit (ptr + BitVec.ofNat 64 len) (cap - len) ∗ block ptr cap

theorem spqrByteVec_body_eq (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
     else ptsTo ptr .full bs ∗
       (if Dfrac.full = .full then
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap
        else emp)) =
    (ptsTo ptr .full bs ∗ VecTail block cap ptr bs.length) := by
  by_cases hc : cap = 0
  · subst hc
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [VecTail, ptsTo_nil]
  · simp [hc, VecTail]

private theorem uninit_of_u64x4 (p w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) ⊢
      |==> ptsToUninit p 0x20 := by
  have heq :
      (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
        ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3) := by
    rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w0).length = 8#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w1).length = 8#64 from rfl,
      show p + 8#64 + 8#64 = p + 0x10#64 from addr_add_nat_add p 8 8,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w2).length = 8#64 from rfl,
      show p + 0x10#64 + 8#64 = p + 0x18#64 from addr_add_nat_add p 16 8]
    rfl
  rw [heq]
  have hlen : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3).length = 0x20 := by
    simp
  exact hlen ▸ ptsTo_uninit_of_full p _

theorem reaches_forget_es32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 w3 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x20 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (uninit_of_u64x4 p w0 w1 w2 w3))
        (bupd_frame_r _ R)))
    hk

theorem ofNat64_add {a b : Nat} (_hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem csel_slotIdx_madd {bufPtr : BitVec 64} {head len cap1 : Nat}
    (hhd : head < cap1) (hlen : len < cap1) (hcap : cap1 * 112 < 2 ^ 63) :
    let slotIdx := if head + len < cap1 then head + len else head + len - cap1
    slotIdx < cap1 ∧
    bufPtr +
      ((BitVec.ofNat 64 head + BitVec.ofNat 64 len) -
        cond (decide (BitVec.ofNat 64 head + BitVec.ofNat 64 len < BitVec.ofNat 64 cap1))
          0#64 (BitVec.ofNat 64 cap1)) * 112#64 =
      bufPtr + BitVec.ofNat 64 (slotIdx * 112) := by
  intro slotIdx
  have hslot_lt : slotIdx < cap1 := by dsimp only [slotIdx]; split <;> omega
  refine ⟨hslot_lt, ?_⟩
  rw [ofNat64_add (by omega)]
  have hidx_eq :
      BitVec.ofNat 64 (head + len) -
        cond (decide (BitVec.ofNat 64 (head + len) < BitVec.ofNat 64 cap1)) 0#64 (BitVec.ofNat 64 cap1) =
      BitVec.ofNat 64 slotIdx := by
    have hdec : decide (BitVec.ofNat 64 (head + len) < BitVec.ofNat 64 cap1) = decide (head + len < cap1) := by
      by_cases h : head + len < cap1 <;>
        simp only [h, decide_true, decide_false, decide_eq_true_iff, decide_eq_false_iff_not,
          BitVec.lt_def, BitVec.toNat_ofNat] <;> omega
    rw [hdec]; dsimp only [slotIdx]
    by_cases h : head + len < cap1
    · simp [h]
    · simp only [h, decide_false, Bool.cond_false, ite_false]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]; omega
  rw [hidx_eq]; exact madd_112_eq bufPtr (by omega)

/-- Repacks an opened `VecDequeChainEpochWithCapOwn` from its header words and body. -/
theorem pack_vecDequeWithCap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head : Nat) (links : List ChainEpoch)
    (hbnd : hdrPtr.toNat + 0x20 ≤ 2 ^ 64) (hle : links.length ≤ cap)
    (hcap63 : cap * 112 < 2 ^ 63) (hhdz : cap = 0 → head = 0) (hhdlt : 0 < cap → head < cap)
    (hne : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 8 = 0) (hbufb : bufPtr.toNat + cap * 112 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
      ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗
      (if cap = 0 then emp
       else if head + links.length ≤ cap then
         ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
         (if Dfrac.full = .full then
            ptsToUninit bufPtr (head * 112) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
              ((cap - (head + links.length)) * 112) ∗
            block bufPtr (cap * 112)
          else emp)
       else
         let firstLen := cap - head
         let wrapLen := links.length - firstLen
         ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full
           (links.take firstLen) ∗
         ChainEpochSliceOwn block bufPtr .full (links.drop firstLen) ∗
         (if Dfrac.full = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
            block bufPtr (cap * 112)
          else emp))) ⊢
    VecDequeChainEpochWithCapOwn block hdrPtr .full cap links := by
  unfold VecDequeChainEpochWithCapOwn
  apply Entails.trans _ (sepExists_intro _ head)
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_
    (pure_sepConj_intro_left ⟨hbnd, hle, hcap63, hhdz, hhdlt, hne, hal, hbufb⟩ Entails.rfl)
  sep_perm

/-- Packs `ChainOwn` after updating `currentEpoch`, `nextRoot` (`32` B), and `links`. -/
theorem pack_chain_after_addEpoch (block : BitVec 64 → Nat → SepProp)
    (selfPtr pRoot : BitVec 64) (ch : Chain) (newEpoch : BitVec 64)
    (newRoot : List (BitVec 8)) (newLinks : List ChainEpoch) (padChain : List (BitVec 8))
    (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64) (hpad : padChain.length = 4)
    (hnr_hdr_bnd : (selfPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64)
    (hroot_len : newRoot.length = 32)
    (hpRoot_ne : pRoot ≠ 0#64) (hpRoot_bnd : pRoot.toNat + 32 ≤ 2 ^ 64) :
    (VecDequeChainEpochOwn block selfPtr .full newLinks ∗
      ptsTo (selfPtr + 0x20#64) .full (leBytes64 32#64) ∗
      ptsTo (selfPtr + 0x28#64) .full (leBytes64 pRoot) ∗
      ptsTo (selfPtr + 0x30#64) .full (leBytes64 32#64) ∗
      ptsTo pRoot .full newRoot ∗ block pRoot 32 ∗
      ptsToU64 (selfPtr + 0x38#64) .full newEpoch ∗
      ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
      ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
      ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
      ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
      ptsTo (selfPtr + 0x54#64) .full padChain) ⊢
    ChainOwn block selfPtr .full
      { ch with currentEpoch := newEpoch, nextRoot := newRoot, links := newLinks } := by
  unfold ChainOwn SpqrByteVecOwn
  apply Entails.trans _ (sepExists_intro _ padChain)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hself_bnd, hpad⟩ Entails.rfl)
  have hbv :
      (ptsTo (selfPtr + 0x20#64) .full (leBytes64 32#64) ∗
        ptsTo (selfPtr + 0x28#64) .full (leBytes64 pRoot) ∗
        ptsTo (selfPtr + 0x30#64) .full (leBytes64 32#64) ∗
        ptsTo pRoot .full newRoot ∗ block pRoot 32) ⊢
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜(selfPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 ∧ newRoot.length ≤ cap ∧
          cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (selfPtr + 0x20#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (selfPtr + 0x20#64 + 8#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 0x20#64 + 16#64) .full (BitVec.ofNat 64 newRoot.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full newRoot ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 newRoot.length)
                (cap - newRoot.length) ∗
              block bufPtr cap
            else emp))) := by
    apply Entails.trans _ (sepExists_intro _ 32)
    apply Entails.trans _ (sepExists_intro _ pRoot)
    simp only [hroot_len, show ¬ (32 = 0) by decide, ite_false, ite_true, Nat.sub_self,
      ptsToUninit_zero,
      show selfPtr + 0x20#64 + 8#64 = selfPtr + 0x28#64 from addr_add_nat_add selfPtr 32 8,
      show selfPtr + 0x20#64 + 16#64 = selfPtr + 0x30#64 from addr_add_nat_add selfPtr 32 16]
    refine Entails.trans ?_
      (pure_sepConj_intro_left ⟨hnr_hdr_bnd, by omega, by decide, hpRoot_ne, hpRoot_bnd⟩
        Entails.rfl)
    sep_perm
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hbv))
  sep_perm

/-- Extracts the 112-byte uninitialized back slot from `VecDequeChainEpochWithCapOwn` when
`links.length < cap1`, together with a wand-free reassembly entailment producing
`VecDequeChainEpochOwn block hdrPtr .full (links ++ [newLink])`. -/
theorem vecDeque_reserve_back_slot (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap1 head : Nat) (links : List ChainEpoch)
    (newLink : ChainEpoch)
    (hhdr_bnd : hdrPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hlen_lt : links.length < cap1)
    (hcap_lt63 : cap1 * 112 < 2 ^ 63)
    (hhd_lt : head < cap1)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap1 * 112 ≤ 2 ^ 64) :
    let slotIdx := if head + links.length < cap1 then head + links.length else head + links.length - cap1
    let slotPtr := bufPtr + BitVec.ofNat 64 (slotIdx * 112)
    ∃ R : SepProp,
      ((if cap1 = 0 then emp
        else if head + links.length ≤ cap1 then
          ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
          (if Dfrac.full = .full then
             ptsToUninit bufPtr (head * 112) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
               ((cap1 - (head + links.length)) * 112) ∗
             block bufPtr (cap1 * 112)
           else emp)
        else
          let firstLen := cap1 - head
          let wrapLen := links.length - firstLen
          ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full
            (links.take firstLen) ∗
          ChainEpochSliceOwn block bufPtr .full (links.drop firstLen) ∗
          (if Dfrac.full = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
             block bufPtr (cap1 * 112)
           else emp)) ⊢ ptsToUninit slotPtr 112 ∗ R) ∧
      ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 (links.length + 1)) ∗
        ChainEpochOwn block slotPtr .full newLink ∗ R) ⊢
        VecDequeChainEpochOwn block hdrPtr .full (links ++ [newLink])) := by
  intro slotIdx slotPtr
  have hc_ne0 : cap1 ≠ 0 := by omega
  have hpack_after : ∀ (P : SepProp),
      (P ⊢
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 (links ++ [newLink]).length) ∗
        (if cap1 = 0 then emp
         else if head + (links ++ [newLink]).length ≤ cap1 then
           ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (links ++ [newLink]) ∗
           (if Dfrac.full = .full then
              ptsToUninit bufPtr (head * 112) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + (links ++ [newLink]).length) * 112))
                ((cap1 - (head + (links ++ [newLink]).length)) * 112) ∗ block bufPtr (cap1 * 112)
            else emp)
         else
           let firstLen := cap1 - head; let wrapLen := (links ++ [newLink]).length - firstLen
           ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ((links ++ [newLink]).take firstLen) ∗
           ChainEpochSliceOwn block bufPtr .full ((links ++ [newLink]).drop firstLen) ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗ block bufPtr (cap1 * 112)
            else emp))) →
      P ⊢ VecDequeChainEpochOwn block hdrPtr .full (links ++ [newLink]) := fun P hP => by
    rw [vecDequeChainEpochOwn_eq_exists_cap]
    apply Entails.trans _ (sepExists_intro _ cap1)
    exact Entails.trans hP (pack_vecDequeWithCap block hdrPtr bufPtr cap1 head (links ++ [newLink])
      hhdr_bnd (by simp; omega) hcap_lt63 (fun h0 => absurd h0 hc_ne0) (fun _ => hhd_lt) hbuf_ne hbuf_al hbuf_bnd)
  by_cases hlt : head + links.length < cap1
  · have hle0 : head + links.length ≤ cap1 := Nat.le_of_lt hlt
    have hslot_eq : slotPtr = bufPtr + BitVec.ofNat 64 ((head + links.length) * 112) := by
      dsimp only [slotPtr, slotIdx]; simp [hlt]
    refine ⟨ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
      ptsToUninit bufPtr (head * 112) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + (links.length + 1)) * 112))
        ((cap1 - (head + (links.length + 1))) * 112) ∗ block bufPtr (cap1 * 112), ?_, hpack_after _ ?_⟩
    · simp only [hc_ne0, hle0, ite_false, ite_true, hslot_eq]
      rw [show (cap1 - (head + links.length)) * 112 = 112 + (cap1 - (head + (links.length + 1))) * 112 by omega,
        ptsToUninit_add (by omega),
        show bufPtr + BitVec.ofNat 64 ((head + links.length) * 112) + BitVec.ofNat 64 112 =
          bufPtr + BitVec.ofNat 64 ((head + (links.length + 1)) * 112) by rw [addr_add_nat_add]; congr 2; omega]
      sep_perm
    · have hle1 : head + (links.length + 1) ≤ cap1 := by omega
      simp only [hc_ne0, List.length_append, List.length_singleton, hle1, ite_false, ite_true]
      rw [chainEpochSliceOwn_append,
        show bufPtr + BitVec.ofNat 64 (head * 112) + BitVec.ofNat 64 (links.length * 112) = slotPtr by
          rw [hslot_eq, Nat.add_mul]; exact addr_add_nat_add bufPtr (head * 112) (links.length * 112)]
      simp only [ChainEpochSliceOwn, Carbon.sepConj_emp]; sep_perm
  · by_cases heq : head + links.length = cap1
    · have hle0 : head + links.length ≤ cap1 := Nat.le_of_eq heq
      have hnot_le1 : ¬ (head + (links ++ [newLink]).length ≤ cap1) := by simp; omega
      have hslot_eq : slotPtr = bufPtr := by
        dsimp only [slotPtr, slotIdx]; simp [hlt, show head + links.length - cap1 = 0 by omega]
      refine ⟨ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (1 * 112)) ((head - 1) * 112) ∗ block bufPtr (cap1 * 112), ?_, hpack_after _ ?_⟩
      · simp only [hc_ne0, hle0, ite_false, ite_true, hslot_eq]
        rw [show cap1 - (head + links.length) = 0 by omega, Nat.zero_mul, ptsToUninit_zero,
          show head * 112 = 112 + (head - 1) * 112 by omega, ptsToUninit_add (by omega), Nat.one_mul, Carbon.emp_sepConj]
        sep_perm
      · simp only [hc_ne0, hnot_le1, ite_false, ite_true]
        rw [show (links ++ [newLink]).length - (cap1 - head) = 1 by simp; omega,
          show cap1 - head = links.length by omega, List.take_left, List.drop_left,
          List.length_append, List.length_singleton, hslot_eq]
        simp only [ChainEpochSliceOwn, Carbon.sepConj_emp]; sep_perm
    · have hnot_le0 : ¬ (head + links.length ≤ cap1) := by omega
      have hnot_le1 : ¬ (head + (links ++ [newLink]).length ≤ cap1) := by simp; omega
      let firstLen := cap1 - head; let wrapLen := links.length - firstLen
      have hslot_eq : slotPtr = bufPtr + BitVec.ofNat 64 (wrapLen * 112) := by
        dsimp only [slotPtr, slotIdx, wrapLen, firstLen]; simp [hlt]; congr 2; omega
      refine ⟨ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (links.take firstLen) ∗
        ChainEpochSliceOwn block bufPtr .full (links.drop firstLen) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ((wrapLen + 1) * 112)) ((head - (wrapLen + 1)) * 112) ∗
        block bufPtr (cap1 * 112), ?_, hpack_after _ ?_⟩
      · simp only [hc_ne0, hnot_le0, ite_false, ite_true, hslot_eq]
        rw [show (head - wrapLen) * 112 = 112 + (head - (wrapLen + 1)) * 112 by omega,
          ptsToUninit_add (by omega),
          show bufPtr + BitVec.ofNat 64 (wrapLen * 112) + BitVec.ofNat 64 112 =
            bufPtr + BitVec.ofNat 64 ((wrapLen + 1) * 112) by rw [addr_add_nat_add, Nat.add_mul, Nat.one_mul]]
        sep_perm
      · simp only [hc_ne0, hnot_le1, ite_false, ite_true]
        rw [show (links ++ [newLink]).length - firstLen = wrapLen + 1 by simp [wrapLen]; omega,
          List.take_append_of_le_length (by omega : firstLen ≤ links.length),
          List.drop_append_of_le_length (by omega : firstLen ≤ links.length),
          chainEpochSliceOwn_append, List.length_drop, show links.length - firstLen = wrapLen from rfl,
          List.length_append, List.length_singleton, ← hslot_eq]
        simp only [ChainEpochSliceOwn, Carbon.sepConj_emp]; sep_perm

end LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
