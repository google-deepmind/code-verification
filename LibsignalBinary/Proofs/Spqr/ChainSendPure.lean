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

/-!
# SPQR v1.6.0 `Chain::send_key` Pure & `VecDeque` Spatial Helpers (`LibsignalBinary.Proofs.Spqr.ChainSendPure`)

Provides the `Chain::send_key` contract specification (`chainSendKeySpec`), `epochIdx` arithmetic
identities, error-envelope packing (`pack_sendKey_err_decreased`, `pack_sendKey_err_oor`),
`VecDeque::pop_front` (`vecDeque_pop_front`), and reusable `VecDeque` element lens
(`vecDeque_focus_nth`, shared with `ChainRecvKey`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainSendPure

open Arm64
open Carbon (
  AbiSpec Dfrac SepProp Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left
  ptsTo_append ptsTo_nil ptsToUninit_add ptsToUninit_zero
)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Error ChainEpochDirection ChainEpoch Chain
  EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn ChainEpochSliceOwn
  VecDequeChainEpochOwn ChainOwn spqrErrorTag SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  SendKeyResultOwn VecDequeChainEpochWithCapOwn add_ofNat_bound addr_add_nat_add
)

/-! ## 1. `ChainSendKeyValid`, Cost Model, & `chainSendKeySpec` -/

/-- Non-panicking validity condition for `Chain::send_key`. -/
@[expose] def ChainSendKeyValid (ch : Chain) (epoch : BitVec 64) : Prop :=
  ∀ idx link, ch.epochIdx epoch = .ok idx → ch.links[idx]? = some link →
    link.send.next.length = 32 ∧ link.send.ctr ≠ 0xffffffff#32

/-- Non-panic `Except` projection of `Chain.sendKey`. -/
@[expose] def chainSendKeyExcept (F : ShaState → List (BitVec 8) → ShaState)
    (ch : Chain) (epoch : BitVec 64) :
    Except Error (Chain × (BitVec 32 × List (BitVec 8))) :=
  match ch.sendKey (spqrHkdfWith F) epoch with
  | .ok v => .ok v
  | .error (.err e) => .error e
  | .error (.panic _) => .error .stateDecode

/-- Physical heap budget required by `Chain::send_key`. -/
@[expose] def chainSendKeyPhysCost (ch : Chain) (epoch : BitVec 64) : Nat :=
  if epoch < ch.sendEpoch then 0
  else match ch.epochIdx epoch with
    | .error _ => 0
    | .ok _ => mallocPhysCost 35 + mallocPhysCost 32

/-- Slot heap budget required by `Chain::send_key`. -/
@[expose] def chainSendKeySlotsCost (ch : Chain) (epoch : BitVec 64) : Nat :=
  if epoch < ch.sendEpoch then 0
  else match ch.epochIdx epoch with
    | .error _ => 0
    | .ok _ => mallocSlotsCost 35 + mallocSlotsCost 32

/-- AAPCS64 contract for `spqrChainSendKeySym`
(`Chain::send_key(&mut self @ x0, epoch @ x1, sret @ x8)`). -/
@[expose] def chainSendKeySpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed : Nat) :
    AbiSpec where
  stackNeed := 384 + concatStackNeed + hkdfStackNeed + allocStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = epoch ∧
      rb.x8 = sretPtr ∧
      sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      ChainSendKeyValid ch epoch ∧
      chainSendKeyPhysCost ch epoch ≤ physAvail ∧
      chainSendKeySlotsCost ch epoch ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    ptsToUninit sretPtr 0x28 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    match chainSendKeyExcept F ch epoch with
    | .ok (ch', out) =>
      ⌜ch.sendKey (spqrHkdfWith F) epoch = .ok (ch', out)⌝ ∗
      ChainOwn block selfPtr .full ch' ∗
      SendKeyResultOwn block sretPtr .full (.ok out) ∗
      heap (physAvail - chainSendKeyPhysCost ch epoch)
        (slotsAvail - chainSendKeySlotsCost ch epoch)
    | .error err =>
      ⌜ch.sendKey (spqrHkdfWith F) epoch = .error (.err err)⌝ ∗
      ChainOwn block selfPtr .full ch ∗
      SendKeyResultOwn block sretPtr .full (.error err) ∗
      heap (physAvail - chainSendKeyPhysCost ch epoch)
        (slotsAvail - chainSendKeySlotsCost ch epoch)

theorem chainSendKeySpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed : Nat) :
    (chainSendKeySpec F heap block selfPtr sretPtr ch epoch
      physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainSendKeySpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed : Nat) :
    (chainSendKeySpec F heap block selfPtr sretPtr ch epoch
      physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure `epochIdx`, `clearSendNextPrefix`, & `mvn`/`add` Arithmetic Lemmas -/

theorem length_clearSendNextPrefix : ∀ (n : Nat) (xs : List ChainEpoch),
    (Chain.clearSendNextPrefix n xs).length = xs.length
  | 0, xs => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by simp [Chain.clearSendNextPrefix, length_clearSendNextPrefix n xs]

theorem clearSendNextPrefix_one : ∀ (xs : List ChainEpoch),
    Chain.clearSendNextPrefix 1 xs =
      match xs with
      | [] => []
      | x :: rest => { x with send := x.send.clearNext } :: rest
  | [] => rfl
  | _ :: _ => rfl

theorem sendKey_target_link_eq {ch : Chain} {epoch : BitVec 64} {idx0 : Nat}
    (hidx0 : idx0 < ch.links.length) :
    let (self1, epochIndex) :=
      if ch.sendEpoch != epoch then
        let dropCount := idx0 - EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH
        let epochIndex' := idx0 - dropCount
        let links1 := ch.links.drop dropCount
        let links2 := Chain.clearSendNextPrefix epochIndex' links1
        ({ ch with sendEpoch := epoch, links := links2 }, epochIndex')
      else
        (ch, idx0)
    epochIndex < self1.links.length ∧ self1.links[epochIndex]? = ch.links[idx0]? := by
  dsimp only [EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH]
  by_cases hne : (ch.sendEpoch != epoch) = true
  · simp only [hne, ↓reduceIte]
    by_cases hz : idx0 = 0
    · subst hz
      simp [Chain.clearSendNextPrefix, hidx0]
    · have h1 : idx0 - (idx0 - 1) = 1 := by omega
      rw [h1]
      have hdrop_len : (ch.links.drop (idx0 - 1)).length = ch.links.length - (idx0 - 1) :=
        List.length_drop
      refine ⟨by rw [length_clearSendNextPrefix]; omega, ?_⟩
      rcases hdl : ch.links.drop (idx0 - 1) with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
      · exfalso; rw [hdl] at hdrop_len; simp at hdrop_len; omega
      · exfalso; rw [hdl] at hdrop_len; simp at hdrop_len; omega
      · rw [clearSendNextPrefix_one]
        have hget : (ch.links.drop (idx0 - 1))[1]? = some x1 := by simp [hdl]
        rw [List.getElem?_drop, show idx0 - 1 + 1 = idx0 by omega] at hget
        simp [hget]
  · simp only [hne, Bool.false_eq_true, ↓reduceIte, and_true]
    exact hidx0

theorem mvn_add_epochIdx {curEp epoch : BitVec 64} {linksLen : Nat}
    (hle : epoch ≤ curEp)
    (hback : (curEp - epoch).toNat < linksLen)
    (hlen64 : linksLen < 2 ^ 64) :
    BitVec.ofNat 64 linksLen + ~~~(curEp - epoch) =
      BitVec.ofNat 64 (linksLen - 1 - (curEp - epoch).toNat) := by
  have hll : (BitVec.ofNat 64 linksLen).toNat = linksLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  have hres : (BitVec.ofNat 64 (linksLen - 1 - (curEp - epoch).toNat)).toNat =
      linksLen - 1 - (curEp - epoch).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have _ := hle
  bv_omega

/-! ## 3. `SendKeyResultOwn` Error Packing Lemmas -/

private theorem pack_sendKey_err_base (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (tag : BitVec 8)
    (pad7 w16 w24 tail8 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hp7 : pad7.length = 7) (hw16 : w16.length = 8) (hw24 : w24.length = 8)
    (ht8 : tail8.length = 8)
    (herr_own : ptsTo (sretPtr + 8#64) .full ([tag] ++ pad7 ++ w16 ++ w24) ⊢
      SpqrErrorOwn (sretPtr + 8#64) .full err) :
    (ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 8#64) .full [tag] ∗
      ptsTo (sretPtr + 9#64) .full pad7 ∗
      ptsTo (sretPtr + 0x10#64) .full w16 ∗
      ptsTo (sretPtr + 0x18#64) .full w24 ∗
      ptsTo (sretPtr + 0x20#64) .full tail8) ⊢
    SendKeyResultOwn block sretPtr .full (.error err) := by
  have hjoin :
      (ptsTo (sretPtr + 8#64) .full [tag] ∗ ptsTo (sretPtr + 9#64) .full pad7 ∗
        ptsTo (sretPtr + 0x10#64) .full w16 ∗ ptsTo (sretPtr + 0x18#64) .full w24) =
      ptsTo (sretPtr + 8#64) .full ([tag] ++ pad7 ++ w16 ++ w24) := by
    rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by simp [hp7, hw16, hw24]),
      show sretPtr + 8#64 + BitVec.ofNat 64 ([tag] : List (BitVec 8)).length = sretPtr + 9#64 from
        addr_add_nat_add sretPtr 8 1,
      ptsTo_append (by simp [hp7, hw16, hw24]),
      show sretPtr + 9#64 + BitVec.ofNat 64 pad7.length = sretPtr + 0x10#64 by
        rw [hp7]; exact addr_add_nat_add sretPtr 9 7,
      ptsTo_append (by simp [hw16, hw24]),
      show sretPtr + 0x10#64 + BitVec.ofNat 64 w16.length = sretPtr + 0x18#64 by
        rw [hw16]; exact addr_add_nat_add sretPtr 16 8]
  unfold SendKeyResultOwn
  apply Entails.trans _ (sepExists_intro _ tail8)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hsret_bnd, ht8⟩ Entails.rfl)
  rw [← hjoin] at herr_own
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ herr_own))
  change _ ⊢ ptsTo sretPtr .full (leBytes64 1#64) ∗ _
  sep_perm

private theorem extract8_of_err_bs {tag : BitVec 8} {pad7 w16 w24 : List (BitVec 8)}
    (hp7 : pad7.length = 7) (hw16 : w16.length = 8) :
    ([tag] ++ pad7 ++ w16 ++ w24).extract 8 16 = w16 := by
  rw [List.extract_eq_take_drop,
    show [tag] ++ pad7 ++ w16 ++ w24 = ([tag] ++ pad7) ++ (w16 ++ w24) by simp [List.append_assoc],
    List.drop_append, show ([tag] ++ pad7).length = 8 by simp [hp7], Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le (by simp [hp7]), List.nil_append,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Packs `SendKeyResultOwn ... (.error (.sendKeyEpochDecreased sendEp ep))`. -/
theorem pack_sendKey_err_decreased (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (sendEp ep : BitVec 64)
    (pad7 tail8 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hp7 : pad7.length = 7) (ht8 : tail8.length = 8) :
    (ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 8#64) .full [13#8] ∗
      ptsTo (sretPtr + 9#64) .full pad7 ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 sendEp) ∗
      ptsTo (sretPtr + 0x18#64) .full (leBytes64 ep) ∗
      ptsTo (sretPtr + 0x20#64) .full tail8) ⊢
    SendKeyResultOwn block sretPtr .full (.error (.sendKeyEpochDecreased sendEp ep)) := by
  refine pack_sendKey_err_base block sretPtr (.sendKeyEpochDecreased sendEp ep) 13#8
    pad7 (leBytes64 sendEp) (leBytes64 ep) tail8 hsret_bnd hp7 (by simp) (by simp) ht8 ?_
  unfold SpqrErrorOwn
  apply Entails.trans _ (sepExists_intro _ ([13#8] ++ pad7 ++ leBytes64 sendEp ++ leBytes64 ep))
  have hm : SpqrErrorBytesMatch ([13#8] ++ pad7 ++ leBytes64 sendEp ++ leBytes64 ep)
      (.sendKeyEpochDecreased sendEp ep) :=
    ⟨by simp [hp7], by simp [spqrErrorTag], extract8_of_err_bs hp7 (by simp), by
      rw [List.extract_eq_take_drop, List.drop_append,
        show ([13#8] ++ pad7 ++ leBytes64 sendEp).length = 16 by simp [hp7],
        Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by simp [hp7]),
        List.nil_append, List.take_of_length_le (by simp)]⟩
  refine Entails.trans ?_
    (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 8) (n2 := 24) (by omega), hm⟩ Entails.rfl)
  dsimp only; rw [Carbon.sepConj_emp]; sep_perm

/-- Packs `SendKeyResultOwn ... (.error (.epochOutOfRange ep))`. -/
theorem pack_sendKey_err_oor (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (ep : BitVec 64)
    (pad7 pad8 tail8 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hp7 : pad7.length = 7) (hp8 : pad8.length = 8) (ht8 : tail8.length = 8) :
    (ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 8#64) .full [4#8] ∗
      ptsTo (sretPtr + 9#64) .full pad7 ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 ep) ∗
      ptsTo (sretPtr + 0x18#64) .full pad8 ∗
      ptsTo (sretPtr + 0x20#64) .full tail8) ⊢
    SendKeyResultOwn block sretPtr .full (.error (.epochOutOfRange ep)) := by
  refine pack_sendKey_err_base block sretPtr (.epochOutOfRange ep) 4#8
    pad7 (leBytes64 ep) pad8 tail8 hsret_bnd hp7 (by simp) hp8 ht8 ?_
  unfold SpqrErrorOwn
  apply Entails.trans _ (sepExists_intro _ ([4#8] ++ pad7 ++ leBytes64 ep ++ pad8))
  have hm : SpqrErrorBytesMatch ([4#8] ++ pad7 ++ leBytes64 ep ++ pad8) (.epochOutOfRange ep) :=
    ⟨by simp [hp7, hp8], by simp [spqrErrorTag], extract8_of_err_bs hp7 (by simp)⟩
  refine Entails.trans ?_
    (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 8) (n2 := 24) (by omega), hm⟩ Entails.rfl)
  dsimp only; rw [Carbon.sepConj_emp]; sep_perm

theorem split_bytes32_as_u128x2 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
    List.drop_zero, ← List.take_add, List.take_of_length_le (by omega)]

/-- Packs `SendKeyResultOwn ... (.ok (ctr, outKey))` from the `stp`/`str` writes at `0x1e4..0x1f4`. -/
theorem pack_sendKey_ok (block : BitVec 64 → Nat → SepProp)
    (sretPtr outBufPtr : BitVec 64) (ctr : BitVec 32) (outKey pad4 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hp4 : pad4.length = 4)
    (hkey_len : outKey.length = 32)
    (hbuf_ne : outBufPtr ≠ 0#64)
    (hbuf_bnd : outBufPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes32 ctr) ∗
      ptsTo (sretPtr + 0x0c#64) .full pad4 ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 32#64 ++ leBytes64 outBufPtr) ∗
      ptsTo (sretPtr + 0x20#64) .full (leBytes64 32#64) ∗
      ptsTo outBufPtr .full outKey ∗
      block outBufPtr 32) ⊢
    SendKeyResultOwn block sretPtr .full (.ok (ctr, outKey)) := by
  have hsplit10 :
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 32#64 ++ leBytes64 outBufPtr) =
      (ptsToU64 (sretPtr + 0x10#64) .full 32#64 ∗
        ptsToU64 (sretPtr + 0x10#64 + 8#64) .full outBufPtr) := by
    rw [ptsTo_append (by simp)]
    rfl
  have hvec_bnd : (sretPtr + 0x10#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 16) (n2 := 24) (by omega)
  have hphi_vec : (sretPtr + 0x10#64).toNat + 24 ≤ 2 ^ 64 ∧
      outKey.length ≤ 32 ∧ (32 : Nat) < 2 ^ 63 ∧
      outBufPtr ≠ 0#64 ∧ outBufPtr.toNat + 32 ≤ 2 ^ 64 :=
    ⟨hvec_bnd, by omega, by decide, hbuf_ne, hbuf_bnd⟩
  have hvec :
      (ptsTo (sretPtr + 0x10#64) .full (leBytes64 32#64 ++ leBytes64 outBufPtr) ∗
        ptsTo (sretPtr + 0x20#64) .full (leBytes64 32#64) ∗
        ptsTo outBufPtr .full outKey ∗
        block outBufPtr 32) ⊢
      SpqrByteVecOwn block (sretPtr + 0x10#64) .full outKey := by
    rw [hsplit10,
      show sretPtr + 0x20#64 = (sretPtr + 0x10#64) + 16#64 from
        (addr_add_nat_add sretPtr 16 16).symm]
    unfold SpqrByteVecOwn
    apply Entails.trans _ (sepExists_intro _ 32)
    apply Entails.trans _ (sepExists_intro _ outBufPtr)
    refine Entails.trans ?_ (pure_sepConj_intro_left hphi_vec Entails.rfl)
    simp only [hkey_len, show ¬ (32 = 0) by decide, Nat.sub_self, ptsToUninit_zero,
      ite_false, ite_true, Carbon.emp_sepConj]
    sep_perm
  unfold SendKeyResultOwn
  apply Entails.trans _ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hsret_bnd, hp4⟩ Entails.rfl)
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hvec)))
  change _ ⊢ ptsTo sretPtr .full (leBytes64 0#64) ∗
    ptsTo (sretPtr + 8#64) .full (leBytes32 ctr) ∗
    ptsTo (sretPtr + 0x0c#64) .full pad4 ∗ _
  sep_perm

/-! ## 4. `VecDequeAt`, `VecDeque::pop_front`, & Reusable `vecDeque_focus_nth` Lens -/

/-- `VecDeque<ChainEpoch>` with explicit `(cap, head, bufPtr)` exposed (for ring-buffer loops
where `head` and `bufPtr` remain in registers across iterations). -/
@[expose] def VecDequeAt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head : Nat) (links : List ChainEpoch) : SepProp :=
  ⌜hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
    links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
    (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
    bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
  ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗
  (if cap = 0 then emp
   else
     (if head + links.length ≤ cap then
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
         else emp)))

theorem vecDequeWithCap_eq_exists_at (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (links : List ChainEpoch) :
    VecDequeChainEpochWithCapOwn block hdrPtr .full cap links =
      (∃ₛ head : Nat, ∃ₛ bufPtr : BitVec 64,
        VecDequeAt block hdrPtr bufPtr cap head links) := rfl

theorem pack_vecDequeWithCap_of_at (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head : Nat) (links : List ChainEpoch) :
    VecDequeAt block hdrPtr bufPtr cap head links ⊢
      VecDequeChainEpochWithCapOwn block hdrPtr .full cap links := by
  rw [vecDequeWithCap_eq_exists_at]
  apply Entails.trans _
    (sepExists_intro (fun h => ∃ₛ b : BitVec 64, VecDequeAt block hdrPtr b cap h links) head)
  exact sepExists_intro (fun b => VecDequeAt block hdrPtr b cap head links) bufPtr

theorem pack_vecDequeOwn_of_at (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head : Nat) (links : List ChainEpoch) :
    VecDequeAt block hdrPtr bufPtr cap head links ⊢
      VecDequeChainEpochOwn block hdrPtr .full links := by
  rw [LibsignalBinary.Proofs.Spqr.ChainDefs.vecDequeChainEpochOwn_eq_exists_cap]
  apply Entails.trans _ (sepExists_intro _ cap)
  exact pack_vecDequeWithCap_of_at block hdrPtr bufPtr cap head links

private theorem list_drop_set_lt {α : Type} :
    ∀ (xs : List α) (n i : Nat) (v : α), i < n → (xs.set i v).drop n = xs.drop n
  | [], _, _, _, _ => rfl
  | _ :: _, 0, _, _, h => by omega
  | _ :: xs, n + 1, 0, _, _ => rfl
  | _ :: xs, n + 1, i + 1, v, h => list_drop_set_lt xs n i v (by omega)

private theorem list_drop_set_ge {α : Type} :
    ∀ (xs : List α) (n i : Nat) (v : α), n ≤ i →
      (xs.set i v).drop n = (xs.drop n).set (i - n) v
  | xs, 0, i, v, _ => by simp
  | [], _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, h => by omega
  | _ :: xs, n + 1, i + 1, v, h => by
    simp only [List.set, List.drop, Nat.succ_sub_succ_eq_sub]
    exact list_drop_set_ge xs n i v (by omega)

/-- Focuses element `idx` of a contiguous `ChainEpochSliceOwn`, yielding a wand-free lens. -/
theorem chainEpochSliceOwn_focus_nth (block : BitVec 64 → Nat → SepProp) :
    ∀ (xs : List ChainEpoch) (idx : Nat) (basePtr : BitVec 64),
      ∀ {x : ChainEpoch}, xs[idx]? = some x →
        ∃ R : SepProp,
          (ChainEpochSliceOwn block basePtr .full xs ⊢
            ChainEpochOwn block (basePtr + BitVec.ofNat 64 (idx * 112)) .full x ∗ R) ∧
          (∀ x' : ChainEpoch,
            (ChainEpochOwn block (basePtr + BitVec.ofNat 64 (idx * 112)) .full x' ∗ R) ⊢
              ChainEpochSliceOwn block basePtr .full (xs.set idx x'))
  | [], _, _, _, h => by simp at h
  | x0 :: rest, 0, basePtr, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨ChainEpochSliceOwn block (basePtr + 0x70#64) .full rest, ?_, ?_⟩
    · simp [ChainEpochSliceOwn]; exact Entails.rfl
    · intro x'; simp [ChainEpochSliceOwn]; exact Entails.rfl
  | x0 :: rest, k + 1, basePtr, x, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨R0, hex, hrep⟩ := chainEpochSliceOwn_focus_nth block rest k (basePtr + 0x70#64) h
    have hadj : basePtr + 0x70#64 + BitVec.ofNat 64 (k * 112) =
        basePtr + BitVec.ofNat 64 ((k + 1) * 112) := by
      rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, addr_add_nat_add]
      congr 2; omega
    refine ⟨ChainEpochOwn block basePtr .full x0 ∗ R0, ?_, ?_⟩
    · dsimp only [ChainEpochSliceOwn]
      refine Entails.trans (sepConj_mono_right _ hex) ?_
      rw [hadj]; sep_perm
    · intro x'
      dsimp only [ChainEpochSliceOwn, List.set]
      refine Entails.trans ?_ (sepConj_mono_right _ (hrep x'))
      rw [hadj]; sep_perm

/-- Reusable wand-free lens focusing `links[idx]` inside `VecDequeAt`, preserving `(cap, head, bufPtr)`. -/
theorem vecDequeAt_focus_nth (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head idx : Nat) (links : List ChainEpoch)
    {link : ChainEpoch}
    (hhdr_bnd : hdrPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hlen_le : links.length ≤ cap)
    (hcap_lt63 : cap * 112 < 2 ^ 63)
    (hhd_lt : head < cap)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hget : links[idx]? = some link) :
    let elemIdx := if head + idx < cap then head + idx else head + idx - cap
    let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
    elemIdx < cap ∧
    ∃ R : SepProp,
      ((if cap = 0 then emp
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
           else emp)) ⊢ ChainEpochOwn block elemPtr .full link ∗ R) ∧
      (∀ link' : ChainEpoch,
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗
          ChainEpochOwn block elemPtr .full link' ∗ R) ⊢
          VecDequeAt block hdrPtr bufPtr cap head (links.set idx link')) := by
  intro elemIdx elemPtr
  have hidx_lt : idx < links.length := (List.getElem?_eq_some_iff.mp hget).1
  have hc_ne0 : cap ≠ 0 := by omega
  have helem_lt : elemIdx < cap := by dsimp only [elemIdx]; split <;> omega
  have hphi_s : ∀ link' : ChainEpoch,
      hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ (links.set idx link').length ≤ cap ∧
      cap * 112 < 2 ^ 63 ∧ (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64 := fun _ =>
    ⟨hhdr_bnd, by simpa [List.length_set] using hlen_le, hcap_lt63,
      fun h0 => absurd h0 hc_ne0, fun _ => hhd_lt, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have h_elem_front : head + idx < cap →
      elemPtr = bufPtr + BitVec.ofNat 64 (head * 112) + BitVec.ofNat 64 (idx * 112) := fun h => by
    dsimp only [elemPtr, elemIdx]; simp only [h, ↓reduceIte]; rw [Nat.add_mul, addr_add_nat_add]
  refine ⟨helem_lt, ?_⟩
  by_cases hnw : head + links.length ≤ cap
  · have helem_eq := h_elem_front (by omega)
    obtain ⟨Rs, hex, hrep⟩ :=
      chainEpochSliceOwn_focus_nth block links idx (bufPtr + BitVec.ofNat 64 (head * 112)) hget
    refine ⟨Rs ∗ ptsToUninit bufPtr (head * 112) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
        ((cap - (head + links.length)) * 112) ∗ block bufPtr (cap * 112), ?_, fun link' => ?_⟩
    · simp only [hc_ne0, hnw, ite_false, ite_true, helem_eq]
      exact Entails.trans (sepConj_mono_left _ hex) (by sep_perm)
    · unfold VecDequeAt
      refine Entails.trans ?_ (pure_sepConj_intro_left (hphi_s link') Entails.rfl)
      simp only [List.length_set, hc_ne0, hnw, ite_false, ite_true, helem_eq]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_left _ (hrep link'))))))
  · let firstLen := cap - head
    let wrapLen := links.length - firstLen
    by_cases hlt_f : idx < firstLen
    · have helem_eq := h_elem_front (by omega)
      obtain ⟨Rs, hex, hrep⟩ := chainEpochSliceOwn_focus_nth block (links.take firstLen) idx
        (bufPtr + BitVec.ofNat 64 (head * 112)) (by rw [List.getElem?_take_of_lt hlt_f]; exact hget)
      refine ⟨Rs ∗ ChainEpochSliceOwn block bufPtr .full (links.drop firstLen) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
        block bufPtr (cap * 112), ?_, fun link' => ?_⟩
      · simp only [hc_ne0, hnw, ite_false, ite_true, helem_eq]
        exact Entails.trans (sepConj_mono_left _ hex) (by sep_perm)
      · unfold VecDequeAt
        refine Entails.trans ?_ (pure_sepConj_intro_left (hphi_s link') Entails.rfl)
        simp only [List.length_set, hc_ne0, hnw, ite_false, ite_true, helem_eq]
        dsimp only [firstLen, wrapLen]
        rw [List.take_set, list_drop_set_lt links (cap - head) idx link' hlt_f]
        exact Entails.trans (by sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_left _ (hrep link'))))))
    · let wIdx := idx - firstLen
      have helem_eq : elemPtr = bufPtr + BitVec.ofNat 64 (wIdx * 112) := by
        dsimp only [elemPtr, elemIdx, wIdx, firstLen]
        simp only [show ¬ (head + idx < cap) by omega, ↓reduceIte]; congr 2; omega
      obtain ⟨Rs, hex, hrep⟩ := chainEpochSliceOwn_focus_nth block (links.drop firstLen) wIdx bufPtr
        (by rw [List.getElem?_drop, show firstLen + wIdx = idx by omega]; exact hget)
      refine ⟨ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full
          (links.take firstLen) ∗ Rs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
        block bufPtr (cap * 112), ?_, fun link' => ?_⟩
      · simp only [hc_ne0, hnw, ite_false, ite_true, helem_eq]
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hex)) (by sep_perm)
      · unfold VecDequeAt
        refine Entails.trans ?_ (pure_sepConj_intro_left (hphi_s link') Entails.rfl)
        simp only [List.length_set, hc_ne0, hnw, ite_false, ite_true, helem_eq]
        dsimp only [firstLen, wrapLen]
        rw [List.take_set_of_le (by omega : cap - head ≤ idx),
          list_drop_set_ge links (cap - head) idx link' (by omega)]
        exact Entails.trans (by sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hrep link')))))))

/-- Reusable wand-free lens focusing `links[idx]` inside `VecDequeChainEpochWithCapOwn`
(shared between `ChainSend` and `ChainRecvKey`). -/
theorem vecDeque_focus_nth (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head idx : Nat) (links : List ChainEpoch)
    {link : ChainEpoch}
    (hhdr_bnd : hdrPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hlen_le : links.length ≤ cap)
    (hcap_lt63 : cap * 112 < 2 ^ 63)
    (hhd_lt : head < cap)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hget : links[idx]? = some link) :
    let elemIdx := if head + idx < cap then head + idx else head + idx - cap
    let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
    elemIdx < cap ∧
    ∃ R : SepProp,
      ((if cap = 0 then emp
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
           else emp)) ⊢ ChainEpochOwn block elemPtr .full link ∗ R) ∧
      (∀ link' : ChainEpoch,
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗
          ChainEpochOwn block elemPtr .full link' ∗ R) ⊢
          VecDequeChainEpochWithCapOwn block hdrPtr .full cap (links.set idx link')) := by
  obtain ⟨hlt, R, hex, hrep⟩ :=
    vecDequeAt_focus_nth block hdrPtr bufPtr cap head idx links
      hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hget
  exact ⟨hlt, R, hex, fun link' =>
    Entails.trans (hrep link') (pack_vecDequeWithCap_of_at block hdrPtr bufPtr cap head _)⟩

/-- Pops the front `ChainEpoch` `e` from `VecDequeAt block hdrPtr bufPtr cap head (e :: rest)`,
returning its `ChainEpochOwn` at `bufPtr + head * 112` and a wand-free reassembly entailment
from `ptsToUninit (bufPtr + head * 112) 112` to `VecDequeAt ... head' rest`. -/
theorem vecDeque_pop_front (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head : Nat) (e : ChainEpoch) (rest : List ChainEpoch)
    (hhdr_bnd : hdrPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hlen_le : (e :: rest).length ≤ cap)
    (hcap_lt63 : cap * 112 < 2 ^ 63)
    (hhd_lt : head < cap)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64) :
    let head' := if head + 1 < cap then head + 1 else 0
    let frontPtr := bufPtr + BitVec.ofNat 64 (head * 112)
    head' < cap ∧
    ∃ R : SepProp,
      ((if cap = 0 then emp
        else if head + (e :: rest).length ≤ cap then
          ChainEpochSliceOwn block frontPtr .full (e :: rest) ∗
          (if Dfrac.full = .full then
             ptsToUninit bufPtr (head * 112) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + (e :: rest).length) * 112))
               ((cap - (head + (e :: rest).length)) * 112) ∗
             block bufPtr (cap * 112)
           else emp)
        else
          let firstLen := cap - head
          let wrapLen := (e :: rest).length - firstLen
          ChainEpochSliceOwn block frontPtr .full ((e :: rest).take firstLen) ∗
          ChainEpochSliceOwn block bufPtr .full ((e :: rest).drop firstLen) ∗
          (if Dfrac.full = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
             block bufPtr (cap * 112)
           else emp)) ⊢ ChainEpochOwn block frontPtr .full e ∗ R) ∧
      ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head') ∗
        ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsToUninit frontPtr 112 ∗ R) ⊢
        VecDequeAt block hdrPtr bufPtr cap head' rest) := by
  intro head' frontPtr
  have hc_ne0 : cap ≠ 0 := by simp [List.length_cons] at hlen_le; omega
  have hhd'_lt : head' < cap := by dsimp only [head']; split <;> omega
  have hphi' : hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ rest.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      (cap = 0 → head' = 0) ∧ (0 < cap → head' < cap) ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64 :=
    ⟨hhdr_bnd, by simp [List.length_cons] at hlen_le; omega, hcap_lt63,
      fun h0 => absurd h0 hc_ne0, fun _ => hhd'_lt, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have h_adj : head + 1 < cap → frontPtr + 0x70#64 = bufPtr + BitVec.ofNat 64 (head' * 112) := fun h => by
    dsimp only [frontPtr, head']; simp only [h, ↓reduceIte]
    rw [Nat.add_mul, Nat.one_mul, show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, addr_add_nat_add]
  have h_merge_slot : ∀ {w : Nat}, w ≤ head →
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (w * 112)) ((head - w) * 112) ∗ ptsToUninit frontPtr 112) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (w * 112)) ((head + 1 - w) * 112) := fun {w} hw => by
    have hf : frontPtr = bufPtr + BitVec.ofNat 64 (w * 112) + BitVec.ofNat 64 ((head - w) * 112) := by
      dsimp only [frontPtr]; rw [addr_add_nat_add, ← Nat.add_mul, Nat.add_sub_of_le hw]
    rw [hf, ← ptsToUninit_add (by omega), show (head - w) * 112 + 112 = (head + 1 - w) * 112 by omega]
  refine ⟨hhd'_lt, ?_⟩
  by_cases hnw : head + (e :: rest).length ≤ cap
  · by_cases hlt1 : head + 1 < cap
    · have hhd'_eq : head' = head + 1 := by dsimp only [head']; simp [hlt1]
      have hnw' : head' + rest.length ≤ cap := by simp [List.length_cons] at hnw; omega
      have hsum_eq : head + (e :: rest).length = head' + rest.length := by simp [List.length_cons, hhd'_eq]; omega
      refine ⟨ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head' * 112)) .full rest ∗
        ptsToUninit bufPtr (head * 112) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ((head' + rest.length) * 112))
          ((cap - (head' + rest.length)) * 112) ∗ block bufPtr (cap * 112), ?_, ?_⟩
      · simp only [hc_ne0, hnw, ite_false, ite_true]
        simp only [ChainEpochSliceOwn, h_adj hlt1, hsum_eq]; sep_perm
      · unfold VecDequeAt; refine Entails.trans ?_ (pure_sepConj_intro_left hphi' Entails.rfl)
        simp only [hc_ne0, hnw', ite_false, ite_true]
        have hm := h_merge_slot (Nat.zero_le head); simp only [Nat.zero_mul, Nat.sub_zero, BitVec.add_zero] at hm
        rw [hhd'_eq, ← hm]; sep_perm
    · have hhd_cap : head + 1 = cap := by omega
      have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by simp [List.length_cons] at hnw; omega)
      subst hrest_nil
      have hhd'_eq : head' = 0 := by dsimp only [head']; simp [hlt1]
      refine ⟨ptsToUninit bufPtr (head * 112) ∗ block bufPtr (cap * 112), ?_, ?_⟩
      · simp only [hc_ne0, hnw, ite_false, ite_true, ChainEpochSliceOwn, Carbon.sepConj_emp]
        rw [show head + [e].length = cap by simp [hhd_cap], Nat.sub_self, Nat.zero_mul,
          ptsToUninit_zero, Carbon.emp_sepConj]; sep_perm
      · unfold VecDequeAt; refine Entails.trans ?_ (pure_sepConj_intro_left hphi' Entails.rfl)
        have hnw' : head' + ([] : List ChainEpoch).length ≤ cap := by simp [hhd'_eq]
        simp only [hc_ne0, hnw', ite_false, ite_true]
        rw [hhd'_eq]
        simp only [ChainEpochSliceOwn, List.length_nil, Nat.zero_mul,
          Nat.add_zero, Nat.sub_zero, BitVec.add_zero, ptsToUninit_zero, Carbon.emp_sepConj]
        have hm := h_merge_slot (Nat.zero_le head)
        simp only [Nat.zero_mul, Nat.sub_zero, BitVec.add_zero, hhd_cap] at hm
        rw [← hm]; sep_perm
  · by_cases hlt1 : head + 1 < cap
    · have hhd'_eq : head' = head + 1 := by dsimp only [head']; simp [hlt1]
      have hnw' : ¬ (head' + rest.length ≤ cap) := by simp [List.length_cons] at hnw; omega
      let k := cap - (head + 1)
      have hf0 : cap - head = k + 1 := by omega
      have hw_eq : (e :: rest).length - (cap - head) = rest.length - k := by rw [hf0, List.length_cons]; omega
      let wrapLen := rest.length - k
      have hw_le_hd : wrapLen ≤ head := by dsimp only [wrapLen, k]; simp [List.length_cons] at hlen_le hnw; omega
      refine ⟨ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head' * 112)) .full (rest.take k) ∗
        ChainEpochSliceOwn block bufPtr .full (rest.drop k) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
        block bufPtr (cap * 112), ?_, ?_⟩
      · simp only [hc_ne0, hnw, ite_false, ite_true]
        rw [show (e :: rest).take (cap - head) = e :: rest.take k by rw [hf0]; rfl,
          show (e :: rest).drop (cap - head) = rest.drop k by rw [hf0]; rfl, hw_eq]
        dsimp only [ChainEpochSliceOwn]; rw [h_adj hlt1]; sep_perm
      · unfold VecDequeAt; refine Entails.trans ?_ (pure_sepConj_intro_left hphi' Entails.rfl)
        simp only [hc_ne0, hnw', ite_false, ite_true]
        have hk_eq : cap - head' = k := by dsimp only [k]; omega
        rw [hk_eq, show rest.length - k = wrapLen from rfl, hhd'_eq, ← h_merge_slot hw_le_hd]
        sep_perm
    · have hhd_cap : head + 1 = cap := by omega
      have hhd'_eq : head' = 0 := by dsimp only [head']; simp [hlt1]
      have hnw' : head' + rest.length ≤ cap := by simp [List.length_cons] at hlen_le; omega
      have hrest_le_hd : rest.length ≤ head := by simp [List.length_cons] at hlen_le; omega
      refine ⟨ChainEpochSliceOwn block bufPtr .full rest ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (rest.length * 112)) ((head - rest.length) * 112) ∗
        block bufPtr (cap * 112), ?_, ?_⟩
      · simp only [hc_ne0, hnw, ite_false, ite_true]
        rw [show cap - head = 1 by omega, show (e :: rest).length - 1 = rest.length by rw [List.length_cons]; omega]
        simp only [List.take, List.drop, ChainEpochSliceOwn, Carbon.sepConj_emp]; sep_perm
      · unfold VecDequeAt; refine Entails.trans ?_ (pure_sepConj_intro_left hphi' Entails.rfl)
        simp only [hc_ne0, hnw', ite_false, ite_true]
        rw [hhd'_eq]
        simp only [Nat.zero_mul, Nat.zero_add, ptsToUninit_zero, BitVec.add_zero, Carbon.emp_sepConj]
        have hm := h_merge_slot hrest_le_hd; rw [hhd_cap] at hm
        rw [← hm]; sep_perm

end LibsignalBinary.Proofs.Spqr.ChainSendPure
