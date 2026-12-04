/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import

/-!
# ARMv8 AES-256 Round-Key Bridges, `inv_expanded_keys::<15>`, & `Decryptor<Aes256>` Drop Glue

Proves layout-generic `AbiCallOk` contracts in `GeneratedLean.ProtocolAtoms`
(`LibsignalBinary`) for:
1. `roundKeys15At` ↔ `ptsTo` / `ptsToUninit` byte-slice bridges,
2. `aes::armv8::expand::inv_expanded_keys::<15>` (`30` insns, `stackNeed := 0`),
3. `core::ptr::drop_glue::<cbc::decrypt::Decryptor<aes::autodetect::Aes256>>` (`55` insns,
   `stackNeed := 16`, hardware branch `features_aes::STORAGE = 1#8`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk Reaches ExecAt
  regsOwn StackBelow ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit Entails
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtom
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  u32OfBytesLE bytesToU32LE u32ToBytesLE u128OfU32sLE
  bytesToU128LE u128ToBytesLE armv8InvExpandedKeys roundKeys15Bytes roundKeys15At
)

attribute [local irreducible] evalAesOp

/-- Short alias for the monomorphized `aes::armv8::expand::inv_expanded_keys::<15>` code atom. -/
abbrev armv8InvExpandedKeysAtom : Carbon.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for `core::ptr::drop_glue::<Decryptor<Aes256>>` in `signal_crypto`. -/
abbrev dropDecryptorAes256Atom : Carbon.ObjLink.CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtom

/-! ## 1. `roundKeys15At` ↔ `ptsTo` / `ptsToUninit` Bridges -/

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by sep_perm
  rw [hp]
  exact Reaches.pure_left h

theorem sp_sub_mod16 {sp : BitVec 64} {n : Nat}
    (hsp : sp.toNat % 16 = 0) (hle : n ≤ sp.toNat) (hn : n % 16 = 0) (hlt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hle),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

theorem leBytes32_eq_u32ToBytesLE (w : BitVec 32) :
    Arm64.leBytes32 w = u32ToBytesLE w := rfl

theorem leBytes128_eq_u128ToBytesLE (v : BitVec 128) :
    Arm64.leBytes128 v = u128ToBytesLE v := by
  simp only [Arm64.leBytes128, Arm64.leBytes64, u128ToBytesLE, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, List.cons_append, List.nil_append]
  refine List.ext_getElem rfl fun i hi1 _ => ?_
  have hi : i < 16 := by simpa using hi1
  interval_cases i <;>
    (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp)

private theorem extract8_u128OfU32sLE (w0 w1 w2 w3 : BitVec 32) (i : Nat) (hi : i < 16) :
    (u128OfU32sLE w0 w1 w2 w3).extractLsb' (8 * i) 8 =
      if i < 4 then w0.extractLsb' (8 * i) 8
      else if i < 8 then w1.extractLsb' (8 * (i - 4)) 8
      else if i < 12 then w2.extractLsb' (8 * (i - 8)) 8
      else w3.extractLsb' (8 * (i - 12)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  interval_cases i <;> interval_cases k <;>
    (simp only [u128OfU32sLE, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp)

theorem u32ToBytesLE_quad_eq (w0 w1 w2 w3 : BitVec 32) :
    u32ToBytesLE w0 ++ (u32ToBytesLE w1 ++ (u32ToBytesLE w2 ++ u32ToBytesLE w3)) =
      u128ToBytesLE (u128OfU32sLE w0 w1 w2 w3) := by
  have h := fun i hi => extract8_u128OfU32sLE w0 w1 w2 w3 i hi
  simp only [u32ToBytesLE, u128ToBytesLE, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, List.cons_append, List.nil_append]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
      h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
      h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]
  rfl

theorem u128ToBytesLE_length (v : BitVec 128) : (u128ToBytesLE v).length = 16 := by
  simp [u128ToBytesLE]

theorem u128ToBytesLE_bytesToU128LE {bs : List (BitVec 8)} (h : bs.length = 16) :
    u128ToBytesLE (bytesToU128LE bs) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at h; done)
  have hbyte : ∀ (x0 x1 x2 x3 : BitVec 8) (j : Nat), j < 4 →
      (u32OfBytesLE x0 x1 x2 x3).extractLsb' (8 * j) 8 = [x0, x1, x2, x3].getD j 0#8 := by
    intro x0 x1 x2 x3 j hj
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    interval_cases j <;> interval_cases k <;>
      (simp only [u32OfBytesLE, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp)
  dsimp only [bytesToU128LE, bytesToU32LE, List.getD_cons_zero, List.getD_cons_succ]
  rw [← u32ToBytesLE_quad_eq]
  dsimp only [u32ToBytesLE]
  simp only [hbyte _ _ _ _ 0 (by decide), hbyte _ _ _ _ 1 (by decide),
    hbyte _ _ _ _ 2 (by decide), hbyte _ _ _ _ 3 (by decide)]
  rfl

/-- Decode 240 bytes into 15 little-endian 128-bit round keys. -/
@[expose] def bytesToRoundKeys15 (bs : List (BitVec 8)) : Vector (BitVec 128) 15 :=
  Vector.ofFn fun i : Fin 15 => bytesToU128LE ((bs.drop (16 * i.val)).take 16)

theorem roundKeys15_toList_eq (rks : Vector (BitVec 128) 15) :
    rks.toList = [rks[0], rks[1], rks[2], rks[3], rks[4], rks[5], rks[6], rks[7],
      rks[8], rks[9], rks[10], rks[11], rks[12], rks[13], rks[14]] :=
  List.ext_getElem (by simp) fun i hi1 _ => by
    have hi : i < 15 := by simpa using hi1
    interval_cases i <;> rfl

theorem roundKeys15Bytes_length (rks : Vector (BitVec 128) 15) :
    (roundKeys15Bytes rks).length = 240 := by
  simp [roundKeys15Bytes, roundKeys15_toList_eq, u128ToBytesLE_length]

theorem roundKeys15At_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (rks : Vector (BitVec 128) 15) :
    roundKeys15At ptr dq rks = ptsTo ptr dq (roundKeys15Bytes rks) := by
  dsimp only [roundKeys15Bytes, roundKeys15At, ptsToU128]
  rw [roundKeys15_toList_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    leBytes128_eq_u128ToBytesLE]
  iterate 14 rw [ptsTo_append (by simp [u128ToBytesLE_length]), u128ToBytesLE_length]
  simp only [BitVec.add_assoc]
  rfl

theorem roundKeys15Bytes_bytesToRoundKeys15 {bs : List (BitVec 8)} (h : bs.length = 240) :
    roundKeys15Bytes (bytesToRoundKeys15 bs) = bs := by
  simp only [roundKeys15Bytes, bytesToRoundKeys15, roundKeys15_toList_eq, Vector.getElem_ofFn,
    Nat.reduceMul, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hc (k : Nat) (hk : 16 * k + 16 ≤ 240) :
      u128ToBytesLE (bytesToU128LE ((bs.drop (16 * k)).take 16)) = (bs.drop (16 * k)).take 16 :=
    u128ToBytesLE_bytesToU128LE (by simp [h]; omega)
  rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega),
      hc 5 (by omega), hc 6 (by omega), hc 7 (by omega), hc 8 (by omega), hc 9 (by omega),
      hc 10 (by omega), hc 11 (by omega), hc 12 (by omega), hc 13 (by omega), hc 14 (by omega)]
  have hsplit (n : Nat) : (bs.drop n).take 16 ++ bs.drop (n + 16) = bs.drop n := by
    rw [← List.drop_drop, List.take_append_drop]
  have hd240 : bs.drop 240 = [] := List.drop_eq_nil_of_le (by omega)
  rw [← List.append_nil ((bs.drop 224).take 16), ← hd240]
  simp only [hsplit]
  rfl

theorem ptsTo_240_eq_roundKeys15At {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 240) :
    ptsTo ptr dq bs = roundKeys15At ptr dq (bytesToRoundKeys15 bs) := by
  rw [roundKeys15At_eq_ptsTo, roundKeys15Bytes_bytesToRoundKeys15 h]

theorem roundKeys15At_to_ptsToUninit (ptr : BitVec 64) (rks : Vector (BitVec 128) 15) :
    roundKeys15At ptr .full rks ⊢ |==> ptsToUninit ptr 240 := by
  rw [roundKeys15At_eq_ptsTo, ← roundKeys15Bytes_length rks]
  exact ptsTo_uninit_of_full ptr (roundKeys15Bytes rks)

/-! ## 2. `inv_expanded_keys::<15>` (`30` Insns) -/

/-- `inv_expanded_keys::<15>` over initialized `roundKeys15At dkPtr .full oldDk`. -/
@[expose] def armv8InvExpandedKeys15Spec (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek oldDk : Vector (BitVec 128) 15) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ekPtr⌝ ∗
    (roundKeys15At dkPtr .full oldDk ∗ roundKeys15At ekPtr dqEk ek)
  post := fun _ _ =>
    roundKeys15At dkPtr .full (armv8InvExpandedKeys ek) ∗ roundKeys15At ekPtr dqEk ek

theorem armv8InvExpandedKeys15Spec_frameX16 (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek oldDk : Vector (BitVec 128) 15) :
    (armv8InvExpandedKeys15Spec dkPtr ekPtr dqEk ek oldDk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8InvExpandedKeys15Spec_frameX30 (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek oldDk : Vector (BitVec 128) 15) :
    (armv8InvExpandedKeys15Spec dkPtr ekPtr dqEk ek oldDk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `inv_expanded_keys::<15>` over uninitialized `ptsToUninit dkPtr 240`. -/
@[expose] def armv8InvExpandedKeys15UninitSpec (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ekPtr⌝ ∗
    (ptsToUninit dkPtr 240 ∗ roundKeys15At ekPtr dqEk ek)
  post := fun _ _ =>
    roundKeys15At dkPtr .full (armv8InvExpandedKeys ek) ∗ roundKeys15At ekPtr dqEk ek

theorem armv8InvExpandedKeys15UninitSpec_frameX16 (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) :
    (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr dqEk ek).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8InvExpandedKeys15UninitSpec_frameX30 (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) :
    (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr dqEk ek).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `armv8InvExpandedKeysAtom` satisfies `armv8InvExpandedKeys15Spec` (`0-sorry`). -/
theorem armv8_inv_expanded_keys15_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac) (ek oldDk : Vector (BitVec 128) 15) :
    AbiCallOk onExit (pl.atomAddr armv8InvExpandedKeysAtom.id)
      (CodeAtomLoaded armv8InvExpandedKeysAtom pl)
      (armv8InvExpandedKeys15Spec dkPtr ekPtr dqEk ek oldDk) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [armv8InvExpandedKeys15Spec, roundKeys15At]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  subst hx0 hx1
  sym_steps
  sym_ret

/-- `armv8InvExpandedKeysAtom` satisfies `armv8InvExpandedKeys15UninitSpec` (`0-sorry`). -/
theorem armv8_inv_expanded_keys15_uninit_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) :
    AbiCallOk onExit (pl.atomAddr armv8InvExpandedKeysAtom.id)
      (CodeAtomLoaded armv8InvExpandedKeysAtom pl)
      (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr dqEk ek) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [armv8InvExpandedKeys15UninitSpec]
  have hfront :
      (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        (⌜rb.x0 = dkPtr ∧ rb.x1 = ekPtr⌝ ∗
          (ptsToUninit dkPtr 240 ∗ roundKeys15At ekPtr dqEk ek))) =
      (ptsToUninit dkPtr 240 ∗
        (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
          (⌜rb.x0 = dkPtr ∧ rb.x1 = ekPtr⌝ ∗ roundKeys15At ekPtr dqEk ek))) := by
    sep_perm
  rw [hfront, Reaches.iff_execAt, sepConj_assoc]
  refine ExecAt.materialize_uninit _ 240 fun bs hbs => ?_
  rw [← sepConj_assoc, ← Reaches.iff_execAt, ptsTo_240_eq_roundKeys15At hbs]
  have hback :
      (roundKeys15At dkPtr .full (bytesToRoundKeys15 bs) ∗
        (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
          (⌜rb.x0 = dkPtr ∧ rb.x1 = ekPtr⌝ ∗ roundKeys15At ekPtr dqEk ek))) =
      (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        (armv8InvExpandedKeys15Spec dkPtr ekPtr dqEk ek (bytesToRoundKeys15 bs)).pre rb) := by
    dsimp only [armv8InvExpandedKeys15Spec]
    sep_perm
  rw [hback]
  exact armv8_inv_expanded_keys15_atom_ok onExit pl dkPtr ekPtr dqEk ek
    (bytesToRoundKeys15 bs) rb 0 hsp (Nat.le_refl 0)

/-! ## 3. `drop_glue::<Decryptor<Aes256>>` Hardware Branch (`55` Insns, `STORAGE = 1#8`) -/

/-- Strong zeroing `AbiSpec` for `drop_glue::<Decryptor<Aes256>>` when `STORAGE = 1#8`:
    zeroes `[decryptorPtr .. decryptorPtr + 480)` and `[decryptorPtr + 960 .. decryptorPtr + 976)`. -/
@[expose] def dropDecryptorHwZeroSpec (storageAddr decryptorPtr : BitVec 64)
    (dqSt : Dfrac) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = decryptorPtr⌝ ∗
    (ptsToUninit decryptorPtr 976 ∗ ptsToU8 storageAddr dqSt 1#8)
  post := fun _ _ =>
    ptsTo decryptorPtr .full (List.replicate 480 0#8) ∗
    ptsToUninit (decryptorPtr + 480#64) 480 ∗
    ptsTo (decryptorPtr + 960#64) .full (List.replicate 16 0#8) ∗
    ptsToU8 storageAddr dqSt 1#8

theorem dropDecryptorHwZeroSpec_frameX16 (storageAddr decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    (dropDecryptorHwZeroSpec storageAddr decryptorPtr dqSt).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropDecryptorHwZeroSpec_frameX30 (storageAddr decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    (dropDecryptorHwZeroSpec storageAddr decryptorPtr dqSt).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Stack-cleanup `AbiSpec` for `drop_glue::<Decryptor<Aes256>>` returning `ptsToUninit decryptorPtr 976`. -/
@[expose] def dropDecryptorHwUninitSpec (storageAddr decryptorPtr : BitVec 64)
    (dqSt : Dfrac) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = decryptorPtr⌝ ∗
    (ptsToUninit decryptorPtr 976 ∗ ptsToU8 storageAddr dqSt 1#8)
  post := fun _ _ =>
    ptsToUninit decryptorPtr 976 ∗ ptsToU8 storageAddr dqSt 1#8

theorem dropDecryptorHwUninitSpec_frameX16 (storageAddr decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    (dropDecryptorHwUninitSpec storageAddr decryptorPtr dqSt).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropDecryptorHwUninitSpec_frameX30 (storageAddr decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    (dropDecryptorHwUninitSpec storageAddr decryptorPtr dqSt).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (A ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

private theorem iv16_ptsToUninit_eq (p : BitVec 64) :
    ptsToUninit p 16 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗
       ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
       ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗
       ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 ∗
       ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗
       ptsToUninit (p + 10#64) 1 ∗ ptsToUninit (p + 11#64) 1 ∗
       ptsToUninit (p + 12#64) 1 ∗ ptsToUninit (p + 13#64) 1 ∗
       ptsToUninit (p + 14#64) 1 ∗ ptsToUninit (p + 15#64) 1) := by
  have hstep : ∀ (a : BitVec 64) (k : Nat), k ≤ 16 →
      ptsToUninit a (1 + k) = (ptsToUninit a 1 ∗ ptsToUninit (a + 1#64) k) := by
    intro a k hk
    exact ptsToUninit_add (by omega : 1 + k ≤ 2 ^ 64)
  rw [show (16 : Nat) = 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+1)))))))))))))) from rfl]
  iterate 15 rw [hstep _ _ (by omega)]
  simp only [BitVec.add_assoc]
  rfl

private theorem iv16_ptsToU8_eq (p : BitVec 64) :
    (ptsToU8 p .full 0#8 ∗ ptsToU8 (p + 1#64) .full 0#8 ∗
     ptsToU8 (p + 2#64) .full 0#8 ∗ ptsToU8 (p + 3#64) .full 0#8 ∗
     ptsToU8 (p + 4#64) .full 0#8 ∗ ptsToU8 (p + 5#64) .full 0#8 ∗
     ptsToU8 (p + 6#64) .full 0#8 ∗ ptsToU8 (p + 7#64) .full 0#8 ∗
     ptsToU8 (p + 8#64) .full 0#8 ∗ ptsToU8 (p + 9#64) .full 0#8 ∗
     ptsToU8 (p + 10#64) .full 0#8 ∗ ptsToU8 (p + 11#64) .full 0#8 ∗
     ptsToU8 (p + 12#64) .full 0#8 ∗ ptsToU8 (p + 13#64) .full 0#8 ∗
     ptsToU8 (p + 14#64) .full 0#8 ∗ ptsToU8 (p + 15#64) .full 0#8) =
    ptsTo p .full (List.replicate 16 0#8) := by
  dsimp only [ptsToU8]
  rw [show List.replicate 16 (0#8) =
    [0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++
    ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ ([0#8] ++ [0#8])))))))))))))) from rfl]
  iterate 15 rw [ptsTo_append (by decide)]
  simp only [List.length_singleton, BitVec.add_assoc]
  rfl

private theorem drop480_inc_eq (k : Fin 480) :
    BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := k.isLt
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem drop480_ne_iff (k : Fin 480) :
    (BitVec.ofNat 64 k.val + 1#64 != 480#64) = decide (k.val + 1 ≠ 480) := by
  rw [drop480_inc_eq]
  have hk := k.isLt
  by_cases hne : k.val + 1 = 480
  · rw [hne]; rfl
  · rw [decide_eq_true hne, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 ^ 64)] at this
    exact hne this

set_option maxHeartbeats 400000 in
private theorem dropHwLoop_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (decryptorPtr : BitVec 64) (dqSt : Dfrac)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb0.sp.toNat) :
    ∀ (rem : Nat), rem ≤ 480 → ∀ (rbL : MachineRegs),
      rbL.sp = rb0.sp - 16#64 →
      rbL.x0 = decryptorPtr →
      rbL.x8 = BitVec.ofNat 64 (480 - rem) →
      rbL.x30 = rb0.x30 →
      CalleeSavedPreserved rb0 { rbL with sp := rb0.sp } →
      Reaches onExit
        (pl.atomAddr dropDecryptorAes256Atom.id + (if rem = 0 then 0xb0#64 else 0x9c#64))
        (CodeAtomLoaded dropDecryptorAes256Atom pl ∗ regsOwn rbL ∗
          StackBelow (rb0.sp - 16#64) 0 ∗
          ptsToUninit (rb0.sp - 16#64) 8 ∗
          ptsToU64 ((rb0.sp - 16#64) + 8#64) .full decryptorPtr ∗
          ptsTo decryptorPtr .full (List.replicate (480 - rem) 0#8) ∗
          ptsToUninit (decryptorPtr + BitVec.ofNat 64 (480 - rem)) rem ∗
          ptsToUninit (decryptorPtr + 480#64) 480 ∗
          ptsTo (decryptorPtr + 960#64) .full (List.replicate 16 0#8) ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 16 ∗
            (ptsTo decryptorPtr .full (List.replicate 480 0#8) ∗
             ptsToUninit (decryptorPtr + 480#64) 480 ∗
             ptsTo (decryptorPtr + 960#64) .full (List.replicate 16 0#8) ∗
             ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)) := by
  intro rem
  induction rem with
  | zero =>
    intro _hle rbL hspL _hx0 _hx8 hx30 hcs
    have hsp_sub : (rb0.sp - 16#64).toNat % 16 = 0 :=
      sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
    have hrbL : rbL = { rbL with sp := rb0.sp - 16#64, x30 := rb0.x30 } := by
      cases rbL; dsimp only at hspL hx30; subst hspL hx30; rfl
    rw [hrbL]
    dsimp only [↓reduceIte, Nat.sub_zero]
    rw [Carbon.ptsToUninit_zero]
    sym_steps
    sym_stack_free
    sym_ret
  | succ rem ih =>
    intro hle rbL hspL hx0 hx8 hx30 hcs
    let k : Fin 480 := ⟨480 - (rem + 1), by omega⟩
    have hk_val : 480 - (rem + 1) = k.val := rfl
    rw [hk_val] at hx8 ⊢
    have hne0 : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
    simp only [hne0, ↓reduceIte]
    have hrbL : rbL =
        { rbL with
          sp := rb0.sp - 16#64, x0 := decryptorPtr,
          x8 := BitVec.ofNat 64 k.val, x30 := rb0.x30 } := by
      cases rbL; dsimp only at hspL hx0 hx8 hx30; subst hspL hx0 hx8 hx30; rfl
    rw [hrbL]
    rw [show rem + 1 = 1 + rem by omega,
        ptsToUninit_add (by omega : 1 + rem ≤ 2 ^ 64),
        BitVec.add_assoc, ← BitVec.ofNat_add, show k.val + 1 = 480 - rem by omega]
    sym_steps
    have hmerge :
        (ptsTo decryptorPtr .full (List.replicate k.val 0#8) ∗
         ptsToU8 (decryptorPtr + BitVec.ofNat 64 k.val) .full 0#8) =
        ptsTo decryptorPtr .full (List.replicate (480 - rem) 0#8) := by
      have hk := k.isLt
      rw [show 480 - rem = k.val + 1 by omega, List.replicate_succ',
          ptsTo_append (by simp; omega), List.length_replicate]
      rfl
    sym_branch hbne
    · rw [drop480_ne_iff k, decide_eq_true_eq] at hbne
      have hrem_ne : rem ≠ 0 := by dsimp [k] at hbne; omega
      refine bind_regs fun rbNext hrb => ?_
      have hih := ih (by omega) rbNext (by rw [hrb]) (by rw [hrb])
        (by rw [hrb, drop480_inc_eq]; dsimp [k]; congr 1; omega)
        (by rw [hrb]) (by rw [hrb]; cases hcs; constructor <;> assumption)
      simp only [hrem_ne, ↓reduceIte] at hih
      refine Reaches.mono_pre ?_ hih
      rw [← hmerge]
      sep_perm
    · rw [drop480_ne_iff k, decide_eq_false_iff_not] at hbne
      have hk480 : k.val + 1 = 480 := Classical.not_not.mp hbne
      have hr0 : rem = 0 := by dsimp [k] at hk480; omega
      subst hr0
      refine bind_regs fun rbNext hrb => ?_
      have hih := ih (by omega) rbNext (by rw [hrb]) (by rw [hrb])
        (by rw [hrb, drop480_inc_eq, hk480])
        (by rw [hrb]) (by rw [hrb]; cases hcs; constructor <;> assumption)
      refine Reaches.mono_pre ?_ hih
      rw [← hmerge]
      sep_perm

set_option maxHeartbeats 400000 in
/-- `dropDecryptorAes256Atom` satisfies `dropDecryptorHwZeroSpec` (`0-sorry`). -/
theorem drop_decryptor_aes256_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id)
      (CodeAtomLoaded dropDecryptorAes256Atom pl)
      (dropDecryptorHwZeroSpec (pl.symAddr featuresAesStorageSym) decryptorPtr dqSt) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropDecryptorHwZeroSpec]
  refine reaches_pure_4th fun hx0 => ?_
  have hrb0 : rb0 = { rb0 with x0 := decryptorPtr } := by
    cases rb0; dsimp only at hx0; subst hx0; rfl
  rw [hrb0]
  rw [show (976 : Nat) = 480 + (480 + 16) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have ha960 : (decryptorPtr + BitVec.ofNat 64 480) + BitVec.ofNat 64 480 = decryptorPtr + 960#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha960, iv16_ptsToUninit_eq (decryptorPtr + 960#64)]
  simp only [BitVec.add_assoc]
  sym_stack_alloc 16
  sym_steps to 0x9c
  refine bind_regs fun rbNext hrb => ?_
  refine Reaches.mono_pre ?_
    (dropHwLoop_reaches onExit pl { rb0 with x0 := decryptorPtr } decryptorPtr dqSt hsp0
      ‹16 ≤ _› 480 (Nat.le_refl 480) rbNext
      (by rw [hrb]) (by rw [hrb]) (by rw [hrb]) (by rw [hrb])
      (by rw [hrb]; constructor <;> rfl))
  simp only [Nat.sub_self, List.replicate_zero, Carbon.ptsTo_nil,
    BitVec.add_zero]
  have hiv := iv16_ptsToU8_eq (decryptorPtr + 960#64)
  simp only [BitVec.add_assoc] at hiv ⊢
  rw [← hiv]
  sep_perm

/-- `dropDecryptorAes256Atom` satisfies `dropDecryptorHwUninitSpec` (`0-sorry`). -/
theorem drop_decryptor_aes256_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id)
      (CodeAtomLoaded dropDecryptorAes256Atom pl)
      (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) decryptorPtr dqSt) := by
  intro rb cap hsp hle
  have hok := drop_decryptor_aes256_zero_atom_ok onExit pl decryptorPtr dqSt rb cap hsp hle
  refine Reaches.bupd_post (Reaches.mono_post (fun pc' => ?_) hok)
  dsimp only [dropDecryptorHwZeroSpec, dropDecryptorHwUninitSpec]
  refine Entails.trans ?_ (Carbon.bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans (Carbon.sepExists_mono fun rb' => ?_) (Carbon.bupd_sepExists _)
  refine Entails.trans ?_ (Carbon.bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (Carbon.bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (Carbon.bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  have h480 : ptsTo decryptorPtr .full (List.replicate 480 0#8) ⊢ |==> ptsToUninit decryptorPtr 480 := by
    have h := ptsTo_uninit_of_full decryptorPtr (List.replicate 480 0#8)
    rwa [List.length_replicate] at h
  have h16 : ptsTo (decryptorPtr + 960#64) .full (List.replicate 16 0#8) ⊢
      |==> ptsToUninit (decryptorPtr + 960#64) 16 := by
    have h := ptsTo_uninit_of_full (decryptorPtr + 960#64) (List.replicate 16 0#8)
    rwa [List.length_replicate] at h
  rw [show (976 : Nat) = 480 + (480 + 16) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have ha960 : (decryptorPtr + BitVec.ofNat 64 480) + BitVec.ofNat 64 480 = decryptorPtr + 960#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha960]
  refine Entails.trans (sepConj_mono h480 (sepConj_mono_right _ (sepConj_mono_left _ h16))) ?_
  refine Entails.trans (Carbon.bupd_frame_r _ _) ?_
  have hin :
      (ptsToUninit (decryptorPtr + 480#64) 480 ∗
        ((|==> ptsToUninit (decryptorPtr + 960#64) 16) ∗
         ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)) ⊢
      |==> (ptsToUninit (decryptorPtr + 480#64) 480 ∗
        (ptsToUninit (decryptorPtr + 960#64) 16 ∗
         ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)) :=
    Entails.trans (sepConj_mono_right _ (Carbon.bupd_frame_r _ _)) (Carbon.bupd_frame_l _ _)
  refine Entails.trans (Carbon.bupd_mono (sepConj_mono_right _ hin)) ?_
  refine Entails.trans (Carbon.bupd_mono (Carbon.bupd_frame_l _ _)) ?_
  rw [Carbon.bupd_trans]
  refine Carbon.bupd_mono ?_
  sep_perm

end LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase
