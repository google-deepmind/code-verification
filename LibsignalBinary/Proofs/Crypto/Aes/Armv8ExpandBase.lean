/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import
import Mathlib.Tactic.IntervalCases
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V5
import GeneratedLean.VDec.AesV5Armv8InvExpandDecomp
import GeneratedLean.VDec.AesV5DropDecryptorDecomp

/-!
# ARMv8 AES-256 Round-Key Bridges, `inv_expanded_keys::<15>`, & `Decryptor<Aes256>` Drop Glue

Clean-room ProofLib V5 Tier-1 (`BufReaches`) verification of `inv_expanded_keys::<15>`
(`AesV5Armv8InvExpandDecomp`, `arm64BufRawSem`) and `drop_glue::<Decryptor<Aes256>>`
(`AesV5DropDecryptorDecomp`, `Mem2RegPlan` + `BufReaches.loop_nat`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk Reaches ExecAt
  emp regsOwn StackBelow ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit Entails
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc sepConj_mono_right
  sepConj_elim_right pure_sepConj_elim_left pure_sepConj_intro_left sepConj_emp emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtom
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  u32OfBytesLE bytesToU32LE u32ToBytesLE u128OfU32sLE
  bytesToU128LE u128ToBytesLE armv8InvExpandedKeys roundKeys15Bytes roundKeys15At
)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx)
open ProofLib.Core.V5 (
  BufCell BufMem BufReaches Mem2RegPlan PromotedFn checkMem2Reg checkMem2Reg_empty
  inferEntryAbs initRegs promoteFn interpBufMem updateBytes
)
open ProofLib.Arm64.V5 (
  arm64BufRawSem
  abiCallOk_of_funcIR_buf_noTpidr_gpr_cc bufWitness_intro matchGprList
  interpBufMem_arm64_nil interpBufMem_arm64_init interpBufMem_arm64_uninit
)
open GeneratedLean.VDec.AesV5Armv8InvExpandDecomp (
  aesArmv8InvExpand_cc aesArmv8InvExpand_hints aesArmv8InvExpand_l2 aesArmv8InvExpand_lowerSound
)
open GeneratedLean.VDec.AesV5DropDecryptorDecomp (
  aesDropDecryptor_cc aesDropDecryptor_hints aesDropDecryptor_l2 aesDropDecryptor_lowerSound
)

attribute [local irreducible] evalAesOp

/-- Short alias for the monomorphized `aes::armv8::expand::inv_expanded_keys::<15>` code atom. -/
abbrev armv8InvExpandedKeysAtom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for `core::ptr::drop_glue::<Decryptor<Aes256>>` in `signal_crypto`. -/
abbrev dropDecryptorAes256Atom : AtomSep.ObjLink.CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtom

/-! ## 1. `roundKeys15At` ↔ `ptsTo` / `ptsToUninit` Bridges -/

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  rw [show (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) by sep_perm]
  exact Reaches.pure_left h

theorem sp_sub_mod16 {sp : BitVec 64} {n : Nat}
    (hsp : sp.toNat % 16 = 0) (hle : n ≤ sp.toNat) (hn : n % 16 = 0) (hlt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hle),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

theorem leBytes32_eq_u32ToBytesLE (w : BitVec 32) : Arm64.leBytes32 w = u32ToBytesLE w := rfl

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
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  interval_cases i <;> interval_cases k <;>
    (simp only [u128OfU32sLE, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp)

theorem u32ToBytesLE_quad_eq (w0 w1 w2 w3 : BitVec 32) :
    u32ToBytesLE w0 ++ (u32ToBytesLE w1 ++ (u32ToBytesLE w2 ++ u32ToBytesLE w3)) =
      u128ToBytesLE (u128OfU32sLE w0 w1 w2 w3) := by
  simp only [u32ToBytesLE, u128ToBytesLE, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, List.cons_append, List.nil_append]
  repeat rw [extract8_u128OfU32sLE _ _ _ _ _ (by decide)]
  rfl

theorem u128ToBytesLE_length (v : BitVec 128) : (u128ToBytesLE v).length = 16 := by
  simp [u128ToBytesLE]

theorem u128ToBytesLE_bytesToU128LE {bs : List (BitVec 8)} (h : bs.length = 16) :
    u128ToBytesLE (bytesToU128LE bs) = bs := by
  have hbyte (x0 x1 x2 x3 : BitVec 8) (j : Nat) (hj : j < 4) :
      (u32OfBytesLE x0 x1 x2 x3).extractLsb' (8 * j) 8 = [x0, x1, x2, x3].getD j 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    interval_cases j <;> interval_cases k <;>
      (simp only [u32OfBytesLE, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp)
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at h; done)
  dsimp only [bytesToU128LE, bytesToU32LE, List.getD_cons_zero, List.getD_cons_succ]
  rw [← u32ToBytesLE_quad_eq]; dsimp only [u32ToBytesLE]
  simp only [hbyte _ _ _ _ 0 (by decide), hbyte _ _ _ _ 1 (by decide),
    hbyte _ _ _ _ 2 (by decide), hbyte _ _ _ _ 3 (by decide)]; rfl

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
  dsimp only [roundKeys15Bytes, roundKeys15At, ptsToU128]; rw [roundKeys15_toList_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    leBytes128_eq_u128ToBytesLE]
  iterate 14 rw [ptsTo_append (by simp [u128ToBytesLE_length]), u128ToBytesLE_length]
  simp only [BitVec.add_assoc]; rfl

theorem roundKeys15Bytes_bytesToRoundKeys15 {bs : List (BitVec 8)} (h : bs.length = 240) :
    roundKeys15Bytes (bytesToRoundKeys15 bs) = bs := by
  simp only [roundKeys15Bytes, bytesToRoundKeys15, roundKeys15_toList_eq, Vector.getElem_ofFn,
    Nat.reduceMul, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  repeat rw [u128ToBytesLE_bytesToU128LE (by simp [h])]
  have hsplit (n : Nat) : (bs.drop n).take 16 ++ bs.drop (n + 16) = bs.drop n := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [← List.append_nil ((bs.drop 224).take 16), ← List.drop_eq_nil_of_le (by omega : bs.length ≤ 240)]
  simp only [hsplit]; rfl

theorem ptsTo_240_eq_roundKeys15At {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 240) :
    ptsTo ptr dq bs = roundKeys15At ptr dq (bytesToRoundKeys15 bs) := by
  rw [roundKeys15At_eq_ptsTo, roundKeys15Bytes_bytesToRoundKeys15 h]

/-- Lift an initialized `roundKeys15At ptr .full old` `AbiCallOk` to `ptsToUninit ptr 240`. -/
theorem uninit240_materialize_abi {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    {P : MachineRegs → Prop} {R : SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (h : ∀ old : Vector (BitVec 128) 15, AbiCallOk onExit pc ctx
      { stackNeed, pre := fun rb => ⌜P rb⌝ ∗ (roundKeys15At ptr .full old ∗ R), post }) :
    AbiCallOk onExit pc ctx
      { stackNeed, pre := fun rb => ⌜P rb⌝ ∗ (ptsToUninit ptr 240 ∗ R), post } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  rw [show (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ (⌜P rb⌝ ∗ (ptsToUninit ptr 240 ∗ R))) =
      (ptsToUninit ptr 240 ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ (⌜P rb⌝ ∗ R)))
      by sep_perm, Reaches.iff_execAt, sepConj_assoc]
  refine ExecAt.materialize_uninit _ 240 fun bs hbs => ?_
  rw [← sepConj_assoc, ← Reaches.iff_execAt, ptsTo_240_eq_roundKeys15At hbs]
  refine Reaches.mono_pre (by dsimp only; sep_perm)
    (h (bytesToRoundKeys15 bs) rb stackNeed hsp (Nat.le_refl _))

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

/-- `inv_expanded_keys::<15>` over uninitialized `ptsToUninit dkPtr 240`. -/
@[expose] def armv8InvExpandedKeys15UninitSpec (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ekPtr⌝ ∗
    (ptsToUninit dkPtr 240 ∗ roundKeys15At ekPtr dqEk ek)
  post := fun _ _ =>
    roundKeys15At dkPtr .full (armv8InvExpandedKeys ek) ∗ roundKeys15At ekPtr dqEk ek

@[simp] theorem armv8InvExpandedKeys15UninitSpec_frameX16 (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) :
    (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr dqEk ek).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem armv8InvExpandedKeys15UninitSpec_frameX30 (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) :
    (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr dqEk ek).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem map_fixedLen_flatten_len {α : Type} (f : α → List (BitVec 8)) (k : Nat)
    (hf : ∀ x, (f x).length = k) :
    ∀ xs : List α, (xs.map f).flatten.length = k * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, hf x,
      map_fixedLen_flatten_len f k hf xs, List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm]

private theorem vec_flatten_split {α : Type} {n : Nat} (f : α → List (BitVec 8))
    (v : Vector α n) (i : Nat) (hi : i < n) :
    (v.toList.map f).flatten =
      ((v.toList.take i).map f).flatten ++ f v[i] ++ ((v.toList.drop (i + 1)).map f).flatten := by
  have hlen : v.toList.length = n := v.length_toList
  have hsplit : v.toList = v.toList.take i ++ [v[i]] ++ v.toList.drop (i + 1) := by
    have h1 := (List.take_append_drop i v.toList).symm
    have h2 : v.toList.drop i = v[i] :: v.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]; rfl
    rw [h2] at h1; simpa [List.append_assoc] using h1
  conv_lhs => rw [hsplit]
  simp [List.map_append, List.flatten_append, List.append_assoc]

private theorem word128OfBytesLE_append_mid (a b c : List (BitVec 8)) (hb : b.length = 16) :
    Arm64.word128OfBytesLE (a ++ b ++ c) a.length = Arm64.word128OfBytesLE b 0 := by
  have hget (j : Nat) (hj : j < 16) :
      (a ++ b ++ c).getD (a.length + j) 0#8 = b.getD j 0#8 := by
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (Nat.le_add_right a.length j), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  have hget0 : (a ++ b ++ c).getD a.length 0#8 = b.getD 0 0#8 := by
    simpa only [Nat.add_zero] using hget 0 (by decide)
  dsimp only [Arm64.word128OfBytesLE, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  simp only [Nat.zero_add, Nat.add_assoc]
  repeat rw [hget _ (by decide)]
  rw [hget0]

private theorem updateBytes_append_mid (a b c b' : List (BitVec 8)) (hlen : b'.length = b.length) :
    updateBytes (a ++ b ++ c) a.length b' = a ++ b' ++ c := by
  simp only [updateBytes, List.append_assoc, List.take_left, List.drop_append, hlen]
  have h1 : a.length + b.length - a.length = b.length := Nat.add_sub_cancel_left _ _
  simp [h1]

private theorem roundKeys15Bytes_eq_map (rks : Vector (BitVec 128) 15) :
    roundKeys15Bytes rks = (rks.toList.map Arm64.leBytes128).flatten := by
  have hfn : u128ToBytesLE = Arm64.leBytes128 := funext fun v => (leBytes128_eq_u128ToBytesLE v).symm
  simp only [roundKeys15Bytes, hfn]

private theorem leBytes128_length (v : BitVec 128) : (Arm64.leBytes128 v).length = 16 := by
  rw [leBytes128_eq_u128ToBytesLE]; exact u128ToBytesLE_length v

private theorem word128OfBytesLE_roundKeys15Bytes (rks : Vector (BitVec 128) 15)
    (i : Nat) (hi : i < 15) :
    Arm64.word128OfBytesLE (roundKeys15Bytes rks) (16 * i) = rks[i] := by
  rw [roundKeys15Bytes_eq_map, vec_flatten_split Arm64.leBytes128 rks i hi]
  have hpre : ((rks.toList.take i).map Arm64.leBytes128).flatten.length = 16 * i := by
    rw [map_fixedLen_flatten_len _ 16 leBytes128_length, List.length_take, rks.length_toList]
    omega
  rw [← hpre, word128OfBytesLE_append_mid _ _ _ (leBytes128_length _),
    AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem updateBytes_roundKeys15Bytes (rks : Vector (BitVec 128) 15)
    (i : Nat) (hi : i < 15) (v : BitVec 128) :
    updateBytes (roundKeys15Bytes rks) (16 * i) (Arm64.leBytes128 v) =
      roundKeys15Bytes (rks.setIfInBounds i v) := by
  rw [roundKeys15Bytes_eq_map, roundKeys15Bytes_eq_map,
    vec_flatten_split Arm64.leBytes128 rks i hi,
    vec_flatten_split Arm64.leBytes128 (rks.setIfInBounds i v) i hi]
  have hpre : ((rks.toList.take i).map Arm64.leBytes128).flatten.length = 16 * i := by
    rw [map_fixedLen_flatten_len _ 16 leBytes128_length, List.length_take, rks.length_toList]
    omega
  rw [← hpre, updateBytes_append_mid _ _ _ _ (by rw [leBytes128_length, leBytes128_length])]
  have hset : (rks.setIfInBounds i v).toList = rks.toList.set i v :=
    Vector.toList_setIfInBounds
  rw [hset, List.take_set_of_le (Nat.le_refl i), List.drop_set_of_lt (by omega)]
  simp only [Vector.getElem_setIfInBounds, ↓reduceIte]

private def invEnvCtx : Arm64EnvCtx :=
  { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }

private def invExpandPfn : PromotedFn :=
  promoteFn aesArmv8InvExpand_l2 Mem2RegPlan.empty

private theorem invExpand_read_ek (ekPtr addr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) (i : Nat) (hi : i < 15)
    (haddr : addr = ekPtr + BitVec.ofNat 64 (16 * i)) :
    (BufCell.init ekPtr dqEk (roundKeys15Bytes ek)).read addr .w128 = some (.v128 ek[i]) := by
  rw [haddr, BufCell.read_init_w128 _ _ _ _ (by rw [roundKeys15Bytes_length]; decide)
    (by rw [roundKeys15Bytes_length]; omega),
    word128OfBytesLE_roundKeys15Bytes ek i hi]

private theorem invExpand_write_dk (dkPtr addr : BitVec 64)
    (rks : Vector (BitVec 128) 15) (i : Nat) (hi : i < 15) (v : BitVec 128)
    (haddr : addr = dkPtr + BitVec.ofNat 64 (16 * i)) :
    (BufCell.init dkPtr .full (roundKeys15Bytes rks)).write addr .w128 (.v128 v) =
      some [.init dkPtr .full (roundKeys15Bytes (rks.setIfInBounds i v))] := by
  rw [haddr, BufCell.write_init_at _ _ _ _ _ (by rw [roundKeys15Bytes_length]; decide)
    (by rw [roundKeys15Bytes_length]; change 16 * i + 16 ≤ 240; omega)]
  exact congrArg (fun bs => some ([BufCell.init dkPtr .full bs] : BufMem))
    (updateBytes_roundKeys15Bytes rks i hi v)

local macro "inv_ld" i:num : tactic =>
  `(tactic| ((try buf_pure); buf_load 1; · exact invExpand_read_ek _ _ _ _ $i (by decide) (by bv_omega)))

local macro "inv_st" i:num : tactic =>
  `(tactic| ((try buf_pure); buf_store 0; · exact invExpand_write_dk _ _ _ $i (by decide) _ (by bv_omega)))

private theorem setIfInBounds_inv_eq (old : Vector (BitVec 128) 15)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 : BitVec 128) :
    (((((((((((((((old.setIfInBounds 0 k0).setIfInBounds 1 k1).setIfInBounds 2 k2).setIfInBounds 3 k3).setIfInBounds 4 k4).setIfInBounds 5 k5).setIfInBounds 6 k6).setIfInBounds 7 k7).setIfInBounds 8 k8).setIfInBounds 9 k9).setIfInBounds 14 k14).setIfInBounds 10 k10).setIfInBounds 11 k11).setIfInBounds 12 k12).setIfInBounds 13 k13) =
      #v[k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14] := by
  apply Vector.ext; intro i hi
  interval_cases i <;> simp only [Vector.getElem_setIfInBounds, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.reduceEqDiff, ↓reduceIte]

private theorem invExpand_buf (ab : ProofLib.V4.AllocaId → BitVec 64)
    (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac) (ek oldDk : Vector (BitVec 128) 15) :
    BufReaches invExpandPfn invEnvCtx.symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 dkPtr] nrs) ∧
        m' = [.init dkPtr .full (roundKeys15Bytes (armv8InvExpandedKeys ek)),
              .init ekPtr dqEk (roundKeys15Bytes ek)])
      0 [.int .w64 dkPtr, .int .w64 ekPtr] (initRegs Mem2RegPlan.empty)
      [.init dkPtr .full (roundKeys15Bytes oldDk),
       .init ekPtr dqEk (roundKeys15Bytes ek)] arm64BufRawSem := by
  dsimp only [invExpandPfn, initRegs]
  buf_enter
  inv_ld 12; inv_ld 13; inv_ld 14; inv_ld 10; inv_ld 11
  buf_isa_raw; buf_isa_raw; buf_isa_raw
  inv_st 0; inv_st 1
  buf_isa_raw
  inv_ld 8; inv_ld 9; inv_st 2; inv_st 3
  buf_isa_raw
  inv_ld 6; inv_ld 7; buf_isa_raw; inv_st 4; inv_st 5
  buf_isa_raw; buf_isa_raw
  inv_ld 4; inv_ld 5; inv_st 6; inv_st 7
  buf_isa_raw; buf_isa_raw
  inv_ld 2; inv_ld 3; inv_st 8; inv_st 9
  inv_ld 0; inv_ld 1
  buf_isa_raw; buf_isa_raw; buf_isa_raw
  inv_st 14; inv_st 10; inv_st 11; inv_st 12; inv_st 13
  buf_ret
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [List.singleton_append, setIfInBounds_inv_eq]
  rfl

/-- `armv8InvExpandedKeysAtom` satisfies `armv8InvExpandedKeys15Spec` (`0-sorry`). -/
theorem armv8_inv_expanded_keys15_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac) (ek oldDk : Vector (BitVec 128) 15) :
    AbiCallOk onExit (pl.atomAddr armv8InvExpandedKeysAtom.id)
      (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ AtomSep.cpuAes)
      (armv8InvExpandedKeys15Spec dkPtr ekPtr dqEk ek oldDk) := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr_cc (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty aesArmv8InvExpand_l2) rfl (Nat.le_refl 0)
    (aesArmv8InvExpand_lowerSound onExit pl (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ AtomSep.cpuAes)
      invEnvCtx (AtomSep.sepConj_elim_left _ _)
      (Entails.trans (by rw [← sepConj_emp (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ AtomSep.cpuAes)]; exact sepConj_elim_right _ _)
        (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl))
      (Entails.trans (sepConj_elim_right _ _) (by
        rw [AtomSep.cpuAes_eq]
        exact AtomSep.cpuProp_mono fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8InvExpand_hints,
            CpuProfile.pmullEnabled, CpuProfile.sha512Enabled, CpuProfile.lrcpc2Enabled, hc])))
    (fun xs => ⌜xs = [dkPtr, ekPtr]⌝ ∗
      (roundKeys15At dkPtr .full oldDk ∗ roundKeys15At ekPtr dqEk ek))
    (fun _ _ =>
      roundKeys15At dkPtr .full (armv8InvExpandedKeys ek) ∗ roundKeys15At ekPtr dqEk ek)
    (fun rb => by
      dsimp only [armv8InvExpandedKeys15Spec, aesArmv8InvExpand_cc, ProofLib.Arm64.V5.aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      exact pure_sepConj_intro_left (by simp [hx0, hx1]) (Entails.refl _))
    (fun _ _ => Entails.refl _)
    (fun xs ab _ => by
      refine pure_sepConj_elim_left fun hxs => ?_
      subst hxs
      refine bufWitness_intro (invExpand_buf ab dkPtr ekPtr dqEk ek oldDk) (F := emp)
        (hLe := ProofLib.Core.V5.instBufRawLeRefl _) ?_ ?_
      · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp,
          roundKeys15At_eq_ptsTo]
        exact Entails.refl _
      · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp,
          roundKeys15At_eq_ptsTo]
        exact Entails.refl _)

/-- `armv8InvExpandedKeysAtom` satisfies `armv8InvExpandedKeys15UninitSpec` (`0-sorry`). -/
theorem armv8_inv_expanded_keys15_uninit_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (dkPtr ekPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) :
    AbiCallOk onExit (pl.atomAddr armv8InvExpandedKeysAtom.id)
      (CodeAtomLoaded armv8InvExpandedKeysAtom pl ∗ AtomSep.cpuAes)
      (armv8InvExpandedKeys15UninitSpec dkPtr ekPtr dqEk ek) :=
  uninit240_materialize_abi fun oldDk =>
    armv8_inv_expanded_keys15_atom_ok onExit pl dkPtr ekPtr dqEk ek oldDk

/-! ## 3. `drop_glue::<Decryptor<Aes256>>` Hardware Branch (`55` Insns, `STORAGE = 1#8`) -/

/-- Strong zeroing `AbiSpec` for `drop_glue::<Decryptor<Aes256>>` when `STORAGE = 1#8`. -/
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

/-- Stack-cleanup `AbiSpec` for `drop_glue::<Decryptor<Aes256>>` returning `ptsToUninit`. -/
@[expose] def dropDecryptorHwUninitSpec (storageAddr decryptorPtr : BitVec 64)
    (dqSt : Dfrac) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = decryptorPtr⌝ ∗
    (ptsToUninit decryptorPtr 976 ∗ ptsToU8 storageAddr dqSt 1#8)
  post := fun _ _ =>
    ptsToUninit decryptorPtr 976 ∗ ptsToU8 storageAddr dqSt 1#8

@[simp] theorem dropDecryptorHwUninitSpec_frameX16 (storageAddr decryptorPtr : BitVec 64)
    (dqSt : Dfrac) :
    (dropDecryptorHwUninitSpec storageAddr decryptorPtr dqSt).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem dropDecryptorHwUninitSpec_frameX30 (storageAddr decryptorPtr : BitVec 64)
    (dqSt : Dfrac) :
    (dropDecryptorHwUninitSpec storageAddr decryptorPtr dqSt).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur → Reaches onExit pc (A ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post := h rbCur rfl

private theorem updateBytes_rep_step (bs : List (BitVec 8)) (k : Nat) :
    updateBytes (List.replicate k 0#8 ++ bs.drop k) k [0#8] =
      List.replicate (k + 1) 0#8 ++ bs.drop (k + 1) := by
  have hlen : (List.replicate k 0#8).length = k := List.length_replicate
  have htake : (List.replicate k 0#8 ++ bs.drop k).take k = List.replicate k 0#8 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (List.replicate k 0#8 ++ bs.drop k).drop (k + 1) = bs.drop (k + 1) := by
    rw [List.drop_append, hlen, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show k + 1 - k = 1 by omega, List.drop_drop]
  simp only [updateBytes, List.length_singleton, htake, hdrop, List.replicate_succ',
    List.append_assoc]

private theorem rep_drop_length (bs : List (BitVec 8)) (n k : Nat)
    (h : bs.length = n) (hk : k ≤ n) :
    (List.replicate k 0#8 ++ bs.drop k).length = n := by
  simp [h]; omega

private def dropEnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun s => if s == 0 then pl.symAddr featuresAesStorageSym else 0#64,
    calls := fun _ _ _ => False,
    callsInd := fun _ _ _ => False }

private def dropPlan : Mem2RegPlan :=
  { fields := [⟨0, 8, .w64⟩],
    kept := [],
    retArities := [],
    entryAbs := inferEntryAbs aesDropDecryptor_l2 [] }

private theorem dropPlan_ok : checkMem2Reg aesDropDecryptor_l2 dropPlan = true := by
  decide +kernel

private def dropPfn : PromotedFn :=
  promoteFn aesDropDecryptor_l2 dropPlan

private theorem drop_write_rep_w8 (base addr : BitVec 64) (bs : List (BitVec 8)) (n k : Nat)
    (hbs : bs.length = n) (hk : k < n) (hn : n ≤ 2 ^ 64)
    (haddr : addr = base + BitVec.ofNat 64 k) :
    (BufCell.init base .full (List.replicate k 0#8 ++ bs.drop k)).write addr .w8 (.int .w8 0#8) =
      some [.init base .full (List.replicate (k + 1) 0#8 ++ bs.drop (k + 1))] := by
  rw [haddr, BufCell.write_init_at _ _ _ _ _
    (by rw [rep_drop_length bs n k hbs (by omega)]; exact hn)
    (by rw [rep_drop_length bs n k hbs (by omega)]; change k + 1 ≤ n; omega)]
  exact congrArg (fun l => some ([BufCell.init base .full l] : BufMem))
    (updateBytes_rep_step bs k)

private theorem drop_read_storage (storageAddr addr : BitVec 64) (dqSt : Dfrac)
    (haddr : addr = storageAddr) :
    (BufCell.init storageAddr dqSt [1#8]).read addr .w8 = some (.int .w8 1#8) := by
  have h := BufCell.read_init_w8 storageAddr dqSt [1#8] 0 (by decide) (by decide)
  simpa [haddr] using h

private theorem dropHw_loop_buf (pl : LinkPlacement) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (decryptorPtr : BitVec 64) (dqSt : Dfrac)
    (bs0 : List (BitVec 8)) (hbs0 : bs0.length = 480) :
    ∀ (rem : Nat), rem ≤ 480 → 0 < rem → ∀ (rs : ProofLib.Core.V5.RegEnv),
      BufReaches dropPfn (dropEnvCtx pl).symAddr ab 0#64
        (fun out m' =>
          (∃ nrs, out = .ret [] nrs) ∧
          m' = [.init decryptorPtr .full (List.replicate 480 0#8),
                .init (decryptorPtr + 960#64) .full (List.replicate 16 0#8),
                .init (pl.symAddr featuresAesStorageSym) dqSt [1#8]])
        2 [.int .w64 decryptorPtr, .int .w64 (BitVec.ofNat 64 (480 - rem))] rs
        [.init decryptorPtr .full (List.replicate (480 - rem) 0#8 ++ bs0.drop (480 - rem)),
         .init (decryptorPtr + 960#64) .full (List.replicate 16 0#8),
         .init (pl.symAddr featuresAesStorageSym) dqSt [1#8]] ProofLib.Core.V5.BufRawSem.empty := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem ih =>
    intro hle _ rs
    let k : Nat := 480 - (rem + 1)
    have hk : k < 480 := by dsimp [k]; omega
    change BufReaches dropPfn (dropEnvCtx pl).symAddr ab 0#64 _
      2 [.int .w64 decryptorPtr, .int .w64 (BitVec.ofNat 64 k)] rs
      [.init decryptorPtr .full (List.replicate k 0#8 ++ bs0.drop k), _, _] _
    dsimp only [dropPfn]
    buf_enter
    buf_pure
    buf_store 0
    · exact drop_write_rep_w8 decryptorPtr _ bs0 480 k hbs0 hk (by decide) (by bv_omega)
    buf_pure
    buf_branch
    · rename_i hbr
      have hne : rem ≠ 0 := by
        intro hr0; subst hr0
        dsimp [k] at hbr; simp at hbr
      have hk1 : k + 1 = 480 - rem := by dsimp [k]; omega
      have harg : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (480 - rem) := by
        rw [← hk1]; apply BitVec.eq_of_toNat_eq; simp
      rw [harg, hk1]
      exact ih (by omega) (by omega) rs
    · rename_i hbr
      have hr0 : rem = 0 := by
        simp only [bne_iff_ne, not_not] at hbr
        have hnat := congrArg BitVec.toNat hbr
        simp at hnat; dsimp [k] at hnat; omega
      subst hr0
      have hk480 : k + 1 = 480 := rfl
      rw [hk480, show bs0.drop 480 = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
      buf_enter
      buf_ret
      exact ⟨⟨_, rfl⟩, rfl⟩

private theorem dropHw_entry_buf (pl : LinkPlacement) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (decryptorPtr : BitVec 64) (dqSt : Dfrac)
    (bs0 : List (BitVec 8)) (hbs0 : bs0.length = 480) :
    BufReaches dropPfn (dropEnvCtx pl).symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = [.init decryptorPtr .full (List.replicate 480 0#8),
              .init (decryptorPtr + 960#64) .full (List.replicate 16 0#8),
              .init (pl.symAddr featuresAesStorageSym) dqSt [1#8]])
      0 [.int .w64 decryptorPtr] (initRegs dropPlan)
      [.init decryptorPtr .full bs0,
       .uninit (decryptorPtr + 960#64) 16,
       .init (pl.symAddr featuresAesStorageSym) dqSt [1#8]] ProofLib.Core.V5.BufRawSem.empty := by
  dsimp only [dropPfn]
  buf_enter
  -- L2 coalesced the 16 volatile byte stores at decryptorPtr + 960..975 into one `.w128` store of 0#128.
  buf_pure
  buf_store 1
  · exact BufCell.write_uninit_zero_eq (decryptorPtr + 960#64) .w128 (.v128 0#128)
  buf_load 2
  · exact drop_read_storage (pl.symAddr featuresAesStorageSym) _ dqSt (by
      dsimp only [dropEnvCtx]; simp only [beq_self_eq_true, ↓reduceIte])
  buf_pure
  buf_branch
  · contradiction
  · buf_enter
    buf_pure 2
    refine ProofLib.Core.V5.buf_step_regStore_val rfl rfl ?_
    buf_br
    have hzero : ProofLib.V4.Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := rfl
    rw [hzero, List.singleton_append]
    simpa only [dropPfn, Nat.sub_self, List.replicate_zero, List.drop_zero, List.nil_append] using
      dropHw_loop_buf pl ab decryptorPtr dqSt bs0 hbs0 480 (Nat.le_refl 480) (by decide) _

private theorem dropDecryptor_veneers (pl : LinkPlacement) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropDecryptorAes256Atom pl :=
  AtomSep.ABI.V2.atomVeneersLoaded_of_relocs (by
    intro r hr hkind
    have : ∀ r ∈ dropDecryptorAes256Atom.relocs,
        r.kind ≠ .call26 ∧ r.kind ≠ .jump26 := by decide +kernel
    have ⟨h1, h2⟩ := this r hr
    rcases hkind with h | h <;> contradiction)

private theorem drop_decryptor_aes256_init_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (decryptorPtr : BitVec 64) (dqSt : Dfrac)
    (bs0 : List (BitVec 8)) (hbs0 : bs0.length = 480) :
    AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id)
      (CodeAtomLoaded dropDecryptorAes256Atom pl)
      { stackNeed := 16,
        pre := fun rb =>
          ⌜rb.x0 = decryptorPtr⌝ ∗
          (ptsTo decryptorPtr .full bs0 ∗
           ptsToUninit (decryptorPtr + 480#64) 480 ∗
           ptsToUninit (decryptorPtr + 960#64) 16 ∗
           ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8),
        post := (dropDecryptorHwZeroSpec (pl.symAddr featuresAesStorageSym) decryptorPtr dqSt).post } := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr_cc (plan := dropPlan)
    dropPlan_ok rfl (Nat.le_refl 16)
    (aesDropDecryptor_lowerSound onExit pl (CodeAtomLoaded dropDecryptorAes256Atom pl)
      (dropEnvCtx pl) (Entails.refl _)
      (Entails.trans (by rw [← sepConj_emp (CodeAtomLoaded dropDecryptorAes256Atom pl)]; exact sepConj_elim_right _ _)
        (dropDecryptor_veneers pl))
      (fun desc hdesc => by
        simp only [aesDropDecryptor_hints, List.mem_singleton] at hdesc
        subst hdesc
        simp [dropEnvCtx, featuresAesStorageSym]))
    (fun xs => ⌜xs = [decryptorPtr]⌝ ∗
      (ptsTo decryptorPtr .full bs0 ∗
       ptsToUninit (decryptorPtr + 480#64) 480 ∗
       ptsToUninit (decryptorPtr + 960#64) 16 ∗
       ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8))
    (fun _ _ =>
      ptsTo decryptorPtr .full (List.replicate 480 0#8) ∗
      ptsToUninit (decryptorPtr + 480#64) 480 ∗
      ptsTo (decryptorPtr + 960#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
    (fun rb => by
      dsimp only [aesDropDecryptor_cc, ProofLib.Arm64.V5.aapcs64GprVals]
      refine pure_sepConj_elim_left fun hx0 => ?_
      exact pure_sepConj_intro_left (by simp [hx0]) (Entails.refl _))
    (fun _ _ => Entails.refl _)
    (fun xs ab _ => by
      refine pure_sepConj_elim_left fun hxs => ?_
      subst hxs
      refine bufWitness_intro
        (dropHw_entry_buf pl ab decryptorPtr dqSt bs0 hbs0)
        (F := ptsToUninit (decryptorPtr + 480#64) 480)
        (hLe := ProofLib.Core.V5.instBufRawLeEmpty _) ?_ ?_
      · simp only [interpBufMem_arm64_init, interpBufMem_arm64_uninit, interpBufMem_arm64_nil, sepConj_emp]
        dsimp only [ptsToU8]; sep_perm
      · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp,
          aesDropDecryptor_cc, List.length_nil, matchGprList]
        dsimp only [ptsToU8]; sep_perm)

/-- `dropDecryptorAes256Atom` satisfies `dropDecryptorHwZeroSpec` (`0-sorry`). -/
theorem drop_decryptor_aes256_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id)
      (CodeAtomLoaded dropDecryptorAes256Atom pl)
      (dropDecryptorHwZeroSpec (pl.symAddr featuresAesStorageSym) decryptorPtr dqSt) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropDecryptorHwZeroSpec]
  rw [show (976 : Nat) = 480 + (480 + 16) from rfl, ptsToUninit_add (by decide),
    ptsToUninit_add (by decide),
    show (decryptorPtr + BitVec.ofNat 64 480) + BitVec.ofNat 64 480 = decryptorPtr + 960#64 by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  rw [show (CodeAtomLoaded dropDecryptorAes256Atom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 16 ∗
        (⌜rb0.x0 = decryptorPtr⌝ ∗
          ((ptsToUninit decryptorPtr 480 ∗
            (ptsToUninit (decryptorPtr + 480#64) 480 ∗
             ptsToUninit (decryptorPtr + 960#64) 16)) ∗
           ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8))) =
      (ptsToUninit decryptorPtr 480 ∗
        (CodeAtomLoaded dropDecryptorAes256Atom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 16 ∗
         ⌜rb0.x0 = decryptorPtr⌝ ∗
         ptsToUninit (decryptorPtr + 480#64) 480 ∗
         ptsToUninit (decryptorPtr + 960#64) 16 ∗
         ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)) by sep_perm,
    Reaches.iff_execAt, sepConj_assoc]
  refine ExecAt.materialize_uninit _ 480 fun bs0 hbs0 => ?_
  rw [← sepConj_assoc, ← Reaches.iff_execAt]
  refine Reaches.mono_pre (by dsimp only; sep_perm)
    (drop_decryptor_aes256_init_atom_ok onExit pl decryptorPtr dqSt bs0 hbs0
      rb0 16 hsp0 (Nat.le_refl 16))

/-- `dropDecryptorAes256Atom` satisfies `dropDecryptorHwUninitSpec` (`0-sorry`). -/
theorem drop_decryptor_aes256_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (decryptorPtr : BitVec 64) (dqSt : Dfrac) :
    AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id)
      (CodeAtomLoaded dropDecryptorAes256Atom pl)
      (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) decryptorPtr dqSt) := by
  intro rb cap hsp hle
  refine Reaches.bupd_post (Reaches.mono_post (fun _ => ?_)
    (drop_decryptor_aes256_zero_atom_ok onExit pl decryptorPtr dqSt rb cap hsp hle))
  dsimp only [dropDecryptorHwZeroSpec, dropDecryptorHwUninitSpec]
  have h480 := ptsTo_uninit_of_full decryptorPtr (List.replicate 480 0#8)
  rw [List.length_replicate] at h480
  have h16 := ptsTo_uninit_of_full (decryptorPtr + 960#64) (List.replicate 16 0#8)
  rw [List.length_replicate] at h16
  have h976 :
      (ptsTo decryptorPtr .full (List.replicate 480 0#8) ∗
       ptsToUninit (decryptorPtr + 480#64) 480 ∗
       ptsTo (decryptorPtr + 960#64) .full (List.replicate 16 0#8) ∗
       ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8) ⊢
      |==> (ptsToUninit decryptorPtr 976 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8) := by
    rw [show (976 : Nat) = 480 + (480 + 16) from rfl, ptsToUninit_add (by decide),
      ptsToUninit_add (by decide),
      show (decryptorPtr + BitVec.ofNat 64 480) + BitVec.ofNat 64 480 = decryptorPtr + 960#64 by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    refine Entails.trans (by sep_perm)
      (Entails.trans (AtomSep.sepConj_mono_left _ (ProofLib.Arm64.V5.bupd_pair h480 h16)) ?_)
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
  refine AtomSep.pure_sepConj_elim_left fun hpc => ?_
  refine AtomSep.sepExists_elim fun rb' => ?_
  refine AtomSep.pure_sepConj_elim_left fun hcs => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ h976)) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
  refine AtomSep.bupd_mono ?_
  refine AtomSep.pure_sepConj_intro_left hpc ?_
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb')
  exact AtomSep.pure_sepConj_intro_left hcs (Entails.refl _)

end LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase
