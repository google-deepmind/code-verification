/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval

/-!
# Shared Framing & Table-Layout Helpers for `LookupTable::select` (`EdwardsTablesSelectAffineAux`)

Provides `.rodata` framing, polymorphic `sret` existential introduction, `simdUsra64_51_append`, and
table layout lemmas shared across `EdwardsTablesSelectAffine` and `EdwardsTablesSelect`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs Reaches CalleeSavedPreserved Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU128 sepExists
  pers_dup sepConj_assoc sepConj_mono_left sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  AffineNiels51 affineNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  affineNielsTableBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (SimdLow8)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore (
  roDataAtomLoaded_ptsTo_bounds
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (
  w22OfByte w23OfByte leBytes128_append64 fe51_word128_16
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval (
  sxtbInner32_byte sbfx7Inner32_byte
)

theorem with_roData_ptsTo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {C R : SepProp} [SepPersistent C] {pc : BitVec 64}
    (atom : ObjDataAtom) {post : BitVec 64 → SepProp}
    (hro : C ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 →
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc (C ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) post) :
    Reaches onExit pc (C ∗ R) post := by
  have hdup : (C ∗ R) ⊢ (C ∗ RODataAtomLoaded atom pl ∗ R) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup C))) ?_
    rw [sepConj_assoc]; exact sepConj_mono_right C (sepConj_mono_left R hro)
  refine Reaches.mono_pre hdup ?_
  have hb := roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen
  refine Reaches.mono_pre (sepConj_mono_right C (sepConj_mono_left R hb)) ?_
  refine Reaches.mono_pre ?_
    (Reaches.pure_left (fun (⟨hal, hbnd⟩ :
      (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48) => hk hal hbnd))
  sep_perm

theorem drop_discarded_after_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {rb : MachineRegs} {R Q : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) {bs : List (BitVec 8)}
    (hp : R ⊢ ptsTo addr .discarded bs ∗ Q)
    (h : Reaches onExit pc (C ∗ regsOwn rb ∗ Q) post) :
    Reaches onExit pc (C ∗ regsOwn rb ∗ R) post :=
  Reaches.mono_pre
    (sepConj_mono_right C (sepConj_mono_right (regsOwn rb)
      (Entails.trans hp (Carbon.sepConj_elim_right _ Q))))
    h

theorem branch_k_lt8_absurd (k : Fin 9) (hk8 : k.val < 8)
    (hbr : (BitVec.ofNat 64 (k.val + 1) != 9#64) = false) : False := by
  revert k hk8 hbr; decide

theorem sxtb_prologue_eq (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    ((x.truncate 32).zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
      (if (x.truncate 32).getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)).truncate 32 =
    (w22OfByte d).truncate 32 :=
  sxtbInner32_byte x d hx

theorem sbfx7_prologue_eq (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    ((x.truncate 32).zeroExtend 64 >>> 7 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) |||
      (if (x.truncate 32).getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).truncate 32 =
    (w23OfByte d).truncate 32 :=
  sbfx7Inner32_byte x d hx

theorem simdUsra64_51_append (d1 d0 s1 s0 : BitVec 64) :
    Carbon.Pure.simdUsra64 (d1 ++ d0) (s1 ++ s0) 51 = (d1 + (s1 >>> 51)) ++ (d0 + (s0 >>> 51)) := by
  simp [Carbon.Pure.simdUsra64, Carbon.Pure.ofFn64]

theorem bv128_ext8_any (a b : BitVec 128) :
    ((a ++ b) >>> 64).truncate 128 = a.truncate 64 ++ (b >>> 64).truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.truncate]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [hi, h64, show 64 + i < 128 by omega]
  · have hi64 : i - 64 < 64 := by omega
    have hidx : 64 + i - 128 = i - 64 := by omega
    simp [hi, h64, show ¬ (64 + i < 128) by omega, hi64, hidx]

theorem bv128_hi64_128 (m1 m0 : BitVec 64) :
    (@HShiftRight.hShiftRight (BitVec 128) Nat (BitVec 128) _ (m1 ++ m0) 64).truncate 64 = m1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.truncate]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  simp [hi, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]

theorem bv_trunc64_zero {n : Nat} : (0#n).truncate 64 = 0#64 := by
  simp [BitVec.truncate_eq_setWidth]

theorem bv_shr64_trunc64_zero {n : Nat} : ((0#n) >>> 64).truncate 64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]

theorem bv128_and_not_zero (x : BitVec 128) : x &&& ~~~0#128 = x := by
  change x &&& BitVec.allOnes 128 = x; exact BitVec.and_allOnes

theorem bv64_xor_self_left (a b : BitVec 64) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem word128_4x64_16 (a0 a1 a2 a3 : BitVec 64) :
    Arm64.word128OfBytesLE
      (Arm64.leBytes64 a0 ++ (Arm64.leBytes64 a1 ++ (Arm64.leBytes64 a2 ++ Arm64.leBytes64 a3)))
      16 = a3 ++ a2 := by
  let xs := Arm64.leBytes64 a0 ++ (Arm64.leBytes64 a1 ++ (Arm64.leBytes64 a2 ++ Arm64.leBytes64 a3))
  have hgd (i : Nat) (hi : i < 32) : xs.getD i 0#8 = (xs ++ Arm64.leBytes64 0#64).getD i 0#8 := by
    have hlen : xs.length = 32 := by simp [xs]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hlen, hi]
  have heq : Arm64.word128OfBytesLE xs 16 = Arm64.word128OfBytesLE (xs ++ Arm64.leBytes64 0#64) 16 := by
    simp only [Arm64.word128OfBytesLE, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE, Nat.reduceAdd]
    rw [hgd 16 (by decide), hgd 17 (by decide), hgd 18 (by decide), hgd 19 (by decide),
        hgd 20 (by decide), hgd 21 (by decide), hgd 22 (by decide), hgd 23 (by decide),
        hgd 24 (by decide), hgd 25 (by decide), hgd 26 (by decide), hgd 27 (by decide),
        hgd 28 (by decide), hgd 29 (by decide), hgd 30 (by decide), hgd 31 (by decide)]
  simpa [xs, List.append_assoc] using heq.trans (fe51_word128_16 ⟨a0, a1, a2, a3, 0#64⟩)

theorem forget_aff_slot16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C S0 S2 D E : SepProp} {addr : BitVec 64} (v : BitVec 128) {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ (S0 ∗ ptsToUninit addr 16 ∗ S2) ∗ D ∗ E) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (S0 ∗ ptsToU128 addr .full v ∗ S2) ∗ D ∗ E) post := by
  refine Reaches.bupd_left ?_ h
  dsimp only [ptsToU128]; sep_frame <;> simp [Carbon.length_leBytes128]

theorem finish_sret {α : Type} {onExit : ProcessOutcome → Prop}
    {pc x30 sp outPtr : BitVec 64} {stackNeed : Nat}
    {pre inProps : SepProp} {rb0 : MachineRegs}
    {P : α → Prop} {enc : α → List (BitVec 8)} {outVal : α}
    (hvalid : P outVal)
    (hreach : Reaches onExit pc pre (fun pc' =>
      ⌜pc' = x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow sp stackNeed ∗
        ptsTo outPtr .full (enc outVal) ∗ inProps)) :
    Reaches onExit pc pre (fun pc' =>
      ⌜pc' = x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow sp stackNeed ∗
        (sepExists fun out : α => ⌜P out⌝ ∗ ptsTo outPtr .full (enc out)) ∗ inProps) := by
  refine Reaches.mono_post ?_ hreach
  intro pc'
  refine sepConj_mono_right _ (Carbon.sepExists_mono fun _ => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  exact Entails.trans
    (Carbon.pure_sepConj_intro_left hvalid Entails.rfl)
    (Carbon.sepExists_intro (fun out => ⌜P out⌝ ∗ ptsTo outPtr .full (enc out)) outVal)

theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  have hl : ∀ v : BitVec 128, (Arm64.leBytes128 v).length = 16 := Carbon.length_leBytes128
  dsimp only [ptsToU128]; rw [Carbon.ptsTo_append (by simp [hl]), hl]

theorem ptsToU128_leBytes64_pair (ptr : BitVec 64) (hi lo : BitVec 64) :
    ptsToU128 ptr .full (hi ++ lo) =
      ptsTo ptr .full (Arm64.leBytes64 lo ++ Arm64.leBytes64 hi) := by
  dsimp only [ptsToU128]; rw [leBytes128_append64]

theorem ptsToUninit_208_prologue (ptr : BitVec 64) :
    ptsToUninit ptr 208 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 32 ∗
       ptsToUninit (ptr + 64#64) 16 ∗ ptsToUninit (ptr + 80#64) 32 ∗ ptsToUninit (ptr + 112#64) 16 ∗
       ptsToUninit (ptr + 128#64) 16 ∗ ptsToUninit (ptr + 144#64) 16 ∗
       ptsToUninit (ptr + 160#64) 16 ∗ ptsToUninit (ptr + 176#64) 16 ∗ ptsToUninit (ptr + 192#64) 16) := by
  have u := @Carbon.ptsToUninit_add ptr
  rw [u (by decide : 192 + 16 ≤ _), u (by decide : 176 + 16 ≤ _), u (by decide : 160 + 16 ≤ _),
      u (by decide : 144 + 16 ≤ _), u (by decide : 128 + 16 ≤ _), u (by decide : 112 + 16 ≤ _),
      u (by decide : 80 + 32 ≤ _), u (by decide : 64 + 16 ≤ _), u (by decide : 32 + 32 ≤ _),
      u (by decide : 16 + 16 ≤ _)]
  simp only [sepConj_assoc]

theorem ptsTo_affineTable8_eq (ptr : BitVec 64) (dq : Dfrac)
    (n0 n1 n2 n3 n4 n5 n6 n7 : AffineNiels51) :
    ptsTo ptr dq (affineNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7]) =
      (ptsTo ptr dq (affineNiels51Bytes n0) ∗
       ptsTo (ptr + 120#64) dq (affineNiels51Bytes n1) ∗
       ptsTo (ptr + 240#64) dq (affineNiels51Bytes n2) ∗
       ptsTo (ptr + 360#64) dq (affineNiels51Bytes n3) ∗
       ptsTo (ptr + 480#64) dq (affineNiels51Bytes n4) ∗
       ptsTo (ptr + 600#64) dq (affineNiels51Bytes n5) ∗
       ptsTo (ptr + 720#64) dq (affineNiels51Bytes n6) ∗
       ptsTo (ptr + 840#64) dq (affineNiels51Bytes n7)) := by
  have hcons (p : BitVec 64) (x : AffineNiels51) (xs : List AffineNiels51)
      (h : xs.length ≤ 7) :
      ptsTo p dq ((x :: xs).flatMap affineNiels51Bytes) =
        (ptsTo p dq (affineNiels51Bytes x) ∗ ptsTo (p + 120#64) dq (xs.flatMap affineNiels51Bytes)) := by
    have hlen : (xs.flatMap affineNiels51Bytes).length = 120 * xs.length := by
      induction xs with
      | nil => simp
      | cons y ys ih => simp [List.flatMap_cons, ih (by simp at h; omega)]; omega
    change ptsTo p dq (affineNiels51Bytes x ++ xs.flatMap affineNiels51Bytes) = _
    rw [Carbon.ptsTo_append (by rw [EdwardsDefs.length_affineNiels51Bytes, hlen]; omega),
        EdwardsDefs.length_affineNiels51Bytes]
  dsimp only [affineNielsTableBytes]
  rw [hcons ptr n0 _ (by simp), hcons _ n1 _ (by simp), hcons _ n2 _ (by simp),
      hcons _ n3 _ (by simp), hcons _ n4 _ (by simp), hcons _ n5 _ (by simp),
      hcons _ n6 _ (by simp)]
  change _ = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, BitVec.add_assoc, BitVec.reduceAdd]

@[expose] def affAccSlots (spF : BitVec 64) (acc : AffineNiels51) : SepProp :=
  ptsToU128 spF .full (acc.xy2d.l3 ++ acc.xy2d.l2) ∗
  ptsToUninit (spF + 16#64) 16 ∗
  ptsToU128 (spF + 32#64) .full (acc.y_plus_x.l1 ++ acc.y_plus_x.l0) ∗
  ptsToU128 (spF + 48#64) .full (acc.y_minus_x.l1 ++ acc.y_minus_x.l0) ∗
  ptsToU128 (spF + 64#64) .full (acc.y_plus_x.l3 ++ acc.y_plus_x.l2) ∗
  ptsToU128 (spF + 80#64) .full (acc.y_minus_x.l3 ++ acc.y_minus_x.l2) ∗
  ptsToU128 (spF + 96#64) .full (acc.xy2d.l4 ++ acc.xy2d.l3) ∗
  ptsToU128 (spF + 112#64) .full (acc.xy2d.l2 ++ acc.xy2d.l1)

@[expose] def affSaved208 (rb0 : MachineRegs) : SepProp :=
  let spF := rb0.sp - 208#64
  ptsTo (spF + 128#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (spF + 144#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (spF + 160#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (spF + 176#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (spF + 192#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

@[expose] def AffTail (rb0 rb : MachineRegs) : Prop :=
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ SimdLow8 rb0 rb

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffineAux
