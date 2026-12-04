/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import

/-!
# Shared Carrier & `.rodata` Helpers for `CpaDecDot` & `ReencVDot` (`Decaps768DotBase`)

Factors out `accStack13`, `.rodata` 4-`u16` zeta extraction, `vec16PairsFrom` splitting, and
accumulator stack reclamation shared by `Decaps768CpaDecDot` and `Decaps768ReencVDot`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase

open Arm64 (leBytes16 leBytes128 word16OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails MachineRegs Reaches emp regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot ptsTo_to_scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  zetasAtom reaches_forget_ptsTo zetasAtom_word16_eq zetasAtom_u16_zext32_ne_0x8000
  vec16PairsFrom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (zeroPoly16 polyVec128_zeroPoly16)

@[expose] def accStack13 (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x940#64) .full (leBytes128 (vecs ⟨0, by decide⟩)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗
  ptsTo (sp + 0x8f0#64) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (vecs ⟨12, by decide⟩))

theorem bind_regs_after_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

theorem bind_regs_after_code2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c1 c2 : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (c1 ∗ c2 ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (c1 ∗ c2 ∗ regsOwn rb ∗ R) post :=
  h rb rfl

theorem drop_discarded {onExit : ProcessOutcome → Prop} {pc a : BitVec 64}
    {bs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo a .discarded bs ∗ R)
    (hcont : Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (Carbon.sepConj_elim_right _ R)) hcont

theorem zetaTableAt_zext32_ne_0x8000 {k : Nat} (hk : k < 128) :
    ((zetaTableAt k).zeroExtend 32 == 0x00008000#32) = false := by
  have heq : zetaTableAt k = word16OfBytesLE zetasAtom.bytes (2 * k) :=
    (zetasAtom_word16_eq hk).symm
  rw [heq]
  exact zetasAtom_u16_zext32_ne_0x8000 hk

theorem trunc16_zext64_16 (z : BitVec 16) : (z.zeroExtend 64).truncate 16 = z := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem zetas_slice8_eq_4u16 {c : Nat} (hc : c < 16) :
    Carbon.Pure.readSlice zetasAtom.bytes (128 + 8 * c) 8 =
      leBytes16 (zetaTableAt (64 + 4 * c)) ++
      (leBytes16 (zetaTableAt (64 + 4 * c + 1)) ++
      (leBytes16 (zetaTableAt (64 + 4 * c + 2)) ++
       leBytes16 (zetaTableAt (64 + 4 * c + 3)))) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals rfl

theorem roData_zetas_4u16 (pl0 : LinkPlacement) {c : Nat} (hc : c < 16) :
    let zPtr := pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * c)
    RODataAtomLoaded zetasAtom pl0 ⊢
      RODataAtomLoaded zetasAtom pl0 ∗
        ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
        ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
        ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
        ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) := by
  intro zPtr
  conv => lhs; rw [Carbon.pers_dup (RODataAtomLoaded zetasAtom pl0)]
  have hsize : zetasAtom.size = 256 := rfl
  have hex := Carbon.ObjLink.roDataAtomLoaded_extract_slice
    (atom := zetasAtom) (pl := pl0) (off := 128 + 8 * c) (len := 8) (by omega) rfl rfl
  have hsl : (zetasAtom.bytes.drop (128 + 8 * c)).take 8 =
      Carbon.Pure.readSlice zetasAtom.bytes (128 + 8 * c) 8 := rfl
  dsimp only [zPtr]
  generalize pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * c) = zp at hex ⊢
  rw [hsl, zetas_slice8_eq_4u16 hc] at hex
  have hl16 : ∀ x : BitVec 16, (leBytes16 x).length = 2 := Carbon.length_leBytes16
  rw [Carbon.ptsTo_append (by simp [hl16]),
      Carbon.ptsTo_append (by simp [hl16]),
      Carbon.ptsTo_append (by simp [hl16])] at hex
  simp only [hl16, BitVec.add_assoc, BitVec.reduceAdd] at hex
  exact Entails.trans (Carbon.sepConj_mono_right _ hex) (by sep_perm)

@[simp] theorem word128OfBytesLE_pair_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have hlen : 0 + 16 ≤ (leBytes128 a ++ leBytes128 b).length := by
    rw [List.length_append, Carbon.length_leBytes128, Carbon.length_leBytes128]; omega
  have h := congrArg (fun l => word128OfBytesLE l 0) (Carbon.Pure.leBytes128_word128OfBytesLE hlen)
  rw [Carbon.Pure.word128OfBytesLE_leBytes128, List.drop_zero,
    List.take_left' (Carbon.length_leBytes128 a), Carbon.Pure.word128OfBytesLE_leBytes128] at h
  exact h

@[simp] theorem word128OfBytesLE_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have hlen : 16 + 16 ≤ (leBytes128 a ++ leBytes128 b).length := by
    rw [List.length_append, Carbon.length_leBytes128, Carbon.length_leBytes128]
  have h := congrArg (fun l => word128OfBytesLE l 0) (Carbon.Pure.leBytes128_word128OfBytesLE hlen)
  have hdr : ((leBytes128 a ++ leBytes128 b).drop 16).take 16 = leBytes128 b := by
    rw [List.drop_left' (Carbon.length_leBytes128 a)]
    exact List.take_of_length_le (by rw [Carbon.length_leBytes128])
  rw [Carbon.Pure.word128OfBytesLE_leBytes128, hdr, Carbon.Pure.word128OfBytesLE_leBytes128] at h
  exact h

@[simp] theorem vec16PairsFrom_zero (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s : Nat) :
    vec16PairsFrom base dq vecs s 0 = emp := rfl

theorem vec16PairsFrom_succ (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s n : Nat) :
    vec16PairsFrom base dq vecs s (n + 1) =
      ptsTo (base + BitVec.ofNat 64 (32 * s)) dq
        (leBytes128 (vecs ⟨(2 * s) % 32, Nat.mod_lt _ (by decide)⟩) ++
         leBytes128 (vecs ⟨(2 * s + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      vec16PairsFrom base dq vecs (s + 1) n := rfl

theorem vec16PairsFrom_append1 (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s n : Nat) :
    vec16PairsFrom base dq vecs s n ∗
      ptsTo (base + BitVec.ofNat 64 (32 * (s + n))) dq
        (leBytes128 (vecs ⟨(2 * (s + n)) % 32, Nat.mod_lt _ (by decide)⟩) ++
         leBytes128 (vecs ⟨(2 * (s + n) + 1) % 32, Nat.mod_lt _ (by decide)⟩)) =
    vec16PairsFrom base dq vecs s (n + 1) := by
  induction n generalizing s with
  | zero => simp [vec16PairsFrom_succ]
  | succ m ih =>
    rw [vec16PairsFrom_succ base dq vecs s m, vec16PairsFrom_succ base dq vecs s (m + 1)]
    have hadd : s + (m + 1) = (s + 1) + m := by omega
    rw [Carbon.sepConj_assoc, hadd, ih (s + 1)]

theorem vec16PairsFrom_split_at (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) {c : Nat} (hc : c < 16) :
    vec16PairsFrom base dq vecs 0 16 =
      vec16PairsFrom base dq vecs 0 c ∗
        ptsTo (base + BitVec.ofNat 64 (32 * c)) dq
          (leBytes128 (vecs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
            leBytes128 (vecs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        vec16PairsFrom base dq vecs (c + 1) (16 - (c + 1)) := by
  have hsplit : ∀ k m : Nat,
      vec16PairsFrom base dq vecs 0 (k + m) =
        vec16PairsFrom base dq vecs 0 k ∗ vec16PairsFrom base dq vecs k m := by
    intro k
    induction k with
    | zero => intro m; simp [vec16PairsFrom]
    | succ k' ih =>
      intro m
      have hk : k' + 1 + m = k' + (m + 1) := by omega
      rw [hk, ih (m + 1), ← vec16PairsFrom_append1 base dq vecs 0 k']
      dsimp only [vec16PairsFrom]
      simp only [Nat.zero_add]
      rw [Carbon.sepConj_assoc]
  have h16 : (16 : Nat) = c + ((16 - (c + 1)) + 1) := by omega
  conv => lhs; rw [h16]
  rw [hsplit c ((16 - (c + 1)) + 1), vec16PairsFrom_succ]

theorem bv64_32_mul_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

theorem bv64_zptr_succ (zBase : BitVec 64) (c : Nat) :
    (zBase + BitVec.ofNat 64 (128 + 8 * c)) + 8#64 =
      zBase + BitVec.ofNat 64 (128 + 8 * (c + 1)) := by
  have h8 : BitVec.ofNat 64 (128 + 8 * c) + 8#64 = BitVec.ofNat 64 (128 + 8 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  rw [BitVec.add_assoc, h8]

theorem bv64_zcur_step (zPtr : BitVec 64) :
    (zPtr + 6#64) + 8#64 = (zPtr + 8#64) + 6#64 := by
  have h14 : (6#64 : BitVec 64) + 8#64 = 8#64 + 6#64 := rfl
  rw [BitVec.add_assoc, h14, ← BitVec.add_assoc]

theorem bne_0x200_true_of_lt {c : Nat} (hc : c + 1 < 16) :
    ((BitVec.ofNat 64 (32 * c) + 32#64) != 0x200#64) = true := by
  rw [bv64_32_mul_succ, bne_iff_ne]
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

theorem tempZero32_to_pairs (base : BitVec 64) (prod : Poly16) :
    (     ptsTo (base + 0x1f0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x1e0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x1d0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x1c0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x1b0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x1a0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x190#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x180#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x170#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x160#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x150#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x140#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x130#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x120#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x110#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x100#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x0f0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x0e0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x0d0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x0c0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x0b0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x0a0#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x090#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x080#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x070#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x060#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x050#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x040#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x030#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x020#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x010#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 0x000#64) .full (leBytes128 0#128)) ⊢
    (vec16PairsFrom base .full (PolyVec128 prod) 0 0 ∗
     vec16PairsFrom base .full (PolyVec128 zeroPoly16) 0 16) := by
  dsimp only [vec16PairsFrom]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, polyVec128_zeroPoly16,
    BitVec.add_zero, Carbon.emp_sepConj, Carbon.sepConj_emp]
  have hl128 : (leBytes128 0#128).length + (leBytes128 0#128).length ≤ 2 ^ 64 := by decide
  rw [Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128,
      Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128,
      Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128,
      Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128,
      Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128,
      Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128,
      Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128,
      Carbon.ptsTo_append hl128, Carbon.ptsTo_append hl128]
  simp only [Carbon.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

theorem reclaim_accStack13_raw {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    (vecs : Fin 32 → BitVec 128) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit pc
      (ptsToUninit (sp + 0x880#64) 96 ∗
       (scratchSlot (sp + 0x8e0#64) ∗ scratchSlot (sp + 0x8f0#64) ∗ scratchSlot (sp + 0x900#64) ∗
        scratchSlot (sp + 0x910#64) ∗ scratchSlot (sp + 0x920#64) ∗ scratchSlot (sp + 0x930#64) ∗
        scratchSlot (sp + 0x940#64)) ∗ R) post) :
    Reaches onExit pc (accStack13 sp vecs ∗ R) post := by
  dsimp only [accStack13]
  refine reaches_forget_ptsTo (addr := sp + 0x880#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x890#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x8a0#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x8b0#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x8c0#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x8d0#64) (by sep_cancel; exact Entails.refl _) ?_
  simp only [Carbon.length_leBytes128]
  have hu96 : uninitSlots sp 0x880 16 6 = ptsToUninit (sp + 0x880#64) 96 :=
    (ptsToUninit_eq_uninitSlots sp 0x880 16 6 (by decide)).symm
  dsimp only [uninitSlots] at hu96
  simp only [Nat.reduceAdd, Carbon.sepConj_emp] at hu96
  refine Reaches.mono_pre ?_ hNext
  rw [← hu96]
  have hs0 := ptsTo_to_scratchSlot (sp + 0x8e0#64) (vecs ⟨6, by decide⟩)
  have hs1 := ptsTo_to_scratchSlot (sp + 0x8f0#64) (vecs ⟨5, by decide⟩)
  have hs2 := ptsTo_to_scratchSlot (sp + 0x900#64) (vecs ⟨4, by decide⟩)
  have hs3 := ptsTo_to_scratchSlot (sp + 0x910#64) (vecs ⟨3, by decide⟩)
  have hs4 := ptsTo_to_scratchSlot (sp + 0x920#64) (vecs ⟨2, by decide⟩)
  have hs5 := ptsTo_to_scratchSlot (sp + 0x930#64) (vecs ⟨1, by decide⟩)
  have hs6 := ptsTo_to_scratchSlot (sp + 0x940#64) (vecs ⟨0, by decide⟩)
  refine Entails.trans ?_
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono
        (Carbon.sepConj_mono hs0 (Carbon.sepConj_mono hs1 (Carbon.sepConj_mono hs2
          (Carbon.sepConj_mono hs3 (Carbon.sepConj_mono hs4 (Carbon.sepConj_mono hs5 hs6))))))
        (Entails.refl _)))
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase
