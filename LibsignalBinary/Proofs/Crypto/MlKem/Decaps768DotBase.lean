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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import

/-!
# Shared Carrier, `.rodata`, & Loop Helpers for `Decaps768*Dot` (`Decaps768DotBase`)

Factors out `accStack13`, `.rodata` 4-`u16` zeta extraction, `vec16PairsFrom` splitting,
accumulator stack reclamation, and parametric inner-16 / outer-3 dot-product loop combinators
shared by `Decaps768CpaDecDot`, `Decaps768ReencVDot`, and `Decaps768ReencUDot` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase

open Arm64 (leBytes16 leBytes128 word16OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches emp subPState regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdIns16)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot ptsTo_to_scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  zetasAtom reaches_forget_ptsTo zetasAtom_word16_eq zetasAtom_u16_zext32_ne_0x8000
  poly16ToBytes vec32ToBytes vec32SlotsFrom vec16PairsFrom
  ptsTo_vec32ToBytes_eq_pairs32 ptsTo_vec32ToBytes_eq_slots16
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwNttZetaVec hwNttMulOut0 hwNttMulOut1 hwNttMulOut0_eq_polyVec128 hwNttMulOut1_eq_polyVec128
  zeroPoly16 neonPolyNttMul16_size polyAdd16_zeroPoly16_left polyVec128_zeroPoly16
)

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
  Reaches.mono_pre (Entails.trans hpull (AtomSep.sepConj_elim_right _ R)) hcont

theorem zetaTableAt_zext32_ne_0x8000 {k : Nat} (hk : k < 128) :
    ((zetaTableAt k).zeroExtend 32 == 0x00008000#32) = false := by
  have heq : zetaTableAt k = word16OfBytesLE zetasAtom.bytes (2 * k) :=
    (zetasAtom_word16_eq hk).symm
  rw [heq]
  exact zetasAtom_u16_zext32_ne_0x8000 hk

theorem trunc16_zext64_16 (z : BitVec 16) : (z.zeroExtend 64).truncate 16 = z := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem zetasAtom_bytes_len : zetasAtom.bytes.length = 256 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem readSlice_split2 (bs : List (BitVec 8)) (off n : Nat) :
    AtomSep.Pure.readSlice bs off (2 + n) =
      AtomSep.Pure.readSlice bs off 2 ++ AtomSep.Pure.readSlice bs (off + 2) n := by
  unfold AtomSep.Pure.readSlice
  rw [← List.take_append_drop 2 ((bs.drop off).take (2 + n)),
      List.take_take, Nat.min_eq_left (Nat.le_add_right 2 n),
      List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

private theorem zetas_slice8_eq_4u16 {c : Nat} (hc : c < 16) :
    AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * c) 8 =
      leBytes16 (zetaTableAt (64 + 4 * c)) ++
      (leBytes16 (zetaTableAt (64 + 4 * c + 1)) ++
      (leBytes16 (zetaTableAt (64 + 4 * c + 2)) ++
       leBytes16 (zetaTableAt (64 + 4 * c + 3)))) := by
  have hlen : zetasAtom.bytes.length = 256 := zetasAtom_bytes_len
  have h2 : ∀ k, k < 128 →
      leBytes16 (zetaTableAt k) = AtomSep.Pure.readSlice zetasAtom.bytes (2 * k) 2 := fun k hk => by
    have heq : zetaTableAt k = word16OfBytesLE zetasAtom.bytes (2 * k) :=
      (zetasAtom_word16_eq hk).symm
    rw [heq]
    exact AtomSep.Pure.leBytes16_word16OfBytesLE_eq_readSlice (by omega)
  rw [h2 (64 + 4 * c) (by omega), h2 (64 + 4 * c + 1) (by omega),
      h2 (64 + 4 * c + 2) (by omega), h2 (64 + 4 * c + 3) (by omega)]
  have h0 : 2 * (64 + 4 * c) = 128 + 8 * c := by omega
  have h1 : 2 * (64 + 4 * c + 1) = (128 + 8 * c) + 2 := by omega
  have h2' : 2 * (64 + 4 * c + 2) = ((128 + 8 * c) + 2) + 2 := by omega
  have h3 : 2 * (64 + 4 * c + 3) = (((128 + 8 * c) + 2) + 2) + 2 := by omega
  rw [h0, h1, h2', h3]
  have h8 : AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * c) 8 =
      AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * c) (2 + (2 + (2 + 2))) := rfl
  rw [h8, readSlice_split2, readSlice_split2, readSlice_split2]

theorem roData_zetas_4u16 (pl0 : LinkPlacement) {c : Nat} (hc : c < 16) :
    let zPtr := pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * c)
    RODataAtomLoaded zetasAtom pl0 ⊢
      RODataAtomLoaded zetasAtom pl0 ∗
        ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
        ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
        ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
        ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) := by
  intro zPtr
  conv => lhs; rw [AtomSep.pers_dup (RODataAtomLoaded zetasAtom pl0)]
  have hsize : zetasAtom.size = 256 := rfl
  have hex := AtomSep.ObjLink.roDataAtomLoaded_extract_slice
    (atom := zetasAtom) (pl := pl0) (off := 128 + 8 * c) (len := 8) (by omega) rfl zetasAtom_bytes_len
  have hsl : (zetasAtom.bytes.drop (128 + 8 * c)).take 8 =
      AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * c) 8 := rfl
  dsimp only [zPtr]
  generalize pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * c) = zp at hex ⊢
  rw [hsl, zetas_slice8_eq_4u16 hc] at hex
  have hl16 : ∀ x : BitVec 16, (leBytes16 x).length = 2 := AtomSep.length_leBytes16
  rw [AtomSep.ptsTo_append (by simp [hl16]),
      AtomSep.ptsTo_append (by simp [hl16]),
      AtomSep.ptsTo_append (by simp [hl16])] at hex
  simp only [hl16, BitVec.add_assoc, BitVec.reduceAdd] at hex
  exact Entails.trans (AtomSep.sepConj_mono_right _ hex) (by sep_perm)

@[simp] theorem word128OfBytesLE_pair_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have hlen : 0 + 16 ≤ (leBytes128 a ++ leBytes128 b).length := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]; omega
  have h := congrArg (fun l => word128OfBytesLE l 0) (AtomSep.Pure.leBytes128_word128OfBytesLE hlen)
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, List.drop_zero,
    List.take_left' (AtomSep.length_leBytes128 a), AtomSep.Pure.word128OfBytesLE_leBytes128] at h
  exact h

@[simp] theorem word128OfBytesLE_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have hlen : 16 + 16 ≤ (leBytes128 a ++ leBytes128 b).length := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]
  have h := congrArg (fun l => word128OfBytesLE l 0) (AtomSep.Pure.leBytes128_word128OfBytesLE hlen)
  have hdr : ((leBytes128 a ++ leBytes128 b).drop 16).take 16 = leBytes128 b := by
    rw [List.drop_left' (AtomSep.length_leBytes128 a)]
    exact List.take_of_length_le (by rw [AtomSep.length_leBytes128])
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, hdr, AtomSep.Pure.word128OfBytesLE_leBytes128] at h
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
    rw [AtomSep.sepConj_assoc, hadd, ih (s + 1)]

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
      rw [AtomSep.sepConj_assoc]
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
    BitVec.add_zero, AtomSep.emp_sepConj, AtomSep.sepConj_emp]
  have hl128 : (leBytes128 0#128).length + (leBytes128 0#128).length ≤ 2 ^ 64 := by decide
  rw [AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128,
      AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128,
      AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128,
      AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128,
      AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128,
      AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128,
      AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128,
      AtomSep.ptsTo_append hl128, AtomSep.ptsTo_append hl128]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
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
  simp only [AtomSep.length_leBytes128]
  have hu96 : uninitSlots sp 0x880 16 6 = ptsToUninit (sp + 0x880#64) 96 :=
    (ptsToUninit_eq_uninitSlots sp 0x880 16 6 (by decide)).symm
  dsimp only [uninitSlots] at hu96
  simp only [Nat.reduceAdd, AtomSep.sepConj_emp] at hu96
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
    (AtomSep.sepConj_mono (Entails.refl _)
      (AtomSep.sepConj_mono
        (AtomSep.sepConj_mono hs0 (AtomSep.sepConj_mono hs1 (AtomSep.sepConj_mono hs2
          (AtomSep.sepConj_mono hs3 (AtomSep.sepConj_mono hs4 (AtomSep.sepConj_mono hs5 hs6))))))
        (Entails.refl _)))
  sep_perm

/-! ## Parametric 3-Way NTT Dot-Product Loop Combinators -/

theorem neg32_zext64_trunc16' (z : BitVec 16) :
    ((0#32 - z.zeroExtend 32).zeroExtend 64).truncate 16 = -z := by
  have hz := z.isLt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

theorem hwNttZetaVec_fold (zA zB : BitVec 16) :
    simdIns16 (simdIns16 (simdIns16 ((zA.zeroExtend 32).zeroExtend 128) 1 zB) 2 (-zA)) 3 (-zB) =
      hwNttZetaVec zA zB := rfl

theorem mono_first {A B Rest P Q : SepProp}
    (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) (h3 : B ∗ Rest ⊢ Q) : P ⊢ Q :=
  Entails.trans h1 (Entails.trans (AtomSep.sepConj_mono h2 (Entails.refl Rest)) h3)

theorem drop_discarded4 {onExit : ProcessOutcome → Prop} {pc zPtr : BitVec 64}
    {b0 b1 b2 b3 : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo zPtr .discarded b0 ∗ ptsTo (zPtr + 2#64) .discarded b1 ∗
      ptsTo (zPtr + 4#64) .discarded b2 ∗ ptsTo (zPtr + 6#64) .discarded b3 ∗ R)
    (hcont : Reaches onExit pc R post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  refine drop_discarded (a := zPtr) (Entails.refl _) ?_
  refine drop_discarded (a := zPtr + 2#64) (Entails.refl _) ?_
  refine drop_discarded (a := zPtr + 4#64) (Entails.refl _) ?_
  exact drop_discarded (a := zPtr + 6#64) (Entails.refl _) hcont

theorem hwNttMulOut0_eq_mod (lhs rhs : Poly16) {c : Nat} (hc : c < 16) :
    hwNttMulOut0
      (PolyVec128 lhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (PolyVec128 lhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (PolyVec128 rhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (PolyVec128 rhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (hwNttZetaVec (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 2)))
      (hwNttZetaVec (zetaTableAt (64 + 4 * c + 1)) (zetaTableAt (64 + 4 * c + 3))) =
      PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ := by
  simp only [Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32)]
  exact hwNttMulOut0_eq_polyVec128 lhs rhs hc

theorem hwNttMulOut1_eq_mod (lhs rhs : Poly16) {c : Nat} (hc : c < 16) :
    hwNttMulOut1
      (PolyVec128 lhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (PolyVec128 lhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (PolyVec128 rhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (PolyVec128 rhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (hwNttZetaVec (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 2)))
      (hwNttZetaVec (zetaTableAt (64 + 4 * c + 1)) (zetaTableAt (64 + 4 * c + 3))) =
      PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  simp only [Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32)]
  exact hwNttMulOut1_eq_polyVec128 lhs rhs hc

theorem vec16Pairs_to_vec32Slots (addr : BitVec 64) (p : Poly16) :
    vec16PairsFrom addr .full (PolyVec128 p) 0 16 ⊢
      vec32SlotsFrom addr .full (PolyVec128 p) 0 32 := by
  rw [← ptsTo_vec32ToBytes_eq_pairs32, ptsTo_vec32ToBytes_eq_slots16]; exact Entails.refl _

theorem vec32Slots_to_poly16 (addr : BitVec 64) (p : Poly16) :
    vec32SlotsFrom addr .full (PolyVec128 p) 0 32 ⊢ ptsTo addr .full (poly16ToBytes p) := by
  change vec32SlotsFrom addr .full (PolyVec128 p) 0 32 ⊢ ptsTo addr .full (vec32ToBytes (PolyVec128 p))
  rw [← ptsTo_vec32ToBytes_eq_slots16]; exact Entails.refl _

theorem poly16_to_vec32Slots (addr : BitVec 64) (p : Poly16) :
    ptsTo addr .full (poly16ToBytes p) ⊢ vec32SlotsFrom addr .full (PolyVec128 p) 0 32 := by
  change ptsTo addr .full (vec32ToBytes (PolyVec128 p)) ⊢ vec32SlotsFrom addr .full (PolyVec128 p) 0 32
  rw [ptsTo_vec32ToBytes_eq_slots16]; exact Entails.refl _

theorem step_dot_inner16 {onExit : ProcessOutcome → Prop}
    {loopAtom : CodeAtom} {plSub pl : LinkPlacement}
    {lhsPtr rhsPtr tmpPtr innerOff brOff exitOff : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs : Poly16)
    (mkInner : MachineRegs → BitVec 64 → BitVec 64 → MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp} (rbS0 : MachineRegs)
    (hIter : ∀ (c : Nat) (_hc : c < 16) (zPtr : BitVec 64) (rbS : MachineRegs) (R' : SepProp),
      (∀ rbS' : MachineRegs,
        Reaches onExit (plSub.atomAddr loopAtom.id + brOff)
          (CodeAtomLoaded loopAtom plSub ∗
            regsOwn { mkInner rbS' (BitVec.ofNat 64 (32 * c) + 32#64) ((zPtr + 8#64) + 6#64) with
              pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗
            vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
            vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
            vec16PairsFrom tmpPtr .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (c + 1) ∗
            vec16PairsFrom tmpPtr .full (PolyVec128 zeroPoly16) (c + 1) (16 - (c + 1)) ∗ R') post) →
      Reaches onExit (plSub.atomAddr loopAtom.id + innerOff)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn (mkInner rbS (BitVec.ofNat 64 (32 * c)) (zPtr + 6#64)) ∗
          ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
          ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
          ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
          ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom tmpPtr .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c ∗
          vec16PairsFrom tmpPtr .full (PolyVec128 zeroPoly16) c (16 - c) ∗ R') post)
    (hBrCont : ∀ (c : Nat) (_hc : c + 1 < 16) (rbS' : MachineRegs) (zCur : BitVec 64) (R' : SepProp),
      Reaches onExit (plSub.atomAddr loopAtom.id + innerOff)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn (mkInner { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 }
            (BitVec.ofNat 64 (32 * c) + 32#64) zCur) ∗ R') post →
      Reaches onExit (plSub.atomAddr loopAtom.id + brOff)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { mkInner rbS' (BitVec.ofNat 64 (32 * c) + 32#64) zCur with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗ R') post)
    (hBrExit : ∀ (rbS' : MachineRegs) (zCur : BitVec 64) (R' : SepProp),
      Reaches onExit (plSub.atomAddr loopAtom.id + exitOff)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn (mkInner { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * 15) + 32#64) 0x200#64 }
            0x200#64 zCur) ∗ R') post →
      Reaches onExit (plSub.atomAddr loopAtom.id + brOff)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { mkInner rbS' (BitVec.ofNat 64 (32 * 15) + 32#64) zCur with
            pstate := subPState (BitVec.ofNat 64 (32 * 15) + 32#64) 0x200#64 } ∗ R') post)
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + exitOff)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
          regsOwn (mkInner rbS' 0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64)) ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom tmpPtr .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 16 ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + innerOff)
      (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
        regsOwn (mkInner rbS0 0#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64)) ∗
        vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom tmpPtr .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 0 ∗
        vec16PairsFrom tmpPtr .full (PolyVec128 zeroPoly16) 0 16 ∗ R) post := by
  have hFrom : ∀ (k : Nat) (_hk_pos : 0 < k) (_hk : k ≤ 16) (rbS : MachineRegs),
      Reaches onExit (plSub.atomAddr loopAtom.id + innerOff)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
          regsOwn (mkInner rbS (BitVec.ofNat 64 (32 * (16 - k)))
            ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * (16 - k))) + 6#64)) ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom tmpPtr .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (16 - k) ∗
          vec16PairsFrom tmpPtr .full (PolyVec128 zeroPoly16) (16 - k) k ∗ R) post := by
    intro k hk_pos hk rbS
    induction k generalizing rbS with
    | zero => omega
    | succ k' ih =>
      have hc : 16 - (k' + 1) < 16 := by omega
      have hro := roData_zetas_4u16 pl hc; dsimp only at hro
      have hrem' : vec16PairsFrom tmpPtr .full (PolyVec128 zeroPoly16) (16 - (k' + 1)) (k' + 1) =
          vec16PairsFrom tmpPtr .full (PolyVec128 zeroPoly16) (16 - (k' + 1)) (16 - (16 - (k' + 1))) := by
        congr 1; omega
      refine Reaches.mono_pre
        (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono hro (Entails.refl _))) ?_
      refine Reaches.mono_pre (by rw [hrem']; sep_perm)
        (hIter (16 - (k' + 1)) hc (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * (16 - (k' + 1))))
          rbS (RODataAtomLoaded zetasAtom pl ∗ R) fun rbS' => ?_)
      rw [bv64_zptr_succ (pl.atomAddr zetasAtom.id) (16 - (k' + 1))]
      by_cases hk0 : k' = 0
      · subst hk0
        refine hBrExit rbS' ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) _ ?_
        rw [show 16 - (15 + 1) = 0 from rfl, vec16PairsFrom_zero]
        exact Reaches.mono_pre (by sep_perm)
          (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * 15) + 32#64) 0x200#64 })
      · have hstep : 16 - (k' + 1) + 1 = 16 - k' := by omega
        refine hBrCont (16 - (k' + 1)) (by omega) rbS' _ _ ?_
        rw [bv64_32_mul_succ, show 16 - (16 - (k' + 1) + 1) = k' by omega, hstep]
        exact Reaches.mono_pre (by sep_perm)
          (ih (by omega) (by omega)
            { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * (16 - k'))) 0x200#64 })
  simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hFrom 16 (by decide) (by decide) rbS0

theorem step_dot_outer3 {onExit : ProcessOutcome → Prop}
    {loopAtom : CodeAtom} {plSub pl : LinkPlacement}
    {lhsBase rhsBase tmpPtr exitOff : BitVec 64}
    {dqL0 dqL1 dqL2 dqR0 dqR1 dqR2 : Dfrac}
    (l0 l1 l2 r0 r1 r2 : Poly16)
    (Acc : Poly16 → SepProp) (Reg : Nat → Poly16 → MachineRegs → SepProp)
    {rbS0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hStep : ∀ (j : Fin 3) (lhs rhs acc : Poly16) (dqL dqR : Dfrac) (rbS : MachineRegs) (R' : SepProp),
      (∀ rbS' : MachineRegs,
        let nextAcc := polyAdd16 acc (neonPolyNttMul16 lhs rhs)
        Reaches onExit (if j.val < 2 then plSub.atomAddr loopAtom.id + 0x000#64
                        else plSub.atomAddr loopAtom.id + exitOff)
          (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
            Reg (j.val + 1) nextAcc rbS' ∗
            ptsTo (lhsBase + BitVec.ofNat 64 (0x200 * j.val)) dqL (poly16ToBytes lhs) ∗
            ptsTo (rhsBase + BitVec.ofNat 64 (0x200 * j.val)) dqR (poly16ToBytes rhs) ∗
            ptsToUninit tmpPtr 512 ∗ Acc nextAcc ∗ R') post) →
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x000#64)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗
          Reg j.val acc rbS ∗
          ptsTo (lhsBase + BitVec.ofNat 64 (0x200 * j.val)) dqL (poly16ToBytes lhs) ∗
          ptsTo (rhsBase + BitVec.ofNat 64 (0x200 * j.val)) dqR (poly16ToBytes rhs) ∗
          ptsToUninit tmpPtr 512 ∗ Acc acc ∗ R') post)
    (hDone : ∀ rbS3 : MachineRegs,
      let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 l0 r0) (neonPolyNttMul16 l1 r1)) (neonPolyNttMul16 l2 r2)
      Reaches onExit (plSub.atomAddr loopAtom.id + exitOff)
        (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗ Reg 3 dot16 rbS3 ∗
          ptsTo lhsBase dqL0 (poly16ToBytes l0) ∗ ptsTo (lhsBase + 0x200#64) dqL1 (poly16ToBytes l1) ∗
          ptsTo (lhsBase + 0x400#64) dqL2 (poly16ToBytes l2) ∗
          ptsTo rhsBase dqR0 (poly16ToBytes r0) ∗ ptsTo (rhsBase + 0x200#64) dqR1 (poly16ToBytes r1) ∗
          ptsTo (rhsBase + 0x400#64) dqR2 (poly16ToBytes r2) ∗
          ptsToUninit tmpPtr 512 ∗ Acc dot16 ∗ R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x000#64)
      (CodeAtomLoaded loopAtom plSub ∗ RODataAtomLoaded zetasAtom pl ∗ Reg 0 zeroPoly16 rbS0 ∗
        ptsTo lhsBase dqL0 (poly16ToBytes l0) ∗ ptsTo (lhsBase + 0x200#64) dqL1 (poly16ToBytes l1) ∗
        ptsTo (lhsBase + 0x400#64) dqL2 (poly16ToBytes l2) ∗
        ptsTo rhsBase dqR0 (poly16ToBytes r0) ∗ ptsTo (rhsBase + 0x200#64) dqR1 (poly16ToBytes r1) ∗
        ptsTo (rhsBase + 0x400#64) dqR2 (poly16ToBytes r2) ∗
        ptsToUninit tmpPtr 512 ∗ Acc zeroPoly16 ∗ R) post := by
  refine Reaches.mono_pre (by simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (hStep 0 l0 r0 zeroPoly16 dqL0 dqR0 rbS0 _ fun rbS1 => ?_)
  dsimp only [Fin.val_zero, show (0 : Nat) < 2 by decide, ↓reduceIte, Nat.mul_zero, BitVec.add_zero]
  rw [polyAdd16_zeroPoly16_left (neonPolyNttMul16_size l0 r0)]
  refine Reaches.mono_pre (by simp only [Fin.val_one, Nat.mul_one]; sep_cancel; exact Entails.refl _)
    (hStep 1 l1 r1 (neonPolyNttMul16 l0 r0) dqL1 dqR1 rbS1 _ fun rbS2 => ?_)
  dsimp only [Fin.val_one, show (1 : Nat) < 2 by decide, ↓reduceIte, Nat.mul_one]
  refine Reaches.mono_pre (by simp only [show (2 : Fin 3).val = 2 from rfl, Nat.reduceMul]; sep_cancel; exact Entails.refl _)
    (hStep 2 l2 r2 (polyAdd16 (neonPolyNttMul16 l0 r0) (neonPolyNttMul16 l1 r1)) dqL2 dqR2 rbS2 _ fun rbS3 => ?_)
  dsimp only [show (2 : Fin 3).val = 2 from rfl, show ¬ (2 < 2) by decide, ↓reduceIte, Nat.reduceMul]
  exact Reaches.mono_pre (by sep_perm) (hDone rbS3)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase
