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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# 3-Way NTT Dot Product for P2_CpaDec `[0x1940 .. 0x1e54]` (`Decaps768CpaDecDot`)

Proves `step_cpaDec_dot` (`0x1aa4` outer 3-iteration + 16-iteration `ntt_multiply` loop) on a
compact `944`-byte relocation-free `subAtom` with `WordTree` decoding (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecDot

open Arm64 (leBytes16 leBytes128 word16OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails MachineRegs Reaches emp subPState regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdIns16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx
  reaches_with_subCtx reaches_forget_ptsTo
  vec32ToBytes poly16ToBytes vec16PairsFrom ptsTo_vec32ToBytes_eq_pairs32
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  decapsNeon_len subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice
  shiftPlSub_atomAddr_ne shiftPlSub_resolve_atom with_decaps_subAtom with_decaps_subAtomRel
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  poly5160Slots ptsTo_of_poly5160Slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW (invNttScratch7)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwNttZetaVec zext128_trunc32_zext64_16 neg32_zext64_trunc16
  hwNttMulOut0 hwNttMulOut1 hwNttMulOut0_eq_polyVec128 hwNttMulOut1_eq_polyVec128
  zeroPoly16 neonPolyNttMul16_size polyAdd16_zeroPoly16_left polyVec128_zeroPoly16
  simdAdd8h_comm_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase (
  accStack13 bind_regs_after_ctx bind_regs_after_code2 drop_discarded
  zetaTableAt_zext32_ne_0x8000 trunc16_zext64_16 roData_zetas_4u16
  word128OfBytesLE_pair_0 word128OfBytesLE_pair_16
  vec16PairsFrom_zero vec16PairsFrom_succ vec16PairsFrom_append1 vec16PairsFrom_split_at
  bv64_32_mul_succ bv64_zptr_succ bv64_zcur_step bne_0x200_true_of_lt
  tempZero32_to_pairs reclaim_accStack13_raw
)

@[expose] def outerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (jVal lhsPtr rhsPtr : BitVec 64) (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := jVal
    x9 := lhsPtr
    x11 := rhsPtr
    x10 := pl.atomAddr zetasAtom.id + 134#64
    x12 := 62209#64
    x13 := 3329#64
    x14 := sp + 0x2ed0#64
    x15 := rbS.x15
    x16 := rbS.x16
    x0 := rbS.x0, x1 := rbS.x1, x2 := rbS.x2, x3 := rbS.x3, x17 := rbS.x17, x18 := rbS.x18
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := { rb0.simd with
      v0 := 0#128
      v22 := accVecs ⟨13, by decide⟩
      v23 := accVecs ⟨14, by decide⟩
      v24 := accVecs ⟨15, by decide⟩
      v25 := accVecs ⟨16, by decide⟩
      v26 := accVecs ⟨17, by decide⟩
      v27 := accVecs ⟨18, by decide⟩
      v28 := accVecs ⟨19, by decide⟩
      v29 := accVecs ⟨20, by decide⟩
      v30 := accVecs ⟨21, by decide⟩
      v31 := accVecs ⟨22, by decide⟩
      v8 := accVecs ⟨23, by decide⟩
      v9 := accVecs ⟨24, by decide⟩
      v10 := accVecs ⟨25, by decide⟩
      v11 := accVecs ⟨26, by decide⟩
      v12 := accVecs ⟨27, by decide⟩
      v13 := accVecs ⟨28, by decide⟩
      v14 := accVecs ⟨29, by decide⟩
      v15 := accVecs ⟨30, by decide⟩
      v1 := accVecs ⟨31, by decide⟩
      v2 := rbS.simd.v2
      v3 := rbS.simd.v3
      v4 := rbS.simd.v4
      v5 := rbS.simd.v5
      v6 := rbS.simd.v6
      v7 := rbS.simd.v7
      v16 := rbS.simd.v16
      v17 := rbS.simd.v17
      v18 := rbS.simd.v18
      v19 := rbS.simd.v19
      v20 := rbS.simd.v20
      v21 := rbS.simd.v21 } }

@[expose] def innerRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (jVal lhsPtr rhsPtr innerOff zCur : BitVec 64) (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  { outerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr accVecs with
    x15 := innerOff
    x16 := zCur }

@[expose] def cpaDecDotExitRegs (rb0 rbS : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64)
    (accVecs : Fin 32 → BitVec 128) : MachineRegs :=
  innerRegs rb0 { rbS with pstate := subPState 3#64 3#64 } pl sp
    3#64 (sp + 0x5e00#64) (sp + 0x1cb0#64)
    0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) accVecs

/-! ## 1. Initialization Sub-Atoms `[0x1940 .. 0x1aa4]` -/

private def initRelBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1940 0x20

private def initRelRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1940 0x20

private theorem initRel_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtomRel 400 initRelBytes initRelRelocs)
        (shiftPlSub pl (subRelId 400) decapsulateNeonAtom.id 0x1940) :=
  codeAtomLoaded_subslice (len := 0x20) rfl rfl (by decide) (by decide) (by decide)
    (by rw [decapsNeon_len]; omega)

private def initZeroBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1960 0x144

private def initZeroAtom : CodeAtom := subAtom 401 initZeroBytes

private theorem initZero_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded initZeroAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1960)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x144) rfl (by decide) (by decide) (by decide)
    (by rw [decapsNeon_len]; omega) (by decide)

private theorem step_init_cpaDec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1aa4#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (outerRegs rb0 rbS' pl sp 0#64 (sp + 0x5800#64) (sp + 0x16b0#64) (PolyVec128 zeroPoly16)) ∗
          accStack13 sp (PolyVec128 zeroPoly16) ∗
          poly5160Slots sp .full (PolyVec128 zeroPoly16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsToUninit (sp + 0x880#64) 208 ∗
        ptsToUninit (sp + 0x5160#64) 512 ∗ R) post := by
  subst hrbSp
  have hemp : Decaps768LoadedCtx pl ⊢ emp := by
    rw [← Carbon.emp_sepConj (Decaps768LoadedCtx pl)]
    exact Carbon.sepConj_elim_left _ _
  refine with_decaps_subAtomRel (subCtx := emp) (len := 0x20) (endOff := 0x1960)
    initRel_sub hemp rfl fun exitRel => ?_
  have hzBnd : ((shiftPlSub pl (subRelId 400) decapsulateNeonAtom.id 0x1940).atomAddr
      zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := by
    rw [shiftPlSub_atomAddr_ne pl (subRelId 400) decapsulateNeonAtom.id zetasAtom.id 0x1940 (by decide)]
    exact hpl.zetas_bound
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x20
  have hres' : (shiftPlSub pl (subRelId 400) decapsulateNeonAtom.id 0x1940).resolveTarget
      (.atom zetasAtom.id 0) 134 = pl.atomAddr zetasAtom.id + 134#64 :=
    shiftPlSub_resolve_atom pl (subRelId 400) decapsulateNeonAtom.id zetasAtom.id 0x1940 134 (by decide)
  dsimp only [zetasAtom, LibsignalBinary.Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_0Atom] at hres'
  rw [hres']
  refine exitRel _ _ (by sep_cancel; exact Entails.refl _) ?_
  have hu880 : ptsToUninit (rb0.sp + 0x880#64) 208 = uninitSlots rb0.sp 0x880 16 13 :=
    ptsToUninit_eq_uninitSlots rb0.sp 0x880 16 13 (by decide)
  have hu5160 : ptsToUninit (rb0.sp + 0x5160#64) 512 = uninitSlots rb0.sp 0x5160 16 32 :=
    ptsToUninit_eq_uninitSlots rb0.sp 0x5160 16 32 (by decide)
  rw [hu880, hu5160]
  dsimp only [uninitSlots]
  simp only [Nat.reduceAdd, Carbon.sepConj_emp]
  refine with_decaps_subAtom (len := 0x144) (endOff := 0x1aa4) initZero_sub rfl fun plSub exitSub => ?_
  decaps_fast_steps to 0x144
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  apply bind_regs_after_code2; intro rbS' hrb
  have hz0 : ∀ k : Fin 32, PolyVec128 zeroPoly16 k = 0#128 := polyVec128_zeroPoly16
  have hrg : rbS' = outerRegs rb0 rbS' pl rb0.sp 0#64
      (rb0.sp + 0x5800#64) (rb0.sp + 0x16b0#64) (PolyVec128 zeroPoly16) := by
    subst hrb
    unfold outerRegs
    simp only [hz0]
    have ha9 : Add.add (rb0.sp + 0x5000#64) 0x800#64 = rb0.sp + 0x5800#64 := by
      change (rb0.sp + 0x5000#64) + 0x800#64 = _; rw [BitVec.add_assoc]; rfl
    have ha11 : Add.add (rb0.sp + 0x1000#64) 0x6b0#64 = rb0.sp + 0x16b0#64 := by
      change (rb0.sp + 0x1000#64) + 0x6b0#64 = _; rw [BitVec.add_assoc]; rfl
    have ha14 : Add.add (rb0.sp + 0x2000#64) 0xed0#64 = rb0.sp + 0x2ed0#64 := by
      change (rb0.sp + 0x2000#64) + 0xed0#64 = _; rw [BitVec.add_assoc]; rfl
    rw [ha9, ha11, ha14]
    rfl
  have hnx := hNext rbS'
  rw [← hrg] at hnx
  refine Reaches.mono_pre ?_ hnx
  dsimp only [accStack13, poly5160Slots]
  simp only [hz0]
  sep_perm


/-! ## 2. `944`-Byte Outer + Inner `ntt_multiply` Sub-Atom `[0x1aa4 .. 0x1e54]` -/

private def loopBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1aa4 0x3b0

private def loopAtom : CodeAtom := subAtom 402 loopBytes

private theorem loop_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded loopAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1aa4)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x3b0) rfl (by decide) (by decide) (by decide)
    (by rw [decapsNeon_len]; omega) (by decide)

private theorem neg32_zext64_trunc16' (z : BitVec 16) :
    ((0#32 - z.zeroExtend 32).zeroExtend 64).truncate 16 = -z := by
  have hz := z.isLt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

private theorem neg32_trunc16' (z : BitVec 16) :
    (0#32 - z.zeroExtend 32).truncate 16 = -z := by
  have hz := z.isLt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

private theorem hwNttZetaVec_fold (zA zB : BitVec 16) :
    simdIns16 (simdIns16 (simdIns16 ((zA.zeroExtend 32).zeroExtend 128) 1 zB) 2 (-zA)) 3 (-zB) =
      hwNttZetaVec zA zB := rfl

private theorem mono_first {A B Rest P Q : SepProp}
    (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) (h3 : B ∗ Rest ⊢ Q) : P ⊢ Q :=
  Entails.trans h1 (Entails.trans (Carbon.sepConj_mono h2 (Entails.refl Rest)) h3)

private theorem step_inner_iter_zptr {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp jVal lhsPtr rhsPtr zPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs : Poly16) (accVecs : Fin 32 → BitVec 128)
    {c : Nat} (hc : c < 16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x1b4#64)
        (CodeAtomLoaded loopAtom plSub ∗
          regsOwn { innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr
              (BitVec.ofNat 64 (32 * c) + 32#64)
              ((zPtr + 8#64) + 6#64) accVecs with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) (c + 1) (16 - (c + 1)) ∗
          R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x08c#64)
      (CodeAtomLoaded loopAtom plSub ∗
        regsOwn (innerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr
          (BitVec.ofNat 64 (32 * c)) (zPtr + 6#64) accVecs) ∗
        ptsTo zPtr .discarded (leBytes16 (zetaTableAt (64 + 4 * c))) ∗
        ptsTo (zPtr + 2#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 1))) ∗
        ptsTo (zPtr + 4#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 2))) ∗
        ptsTo (zPtr + 6#64) .discarded (leBytes16 (zetaTableAt (64 + 4 * c + 3))) ∗
        vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - c) ∗
        R) post := by
  have hrem : 16 - c = (16 - (c + 1)) + 1 := by omega
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hrem, vec16PairsFrom_succ (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - (c + 1)),
      vec16PairsFrom_split_at lhsPtr dqL (PolyVec128 lhs) hc,
      vec16PairsFrom_split_at rhsPtr dqR (PolyVec128 rhs) hc]
  unfold innerRegs outerRegs
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x094
  sym_branch hbr1
  · change (_ == 0x8000#32) = true at hbr1; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr1; cases hbr1
  · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0a0
    sym_branch hbr2
    · change (_ == 0x8000#32) = true at hbr2; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr2; cases hbr2
    · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0ac
      sym_branch hbr3
      · change (_ == 0x8000#32) = true at hbr3; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr3; cases hbr3
      · ntt768_chunk_steps (chunk := 4, latch := false) to 0x0b8
        sym_branch hbr4
        · change (_ == 0x8000#32) = true at hbr4; rw [zetaTableAt_zext32_ne_0x8000 (by omega)] at hbr4; cases hbr4
        · decaps_fast_steps to 0x1b4
          refine drop_discarded (a := zPtr) (by sep_cancel; exact Entails.refl _) ?_
          refine drop_discarded (a := zPtr + 2#64) (by sep_cancel; exact Entails.refl _) ?_
          refine drop_discarded (a := zPtr + 4#64) (by sep_cancel; exact Entails.refl _) ?_
          refine drop_discarded (a := zPtr + 6#64) (by sep_cancel; exact Entails.refl _) ?_
          apply bind_regs_after_ctx; intro rbS' hrb
          have hzc : zPtr + BitVec.ofNat 64 (6 + 8) = (zPtr + 8#64) + 6#64 := by
            rw [BitVec.add_assoc]; rfl
          have hrg : rbS' = { innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr
              (BitVec.ofNat 64 (32 * c) + 32#64)
              ((zPtr + 8#64) + 6#64) accVecs with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } := by
            subst hrb
            unfold innerRegs outerRegs
            rw [hzc]
            rfl
          have hout0 : hwNttMulOut0
              (PolyVec128 lhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
              (PolyVec128 lhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
              (PolyVec128 rhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
              (PolyVec128 rhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
              (hwNttZetaVec (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 2)))
              (hwNttZetaVec (zetaTableAt (64 + 4 * c + 1)) (zetaTableAt (64 + 4 * c + 3))) =
              PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ := by
            simp only [hm0, hm1]; exact hwNttMulOut0_eq_polyVec128 lhs rhs hc
          have hout1 : hwNttMulOut1
              (PolyVec128 lhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
              (PolyVec128 lhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
              (PolyVec128 rhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
              (PolyVec128 rhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
              (hwNttZetaVec (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 2)))
              (hwNttZetaVec (zetaTableAt (64 + 4 * c + 1)) (zetaTableAt (64 + 4 * c + 3))) =
              PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
            simp only [hm0, hm1]; exact hwNttMulOut1_eq_polyVec128 lhs rhs hc
          have hnx := hNext rbS'
          rw [← hrg] at hnx
          refine Reaches.mono_pre ?_ hnx
          rw [vec16PairsFrom_split_at lhsPtr dqL (PolyVec128 lhs) hc,
              vec16PairsFrom_split_at rhsPtr dqR (PolyVec128 rhs) hc]
          change (CodeAtomLoaded loopAtom plSub ∗ regsOwn rbS' ∗
            ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (hwNttMulOut0
                (PolyVec128 lhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
                (PolyVec128 lhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
                (PolyVec128 rhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
                (PolyVec128 rhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩) _ _) ++
               leBytes128 (hwNttMulOut1
                (PolyVec128 lhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
                (PolyVec128 lhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
                (PolyVec128 rhs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
                (PolyVec128 rhs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩) _ _)) ∗ _) ⊢ _
          simp only [trunc16_zext64_16, neg32_zext64_trunc16', hwNttZetaVec_fold]
          rw [hout0, hout1,
              ← vec16PairsFrom_append1 (sp + 0x2ed0#64) .full
                (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c]
          simp only [Nat.zero_add]
          sep_perm

private theorem step_inner_iter {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp jVal lhsPtr rhsPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs : Poly16) (accVecs : Fin 32 → BitVec 128)
    {c : Nat} (hc : c < 16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x1b4#64)
        (CodeAtomLoaded loopAtom plSub ∗
          RODataAtomLoaded zetasAtom pl ∗
          regsOwn { innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr
              (BitVec.ofNat 64 (32 * c) + 32#64)
              ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * (c + 1))) + 6#64) accVecs with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) (c + 1) (16 - (c + 1)) ∗
          R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x08c#64)
      (CodeAtomLoaded loopAtom plSub ∗
        RODataAtomLoaded zetasAtom pl ∗
        regsOwn (innerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr
          (BitVec.ofNat 64 (32 * c))
          ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * c)) + 6#64) accVecs) ∗
        vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 c ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) c (16 - c) ∗
        R) post := by
  have hro := roData_zetas_4u16 pl hc
  dsimp only at hro
  refine Reaches.mono_pre
    (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono hro (Entails.refl _))) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_inner_iter_zptr (pl := pl) (sp := sp) (jVal := jVal)
      (lhsPtr := lhsPtr) (rhsPtr := rhsPtr) (dqL := dqL) (dqR := dqR)
      (zPtr := pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * c))
      (R := RODataAtomLoaded zetasAtom pl ∗ R)
      rb0 rbS lhs rhs accVecs hc fun rbS' => ?_)
  rw [bv64_zptr_succ (pl.atomAddr zetasAtom.id) c]
  exact Reaches.mono_pre (by sep_perm) (hNext rbS')

private theorem step_inner_from {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 : MachineRegs) {sp jVal lhsPtr rhsPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs : Poly16) (accVecs : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (k : Nat) (hk_pos : 0 < k) (hk : k ≤ 16) (rbS : MachineRegs)
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x1b8#64)
        (CodeAtomLoaded loopAtom plSub ∗
          RODataAtomLoaded zetasAtom pl ∗
          regsOwn (innerRegs rb0 rbS' pl sp jVal lhsPtr rhsPtr 0x200#64
            ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64) accVecs) ∗
          vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
          vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 16 ∗
          R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x08c#64)
      (CodeAtomLoaded loopAtom plSub ∗
        RODataAtomLoaded zetasAtom pl ∗
        regsOwn (innerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr
          (BitVec.ofNat 64 (32 * (16 - k)))
          ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * (16 - k))) + 6#64) accVecs) ∗
        vec16PairsFrom lhsPtr dqL (PolyVec128 lhs) 0 16 ∗
        vec16PairsFrom rhsPtr dqR (PolyVec128 rhs) 0 16 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (16 - k) ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) (16 - k) k ∗
        R) post := by
  induction k generalizing rbS with
  | zero => omega
  | succ k' ih =>
    by_cases hk0 : k' = 0
    · subst hk0
      have hc15 : 16 - 1 = 15 := rfl
      have hr15 : 1 = 16 - 15 := rfl
      rw [hc15]
      conv => arg 3; rw [hr15]
      refine step_inner_iter rb0 rbS lhs rhs accVecs (by decide) fun rbS' => ?_
      unfold innerRegs outerRegs
      sym_branch hbr
      have hx : BitVec.ofNat 64 (32 * 15) + 32#64 = 0x200#64 := by decide
      have h16 : 16 - (15 + 1) = 0 := rfl
      rw [h16, vec16PairsFrom_zero]
      refine Reaches.mono_pre ?_
        (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * 15) + 32#64) 0x200#64 })
      dsimp only [innerRegs, outerRegs]
      rw [hx]
      sep_perm
    · have hc_lt : 16 - (k' + 1) < 16 := by omega
      have hrem_eq :
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16)
            (16 - (k' + 1)) (k' + 1) =
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16)
            (16 - (k' + 1)) (16 - (16 - (k' + 1))) := by congr 1; omega
      have hrem_next : 16 - (16 - (k' + 1) + 1) = k' := by omega
      have hstep_c : 16 - (k' + 1) + 1 = 16 - k' := by omega
      rw [hrem_eq]
      refine step_inner_iter rb0 rbS lhs rhs accVecs hc_lt fun rbS' => ?_
      unfold innerRegs outerRegs
      sym_branch hbr
      · rw [hrem_next, hstep_c]
        have hx : BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 32#64 =
            BitVec.ofNat 64 (32 * (16 - k')) := by
          rw [bv64_32_mul_succ, hstep_c]
        refine Reaches.mono_pre ?_
          (ih (by omega) (by omega)
            { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 32#64) 0x200#64 })
        dsimp only [innerRegs, outerRegs]
        rw [hx]
        sep_perm
      · rw [bne_0x200_true_of_lt (by omega)] at hbr; cases hbr

/-! ## 3. Full Outer Iteration (`0x000 -> 0x3ac`) & 3-Iteration Instantiation -/

attribute [local irreducible] PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 vec16PairsFrom

private theorem step_outer_iter {onExit : ProcessOutcome → Prop} {plSub pl : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp jVal lhsPtr rhsPtr : BitVec 64}
    {dqL dqR : Dfrac} (lhs rhs acc : Poly16) (prevOut : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      let nextAcc := polyAdd16 acc (neonPolyNttMul16 lhs rhs)
      Reaches onExit (plSub.atomAddr loopAtom.id + 0x3ac#64)
        (CodeAtomLoaded loopAtom plSub ∗
          RODataAtomLoaded zetasAtom pl ∗
          regsOwn { innerRegs rb0 rbS' pl sp (jVal + 1#64) (lhsPtr + 0x200#64) (rhsPtr + 0x200#64)
              0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64)
              (PolyVec128 nextAcc) with
            pstate := subPState (jVal + 1#64) 3#64 } ∗
          ptsTo lhsPtr dqL (poly16ToBytes lhs) ∗
          ptsTo rhsPtr dqR (poly16ToBytes rhs) ∗
          accStack13 sp (PolyVec128 nextAcc) ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗
          poly5160Slots sp .full (PolyVec128 nextAcc) ∗
          R) post) :
    Reaches onExit (plSub.atomAddr loopAtom.id + 0x000#64)
      (CodeAtomLoaded loopAtom plSub ∗
        RODataAtomLoaded zetasAtom pl ∗
        regsOwn (outerRegs rb0 rbS pl sp jVal lhsPtr rhsPtr (PolyVec128 acc)) ∗
        ptsTo lhsPtr dqL (poly16ToBytes lhs) ∗
        ptsTo rhsPtr dqR (poly16ToBytes rhs) ∗
        accStack13 sp (PolyVec128 acc) ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗
        poly5160Slots sp .full prevOut ∗
        R) post := by
  have huTemp : ptsToUninit (sp + 0x2ed0#64) 512 = uninitSlots sp 0x2ed0 16 32 :=
    ptsToUninit_eq_uninitSlots sp 0x2ed0 16 32 (by decide)
  rw [huTemp]
  dsimp only [uninitSlots]
  simp only [Nat.reduceAdd, Carbon.sepConj_emp]
  unfold outerRegs
  decaps_fast_steps to 0x08c
  have hpL : poly16ToBytes lhs = vec32ToBytes (PolyVec128 lhs) := rfl
  have hpR : poly16ToBytes rhs = vec32ToBytes (PolyVec128 rhs) := rfl
  rw [hpL, hpR,
      ptsTo_vec32ToBytes_eq_pairs32 lhsPtr dqL (PolyVec128 lhs),
      ptsTo_vec32ToBytes_eq_pairs32 rhsPtr dqR (PolyVec128 rhs)]
  apply bind_regs_after_ctx; intro rbS0 hrb0
  have hrg0 : rbS0 = innerRegs rb0 rbS0 pl sp (jVal + 1#64) lhsPtr rhsPtr
      (BitVec.ofNat 64 (32 * (16 - 16)))
      ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (128 + 8 * (16 - 16))) + 6#64)
      (PolyVec128 acc) := by
    subst hrb0
    unfold innerRegs outerRegs
    have hz134 : pl.atomAddr zetasAtom.id + 134#64 =
        (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 128) + 6#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hz134]
    rfl
  have ht0 :
      (       ptsTo (sp + 0x30c0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x30b0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x30a0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3090#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3080#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3070#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3060#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3050#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3040#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3030#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3020#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3010#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x3000#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2ff0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2fe0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2fd0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2fc0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2fb0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2fa0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f90#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f80#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f70#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f60#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f50#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f40#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f30#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f20#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f10#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2f00#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2ef0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2ee0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x2ed0#64) .full (leBytes128 0#128)) ⊢
      (vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 (16 - 16) ∗
       vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 zeroPoly16) (16 - 16) 16) := by
    simpa only [Nat.sub_self, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using
      tempZero32_to_pairs (sp + 0x2ed0#64) (neonPolyNttMul16 lhs rhs)
  rw [hrg0]
  refine Reaches.mono_pre ?_
    (step_inner_from (pl := pl) (sp := sp) (jVal := jVal + 1#64)
      (lhsPtr := lhsPtr) (rhsPtr := rhsPtr) (dqL := dqL) (dqR := dqR)
      (R := accStack13 sp (PolyVec128 acc) ∗ poly5160Slots sp .full prevOut ∗ R)
      rb0 lhs rhs (PolyVec128 acc) 16 (by decide) (by decide) rbS0 fun rbS1 => ?_)
  · exact mono_first (by sep_cancel; exact Entails.refl _) ht0 (by sep_perm)
  rw [← ptsTo_vec32ToBytes_eq_pairs32 lhsPtr dqL (PolyVec128 lhs), ← hpL,
      ← ptsTo_vec32ToBytes_eq_pairs32 rhsPtr dqR (PolyVec128 rhs), ← hpR]
  have hSplitTemp :
      vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 16 ⊢
      Decaps768Defs.vec32SlotsFrom (sp + 0x2ed0#64) .full
        (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 32 := by
    rw [← ptsTo_vec32ToBytes_eq_pairs32, Decaps768Defs.ptsTo_vec32ToBytes_eq_slots16]
    exact Entails.refl _
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) hSplitTemp (Entails.refl _)) ?_
  dsimp only [Decaps768Defs.vec32SlotsFrom, accStack13, poly5160Slots]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, Carbon.sepConj_emp]
  unfold innerRegs outerRegs
  decaps_fast_steps to 0x3ac
  have hFoldTemp :
      Decaps768Defs.vec32SlotsFrom (sp + 0x2ed0#64) .full
        (PolyVec128 (neonPolyNttMul16 lhs rhs)) 0 32 ⊢
      ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes (neonPolyNttMul16 lhs rhs)) := by
    rw [← Decaps768Defs.ptsTo_vec32ToBytes_eq_slots16]; exact Entails.refl _
  dsimp only [Decaps768Defs.vec32SlotsFrom] at hFoldTemp
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, Carbon.sepConj_emp] at hFoldTemp
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _) hFoldTemp (Entails.refl _)) ?_
  refine reaches_forget_ptsTo
    (addr := sp + 0x2ed0#64) (bs := poly16ToBytes (neonPolyNttMul16 lhs rhs))
    (by sep_cancel; exact Entails.refl _) ?_
  rw [Decaps768Defs.poly16ToBytes_length]
  apply bind_regs_after_code2; intro rbS2 hrb2
  have hadd_comm : ∀ i : Fin 32,
      simdAdd8h (PolyVec128 (neonPolyNttMul16 lhs rhs) i) (PolyVec128 acc i) =
        PolyVec128 (polyAdd16 acc (neonPolyNttMul16 lhs rhs)) i :=
    simdAdd8h_comm_polyVec128 acc (neonPolyNttMul16 lhs rhs)
  have hrg2 : rbS2 = { innerRegs rb0 rbS2 pl sp (jVal + 1#64) (lhsPtr + 0x200#64) (rhsPtr + 0x200#64)
      0x200#64 ((pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64)
      (PolyVec128 (polyAdd16 acc (neonPolyNttMul16 lhs rhs))) with
    pstate := subPState (jVal + 1#64) 3#64 } := by
    subst hrb2
    unfold innerRegs outerRegs
    simp only [hadd_comm]
    rw [show (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64 =
          pl.atomAddr zetasAtom.id + 262#64 by rw [BitVec.add_assoc]; rfl]
    rfl
  have hnx := hNext rbS2
  dsimp only at hnx
  rw [← hrg2] at hnx
  refine Reaches.mono_pre ?_ hnx
  dsimp only [accStack13, poly5160Slots]
  simp only [← hadd_comm]
  sep_perm

/-- Full `CpaDec` 3-way NTT dot-product contract (`+0x1940` -> `+0x1e54`). -/
theorem step_cpaDec_dot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64}
    {dqS0 dqS1 dqS2 dqU0 dqU1 dqU2 : Dfrac}
    (s0 s1 s2 u0 u1 u2 : Poly16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      let dot16 := polyAdd16 (polyAdd16 (neonPolyNttMul16 s0 u0) (neonPolyNttMul16 s1 u1))
        (neonPolyNttMul16 s2 u2)
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (cpaDecDotExitRegs rb0 rbS' pl sp (PolyVec128 dot16)) ∗
          ptsTo (sp + 0x5800#64) dqS0 (poly16ToBytes s0) ∗
          ptsTo (sp + 0x5a00#64) dqS1 (poly16ToBytes s1) ∗
          ptsTo (sp + 0x5c00#64) dqS2 (poly16ToBytes s2) ∗
          ptsTo (sp + 0x16b0#64) dqU0 (poly16ToBytes u0) ∗
          ptsTo (sp + 0x18b0#64) dqU1 (poly16ToBytes u1) ∗
          ptsTo (sp + 0x1ab0#64) dqU2 (poly16ToBytes u2) ∗
          ptsToUninit (sp + 0x880#64) 96 ∗
          invNttScratch7 sp ∗
          ptsToUninit (sp + 0x2ed0#64) 512 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes dot16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsTo (sp + 0x5800#64) dqS0 (poly16ToBytes s0) ∗
        ptsTo (sp + 0x5a00#64) dqS1 (poly16ToBytes s1) ∗
        ptsTo (sp + 0x5c00#64) dqS2 (poly16ToBytes s2) ∗
        ptsTo (sp + 0x16b0#64) dqU0 (poly16ToBytes u0) ∗
        ptsTo (sp + 0x18b0#64) dqU1 (poly16ToBytes u1) ∗
        ptsTo (sp + 0x1ab0#64) dqU2 (poly16ToBytes u2) ∗
        ptsToUninit (sp + 0x880#64) 208 ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗
        ptsToUninit (sp + 0x5160#64) 512 ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_init_cpaDec hpl rb0 hrbSp hsp fun rbS0 => ?_)
  refine reaches_with_subCtx (subCtx := RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_decaps_subAtom (len := 0x3b0) (endOff := 0x1e54) loop_sub rfl fun plSub exitSub => ?_)
  -- Outer iteration j = 0:
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_outer_iter (plSub := plSub) (pl := pl) rb0 rbS0
      (jVal := 0#64) (lhsPtr := sp + 0x5800#64) (rhsPtr := sp + 0x16b0#64)
      (dqL := dqS0) (dqR := dqU0) s0 u0 zeroPoly16 (PolyVec128 zeroPoly16) hsp fun rbS1 => ?_)
  dsimp only
  rw [polyAdd16_zeroPoly16_left (neonPolyNttMul16_size s0 u0)]
  unfold innerRegs outerRegs
  sym_branch hbr0
  have haL1 : (sp + 0x5800#64) + 0x200#64 = sp + 0x5a00#64 := by
    rw [BitVec.add_assoc]; rfl
  have haR1 : (sp + 0x16b0#64) + 0x200#64 = sp + 0x18b0#64 := by
    rw [BitVec.add_assoc]; rfl
  have hj1 : (0#64 : BitVec 64) + 1#64 = 1#64 := rfl
  rw [haL1, haR1, hj1]
  -- Outer iteration j = 1:
  let acc1 := neonPolyNttMul16 s0 u0
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_outer_iter (plSub := plSub) (pl := pl) rb0
      ({ rbS1 with
          x15 := 0x200#64,
          x16 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64,
          pstate := subPState 1#64 3#64 })
      (jVal := 1#64) (lhsPtr := sp + 0x5a00#64)
      (rhsPtr := sp + 0x18b0#64)
      (dqL := dqS1) (dqR := dqU1) s1 u1 acc1 (PolyVec128 acc1) hsp fun rbS2 => ?_)
  dsimp only
  unfold innerRegs outerRegs
  sym_branch hbr1
  have haL2 : (sp + 0x5a00#64) + 0x200#64 = sp + 0x5c00#64 := by
    rw [BitVec.add_assoc]; rfl
  have haR2 : (sp + 0x18b0#64) + 0x200#64 = sp + 0x1ab0#64 := by
    rw [BitVec.add_assoc]; rfl
  have hj2 : (1#64 : BitVec 64) + 1#64 = 2#64 := rfl
  rw [haL2, haR2, hj2]
  -- Outer iteration j = 2:
  let acc2 := polyAdd16 acc1 (neonPolyNttMul16 s1 u1)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_outer_iter (plSub := plSub) (pl := pl) rb0
      ({ rbS2 with
          x15 := 0x200#64,
          x16 := (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 256) + 6#64,
          pstate := subPState 2#64 3#64 })
      (jVal := 2#64) (lhsPtr := sp + 0x5c00#64)
      (rhsPtr := sp + 0x1ab0#64)
      (dqL := dqS2) (dqR := dqU2) s2 u2 acc2 (PolyVec128 acc2) hsp fun rbS3 => ?_)
  dsimp only
  unfold innerRegs outerRegs
  sym_branch hbr2
  have haL3 : (sp + 0x5c00#64) + 0x200#64 = sp + 0x5e00#64 := by
    rw [BitVec.add_assoc]; rfl
  have haR3 : (sp + 0x1ab0#64) + 0x200#64 = sp + 0x1cb0#64 := by
    rw [BitVec.add_assoc]; rfl
  have hj3 : (2#64 : BitVec 64) + 1#64 = 3#64 := rfl
  rw [haL3, haR3, hj3]
  refine exitSub _ _ (by dsimp only [loopAtom]; sep_cancel; exact Entails.refl _) ?_
  let dot16 := polyAdd16 acc2 (neonPolyNttMul16 s2 u2)
  refine Reaches.mono_pre
    (mono_first (by sep_cancel; exact Entails.refl _)
      (ptsTo_of_poly5160Slots sp .full (PolyVec128 dot16)) (Entails.refl _)) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reclaim_accStack13_raw (sp := sp) (PolyVec128 dot16) ?_)
  have hdropRo : Decaps768LoadedCtx pl ∗ RODataAtomLoaded zetasAtom pl ⊢ Decaps768LoadedCtx pl :=
    Carbon.sepConj_elim_left _ _
  refine Reaches.mono_pre ?_ (hNext rbS3)
  dsimp only [cpaDecDotExitRegs, innerRegs, outerRegs, poly16ToBytes]
  refine Entails.trans ?_ (Carbon.sepConj_mono hdropRo (Entails.refl _))
  unfold invNttScratch7
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecDot
