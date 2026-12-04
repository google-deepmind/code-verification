/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# `sHat` Stage 4, Stage 2, & Barrett (`KyberKeyGenNoiseSNtt2`)

Proves `kg_noiseS_ntt2_ok : KgNoiseSNtt2Spec` (`+0x4db0 .. +0x5110` of `kyberKeyGenNeonAtom`):
single-iteration forward NTT Stage 4 (`24i` rolled loop), Stage 2 setup (`3i`), Stage 2 (`22i`
rolled loop), and Barrett reduction (`167i`), advancing `x1 := idx1`, `x4 := prfPtr + 128`,
`x9 := (outPtr + 512) + 16`, and `pstate := subPState idx1 4#64`.

- Carves a single relocation-free `0x360`-byte region sub-atom (`+0x4db0 .. +0x5110`) once from
  `kyberKeyGenNeonAtom`, then splits it into four sub-atoms (`subStage4`, `subStage2Setup`,
  `subStage2`, `subBarrett`) so kernel byte-equality checks run only on the `864`-byte slice.
- Reuses `FromSeedNtt42BS` algebraic pair lemmas (`stage4_step_pair_eq`, `stage2_step_pair_eq`,
  `poly16SplitPairs_eq_poly32`, `dup_zeta_slice`) and `FromSeedNttStep` / `Ntt768Step` to prove
  the two 16-iteration loops and Barrett block.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt2

open Arm64 (PState leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Entails SepProp MachineRegs SimdRegs Reaches
  ptsTo regsOwn subPState pers_dup sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_right
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  bind_regs reaches_enter_named_subAtom reaches_exit_named_subAtom poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecStage4 vecStage2 vecBarrett simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS (
  poly16SplitPairs poly16SplitPairs_eq_poly32 ptsTo_pair128_eq dup_zeta_slice
  len_zeta_slice4 len_zeta_slice2 bne_0x40_true_of_lt bne_0x80_true_of_lt
  pair_align_bnd stage4_step_pair_eq stage2_step_pair_eq bv64_add_def
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep (
  outPoly32Slots outPoly32Slots_eq_poly32 fromseedNttStepsTac
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_zeta kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSMidNttOff kgNoiseSLoopBackOff KgSLoopInv KgNoiseSNtt2Spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

/-! ## 1. Tight Region & Sub-Atom Slices (`+0x4db0 .. +0x5110`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def ntt2RegionBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4db0 0x360

private def subNtt2Region : CodeAtom := subAtom 99330 ntt2RegionBytes

private theorem subNtt2Region_len : subNtt2Region.bytes.length = 0x360 := by
  decide +kernel

private theorem ntt2RegionBytes_eq :
    ntt2RegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x4db0).take 0x360 := by
  decide +kernel

private def subStage4Bytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4db0 0x060

private def subStage4 : CodeAtom := subAtom 99331 subStage4Bytes

private def subStage2SetupBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4e10 0x00c

private def subStage2Setup : CodeAtom := subAtom 99332 subStage2SetupBytes

private def subStage2Bytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4e1c 0x058

private def subStage2 : CodeAtom := subAtom 99333 subStage2Bytes

private def subBarrettBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x4e74 0x29c

private def subBarrett : CodeAtom := subAtom 99334 subBarrettBytes

private def kgSRegs (rb0 : MachineRegs) (sp zetaAddr x3v x5v x10v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨0x4ebf#64, rb0.x1, rb0.x2, x3v, rb0.x4, x5v, 0xf9be#64, 0x53be#64,
   0x2260#64, rb0.x9, x10v, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64,
   0xf9dd#64, 0xc0dd#64, 0xf301#64, zetaAddr, sp + 0x0950#64, 0x997e#64, 0xfd57#64,
   0x9257#64, sp + 0x61d0#64, 0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64,
   sp + 0x63a0#64, 0x0260#64, sp, pst, fp, sr⟩

private theorem readReg64_gpr_3 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.gpr 3#5) = rb.x3 := rfl

private theorem readReg64_gpr_10 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.gpr 10#5) = rb.x10 := rfl

private theorem rzr18
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
     x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64)
    (ps : PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 18#5) =
      x18 := rfl

private theorem kgCbd2CstSlots_head (sp : BitVec 64) :
    ∃ rest : SepProp, kgCbd2CstSlots sp =
      (ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗ rest) :=
  ⟨_, rfl⟩

/-! ## 2. Stage 4 (`+0x4db0 .. +0x4e10`, rel `0x000 .. 0x060`) -/

private theorem step_stage4_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x5' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 0xf301#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage4.id + 0x05c#64)
        (CodeAtomLoaded subStage4 pl' ∗
         regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
           (BitVec.ofNat 64 (4 * (b + 1))) x5'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage4.id + 0#64)
      (CodeAtomLoaded subStage4 pl' ∗
       regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
         (BitVec.ofNat 64 (4 * b)) x5v
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
         (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
         (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzSub : (64 + 4 * b) + 4 ≤ 256 := by omega
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (64 + 4 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) =
      (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx3_next : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx10_step : ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice4 hb
  refine Reaches.mono_pre
    (sepConj_mono_right (CodeAtomLoaded subStage4 pl')
      (sepConj_mono_right _ (sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
  rw [Carbon.sepConj_assoc (RODataAtomLoaded zetaAtom pl),
      hzAddr, hp16, ← Carbon.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _),
      ptsTo_pair128_eq]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
          rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
          simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [kgSRegs] at hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 64#64 = Add.add a d + 64#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  rw [show ∀ a d : BitVec 64, Add.add a d + 64#64 = (a + d) + 64#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [rzr18, readReg64_gpr_3, show BitVec.truncate 16 0xf301#64 = 0xf301#16 from rfl]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgSRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) rbCur.x5
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgSRegs]; simp only [bv64_add_def, hx3_next, hx10_step]
  have hv0' : rbCur.simd.v0 = dup8x16 0xf301#16 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.x5 rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← ptsTo_pair128_eq, ← hp16]
  refine Entails.trans ?_ (sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64) .discarded
      ((zetaAtom.bytes.drop (64 + 4 * b)).take 4)) _)
  sep_perm

private theorem step_stage4_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr : BitVec 64} (u : Fin 32 → BitVec 128)
    (hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x5v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v6 = 0x03020302030203020100010001000100#128 →
      sr0.v17 = dup8x16 0x0d01#16 →
      (∀ (x5' : BitVec 64) (pst' : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        sr1.v0 = dup8x16 0xf301#16 → sr1.v17 = dup8x16 0x0d01#16 →
        Reaches onExit (pl'.atomAddr subStage4.id + 0x060#64)
          (CodeAtomLoaded subStage4 pl' ∗
           regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id) 0x40#64 x5'
             ((outPtr + 512#64) + 16#64) pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage4 u) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subStage4.id + 0#64)
        (CodeAtomLoaded subStage4 pl' ∗
         regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
           (BitVec.ofNat 64 (4 * b)) x5v
           ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
         RODataAtomLoaded zetaAtom pl ∗
         poly16SplitPairs outPtr u b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x5v pst0 fp0 sr0 R post hsum _ hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [Carbon.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage4_body rb0 u (b := 15) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x5' fp1 sr1 hv0 _ hv17' => ?_)
      dsimp only [kgSRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x5' (subPState 0x40#64 0x40#64) fp1 sr1 hv0 (hv17'.trans hv17))
      dsimp only [kgSRegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_stage4_body rb0 u (b := b) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr u (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x5' fp1 sr1 _ hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [kgSRegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (x5v := x5') (pst0 := subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64)
            (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv6'.trans hv6) (hv17'.trans hv17) fun x5'' pst'' fp2 sr2 hv0_2 hv17_2 => ?_)
        · dsimp only [kgSRegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x5'' pst'' fp2 sr2 hv0_2 hv17_2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x40_true_of_lt hlt16] at hbr; cases hbr

/-! ## 3. Stage 2 Setup (`+0x4e10 .. +0x4e1c`) & Loop (`+0x4e1c .. +0x4e74`) -/

private theorem step_stage2Setup {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr x3v x5v x10v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl'.atomAddr subStage2Setup.id + 0x00c#64)
      (CodeAtomLoaded subStage2Setup pl' ∗
       regsOwn (kgSRegs rb0 sp zetaAddr rb0.x9 x5v 0#64 pst0 fp0
         { sr0 with v6 := 0x07060706030203020504050401000100#128 }) ∗
       ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2Setup.id + 0#64)
      (CodeAtomLoaded subStage2Setup pl' ∗
       regsOwn (kgSRegs rb0 sp zetaAddr x3v x5v x10v pst0 fp0 sr0) ∗
       ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold kgSRegs
  fromseed_ntt_steps to 0x00c
  unfold kgSRegs at hNext
  refine Reaches.mono_pre (by sep_perm) hNext

private theorem step_stage2_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16)
    (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x5' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage2.id + 0x054#64)
        (CodeAtomLoaded subStage2 pl' ∗
         regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) x5'
           (BitVec.ofNat 64 (8 * (b + 1)))
           (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2.id + 0#64)
      (CodeAtomLoaded subStage2 pl' ∗
       regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) x5v
         (BitVec.ofNat 64 (8 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
         (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
         (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzSub : (128 + 8 * b) + 8 ≤ 256 := by omega
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) =
      (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx10_next : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx3_step : ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice2 hb
  refine Reaches.mono_pre
    (sepConj_mono_right (CodeAtomLoaded subStage2 pl')
      (sepConj_mono_right _ (sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
  rw [Carbon.sepConj_assoc (RODataAtomLoaded zetaAtom pl),
      hzAddr, hp16, ← Carbon.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _),
      ptsTo_pair128_eq]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
          rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
          simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨rv0, v1, v2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [kgSRegs] at hv0 hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 128#64 = Add.add a d + 128#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  rw [show ∀ a d : BitVec 64, Add.add a d + 128#64 = (a + d) + 128#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [readReg64_gpr_10]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) rbCur.x5
      (BitVec.ofNat 64 (8 * (b + 1)))
      (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgSRegs]; simp only [bv64_add_def, hx10_next, hx3_step]
  have hv0' : rbCur.simd.v0 = rv0 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.x5 rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← ptsTo_pair128_eq, ← hp16]
  refine Entails.trans ?_ (sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64) .discarded
      ((zetaAtom.bytes.drop (128 + 8 * b)).take 8)) _)
  sep_perm

private theorem step_stage2_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr : BitVec 64} (v : Fin 32 → BitVec 128)
    (hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x5v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v0 = dup8x16 0xf301#16 →
      sr0.v6 = 0x07060706030203020504050401000100#128 →
      sr0.v17 = dup8x16 0x0d01#16 →
      (∀ (x5' : BitVec 64) (pst' : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        Reaches onExit (pl'.atomAddr subStage2.id + 0x058#64)
          (CodeAtomLoaded subStage2 pl' ∗
           regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
             ((outPtr + 512#64) + 16#64) x5' 0x80#64 pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage2 v) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subStage2.id + 0#64)
        (CodeAtomLoaded subStage2 pl' ∗
         regsOwn (kgSRegs rb0 sp (pl.atomAddr zetaAtom.id)
           ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) x5v
           (BitVec.ofNat 64 (8 * b)) pst0 fp0 sr0) ∗
         RODataAtomLoaded zetaAtom pl ∗
         poly16SplitPairs outPtr v b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x5v pst0 fp0 sr0 R post hsum _ hv0 hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [Carbon.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage2_body rb0 v (b := 15) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hout16 hz_bnd hout_bnd hv0 hv6 hv17 fun x5' fp1 sr1 _ _ _ => ?_)
      dsimp only [kgSRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x5' (subPState 0x80#64 0x80#64) fp1 sr1)
      dsimp only [kgSRegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_stage2_body rb0 v (b := b) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr v (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hout16 hz_bnd hout_bnd hv0 hv6 hv17 fun x5' fp1 sr1 hv0' hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [kgSRegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (x5v := x5') (pst0 := subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64)
            (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv0'.trans hv0) (hv6'.trans hv6) (hv17'.trans hv17) fun x5'' pst'' fp2 sr2 => ?_)
        · dsimp only [kgSRegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x5'' pst'' fp2 sr2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x80_true_of_lt hlt16] at hbr; cases hbr

/-! ## 4. Barrett Reduction (`+0x4e74 .. +0x5110`, rel `0x0c4 .. 0x360`) & Assembly -/

private theorem step_barrett {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr outPtr x3v x5v x10v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (w : Fin 32 → BitVec 128) {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (hx1 : rb0.x1 = outPtr)
    (hNext : ∀ (fp1 : BitVec 32) (sr1 : SimdRegs),
      Reaches onExit (pl'.atomAddr subBarrett.id + 0x29c#64)
        (CodeAtomLoaded subBarrett pl' ∗
         regsOwn { kgSRegs rb0 sp zetaAddr x3v x5v x10v pst0 fp0 sr0 with
           x1 := rb0.x2, x4 := rb0.x4 + 128#64, x9 := rb0.x9 + 512#64,
           pstate := subPState rb0.x2 4#64, fpsr := fp1, simd := sr1 } ∗
         outPoly32Slots outPtr (vecBarrett w) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subBarrett.id + 0#64)
      (CodeAtomLoaded subBarrett pl' ∗
       regsOwn (kgSRegs rb0 sp zetaAddr x3v x5v x10v pst0 fp0 sr0) ∗
       outPoly32Slots outPtr w ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold kgSRegs outPoly32Slots
  rw [hx1]
  fromseed_ntt_steps to 0x29c
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { kgSRegs rb0 sp zetaAddr x3v x5v x10v pst0 fp0
        ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
         v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩ with
      x1 := rb0.x2, x4 := rb0.x4 + 128#64, x9 := rb0.x9 + 512#64,
      pstate := subPState rb0.x2 4#64, fpsr := rb1.fpsr, simd := rb1.simd } := by
    rw [hrb1]; dsimp only [kgSRegs]
  rw [hregs]
  have hc := hNext rb1.fpsr rb1.simd
  unfold outPoly32Slots vecBarrett at hc
  refine Reaches.mono_pre ?_ hc
  simp only [simdBarrett_mla_eq]
  sep_cancel

private theorem kgSRegs_inv {rb0 : MachineRegs} {sp zetaAddr x3v x5v x10v x1v x4v x9v : BitVec 64}
    {pst pst' : PState} {fp fp' : BitVec 32} {sr sr' : SimdRegs} :
    KgSLoopInv sp zetaAddr
      { kgSRegs rb0 sp zetaAddr x3v x5v x10v pst fp sr with
        x1 := x1v, x4 := x4v, x9 := x9v, pstate := pst', fpsr := fp', simd := sr' } := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Discharges `KgNoiseSNtt2Spec` (`+0x4db0 → +0x5110`). -/
theorem kg_noiseS_ntt2_ok : KgNoiseSNtt2Spec := by
  constructor
  intro onExit pl hpl sp prfPtr outPtr idx1 u rb R post
    hsp16 _hsp_bnd hout16 hout_bnd hinv hx1 hx2 hx3 hx4 hx9 hx10 hv6 hv17 hcont
  have hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zeta_bound
  have hrbS : rb = kgSRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * 0)) rb.x5
      ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) rb.pstate rb.fpsr rb.simd := by
    rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15,
      hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [kgSRegs] at *; simp_all [BitVec.add_zero]
  rcases kgCbd2CstSlots_head sp with ⟨cstRest, hcst⟩
  have hDupCtx : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      KyberKeyGenLoadedCtx pl := by
    have h1 : KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl := by
      rw [← pers_dup (KyberKeyGenLoadedCtx pl)]; exact Entails.rfl
    have h2 : KyberKeyGenLoadedCtx pl ⊢
        CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl := by
      refine h1.trans ?_
      exact sepConj_mono (ctx_kyberKeyGenNeon pl) (ctx_zeta pl)
    refine h1.trans ?_
    exact (sepConj_mono h2 (Entails.refl _)).trans (by sep_perm)
  rw [hrbS, hcst, ← poly16SplitPairs_eq_poly32 outPtr u]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hDupCtx)
      (by show _ ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
            regsOwn (kgSRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * 0)) rb.x5
              ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) rb.pstate rb.fpsr rb.simd) ∗
            (RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl ∗
             ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
             cstRest ∗ poly16SplitPairs outPtr u 0 16 ∗ R)
          sep_perm)) ?_
  dsimp only [kgNoiseSMidNttOff]
  refine reaches_enter_named_subAtom (len := 0x360) subNtt2Region rfl kyberKeyGenNeonAtom_len
    ntt2RegionBytes_eq fun plReg hlinkReg => ?_
  -- Enter subStage4 (rel 0x000, len 0x060)
  refine reaches_enter_named_subAtom (len := 0x060) subStage4 rfl subNtt2Region_len
    (by decide +kernel) fun pl1 hlink1 => ?_
  refine Reaches.mono_pre ?_
    (step_stage4_loop rb u hsp16 hout16 hz_bnd hout_bnd 16 0 (x5v := rb.x5) (pst0 := rb.pstate)
      (fp0 := rb.fpsr) (sr0 := rb.simd)
      (R := CodeAtomLoaded subNtt2Region plReg ∗ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        KyberKeyGenLoadedCtx pl ∗
        ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        cstRest ∗ R)
      rfl (by decide) hv6 hv17 fun x5_1 pst_1 fp_1 sr_1 hv0_1 hv17_1 => ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subStage4 rfl hlink1 (endOff := 0x060) (by decide) ?_
  -- Enter subStage2Setup (rel 0x060, len 0x00c)
  refine reaches_enter_named_subAtom (len := 0x00c) subStage2Setup rfl subNtt2Region_len
    (by decide +kernel) fun pl2 hlink2 => ?_
  refine Reaches.mono_pre ?_
    (step_stage2Setup rb (zetaAddr := pl.atomAddr zetaAtom.id) (x3v := 0x40#64) (x5v := x5_1)
      (x10v := (outPtr + 512#64) + 16#64) (pst0 := pst_1) (fp0 := fp_1) (sr0 := sr_1)
      (R := CodeAtomLoaded subNtt2Region plReg ∗ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl ∗
        poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ cstRest ∗ R) hsp16 ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subStage2Setup rfl hlink2 (endOff := 0x06c) (by decide) ?_
  -- Enter subStage2 (rel 0x06c, len 0x058)
  refine reaches_enter_named_subAtom (len := 0x058) subStage2 rfl subNtt2Region_len
    (by decide +kernel) fun pl3 hlink3 => ?_
  rw [hx9]
  refine Reaches.mono_pre ?_
    (step_stage2_loop rb (vecStage4 u) hsp16 hout16 hz_bnd hout_bnd 16 0
      (x5v := x5_1) (pst0 := pst_1) (fp0 := fp_1)
      (sr0 := { sr_1 with v6 := 0x07060706030203020504050401000100#128 })
      (R := CodeAtomLoaded subNtt2Region plReg ∗ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        KyberKeyGenLoadedCtx pl ∗
        ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        cstRest ∗ R)
      rfl (by decide) hv0_1 rfl hv17_1 fun x5_2 pst_2 fp_2 sr_2 => ?_)
  · dsimp only [Nat.mul_zero, Nat.add_zero]; rw [BitVec.add_zero]; sep_perm
  refine reaches_exit_named_subAtom subStage2 rfl hlink3 (endOff := 0x0c4) (by decide) ?_
  -- Enter subBarrett (rel 0x0c4, len 0x29c)
  rw [poly16SplitPairs_eq_poly32 outPtr (vecStage2 (vecStage4 u)),
      ← outPoly32Slots_eq_poly32 outPtr (vecStage2 (vecStage4 u))]
  refine reaches_enter_named_subAtom (len := 0x29c) subBarrett rfl subNtt2Region_len
    (by decide +kernel) fun pl4 hlink4 => ?_
  refine Reaches.mono_pre ?_
    (step_barrett rb (zetaAddr := pl.atomAddr zetaAtom.id) (outPtr := outPtr)
      (x3v := (outPtr + 512#64) + 16#64) (x5v := x5_2) (x10v := 0x80#64)
      (pst0 := pst_2) (fp0 := fp_2) (sr0 := sr_2)
      (vecStage2 (vecStage4 u))
      (R := CodeAtomLoaded subNtt2Region plReg ∗ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
        RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl ∗
        ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        cstRest ∗ R)
      hsp16 hx1 fun fp_3 sr_3 => ?_)
  · sep_perm
  rw [outPoly32Slots_eq_poly32 outPtr (vecBarrett (vecStage2 (vecStage4 u)))]
  refine reaches_exit_named_subAtom subBarrett rfl hlink4 (endOff := 0x360) (by decide) ?_
  refine reaches_exit_named_subAtom subNtt2Region rfl hlinkReg (endOff := 0x5110) (by decide) ?_
  have hx9_end : rb.x9 + 512#64 = (outPtr + 512#64) + 16#64 := by
    rw [hx9, BitVec.add_assoc, BitVec.add_comm 16#64 512#64, ← BitVec.add_assoc]
  have hc := hcont
    { kgSRegs rb sp (pl.atomAddr zetaAtom.id) ((outPtr + 512#64) + 16#64) x5_2 0x80#64
        pst_2 fp_2 sr_2 with
      x1 := rb.x2, x4 := rb.x4 + 128#64, x9 := rb.x9 + 512#64,
      pstate := subPState rb.x2 4#64, fpsr := fp_3, simd := sr_3 }
    kgSRegs_inv hx2 (by rw [hx4]) hx9_end (by rw [hx2])
  dsimp only [kgNoiseSLoopBackOff] at hc
  rw [hcst] at hc
  refine Reaches.mono_pre ?_ hc
  refine Entails.trans ?_
    (sepConj_elim_right (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl) _)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt2
