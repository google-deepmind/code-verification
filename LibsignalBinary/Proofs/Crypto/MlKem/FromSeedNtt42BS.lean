/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# `sHat` Forward Binomial NTT Stage 4, Stage 2, & Barrett (`FromSeedNtt42BS`)

Proves `step_ntt42BS` (`+0x4a60 .. +0x4dc4`) for `sHat` in `generate_keypair_compressed`, plus
shared `16`-pair polynomial and `.rodata` `zetaAtom` helpers reused by `eHat` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS

open Arm64 (PState leBytes128 word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac Entails SepProp MachineRegs SimdRegs Reaches
  ptsTo ptsTo_append regsOwn subPState
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom zetaAtom zetaAtom_bytes_len roData_zeta_slice dup_ctx_roData
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len bind_regs
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecStage4 vecStage2 vecBarrett simdBarrett_mla_eq nttLayer4_neon_eq nttLayer2_neon_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (cbdCstNtt)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (
  vecStage4_pair_eq vecStage2_pair_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (
  SLoopInv
  fm00 fm01 fm02 fm03 fm04 fm05 fm06 fm07 fm08 fm09 fm10 fm11 fm12 fm13 fm14 fm15
  fm16 fm17 fm18 fm19 fm20 fm21 fm22 fm23 fm24 fm25 fm26 fm27 fm28 fm29 fm30 fm31
  rzr17
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom simdZip1_2d simdZip2_2d simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep (
  outPoly32Slots outPoly32Slots_eq_poly32 fromseedNttStepsTac
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s
)

/-! ## 1. Shared `16`-Pair Polynomial Slots & `.rodata` `zetaAtom` Helpers -/

@[expose] def poly16SplitPairs (base : BitVec 64) (u : Fin 32 → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => Carbon.emp
  | b, rem + 1 =>
    ptsTo (base + BitVec.ofNat 64 (32 * b)) .full
      (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    ptsTo (base + BitVec.ofNat 64 (32 * b + 16)) .full
      (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    poly16SplitPairs base u (b + 1) rem

theorem poly16SplitPairs_eq_poly32 (base : BitVec 64) (u : Fin 32 → BitVec 128) :
    poly16SplitPairs base u 0 16 = ptsTo base .full (poly32Bytes u) := by
  rw [← outPoly32Slots_eq_poly32]
  unfold outPoly32Slots
  simp only [poly16SplitPairs, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd,
    fm00, fm01, fm02, fm03, fm04, fm05, fm06, fm07, fm08, fm09, fm10, fm11, fm12, fm13, fm14, fm15,
    fm16, fm17, fm18, fm19, fm20, fm21, fm22, fm23, fm24, fm25, fm26, fm27, fm28, fm29, fm30, fm31,
    Carbon.sepConj_emp]

theorem ptsTo_pair128_eq (addr : BitVec 64) (vLo vHi : BitVec 128) :
    (ptsTo addr .full (leBytes128 vLo) ∗ ptsTo (addr + 16#64) .full (leBytes128 vHi)) =
      ptsTo addr .full (leBytes128 vLo ++ leBytes128 vHi) := by
  rw [ptsTo_append (by rw [Carbon.length_leBytes128, Carbon.length_leBytes128]; decide),
      Carbon.length_leBytes128]

theorem dup_zeta_slice {pl : LinkPlacement} {off len : Nat} (hsub : off + len ≤ 256) :
    RODataAtomLoaded zetaAtom pl ⊢
      RODataAtomLoaded zetaAtom pl ∗
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        ((zetaAtom.bytes.drop off).take len) :=
  dup_ctx_roData (roData_zeta_slice hsub)

theorem word32_zeta_slice4 {b : Nat} (hb : b < 16) :
    word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) 0 =
      word32OfBytesLE zetaAtom.bytes (64 + 4 * b) := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | omega | decide +kernel

theorem word64_zeta_slice2 {b : Nat} (hb : b < 16) :
    word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) 0 =
      word64OfBytesLE zetaAtom.bytes (128 + 8 * b) := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | omega | decide +kernel

theorem len_zeta_slice4 {b : Nat} (hb : b < 16) :
    ((zetaAtom.bytes.drop (64 + 4 * b)).take 4).length = 4 := by
  simp [zetaAtom_bytes_len]; omega

theorem len_zeta_slice2 {b : Nat} (hb : b < 16) :
    ((zetaAtom.bytes.drop (128 + 8 * b)).take 8).length = 8 := by
  simp [zetaAtom_bytes_len]; omega

theorem bne_0x40_true_of_lt {b : Nat} (hb : b + 1 < 16) :
    ((BitVec.ofNat 64 (4 * b) + 4#64) != 0x40#64) = true := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | omega | decide

theorem bne_0x80_true_of_lt {b : Nat} (hb : b + 1 < 16) :
    ((BitVec.ofNat 64 (8 * b) + 8#64) != 0x80#64) = true := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | omega | decide

theorem bne_0x200_true_of_lt {b : Nat} (hb : b + 1 < 16) :
    ((BitVec.ofNat 64 (32 * b) + 32#64) != 0x200#64) = true := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | omega | decide

theorem pair_align_bnd {outBase : BitVec 64} {b : Nat} (hb : b < 16)
    (ha : outBase.toNat % 16 = 0) (hbnd : outBase.toNat + 512 ≤ 2 ^ 64) :
    (outBase + BitVec.ofNat 64 (32 * b)).toNat % 16 = 0 ∧
    (outBase + BitVec.ofNat 64 (32 * b)).toNat + 32 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 32 * b < 2 ^ 64 by omega)]
  refine ⟨?_, ?_⟩ <;> omega

private theorem simdZip1_2d_eq_ins64 (x y : BitVec 128) :
    simdZip1_2d x y = simdIns64 x 1 (lane64 y 0) := by
  unfold simdZip1_2d simdIns64; congr 1; funext ⟨c, hc⟩
  rcases c with _ | _ | _ <;> first | rfl | omega

theorem stage4_step_pair_eq (u : Fin 32 → BitVec 128) {b : Nat} (hb : b < 16)
    {v6 v17 : BitVec 128}
    (hv6 : v6 = 0x03020302030203020100010001000100#128)
    (hv17 : v17 = dup8x16 0x0d01#16) :
    let vLo := u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zVec := simdTbl16b
      ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) 0).zeroExtend 128) v6
    let a := simdZip1_2d vLo vHi
    let bVec := simdZip2_2d vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec) v17) 1)
    simdZip1_2d (simdAdd8h t a) (simdSub8h a t) =
      vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdZip2_2d (simdAdd8h t a) (simdSub8h a t) =
      vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv6 hv17
  have hf0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by
    ext; dsimp only; omega
  have hf1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by
    ext; dsimp only; omega
  have hp := (nttLayer4_neon_eq hb (u ⟨2 * b, by omega⟩) (u ⟨2 * b + 1, by omega⟩)).trans
    (vecStage4_pair_eq u hb)
  dsimp only
  rw [hf0, hf1, word32_zeta_slice4 hb, simdZip1_2d_eq_ins64]
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

theorem stage2_step_pair_eq (u : Fin 32 → BitVec 128) {b : Nat} (hb : b < 16)
    {v0 v6 v17 : BitVec 128}
    (hv0 : v0 = dup8x16 0xf301#16)
    (hv6 : v6 = 0x07060706030203020504050401000100#128)
    (hv17 : v17 = dup8x16 0x0d01#16) :
    let vLo := u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zVec := simdTbl16b
      ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) 0).zeroExtend 128) v6
    let a := simdTrn1_4s vLo vHi
    let bVec := simdTrn2_4s vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec v0) zVec) v17) 1)
    simdTrn1_4s (simdAdd8h t a) (simdSub8h a t) =
      vecStage2 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdTrn2_4s (simdAdd8h t a) (simdSub8h a t) =
      vecStage2 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv0 hv6 hv17
  have hf0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by
    ext; dsimp only; omega
  have hf1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by
    ext; dsimp only; omega
  have hp := (nttLayer2_neon_eq hb (u ⟨2 * b, by omega⟩) (u ⟨2 * b + 1, by omega⟩)).trans
    (vecStage2_pair_eq u hb)
  dsimp only
  rw [hf0, hf1, word64_zeta_slice2 hb]
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

theorem bv64_add_def (a b : BitVec 64) : Add.add a b = a + b := rfl

/-! ## 2. `sHat` Sub-Atoms (`+0x4a60 .. +0x4dc4`) -/

def subStage4S : CodeAtom :=
  subAtom 99231
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x4a60 0x060)

def subStage2SetupS : CodeAtom :=
  subAtom 99232
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x4ac0 0x00c)

def subStage2S : CodeAtom :=
  subAtom 99233
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x4acc 0x058)

def subBarrettS : CodeAtom :=
  subAtom 99234
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x4b24 0x2a0)

@[expose] def sRegs (rb0 : MachineRegs) (sp zetaAddr x3v x5v x9v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨0x4ebf#64, rb0.x1, rb0.x2, x3v, rb0.x4, x5v, 0x53be#64, 0x997e#64,
   rb0.x8, x9v, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64,
   0xc0dd#64, 0xf301#64, zetaAddr + 0x80#64, sp + 0x4410#64, 0xfd57#64, 0x9257#64,
   zetaAddr, 0x03f9#64, 0x5ef9#64, 0x02dc#64, rb0.x26, 0xd6dc#64,
   0x0260#64, sp + 0x7550#64, 0x2260#64, sp, pst, fp, sr⟩

private theorem readReg64_gpr_3 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 3#5) = rb.x3 := rfl
private theorem readReg64_gpr_9 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 9#5) = rb.x9 := rfl

/-! ## 3. `sHat` Stage 4 (`+0x4a60 .. +0x4ac0`) -/

private theorem step_stage4S_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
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
      Reaches onExit (pl'.atomAddr subStage4S.id + 0x05c#64)
        (CodeAtomLoaded subStage4S pl' ∗
         regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
           (BitVec.ofNat 64 (4 * (b + 1))) x5'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage4S.id + 0#64)
      (CodeAtomLoaded subStage4S pl' ∗
       regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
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
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx3_next : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_step : ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice4 hb
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_right (CodeAtomLoaded subStage4S pl')
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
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
  dsimp only [sRegs] at hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 64#64 = Add.add a d + 64#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  rw [show ∀ a d : BitVec 64, Add.add a d + 64#64 = (a + d) + 64#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [rzr17, readReg64_gpr_3, show BitVec.truncate 16 0xf301#64 = 0xf301#16 from rfl]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = sRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) rbCur.x5
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [sRegs]; simp only [bv64_add_def, hx3_next, hx9_step]
  have hv0' : rbCur.simd.v0 = dup8x16 0xf301#16 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.x5 rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← ptsTo_pair128_eq, ← hp16]
  refine Entails.trans ?_ (Carbon.sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64) .discarded
      ((zetaAtom.bytes.drop (64 + 4 * b)).take 4)) _)
  sep_perm

private theorem step_stage4S_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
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
        Reaches onExit (pl'.atomAddr subStage4S.id + 0x060#64)
          (CodeAtomLoaded subStage4S pl' ∗
           regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id) 0x40#64 x5'
             ((outPtr + 512#64) + 16#64) pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage4 u) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subStage4S.id + 0#64)
        (CodeAtomLoaded subStage4S pl' ∗
         regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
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
        (step_stage4S_body rb0 u (b := 15) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x5' fp1 sr1 hv0 _ hv17' => ?_)
      dsimp only [sRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x5' (subPState 0x40#64 0x40#64) fp1 sr1 hv0 (hv17'.trans hv17))
      dsimp only [sRegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_stage4S_body rb0 u (b := b) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr u (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x5' fp1 sr1 _ hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [sRegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (x5v := x5') (pst0 := subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64)
            (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv6'.trans hv6) (hv17'.trans hv17) fun x5'' pst'' fp2 sr2 hv0_2 hv17_2 => ?_)
        · dsimp only [sRegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x5'' pst'' fp2 sr2 hv0_2 hv17_2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x40_true_of_lt hlt16] at hbr; cases hbr

/-! ## 4. `sHat` Stage 2 Setup (`+0x4ac0 .. +0x4acc`) & Loop (`+0x4acc .. +0x4b24`) -/

private theorem step_stage2SetupS {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr x3v x5v x9v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl'.atomAddr subStage2SetupS.id + 0x00c#64)
      (CodeAtomLoaded subStage2SetupS pl' ∗
       regsOwn (sRegs rb0 sp zetaAddr (zetaAddr + 0x80#64) x5v 0#64 pst0 fp0
         { sr0 with v6 := 0x07060706030203020504050401000100#128 }) ∗
       cbdCstNtt sp ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2SetupS.id + 0#64)
      (CodeAtomLoaded subStage2SetupS pl' ∗
       regsOwn (sRegs rb0 sp zetaAddr x3v x5v x9v pst0 fp0 sr0) ∗
       cbdCstNtt sp ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold cbdCstNtt sRegs
  fromseed_ntt_steps to 0x00c
  unfold cbdCstNtt sRegs at hNext
  refine Reaches.mono_pre (by sep_perm) hNext

private theorem step_stage2S_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp16 : sp.toNat % 16 = 0)
    (hx26 : rb0.x26 = outPtr) (hx8 : rb0.x8 = outPtr + 16#64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16)
    (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage2S.id + 0x054#64)
        (CodeAtomLoaded subStage2S pl' ∗
         regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
           (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * (b + 1))) x5v
           (BitVec.ofNat 64 (32 * (b + 1)))
           (subPState (BitVec.ofNat 64 (32 * b) + 32#64) 0x200#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2S.id + 0#64)
      (CodeAtomLoaded subStage2S pl' ∗
       regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
         (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) x5v
         (BitVec.ofNat 64 (32 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
         (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
         (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzSub : (128 + 8 * b) + 8 ≤ 256 := by omega
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + 16#64) + BitVec.ofNat 64 (32 * b) := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx3_next : (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) + 8#64 =
      pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * (b + 1)) := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_next : BitVec.ofNat 64 (32 * b) + 32#64 = BitVec.ofNat 64 (32 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice2 hb
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_right (CodeAtomLoaded subStage2S pl')
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
  rw [Carbon.sepConj_assoc (RODataAtomLoaded zetaAtom pl)]
  have hbndLo : (outPtr + BitVec.ofNat 64 (32 * b)).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hbndHi : ((outPtr + 16#64) + BitVec.ofNat 64 (32 * b)).toNat + 16 ≤ 2 ^ 64 := by
    rw [← hp16, BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hza_bnd : (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  rw [hp16]
  generalize hoff_def : BitVec.ofNat 64 (32 * b) = off32 at hbndLo hbndHi ⊢
  generalize hzp_def : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b) = zPtr at hza_bnd ⊢
  rcases sr0 with ⟨rv0, v1, v2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [sRegs] at hv0 hv6 hv17 ⊢
  rw [hx26, hx8]
  rw [show outPtr + off32 = Add.add outPtr off32 from rfl,
      show (outPtr + 16#64) + off32 = Add.add (outPtr + 16#64) off32 from rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  rw [show Add.add outPtr off32 = outPtr + off32 from rfl,
      show Add.add (outPtr + 16#64) off32 = (outPtr + 16#64) + off32 from rfl]
  subst hoff_def hzp_def
  simp only [readReg64_gpr_9]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = sRegs rb0 sp (pl.atomAddr zetaAtom.id)
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * (b + 1))) x5v
      (BitVec.ofNat 64 (32 * (b + 1)))
      (subPState (BitVec.ofNat 64 (32 * b) + 32#64) 0x200#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [sRegs]; simp only [bv64_add_def, hx26, hx8, hx3_next, hx9_next]
  have hv0' : rbCur.simd.v0 = rv0 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← hp16]
  refine Entails.trans ?_ (Carbon.sepConj_elim_right
    (ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) .discarded
      ((zetaAtom.bytes.drop (128 + 8 * b)).take 8)) _)
  sep_perm

private theorem step_stage2S_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64} (v : Fin 32 → BitVec 128)
    (hsp16 : sp.toNat % 16 = 0)
    (hx26 : rb0.x26 = outPtr) (hx8 : rb0.x8 = outPtr + 16#64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v0 = dup8x16 0xf301#16 →
      sr0.v6 = 0x07060706030203020504050401000100#128 →
      sr0.v17 = dup8x16 0x0d01#16 →
      (∀ (pst' : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        Reaches onExit (pl'.atomAddr subStage2S.id + 0x058#64)
          (CodeAtomLoaded subStage2S pl' ∗
           regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
             (pl.atomAddr zetaAtom.id + 0x100#64) x5v 0x200#64 pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage2 v) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subStage2S.id + 0#64)
        (CodeAtomLoaded subStage2S pl' ∗
         regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
           (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) x5v
           (BitVec.ofNat 64 (32 * b)) pst0 fp0 sr0) ∗
         RODataAtomLoaded zetaAtom pl ∗
         poly16SplitPairs outPtr v b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b pst0 fp0 sr0 R post hsum _ hv0 hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [Carbon.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage2S_body rb0 v (b := 15) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hx26 hx8 hz_bnd hout_bnd hv0 hv6 hv17 fun fp1 sr1 _ _ _ => ?_)
      dsimp only [sRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone (subPState 0x200#64 0x200#64) fp1 sr1)
      dsimp only [sRegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_stage2S_body rb0 v (b := b) (x5v := x5v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr v (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hx26 hx8 hz_bnd hout_bnd hv0 hv6 hv17 fun fp1 sr1 hv0' hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [sRegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (pst0 := subPState (BitVec.ofNat 64 (32 * b) + 32#64) 0x200#64) (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv0'.trans hv0) (hv6'.trans hv6) (hv17'.trans hv17) fun pst'' fp2 sr2 => ?_)
        · dsimp only [sRegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone pst'' fp2 sr2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x200_true_of_lt hlt16] at hbr; cases hbr

/-! ## 5. `sHat` Barrett (`+0x4b24 .. +0x4dc4`) & Combined `step_ntt42BS` -/

private theorem step_barrettS {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr outPtr x3v x5v x9v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (w : Fin 32 → BitVec 128) {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (hx1 : rb0.x1 = outPtr)
    (hNext : ∀ (fp1 : BitVec 32) (sr1 : SimdRegs),
      Reaches onExit (pl'.atomAddr subBarrettS.id + 0x2a0#64)
        (CodeAtomLoaded subBarrettS pl' ∗
         regsOwn { sRegs rb0 sp zetaAddr x3v x5v x9v pst0 fp0 sr0 with
           x1 := rb0.x2, x4 := rb0.x4 + 128#64, x8 := rb0.x8 + 512#64, x26 := rb0.x26 + 512#64,
           pstate := subPState rb0.x2 3#64, fpsr := fp1, simd := sr1 } ∗
         outPoly32Slots outPtr (vecBarrett w) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subBarrettS.id + 0#64)
      (CodeAtomLoaded subBarrettS pl' ∗
       regsOwn (sRegs rb0 sp zetaAddr x3v x5v x9v pst0 fp0 sr0) ∗
       outPoly32Slots outPtr w ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold sRegs outPoly32Slots
  rw [hx1]
  fromseed_ntt_steps to 0x2a0
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { sRegs rb0 sp zetaAddr x3v x5v x9v pst0 fp0
        ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
         v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩ with
      x1 := rb0.x2, x4 := rb0.x4 + 128#64, x8 := rb0.x8 + 512#64, x26 := rb0.x26 + 512#64,
      pstate := subPState rb0.x2 3#64, fpsr := rb1.fpsr, simd := rb1.simd } := by
    rw [hrb1]; dsimp only [sRegs]
  rw [hregs]
  have hc := hNext rb1.fpsr rb1.simd
  unfold outPoly32Slots vecBarrett at hc
  refine Reaches.mono_pre ?_ hc
  simp only [simdBarrett_mla_eq]
  sep_cancel

/-- Combined `sHat` Stage 4 + Stage 2 + Barrett (`+0x4a60 .. +0x4dc4`). -/
theorem step_ntt42BS {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp outPtr : BitVec 64}
    {u : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : SLoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = outPtr)
    (hx3 : rb.x3 = 0#64)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hx9 : rb.x9 = outPtr + 16#64)
    (hx26 : rb.x26 = outPtr)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ (x3End x5End : BitVec 64) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc4#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn { rb with x1 := rb.x2, x3 := x3End, x4 := rb.x4 + 128#64, x5 := x5End,
                           x8 := rb.x8 + 512#64, x9 := 0x200#64, x26 := rb.x26 + 512#64,
                           pstate := subPState rb.x2 3#64, fpsr := fpEnd, simd := simdEnd } ∗
         cbdCstNtt sp ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4a60#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       cbdCstNtt sp ∗ ptsTo outPtr .full (poly32Bytes u) ∗ Frame) post := by
  have hrbS : rb = sRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * 0)) rb.x5
      ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) rb.pstate rb.fpsr rb.simd := by
    rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30⟩
    cases rb; dsimp only [sRegs] at *; simp_all [BitVec.add_zero]
  rw [hrbS, ← poly16SplitPairs_eq_poly32 outPtr u]
  rw [show (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        regsOwn (sRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * 0)) rb.x5
          ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) rb.pstate rb.fpsr rb.simd) ∗
        cbdCstNtt sp ∗ poly16SplitPairs outPtr u 0 16 ∗ Frame) =
      (CodeAtomLoaded generateKeypairAtom pl ∗
        regsOwn (sRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * 0)) rb.x5
          ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) rb.pstate rb.fpsr rb.simd) ∗
        (RODataAtomLoaded zetaAtom pl ∗ cbdCstNtt sp ∗ poly16SplitPairs outPtr u 0 16 ∗ Frame))
      by sep_perm]
  refine reaches_enter_named_subAtom (len := 0x060) subStage4S rfl generateKeypairAtom_len
    (by decide +kernel) fun pl1 hlink1 => ?_
  refine Reaches.mono_pre ?_
    (step_stage4S_loop rb u hsp16 hout16 hz_bnd hout_bnd 16 0 (x5v := rb.x5) (pst0 := rb.pstate)
      (fp0 := rb.fpsr) (sr0 := rb.simd)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      rfl (by decide) hv6 hv17 fun x5_1 pst_1 fp_1 sr_1 hv0_1 hv17_1 => ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subStage4S rfl hlink1 (endOff := 0x4ac0) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x00c) subStage2SetupS rfl generateKeypairAtom_len
    (by decide +kernel) fun pl2 hlink2 => ?_
  refine Reaches.mono_pre ?_
    (step_stage2SetupS rb (zetaAddr := pl.atomAddr zetaAtom.id) (x3v := 0x40#64) (x5v := x5_1)
      (x9v := (outPtr + 512#64) + 16#64) (pst0 := pst_1) (fp0 := fp_1) (sr0 := sr_1)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ Frame) hsp16 ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subStage2SetupS rfl hlink2 (endOff := 0x4acc) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x058) subStage2S rfl generateKeypairAtom_len
    (by decide +kernel) fun pl3 hlink3 => ?_
  refine Reaches.mono_pre ?_
    (step_stage2S_loop rb (vecStage4 u) (x5v := x5_1) hsp16 hx26 hx8 hz_bnd hout_bnd 16 0
      (pst0 := pst_1) (fp0 := fp_1)
      (sr0 := { sr_1 with v6 := 0x07060706030203020504050401000100#128 })
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      rfl (by decide) hv0_1 rfl hv17_1 fun pst_2 fp_2 sr_2 => ?_)
  · dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm
  refine reaches_exit_named_subAtom subStage2S rfl hlink3 (endOff := 0x4b24) (by decide) ?_
  rw [poly16SplitPairs_eq_poly32 outPtr (vecStage2 (vecStage4 u)),
      ← outPoly32Slots_eq_poly32 outPtr (vecStage2 (vecStage4 u))]
  refine reaches_enter_named_subAtom (len := 0x2a0) subBarrettS rfl generateKeypairAtom_len
    (by decide +kernel) fun pl4 hlink4 => ?_
  refine Reaches.mono_pre ?_
    (step_barrettS rb (zetaAddr := pl.atomAddr zetaAtom.id) (outPtr := outPtr)
      (x3v := pl.atomAddr zetaAtom.id + 0x100#64)
      (x5v := x5_1) (x9v := 0x200#64) (pst0 := pst_2) (fp0 := fp_2) (sr0 := sr_2)
      (vecStage2 (vecStage4 u))
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ cbdCstNtt sp ∗ Frame)
      hsp16 hx1 fun fp_3 sr_3 => ?_)
  · sep_perm
  rw [outPoly32Slots_eq_poly32 outPtr (vecBarrett (vecStage2 (vecStage4 u)))]
  refine reaches_exit_named_subAtom subBarrettS rfl hlink4 (endOff := 0x4dc4) (by decide) ?_
  have hrbEnd : { sRegs rb sp (pl.atomAddr zetaAtom.id) (pl.atomAddr zetaAtom.id + 0x100#64)
      x5_1 0x200#64 pst_2 fp_2 sr_2 with
      x1 := rb.x2, x4 := rb.x4 + 128#64, x8 := rb.x8 + 512#64, x26 := rb.x26 + 512#64,
      pstate := subPState rb.x2 3#64, fpsr := fp_3, simd := sr_3 } =
      { rb with x1 := rb.x2, x3 := pl.atomAddr zetaAtom.id + 0x100#64, x4 := rb.x4 + 128#64, x5 := x5_1,
                x8 := rb.x8 + 512#64, x9 := 0x200#64, x26 := rb.x26 + 512#64,
                pstate := subPState rb.x2 3#64, fpsr := fp_3, simd := sr_3 } := by
    rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30⟩
    cases rb; dsimp only [sRegs] at *; simp_all
  rw [hrbEnd]
  refine Reaches.mono_pre (by sep_perm) (hcont (pl.atomAddr zetaAtom.id + 0x100#64) x5_1 fp_3 sr_3)

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS
