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
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# Shared Forward NTT Stage 4/2/Barrett Engine & `sHat` Proof (`FromSeedNtt42BS`)

Provides the generic 16-iteration pair loop combinator (`step_poly16_loop`), pair enter/exit
combinators (`stage4_enter_pair`/`stage4_exit_pair`, `stage2_enter_pair`/`stage2_exit_pair`,
`stage2_enter_split`/`stage2_exit_split`), 4-stage pipeline combinator (`step_ntt42B_pipeline`),
shared `.rodata` `zetaAtom` / bitvector helpers, and `step_ntt42BS` (`+0x4a60 .. +0x4dc4`) for
`sHat` in `generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS

open Arm64 (PState leBytes128 word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails SepProp MachineRegs SimdRegs Reaches
  ptsTo ptsTo_append regsOwn subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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
  SLoopInv outPoly32Slots outPoly32Slots_eq_poly32
  fm00 fm01 fm02 fm03 fm04 fm05 fm06 fm07 fm08 fm09 fm10 fm11 fm12 fm13 fm14 fm15
  fm16 fm17 fm18 fm19 fm20 fm21 fm22 fm23 fm24 fm25 fm26 fm27 fm28 fm29 fm30 fm31
  rzr17
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom simdZip1_2d simdZip2_2d simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s
)

/-! ## 1. Shared `16`-Pair Polynomial Slots, `.rodata` `zetaAtom`, & Address Helpers -/

@[expose] def poly16SplitPairs (base : BitVec 64) (u : Fin 32 → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => AtomSep.emp
  | b, rem + 1 =>
    ptsTo (base + BitVec.ofNat 64 (32 * b)) .full
      (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    ptsTo (base + BitVec.ofNat 64 (32 * b + 16)) .full
      (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    poly16SplitPairs base u (b + 1) rem

theorem poly16SplitPairs_eq_poly32 (base : BitVec 64) (u : Fin 32 → BitVec 128) :
    poly16SplitPairs base u 0 16 = ptsTo base .full (poly32Bytes u) := by
  rw [← outPoly32Slots_eq_poly32]; unfold outPoly32Slots
  simp only [poly16SplitPairs, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd,
    fm00, fm01, fm02, fm03, fm04, fm05, fm06, fm07, fm08, fm09, fm10, fm11, fm12, fm13, fm14, fm15,
    fm16, fm17, fm18, fm19, fm20, fm21, fm22, fm23, fm24, fm25, fm26, fm27, fm28, fm29, fm30, fm31,
    AtomSep.sepConj_emp]

theorem ptsTo_pair128_eq (addr : BitVec 64) (vLo vHi : BitVec 128) :
    (ptsTo addr .full (leBytes128 vLo) ∗ ptsTo (addr + 16#64) .full (leBytes128 vHi)) =
      ptsTo addr .full (leBytes128 vLo ++ leBytes128 vHi) := by
  rw [ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
      AtomSep.length_leBytes128]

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

theorem bv64_add_def (a b : BitVec 64) : Add.add a b = a + b := rfl
theorem trunc16_f301 : BitVec.truncate 16 0xf301#64 = 0xf301#16 := rfl
theorem readReg64_gpr3 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 3#5) = rb.x3 := rfl
theorem readReg64_gpr9 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 9#5) = rb.x9 := rfl
theorem readReg64_gpr10 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 10#5) = rb.x10 := rfl
theorem readReg64_gpr18 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 18#5) = rb.x18 := rfl

theorem bv_step4 (b : Nat) : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bv_step8 (b : Nat) : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bv_step32 (b : Nat) : BitVec.ofNat 64 (32 * b) + 32#64 = BitVec.ofNat 64 (32 * (b + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem pair_ptr_step32 (outPtr : BitVec 64) (b : Nat) :
    ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
  simp only [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem zeta8_ptr_step (z : BitVec 64) (b : Nat) :
    (z + BitVec.ofNat 64 (128 + 8 * b)) + 8#64 = z + BitVec.ofNat 64 (128 + 8 * (b + 1)) := by
  simp only [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem pair16_addr_eq (outPtr : BitVec 64) (b : Nat) :
    outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
  simp only [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem pair16_addr_comm (outPtr : BitVec 64) (b : Nat) :
    outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + 16#64) + BitVec.ofNat 64 (32 * b) := by
  simp only [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem zeta4_addr_eq (z : BitVec 64) (b : Nat) :
    z + BitVec.ofNat 64 (64 + 4 * b) = (z + BitVec.ofNat 64 (4 * b)) + 64#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem zeta8_addr_eq (z : BitVec 64) (b : Nat) :
    z + BitVec.ofNat 64 (128 + 8 * b) = (z + BitVec.ofNat 64 (8 * b)) + 128#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem zeta4_bnd {z : BitVec 64} {b : Nat} (hz : z.toNat + 256 ≤ 2 ^ 64) (hb : b < 16) :
    ((z + BitVec.ofNat 64 (4 * b)) + 64#64).toNat + 4 ≤ 2 ^ 64 := by
  rw [← zeta4_addr_eq, BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
  simp [BitVec.toNat_ofNat]; omega

theorem zeta8_bnd {z : BitVec 64} {b : Nat} (hz : z.toNat + 256 ≤ 2 ^ 64) (hb : b < 16) :
    ((z + BitVec.ofNat 64 (8 * b)) + 128#64).toNat + 8 ≤ 2 ^ 64 := by
  rw [← zeta8_addr_eq, BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
  simp [BitVec.toNat_ofNat]; omega

theorem zeta8_ptr_bnd {z : BitVec 64} {b : Nat} (hz : z.toNat + 256 ≤ 2 ^ 64) (hb : b < 16) :
    (z + BitVec.ofNat 64 (128 + 8 * b)).toNat + 8 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega

theorem pair_lo_bnd {outPtr : BitVec 64} {b : Nat} (hout : outPtr.toNat + 512 ≤ 2 ^ 64) (hb : b < 16) :
    (outPtr + BitVec.ofNat 64 (32 * b)).toNat + 16 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega

theorem pair_hi_bnd {outPtr : BitVec 64} {b : Nat} (hout : outPtr.toNat + 512 ≤ 2 ^ 64) (hb : b < 16) :
    ((outPtr + 16#64) + BitVec.ofNat 64 (32 * b)).toNat + 16 ≤ 2 ^ 64 := by
  rw [← pair16_addr_comm, BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
  simp [BitVec.toNat_ofNat]; omega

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
  have hf0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by ext; dsimp only; omega
  have hf1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by ext; dsimp only; omega
  have hp := (nttLayer4_neon_eq hb (u ⟨2 * b, by omega⟩) (u ⟨2 * b + 1, by omega⟩)).trans (vecStage4_pair_eq u hb)
  dsimp only; rw [hf0, hf1, word32_zeta_slice4 hb, simdZip1_2d_eq_ins64]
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
  have hf0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by ext; dsimp only; omega
  have hf1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by ext; dsimp only; omega
  have hp := (nttLayer2_neon_eq hb (u ⟨2 * b, by omega⟩) (u ⟨2 * b + 1, by omega⟩)).trans (vecStage2_pair_eq u hb)
  dsimp only; rw [hf0, hf1, word64_zeta_slice2 hb]
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-! ## 2. Generic 16-Iteration Pair Loop, Enter/Exit, & 4-Stage Pipeline Combinators -/

/-- Generic 16-iteration rolled `poly16SplitPairs` loop combinator (Stage 4 & Stage 2). -/
theorem step_poly16_loop {onExit : ProcessOutcome → Prop}
    {sub : CodeAtom} {pl' : LinkPlacement} {outPtr : BitVec 64}
    {branchOff exitOff : BitVec 64} {u v : Fin 32 → BitVec 128}
    {St : Type} (RegsOf : Nat → St → MachineRegs) (MidRegsOf : Nat → St → MachineRegs)
    (Inv : St → Prop) (MidInv : St → Prop) (Post : St → Prop) {Ctx : SepProp}
    {st0 : St} {R : SepProp} {post : BitVec 64 → SepProp}
    (hInv0 : Inv st0)
    (hBody : ∀ (b : Nat) (hb : b < 16) (st : St) (R' : SepProp), Inv st →
      (∀ (st' : St), MidInv st' →
        Reaches onExit (pl'.atomAddr sub.id + branchOff)
          (CodeAtomLoaded sub pl' ∗ regsOwn (MidRegsOf b st') ∗ Ctx ∗
           ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
             (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
           ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
             (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R') post) →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn (RegsOf b st) ∗ Ctx ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R') post)
    (hBrCont : ∀ (b : Nat) (_hlt : b + 1 < 16) (st' : St) (R' : SepProp), MidInv st' →
      (∀ (stNext : St), Inv stNext →
        Reaches onExit (pl'.atomAddr sub.id + 0#64)
          (CodeAtomLoaded sub pl' ∗ regsOwn (RegsOf (b + 1) stNext) ∗ R') post) →
      Reaches onExit (pl'.atomAddr sub.id + branchOff)
        (CodeAtomLoaded sub pl' ∗ regsOwn (MidRegsOf b st') ∗ R') post)
    (hBrExit : ∀ (st' : St) (R' : SepProp), MidInv st' →
      (∀ (stEnd : St), Post stEnd →
        Reaches onExit (pl'.atomAddr sub.id + exitOff)
          (CodeAtomLoaded sub pl' ∗ regsOwn (RegsOf 16 stEnd) ∗ R') post) →
      Reaches onExit (pl'.atomAddr sub.id + branchOff)
        (CodeAtomLoaded sub pl' ∗ regsOwn (MidRegsOf 15 st') ∗ R') post)
    (hDone : ∀ stEnd : St, Post stEnd →
      Reaches onExit (pl'.atomAddr sub.id + exitOff)
        (CodeAtomLoaded sub pl' ∗ regsOwn (RegsOf 16 stEnd) ∗ Ctx ∗
         poly16SplitPairs outPtr v 0 16 ∗ R) post) :
    Reaches onExit (pl'.atomAddr sub.id + 0#64)
      (CodeAtomLoaded sub pl' ∗ regsOwn (RegsOf 0 st0) ∗ Ctx ∗
       poly16SplitPairs outPtr u 0 16 ∗ R) post := by
  suffices hFrom : ∀ (rem b : Nat) (st : St) (R' : SepProp),
      b + rem = 16 → rem > 0 → Inv st →
      (∀ stEnd : St, Post stEnd →
        Reaches onExit (pl'.atomAddr sub.id + exitOff)
          (CodeAtomLoaded sub pl' ∗ regsOwn (RegsOf 16 stEnd) ∗ Ctx ∗
           poly16SplitPairs outPtr v b rem ∗ R') post) →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn (RegsOf b st) ∗ Ctx ∗
         poly16SplitPairs outPtr u b rem ∗ R') post from
    hFrom 16 0 st0 R rfl (by decide) hInv0 hDone
  intro rem; induction rem with
  | zero => intro _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b st R' hsum _ hInv hExit
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [AtomSep.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm) (hBody 15 (by decide) st R' hInv fun st' hMid => ?_)
      refine hBrExit st' _ hMid fun stEnd hPost => Reaches.mono_pre ?_ (hExit stEnd hPost)
      dsimp only [poly16SplitPairs]; simp only [AtomSep.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt : b + 1 < 16 := by omega
      refine Reaches.mono_pre (by dsimp only [poly16SplitPairs]; sep_perm)
        (hBody b hb st (poly16SplitPairs outPtr u (b + 1) (rem' + 1) ∗ R') hInv fun st' hMid => ?_)
      refine hBrCont b hlt st' _ hMid fun stNext hInvNext => ?_
      refine Reaches.mono_pre (by sep_cancel)
        (ih (b + 1) stNext
          (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
              (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
            ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
              (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R')
          (by omega) (by omega) hInvNext fun stEnd hPost => ?_)
      refine Reaches.mono_pre ?_ (hExit stEnd hPost)
      dsimp only [poly16SplitPairs]; sep_cancel

/-- Stage-4 body pre-setup: duplicates the 4-byte `zetaAtom` slice and merges the pair `ptsTo`. -/
theorem stage4_enter_pair {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {sub : CodeAtom} {outPtr : BitVec 64} {rb : MachineRegs} {b : Nat} {vLo vHi : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hBody :
      let pairAddr := outPtr + BitVec.ofNat 64 (32 * b)
      let zOff := BitVec.ofNat 64 (4 * b)
      pairAddr.toNat % 16 = 0 → pairAddr.toNat + 32 ≤ 2 ^ 64 →
      ((pl.atomAddr zetaAtom.id + zOff) + 64#64).toNat + 4 ≤ 2 ^ 64 →
      ((zetaAtom.bytes.drop (64 + 4 * b)).take 4).length = 4 →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
         ptsTo (Add.add (pl.atomAddr zetaAtom.id) zOff + 64#64) .discarded
           ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) ∗
         ptsTo pairAddr .full (leBytes128 vLo ++ leBytes128 vHi) ∗ R) post) :
    Reaches onExit (pl'.atomAddr sub.id + 0#64)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 vLo) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 vHi) ∗ R) post := by
  have ⟨hpa_al, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono_right (CodeAtomLoaded sub pl')
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (dup_zeta_slice (by omega : (64 + 4 * b) + 4 ≤ 256))))) ?_
  rw [AtomSep.sepConj_assoc (RODataAtomLoaded zetaAtom pl), zeta4_addr_eq, pair16_addr_eq,
      ← AtomSep.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _), ptsTo_pair128_eq]
  exact hBody hpa_al hpa_bnd (zeta4_bnd hz_bnd hb) (len_zeta_slice4 hb)

/-- Stage-4 body post-cleanup: splits the pair `ptsTo` and drops the duplicated 4-byte zeta slice. -/
theorem stage4_exit_pair {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {sub : CodeAtom} {pc outPtr : BitVec 64} {rb : MachineRegs} {b : Nat}
    {wLo wHi tLo tHi : BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hLo : wLo = tLo) (hHi : wHi = tHi)
    (hNext : Reaches onExit pc
      (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 tLo) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 tHi) ∗ R) post)
    (hperm : P ⊢
      CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
       ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64) .discarded
         ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 wLo ++ leBytes128 wHi) ∗ R := by sep_perm) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm ?_) hNext
  rw [hLo, hHi, ← ptsTo_pair128_eq, ← pair16_addr_eq]
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64) .discarded
      ((zetaAtom.bytes.drop (64 + 4 * b)).take 4)) _)

/-- Stage-2 body pre-setup (pair128 variant for `E`/`KgS`/`KgE`): duplicates 8B zeta slice & merges pair. -/
theorem stage2_enter_pair {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {sub : CodeAtom} {outPtr : BitVec 64} {rb : MachineRegs} {b : Nat} {vLo vHi : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hBody :
      let pairAddr := outPtr + BitVec.ofNat 64 (32 * b)
      let zOff := BitVec.ofNat 64 (8 * b)
      pairAddr.toNat % 16 = 0 → pairAddr.toNat + 32 ≤ 2 ^ 64 →
      ((pl.atomAddr zetaAtom.id + zOff) + 128#64).toNat + 8 ≤ 2 ^ 64 →
      ((zetaAtom.bytes.drop (128 + 8 * b)).take 8).length = 8 →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
         ptsTo (Add.add (pl.atomAddr zetaAtom.id) zOff + 128#64) .discarded
           ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) ∗
         ptsTo pairAddr .full (leBytes128 vLo ++ leBytes128 vHi) ∗ R) post) :
    Reaches onExit (pl'.atomAddr sub.id + 0#64)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 vLo) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 vHi) ∗ R) post := by
  have ⟨hpa_al, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono_right (CodeAtomLoaded sub pl')
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (dup_zeta_slice (by omega : (128 + 8 * b) + 8 ≤ 256))))) ?_
  rw [AtomSep.sepConj_assoc (RODataAtomLoaded zetaAtom pl), zeta8_addr_eq, pair16_addr_eq,
      ← AtomSep.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _), ptsTo_pair128_eq]
  exact hBody hpa_al hpa_bnd (zeta8_bnd hz_bnd hb) (len_zeta_slice2 hb)

/-- Stage-2 body post-cleanup (pair128 variant). -/
theorem stage2_exit_pair {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {sub : CodeAtom} {pc outPtr : BitVec 64} {rb : MachineRegs} {b : Nat}
    {wLo wHi tLo tHi : BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hLo : wLo = tLo) (hHi : wHi = tHi)
    (hNext : Reaches onExit pc
      (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 tLo) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 tHi) ∗ R) post)
    (hperm : P ⊢
      CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
       ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64) .discarded
         ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 wLo ++ leBytes128 wHi) ∗ R := by sep_perm) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm ?_) hNext
  rw [hLo, hHi, ← ptsTo_pair128_eq, ← pair16_addr_eq]
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64) .discarded
      ((zetaAtom.bytes.drop (128 + 8 * b)).take 8)) _)

/-- Generic 4-stage pipeline combinator (`Stage4` → `Stage2Setup` → `Stage2` → `Barrett`). -/
theorem step_ntt42B_pipeline {onExit : ProcessOutcome → Prop}
    {parent sub4 sub2Setup sub2 subBar : CodeAtom} {pl plZ : LinkPlacement}
    {pLen idx4 idx2S idx2 idxBar off4 off2S off2 offBar barLen offEnd : Nat}
    {bs4 bs2S bs2 bsBar : List (BitVec 8)}
    {outPtr : BitVec 64} {u : Fin 32 → BitVec 128}
    {rb0 : MachineRegs} {Cst Frame : SepProp} {post : BitVec 64 → SepProp}
    (P1 P2 P3 P4 : MachineRegs → Prop)
    (hPLen : parent.bytes.length = pLen)
    (hSub4 : sub4 = subAtom idx4 bs4) (hBs4 : bs4 = (parent.bytes.drop off4).take 0x060)
    (hEnd4 : off4 + 0x060 = off2S)
    (hSub2S : sub2Setup = subAtom idx2S bs2S) (hBs2S : bs2S = (parent.bytes.drop off2S).take 0x00c)
    (hEnd2S : off2S + 0x00c = off2)
    (hSub2 : sub2 = subAtom idx2 bs2) (hBs2 : bs2 = (parent.bytes.drop off2).take 0x058)
    (hEnd2 : off2 + 0x058 = offBar)
    (hSubBar : subBar = subAtom idxBar bsBar) (hBsBar : bsBar = (parent.bytes.drop offBar).take barLen)
    (hEndBar : offBar + barLen = offEnd)
    (hS4 : ∀ pl1 R',
      (∀ rb1 : MachineRegs, P1 rb1 →
        Reaches onExit (pl1.atomAddr sub4.id + 0x060#64)
          (CodeAtomLoaded sub4 pl1 ∗ regsOwn rb1 ∗ RODataAtomLoaded zetaAtom plZ ∗
           poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ R') post) →
      Reaches onExit (pl1.atomAddr sub4.id + 0#64)
        (CodeAtomLoaded sub4 pl1 ∗ regsOwn rb0 ∗ RODataAtomLoaded zetaAtom plZ ∗
         poly16SplitPairs outPtr u 0 16 ∗ R') post)
    (hS2S : ∀ pl2 rb1 R', P1 rb1 →
      (∀ rb2 : MachineRegs, P2 rb2 →
        Reaches onExit (pl2.atomAddr sub2Setup.id + 0x00c#64)
          (CodeAtomLoaded sub2Setup pl2 ∗ regsOwn rb2 ∗ Cst ∗ R') post) →
      Reaches onExit (pl2.atomAddr sub2Setup.id + 0#64)
        (CodeAtomLoaded sub2Setup pl2 ∗ regsOwn rb1 ∗ Cst ∗ R') post)
    (hS2 : ∀ pl3 rb2 R', P2 rb2 →
      (∀ rb3 : MachineRegs, P3 rb3 →
        Reaches onExit (pl3.atomAddr sub2.id + 0x058#64)
          (CodeAtomLoaded sub2 pl3 ∗ regsOwn rb3 ∗ RODataAtomLoaded zetaAtom plZ ∗
           poly16SplitPairs outPtr (vecStage2 (vecStage4 u)) 0 16 ∗ R') post) →
      Reaches onExit (pl3.atomAddr sub2.id + 0#64)
        (CodeAtomLoaded sub2 pl3 ∗ regsOwn rb2 ∗ RODataAtomLoaded zetaAtom plZ ∗
         poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ R') post)
    (hBar : ∀ pl4 rb3 R', P3 rb3 →
      (∀ rb4 : MachineRegs, P4 rb4 →
        Reaches onExit (pl4.atomAddr subBar.id + BitVec.ofNat 64 barLen)
          (CodeAtomLoaded subBar pl4 ∗ regsOwn rb4 ∗
           outPoly32Slots outPtr (vecBarrett (vecStage2 (vecStage4 u))) ∗ R') post) →
      Reaches onExit (pl4.atomAddr subBar.id + 0#64)
        (CodeAtomLoaded subBar pl4 ∗ regsOwn rb3 ∗
         outPoly32Slots outPtr (vecStage2 (vecStage4 u)) ∗ R') post)
    (hDone : ∀ rb4 : MachineRegs, P4 rb4 →
      Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 offEnd)
        (CodeAtomLoaded parent pl ∗ RODataAtomLoaded zetaAtom plZ ∗ regsOwn rb4 ∗
         Cst ∗ ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ Frame) post)
    (hLen4 : 0x060 % 4 = 0 := by decide) (hStart4 : off4 % 4 = 0 := by decide)
    (hAl : Nat.max parent.align 4 % 4 = 0 := by decide) (hBnd4 : off4 + 0x060 ≤ pLen := by decide)
    (hRel4 : parent.relocs.all (fun r => decide (r.offset < off4 ∨ off4 + 0x060 ≤ r.offset)) = true := by decide +kernel)
    (hLen2S : 0x00c % 4 = 0 := by decide) (hStart2S : off2S % 4 = 0 := by decide)
    (hBnd2S : off2S + 0x00c ≤ pLen := by decide)
    (hRel2S : parent.relocs.all (fun r => decide (r.offset < off2S ∨ off2S + 0x00c ≤ r.offset)) = true := by decide +kernel)
    (hLen2 : 0x058 % 4 = 0 := by decide) (hStart2 : off2 % 4 = 0 := by decide)
    (hBnd2 : off2 + 0x058 ≤ pLen := by decide)
    (hRel2 : parent.relocs.all (fun r => decide (r.offset < off2 ∨ off2 + 0x058 ≤ r.offset)) = true := by decide +kernel)
    (hLenBar : barLen % 4 = 0 := by decide) (hStartBar : offBar % 4 = 0 := by decide)
    (hBndBar : offBar + barLen ≤ pLen := by decide)
    (hRelBar : parent.relocs.all (fun r => decide (r.offset < offBar ∨ offBar + barLen ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded parent pl ∗ RODataAtomLoaded zetaAtom plZ ∗ regsOwn rb0 ∗
       Cst ∗ ptsTo outPtr .full (poly32Bytes u) ∗ Frame) post := by
  rw [← poly16SplitPairs_eq_poly32 outPtr u]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb0)
      (P := RODataAtomLoaded zetaAtom plZ ∗ Cst ∗ poly16SplitPairs outPtr u 0 16 ∗ Frame)
      (len := 0x060) sub4 hSub4 hPLen hBs4
      (hlen4 := hLen4) (hstart4 := hStart4) (halign := hAl) (hbnd := hBnd4) (hrel := hRel4)
      fun pl1 hlink1 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hS4 pl1 (CodeAtomLoaded parent pl ∗ Cst ∗ Frame) fun rb1 hP1 => ?_)
  refine reaches_exit_named_subAtom sub4 hSub4 hlink1 (endOff := off2S) hEnd4
    (P' := RODataAtomLoaded zetaAtom plZ ∗ poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ Cst ∗ Frame) ?_
  refine reaches_enter_named_subAtom (len := 0x00c) sub2Setup hSub2S hPLen hBs2S
    (hlen4 := hLen2S) (hstart4 := hStart2S) (halign := hAl) (hbnd := hBnd2S) (hrel := hRel2S)
    fun pl2 hlink2 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (hS2S pl2 rb1 (CodeAtomLoaded parent pl ∗ RODataAtomLoaded zetaAtom plZ ∗ poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ Frame) hP1 fun rb2 hP2 => ?_)
  refine reaches_exit_named_subAtom sub2Setup hSub2S hlink2 (endOff := off2) hEnd2S
    (P' := RODataAtomLoaded zetaAtom plZ ∗ Cst ∗ poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ Frame) ?_
  refine reaches_enter_named_subAtom (len := 0x058) sub2 hSub2 hPLen hBs2
    (hlen4 := hLen2) (hstart4 := hStart2) (halign := hAl) (hbnd := hBnd2) (hrel := hRel2)
    fun pl3 hlink3 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (hS2 pl3 rb2 (CodeAtomLoaded parent pl ∗ Cst ∗ Frame) hP2 fun rb3 hP3 => ?_)
  refine reaches_exit_named_subAtom sub2 hSub2 hlink3 (endOff := offBar) hEnd2
    (P' := RODataAtomLoaded zetaAtom plZ ∗ Cst ∗ poly16SplitPairs outPtr (vecStage2 (vecStage4 u)) 0 16 ∗ Frame) ?_
  rw [poly16SplitPairs_eq_poly32 outPtr (vecStage2 (vecStage4 u)),
      ← outPoly32Slots_eq_poly32 outPtr (vecStage2 (vecStage4 u))]
  refine reaches_enter_named_subAtom (len := barLen) subBar hSubBar hPLen hBsBar
    (hlen4 := hLenBar) (hstart4 := hStartBar) (halign := hAl) (hbnd := hBndBar) (hrel := hRelBar)
    fun pl4 hlink4 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (hBar pl4 rb3 (CodeAtomLoaded parent pl ∗ RODataAtomLoaded zetaAtom plZ ∗ Cst ∗ Frame) hP3 fun rb4 hP4 => ?_)
  rw [outPoly32Slots_eq_poly32 outPtr (vecBarrett (vecStage2 (vecStage4 u)))]
  refine reaches_exit_named_subAtom subBar hSubBar hlink4 (endOff := offEnd) hEndBar
    (P' := RODataAtomLoaded zetaAtom plZ ∗ Cst ∗ ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ Frame) ?_
  exact Reaches.mono_pre (by sep_perm) (hDone rb4 hP4)

/-! ## 3. `sHat` Sub-Atoms (`+0x4a60 .. +0x4dc4`) & `step_ntt42BS` -/

def subStage4S : CodeAtom := subAtom 99231 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4a60 0x060)
def subStage2SetupS : CodeAtom := subAtom 99232 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4ac0 0x00c)
def subStage2S : CodeAtom := subAtom 99233 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4acc 0x058)
def subBarrettS : CodeAtom := subAtom 99234 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4b24 0x2a0)

@[expose] def sRegs (rb0 : MachineRegs) (sp zetaAddr x3v x5v x9v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨0x4ebf#64, rb0.x1, rb0.x2, x3v, rb0.x4, x5v, 0x53be#64, 0x997e#64,
   rb0.x8, x9v, 0xf9fa#64, 0x47fa#64, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64,
   0xc0dd#64, 0xf301#64, zetaAddr + 0x80#64, sp + 0x4410#64, 0xfd57#64, 0x9257#64,
   zetaAddr, 0x03f9#64, 0x5ef9#64, 0x02dc#64, rb0.x26, 0xd6dc#64,
   0x0260#64, sp + 0x7550#64, 0x2260#64, sp, pst, fp, sr⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_stage4S_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = 0x03020302030203020100010001000100#128) (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x5' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 0xf301#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage4S.id + 0x05c#64)
        (CodeAtomLoaded subStage4S pl' ∗
         regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) x5'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage4S.id + 0#64)
      (CodeAtomLoaded subStage4S pl' ∗
       regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * b)) x5v
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  refine stage4_enter_pair hb hout16 hz_bnd hout_bnd fun hpa_al hpa_bnd hza_bnd _hzLen => ?_
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_al hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨_, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [sRegs] at hv6 hv17 ⊢
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  subst hpa_def hzOff_def
  simp only [rzr17, readReg64_gpr3, trunc16_f301]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = sRegs rb0 sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) rbCur.x5
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [sRegs]; simp only [bv64_add_def, bv_step4, pair_ptr_step32]
  rw [hrb]; simp only [bv64_add_def]
  exact stage4_exit_pair hLo hHi (hNext rbCur.x5 rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_stage2S_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x5v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hx26 : rb0.x26 = outPtr) (hx8 : rb0.x8 = outPtr + 16#64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16) (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage2S.id + 0x054#64)
        (CodeAtomLoaded subStage2S pl' ∗
         regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
           (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * (b + 1))) x5v (BitVec.ofNat 64 (32 * (b + 1)))
           (subPState (BitVec.ofNat 64 (32 * b) + 32#64) 0x200#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2S.id + 0#64)
      (CodeAtomLoaded subStage2S pl' ∗
       regsOwn (sRegs rb0 sp (pl.atomAddr zetaAtom.id)
         (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) x5v (BitVec.ofNat 64 (32 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have _hzLen := len_zeta_slice2 hb
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono_right (CodeAtomLoaded subStage2S pl')
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (dup_zeta_slice (by omega : (128 + 8 * b) + 8 ≤ 256))))) ?_
  rw [AtomSep.sepConj_assoc (RODataAtomLoaded zetaAtom pl), pair16_addr_comm]
  have hbndLo := pair_lo_bnd hout_bnd hb; have hbndHi := pair_hi_bnd hout_bnd hb
  have hza_bnd := zeta8_ptr_bnd hz_bnd hb
  generalize hoff_def : BitVec.ofNat 64 (32 * b) = off32 at hbndLo hbndHi ⊢
  generalize hzp_def : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b) = zPtr at hza_bnd ⊢
  rcases sr0 with ⟨rv0, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [sRegs] at hv0 hv6 hv17 ⊢; rw [hx26, hx8]
  rw [show outPtr + off32 = Add.add outPtr off32 from rfl,
      show (outPtr + 16#64) + off32 = Add.add (outPtr + 16#64) off32 from rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  rw [show Add.add outPtr off32 = outPtr + off32 from rfl,
      show Add.add (outPtr + 16#64) off32 = (outPtr + 16#64) + off32 from rfl]
  subst hoff_def hzp_def; simp only [readReg64_gpr9]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = sRegs rb0 sp (pl.atomAddr zetaAtom.id)
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * (b + 1))) x5v (BitVec.ofNat 64 (32 * (b + 1)))
      (subPState (BitVec.ofNat 64 (32 * b) + 32#64) 0x200#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [sRegs]; simp only [bv64_add_def, hx26, hx8, zeta8_ptr_step, bv_step32]
  refine Reaches.mono_pre ?_ (hNext rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))
  rw [hrb, hLo, hHi, ← pair16_addr_comm]
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right
    (ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) .discarded ((zetaAtom.bytes.drop (128 + 8 * b)).take 8)) _)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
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
  let mkEnd := fun (x5' : BitVec 64) (fp' : BitVec 32) (sr' : SimdRegs) =>
    { rb with
      x1 := rb.x2, x3 := pl.atomAddr zetaAtom.id + 0x100#64, x4 := rb.x4 + 128#64, x5 := x5',
      x8 := rb.x8 + 512#64, x9 := 0x200#64, x26 := rb.x26 + 512#64, pstate := subPState rb.x2 3#64, fpsr := fp', simd := sr' }
  rw [hrbS]
  refine step_ntt42B_pipeline (parent := generateKeypairAtom)
    (sub4 := subStage4S) (sub2Setup := subStage2SetupS) (sub2 := subStage2S) (subBar := subBarrettS)
    (off4 := 0x4a60) (off2S := 0x4ac0) (off2 := 0x4acc) (offBar := 0x4b24) (barLen := 0x2a0) (offEnd := 0x4dc4)
    (P1 := fun r => ∃ x5' pst' fp' sr', r = sRegs rb sp (pl.atomAddr zetaAtom.id) 0x40#64 x5' ((outPtr + 512#64) + 16#64) pst' fp' sr' ∧
      sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v17 = dup8x16 0x0d01#16)
    (P2 := fun r => ∃ x5' pst' fp' sr', r = sRegs rb sp (pl.atomAddr zetaAtom.id) (pl.atomAddr zetaAtom.id + 0x80#64) x5' 0#64 pst' fp' sr' ∧
      sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v6 = 0x07060706030203020504050401000100#128 ∧ sr'.v17 = dup8x16 0x0d01#16)
    (P3 := fun r => ∃ x5' pst' fp' sr', r = sRegs rb sp (pl.atomAddr zetaAtom.id) (pl.atomAddr zetaAtom.id + 0x100#64) x5' 0x200#64 pst' fp' sr')
    (P4 := fun r => ∃ x5' fp' sr', r = mkEnd x5' fp' sr')
    generateKeypairAtom_len rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl
    rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl
    (hS4 := fun pl1 R' hDone =>
      step_poly16_loop (St := BitVec 64 × PState × BitVec 32 × SimdRegs)
        (RegsOf := fun b st => sRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * b)) st.1
          ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) st.2.1 st.2.2.1 st.2.2.2)
        (MidRegsOf := fun b st => sRegs rb sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (4 * (b + 1))) st.1
          ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
          (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) st.2.2.1 st.2.2.2)
        (Inv := fun st => st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (MidInv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
          st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (Post := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (st0 := (rb.x5, rb.pstate, rb.fpsr, rb.simd)) ⟨hv6, hv17⟩
        (fun b hb ⟨x5v, pst0, fp0, sr0⟩ R'' hI hCont =>
          step_stage4S_body rb u hb hout16 hz_bnd hout_bnd hI.1 hI.2 fun x5' fp1 sr1 hv0' hv6' hv17' =>
            hCont (x5', pst0, fp1, sr1) ⟨hv0', hv6'.trans hI.1, hv17'.trans hI.2⟩)
        (fun b hlt ⟨x5', _, fp1, sr1⟩ R'' hM hCont => by
          dsimp only [sRegs]; sym_branch hbr
          · exact hCont (x5', subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64, fp1, sr1) ⟨hM.2.1, hM.2.2⟩
          · rw [bne_0x40_true_of_lt hlt] at hbr; cases hbr)
        (fun ⟨x5', _, fp1, sr1⟩ R'' hM hCont => by
          dsimp only [sRegs]; sym_branch _hbr
          exact hCont (x5', subPState 0x40#64 0x40#64, fp1, sr1) ⟨hM.1, hM.2.2⟩)
        (fun ⟨x5', pst', fp', sr'⟩ hP => hDone _ ⟨x5', pst', fp', sr', rfl, hP.1, hP.2⟩))
    (hS2S := fun pl2 rb1 R' hP1 hDone => by
      rcases hP1 with ⟨x5', pst', fp', sr', rfl, hv0', hv17'⟩
      rcases sr' with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
        v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
      dsimp only [subStage2SetupS, cbdCstNtt, sRegs] at *; rw [BitVec.add_zero]
      fast_raw_steps to 0x00c
      apply bind_regs; intro rb2 hrb2
      have hc := hDone rb2 ⟨x5', pst', fp', rb2.simd,
        by rw [hrb2],
        by rw [hrb2]; exact hv0', by rw [hrb2], by rw [hrb2]; exact hv17'⟩
      exact Reaches.mono_pre (by sep_perm) hc)
    (hS2 := fun pl3 rb2 R' hP2 hDone => by
      rcases hP2 with ⟨x5', pst', fp', sr', rfl, hv0', hv6', hv17'⟩
      refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_poly16_loop (St := PState × BitVec 32 × SimdRegs)
          (RegsOf := fun b st => sRegs rb sp (pl.atomAddr zetaAtom.id)
            (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) x5' (BitVec.ofNat 64 (32 * b)) st.1 st.2.1 st.2.2)
          (MidRegsOf := fun b st => sRegs rb sp (pl.atomAddr zetaAtom.id)
            (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * (b + 1))) x5' (BitVec.ofNat 64 (32 * (b + 1)))
            (subPState (BitVec.ofNat 64 (32 * b) + 32#64) 0x200#64) st.2.1 st.2.2)
          (Inv := fun st => st.2.2.v0 = dup8x16 0xf301#16 ∧
            st.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.v17 = dup8x16 0x0d01#16)
          (MidInv := fun st => st.2.2.v0 = dup8x16 0xf301#16 ∧
            st.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.v17 = dup8x16 0x0d01#16)
          (Post := fun _ => True)
          (st0 := (pst', fp', sr')) ⟨hv0', hv6', hv17'⟩
          (fun b hb ⟨pst0, fp0, sr0⟩ R'' hI hCont =>
            step_stage2S_body rb (vecStage4 u) hb hx26 hx8 hz_bnd hout_bnd hI.1 hI.2.1 hI.2.2 fun fp1 sr1 h0 h6 h17 =>
              hCont (pst0, fp1, sr1) ⟨h0.trans hI.1, h6.trans hI.2.1, h17.trans hI.2.2⟩)
          (fun b hlt ⟨_, fp1, sr1⟩ R'' hM hCont => by
            dsimp only [sRegs]; sym_branch hbr
            · exact hCont (subPState (BitVec.ofNat 64 (32 * b) + 32#64) 0x200#64, fp1, sr1) hM
            · rw [bne_0x200_true_of_lt hlt] at hbr; cases hbr)
          (fun ⟨_, fp1, sr1⟩ R'' _ hCont => by
            dsimp only [sRegs]; sym_branch _hbr; exact hCont (subPState 0x200#64 0x200#64, fp1, sr1) trivial)
          (fun ⟨pst2, fp2, sr2⟩ _ => hDone _ ⟨x5', pst2, fp2, sr2, rfl⟩)))
    (hBar := fun pl4 rb3 R' hP3 hDone => by
      rcases hP3 with ⟨x5', pst2, fp2, sr2, rfl⟩
      rcases sr2 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
        v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
      dsimp only [subBarrettS, sRegs, outPoly32Slots]; rw [hx1, BitVec.add_zero]
      fast_raw_steps to 0x02c
      ntt768_chunk_steps (chunk := 1, maxChunks := 1, latch := false) to 0x030
      fast_raw_steps to 0x2a0
      apply bind_regs; intro rb4 hrb4
      have hrbEnd : rb4 = mkEnd x5' rb4.fpsr rb4.simd := by
        rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
          hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx30⟩
        rw [hrb4]; cases rb; dsimp only [sRegs, mkEnd] at *; simp_all; rfl
      rw [hrbEnd]; have hc := hDone _ ⟨x5', rb4.fpsr, rb4.simd, rfl⟩
      dsimp only [subBarrettS, outPoly32Slots, vecBarrett] at hc
      exact Reaches.mono_pre (by simp only [simdBarrett_mla_eq]; sep_cancel) hc)
    (hDone := fun rb4 hP4 => by
      rcases hP4 with ⟨x5', fp', sr', rfl⟩
      exact hcont (pl.atomAddr zetaAtom.id + 0x100#64) x5' fp' sr')

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS
