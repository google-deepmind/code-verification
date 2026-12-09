/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure

/-!
# Memoized Binomial `NTT` DAG Folder & Pure Helpers (`Encaps1NoiseR18hStep`)

Provides `bnAt`, parametric Layer-7 / Stage-`8h` fold lemmas, pure arithmetic helpers, and
`foldGoalBinomNtt` for `Encaps1NoiseR18h` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep

open Lean Meta Elab Tactic
open Arm64 (leBytes128)
open AtomSep (MachineRegs)
open AtomSep.SymExecImpl (mkCheckedDecideProof?)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR zetasTimesMontgomeryR_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  simdMontMul8h nttBinomialLayer7VecPair nttLayer8hVecPair
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecBinomLayer7 vecStage8h simdMontMulPre_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (add_montMul_comm add_mulF9c0_comm)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  parseClosedNat37? bv16_trans trunc16_zext64 trunc16_setW64 trunc16_zext32 trunc16_setW32
  trunc16_bv16_ofNat trunc16_ofNat16 trunc16_bv32_ofNat trunc16_ofNat32
  trunc16_bv64_ofNat trunc16_ofNat64 bv16_ofNat_mod bv16_ofNat_canon
  bv128_trans bv128_op2_l bv128_op2_r bv128_op2_lr sshr_congr
  ptsTo128_congr sep_congr_l sep_congr_r sep_congr_lr
)

/-! ## 1. Parametric Stage-Folding Lemmas & Arithmetic Pure Helpers -/

@[expose] def bnAt (u : Fin 32 → BitVec 128) (k : Nat) : BitVec 128 :=
  u ⟨k % 32, Nat.mod_lt _ (by decide)⟩

theorem hv8 : (8 : Nat) = 8 ∨ 8 = 4 ∨ 8 = 2 ∨ 8 = 1 := Or.inl rfl
theorem hv4 : (4 : Nat) = 8 ∨ 4 = 4 ∨ 4 = 2 ∨ 4 = 1 := Or.inr (Or.inl rfl)
theorem hv2 : (2 : Nat) = 8 ∨ 2 = 4 ∨ 2 = 2 ∨ 2 = 1 := Or.inr (Or.inr (Or.inl rfl))
theorem hv1 : (1 : Nat) = 8 ∨ 1 = 4 ∨ 1 = 2 ∨ 1 = 1 := Or.inr (Or.inr (Or.inr rfl))

theorem zeta_01 : zetaTableAt 1 = 0xfd0a#16 := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by decide), zetasTimesMontgomeryR_getD (by decide)]
  decide +kernel

theorem mont_01 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfd0a#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x7b0a#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 0xfd0a#16) := simdMontMulPre_eq rfl b

theorem fold_8h16_add (u : Fin 32 → BitVec 128) (i j : Nat) (hi : i < 16) (hj : j = i + 16) :
    simdAdd8h (bnAt u i) (simdMontMul8h (bnAt u j) (dup8x16 0xfd0a#16)) =
      bnAt (vecStage8h 16 1 u) i := by
  subst hj; unfold bnAt vecStage8h
  have hi32 : i % 32 = i := Nat.mod_eq_of_lt (by omega)
  have hlt1 : (⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val % (2 * 16) < 16 := by
    dsimp; rw [hi32]; omega
  have hlt2 : (⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val + 16 < 32 := by
    dsimp; omega
  simp only [hlt1, hlt2, ↓reduceIte, ↓reduceDIte, nttLayer8hVecPair]
  have hf : (⟨(⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val + 16, hlt2⟩ : Fin 32) =
      ⟨(i + 16) % 32, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
  have hidx : 1 + (⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val / (2 * 16) = 1 := by
    dsimp; omega
  rw [hf, hidx, zeta_01]

theorem fold_8h16_sub (u : Fin 32 → BitVec 128) (i j : Nat) (hi : i < 16) (hj : j = i + 16) :
    simdSub8h (bnAt u i) (simdMontMul8h (bnAt u j) (dup8x16 0xfd0a#16)) =
      bnAt (vecStage8h 16 1 u) j := by
  subst hj; unfold bnAt vecStage8h
  have hj32 : (i + 16) % 32 = i + 16 := Nat.mod_eq_of_lt (by omega)
  have hnlt : ¬ ((⟨(i + 16) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val % (2 * 16) < 16) := by
    dsimp; rw [hj32]; omega
  simp only [hnlt, ↓reduceIte, nttLayer8hVecPair]
  have hf : (⟨(⟨(i + 16) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val - 16, by omega⟩ : Fin 32) =
      ⟨i % 32, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
  have hidx : 1 + (⟨(i + 16) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val / (2 * 16) = 1 := by
    dsimp; omega
  rw [hf, hidx, zeta_01]

theorem fold_l7_add (v : Fin 32 → BitVec 128) (i j : Nat) (hi : i < 16) (hj : j = i + 16) :
    simdAdd8h (bnAt v i) (simdMul8h (bnAt v j) (dup8x16 0xf9c0#16)) = bnAt (vecBinomLayer7 v) i := by
  subst hj; unfold bnAt vecBinomLayer7
  have hlt : (⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val < 16 := by dsimp; omega
  simp only [hlt, ↓reduceDIte, nttBinomialLayer7VecPair]
  have hf : (⟨(⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val + 16, by omega⟩ : Fin 32) =
      ⟨(i + 16) % 32, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
  rw [hf]

theorem fold_l7_sub (v : Fin 32 → BitVec 128) (i j : Nat) (hi : i < 16) (hj : j = i + 16) :
    simdSub8h (bnAt v i) (simdMul8h (bnAt v j) (dup8x16 0xf9c0#16)) = bnAt (vecBinomLayer7 v) j := by
  subst hj; unfold bnAt vecBinomLayer7
  have hnlt : ¬ (⟨(i + 16) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val < 16 := by dsimp; omega
  simp only [hnlt, ↓reduceDIte, nttBinomialLayer7VecPair]
  have hf : (⟨(⟨(i + 16) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val - 16, by omega⟩ : Fin 32) =
      ⟨i % 32, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
  rw [hf]

theorem fold_8h_add (u : Fin 32 → BitVec 128) (vCnt kInit i j k : Nat) (z : BitVec 16)
    (hv : vCnt = 8 ∨ vCnt = 4 ∨ vCnt = 2 ∨ vCnt = 1)
    (hj : j = i + vCnt) (hj32 : j < 32) (hrem : i % (2 * vCnt) < vCnt)
    (hk : k = kInit + i / (2 * vCnt)) (hz : zetaTableAt k = z) :
    simdAdd8h (bnAt u i) (simdMontMul8h (bnAt u j) (dup8x16 z)) =
      bnAt (vecStage8h vCnt kInit u) i := by
  subst hj hk hz; unfold bnAt vecStage8h
  have hi32 : i % 32 = i := Nat.mod_eq_of_lt (by rcases hv with rfl | rfl | rfl | rfl <;> omega)
  have hlt1 : (⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val % (2 * vCnt) < vCnt := by
    dsimp; rwa [hi32]
  have hlt2 : (⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val + vCnt < 32 := by
    dsimp; rcases hv with rfl | rfl | rfl | rfl <;> omega
  simp only [hlt1, hlt2, ↓reduceIte, ↓reduceDIte, nttLayer8hVecPair]
  have hf : (⟨(⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val + vCnt, hlt2⟩ : Fin 32) =
      ⟨(i + vCnt) % 32, Nat.mod_lt _ (by decide)⟩ := by
    ext; dsimp; rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hidx : kInit + (⟨i % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val / (2 * vCnt) =
      kInit + i / (2 * vCnt) := by dsimp; rw [hi32]
  rw [hf, hidx]

theorem fold_8h_sub (u : Fin 32 → BitVec 128) (vCnt kInit i j k : Nat) (z : BitVec 16)
    (hv : vCnt = 8 ∨ vCnt = 4 ∨ vCnt = 2 ∨ vCnt = 1)
    (hj : j = i + vCnt) (hj32 : j < 32) (hrem : i % (2 * vCnt) < vCnt)
    (hk : k = kInit + i / (2 * vCnt)) (hz : zetaTableAt k = z) :
    simdSub8h (bnAt u i) (simdMontMul8h (bnAt u j) (dup8x16 z)) =
      bnAt (vecStage8h vCnt kInit u) j := by
  subst hj hk hz; unfold bnAt vecStage8h
  have hj_mod : (i + vCnt) % 32 = i + vCnt := Nat.mod_eq_of_lt hj32
  have hnlt : ¬ ((⟨(i + vCnt) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val % (2 * vCnt) < vCnt) := by
    dsimp; rw [hj_mod]; rcases hv with rfl | rfl | rfl | rfl <;> omega
  simp only [hnlt, ↓reduceIte, nttLayer8hVecPair]
  have hdiv : (i + vCnt) / (2 * vCnt) = i / (2 * vCnt) := by
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hf : (⟨(⟨(i + vCnt) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val - vCnt, by omega⟩ : Fin 32) =
      ⟨i % 32, Nat.mod_lt _ (by decide)⟩ := by
    ext; dsimp; rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hidx : kInit + (⟨(i + vCnt) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val / (2 * vCnt) =
      kInit + i / (2 * vCnt) := by dsimp; rw [hj_mod, hdiv]
  rw [hf, hidx]

theorem evalPure_addImm64_sh0 (pc : BitVec 64) (rd rn : Arm64.Reg) (imm12 : BitVec 12)
    (imm64 : BitVec 64) (rb : MachineRegs) (hrd : rd ≠ .sp) (himm : imm12.zeroExtend 64 = imm64) :
    AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD rd rn imm12 false) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + imm64)) := by
  subst himm; cases rd <;> try contradiction
  all_goals (cases rn <;> rfl)

theorem evalPure_addImm64_sh12 (pc : BitVec 64) (rd rn : Arm64.Reg) (imm12 : BitVec 12)
    (imm64 : BitVec 64) (rb : MachineRegs) (hrd : rd ≠ .sp)
    (himm : imm12.zeroExtend 64 <<< 12 = imm64) :
    AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD rd rn imm12 true) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + imm64)) := by
  subst himm; cases rd <;> try contradiction
  all_goals (cases rn <;> rfl)

theorem evalPure_addShift64_lsl9 (pc : BitVec 64) (rd rn rm : Arm64.Reg) (rb : MachineRegs)
    (hrd : rd ≠ .sp) (hrn : rn ≠ .sp) (hrm : rm ≠ .sp) :
    AtomSep.evalPureInstr? pc (.addSubShift .W64 .ADD rd rn rm .LSL 9) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + (rb.readReg64 rm <<< 9))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, Arm64.shiftVal,
    Arm64.shift64, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState]
  cases rd <;> try contradiction
  all_goals (cases rn <;> try contradiction)
  all_goals (cases rm <;> try contradiction)
  all_goals rfl

/-! ## 2. Memoized Binomial `NTT` DAG Folder (`foldGoalBinomNtt`) -/

private meta abbrev FoldMemo := Std.HashMap Expr (Expr × Option Expr)
private meta abbrev FoldM := StateRefT FoldMemo MetaM

private meta def fsPureConst (s : String) : Name :=
  Name.mkStr6 "LibsignalBinary" "Proofs" "Crypto" "MlKem" "FromSeedNttPure" s

private meta def mkBv16Lit (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit (n % 65536))

private meta def parseBv16Lit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if parseClosedNat37? (ec.getArg! 0) == some 16 then (parseClosedNat37? (ec.getArg! 1)).map (· % 65536)
    else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then (ec.getArg! 1).cleanupAnnotations.rawNatLit?.map (· % 65536)
  else none

private meta def parseDup16Lit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``dup8x16 1 then parseBv16Lit? (ec.getArg! 0) else none

private meta def montTable : Array (Nat × Nat × Nat) := #[
  (1, 0xfd0a, 0x7b0a),
  (2, 0xfe99, 0x3999),  (3, 0xfa13, 0x0313),  (4, 0x05d5, 0x34d5),  (5, 0x058e, 0xcf8e),
  (6, 0x011f, 0x6e1f),  (7, 0x00ca, 0xbeca),  (8, 0xff55, 0xae55),  (9, 0x026e, 0x6c6e),
  (10, 0x0629, 0xf129), (11, 0x00b6, 0xc2b6), (12, 0x03c2, 0x29c2), (13, 0xfb4e, 0x054e),
  (14, 0xfa3e, 0xd43e), (15, 0x05bc, 0x79bc), (16, 0x023d, 0xe93d), (17, 0xfad3, 0x43d3),
  (18, 0x0108, 0x9908), (19, 0x017f, 0x8e7f), (20, 0xfcc3, 0x15c3), (21, 0x05b2, 0xfbb2),
  (22, 0xf9be, 0x53be), (23, 0xff7e, 0x997e), (24, 0xfd57, 0x9257), (25, 0x03f9, 0x5ef9),
  (26, 0x02dc, 0xd6dc), (27, 0x0260, 0x2260), (28, 0xf9fa, 0x47fa), (29, 0x019b, 0x229b),
  (30, 0xff33, 0x6833), (31, 0xf9dd, 0xc0dd)]

private meta def twoDig (k : Nat) : String :=
  if k < 10 then s!"0{k}" else s!"{k}"

private meta def parseBnStage? (u : Expr) : Nat × Expr :=
  let uc := u.cleanupAnnotations
  if uc.isAppOfArity ``vecStage8h 3 then
    match parseClosedNat37? (uc.getArg! 0), parseClosedNat37? (uc.getArg! 1) with
    | some 16, some 1 => (1, uc)
    | some 8, some 2  => (2, uc)
    | some 4, some 4  => (3, uc)
    | some 2, some 8  => (4, uc)
    | some 1, some 16 => (5, uc)
    | _, _ => (0, uc)
  else if uc.isAppOfArity ``vecBinomLayer7 1 then (1, uc)
  else (0, uc)

private meta def parseBnAt? (e : Expr) : Option (Nat × Expr × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``bnAt 2 then
    match parseClosedNat37? (ec.getArg! 1) with
    | some idx => if idx < 32 then
        let (stg, uE) := parseBnStage? (ec.getArg! 0)
        some (stg, uE, idx)
      else none
    | none => none
  else none

private meta def mkNatMod65536Refl (n : Nat) : Expr × Expr :=
  let mE := mkNatLit (n % 65536)
  (mE, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) mE)

private meta partial def normTrunc16Inner? (inner : Expr) : MetaM (Option (Expr × Expr)) := do
  let ic := inner.cleanupAnnotations
  if ic.isAppOfArity ``BitVec.zeroExtend 3 || ic.isAppOfArity ``BitVec.setWidth 3 then
    let (srcW, dstW?, sub) := (ic.getArg! 0, parseClosedNat37? (ic.getArg! 1), ic.getArg! 2)
    if dstW? == some 64 then
      if let some (lit16, hSub) ← normTrunc16Inner? sub then
        let step1 := mkApp2 (mkConst (if ic.isAppOfArity ``BitVec.zeroExtend 3 then ``trunc16_zext64 else ``trunc16_setW64)) srcW sub
        let t0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) inner
        let t1 := mkApp3 (mkConst ``BitVec.truncate) srcW (mkNatLit 16) sub
        return some (lit16, mkApp5 (mkConst ``bv16_trans) t0 t1 lit16 step1 hSub)
    else if dstW? == some 32 then
      if let some (lit16, hSub) ← normTrunc16Inner? sub then
        let step1 := mkApp2 (mkConst (if ic.isAppOfArity ``BitVec.zeroExtend 3 then ``trunc16_zext32 else ``trunc16_setW32)) srcW sub
        let t0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 32) (mkNatLit 16) inner
        let t1 := mkApp3 (mkConst ``BitVec.truncate) srcW (mkNatLit 16) sub
        return some (lit16, mkApp5 (mkConst ``bv16_trans) t0 t1 lit16 step1 hSub)
  if ic.isAppOfArity ``BitVec.ofNat 2 then
    match parseClosedNat37? (ic.getArg! 0), parseClosedNat37? (ic.getArg! 1) with
    | some 16, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv16_ofNat) (ic.getArg! 1) mE hm)
    | some 32, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv32_ofNat) (ic.getArg! 1) mE hm)
    | some 64, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv64_ofNat) (ic.getArg! 1) mE hm)
    | _, _ => return none
  if ic.isAppOfArity ``OfNat.ofNat 3 then
    let (ty, nE) := ((ic.getArg! 0).cleanupAnnotations, ic.getArg! 1)
    if ty.isAppOfArity ``BitVec 1 then
      match parseClosedNat37? (ty.getArg! 0), parseClosedNat37? nE with
      | some 16, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat16) nE mE hm)
      | some 32, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat32) nE mE hm)
      | some 64, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat64) nE mE hm)
      | _, _ => return none
  return none

private meta def normBv16Arg? (arg : Expr) : MetaM (Option (Expr × Expr)) := do
  let ac := arg.cleanupAnnotations
  if ac.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat37? (ac.getArg! 0) == some 16 then
    if let some n := parseClosedNat37? (ac.getArg! 1) then
      if n < 65536 && (ac.getArg! 1).cleanupAnnotations.rawNatLit?.isSome then return none
      let (mE, hm) := mkNatMod65536Refl n
      return some (mkBv16Lit n, mkApp3 (mkConst ``bv16_ofNat_mod) (ac.getArg! 1) mE hm)
  if ac.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := parseClosedNat37? (ac.getArg! 1) then
      let (mE, hm) := mkNatMod65536Refl n
      return some (mkBv16Lit n, mkApp3 (mkConst ``bv16_ofNat_canon) (ac.getArg! 1) mE hm)
  if (ac.isAppOfArity ``BitVec.truncate 3 || ac.isAppOfArity ``BitVec.setWidth 3) &&
     parseClosedNat37? (ac.getArg! 1) == some 16 then
    return (← normTrunc16Inner? (ac.getArg! 2))
  return none

private meta partial def foldVecTop (dCache : IO.Ref (ExprMap Expr)) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let mkDec (p : Expr) : MetaM Expr := do
    if let some h := (← dCache.get)[p]? then return h
    let some h ← mkCheckedDecideProof? p | throwError "r18h: decide failed on {p}"
    dCache.modify (·.insert p h); return h
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``dup8x16 1 then
    if let some (lit16, hArg) ← normBv16Arg? (ec.getArg! 0) then
      return some (mkApp (mkConst ``dup8x16) lit16, ← mkCongrArg (mkConst ``dup8x16) hArg)
  if ec.isAppOfArity ``simdSub8h 2 then
    let (lhs, rhs) := ((ec.getArg! 0).cleanupAnnotations, (ec.getArg! 1).cleanupAnnotations)
    if lhs.isAppOfArity ``simdSshr8h 2 && rhs.isAppOfArity ``simdSshr8h 2 &&
       parseClosedNat37? (lhs.getArg! 1) == some 1 && parseClosedNat37? (rhs.getArg! 1) == some 1 then
      let (sq1, sq2) := ((lhs.getArg! 0).cleanupAnnotations, (rhs.getArg! 0).cleanupAnnotations)
      if sq1.isAppOfArity ``simdSqdmulh8h 2 && sq2.isAppOfArity ``simdSqdmulh8h 2 then
        let mulE := (sq2.getArg! 0).cleanupAnnotations
        if mulE.isAppOfArity ``simdMul8h 2 && sq1.getArg! 0 == mulE.getArg! 0 &&
           parseDup16Lit? (sq2.getArg! 1) == some 0x0d01 then
          if let (some zVal, some cVal) := (parseDup16Lit? (sq1.getArg! 1), parseDup16Lit? (mulE.getArg! 1)) then
            for (k, tz, tc) in montTable do
              if zVal == tz && cVal == tc then
                let nm := if k == 1 then ``mont_01 else fsPureConst s!"mont_{twoDig k}"
                let prf := mkApp (mkConst nm) (sq1.getArg! 0)
                return some ((← inferType prf).appArg!, prf)
  if ec.isAppOfArity ``simdAdd8h 2 || ec.isAppOfArity ``simdSub8h 2 then
    let isAdd := ec.isAppOfArity ``simdAdd8h 2
    let (a0, b0) := (ec.getArg! 0, ec.getArg! 1)
    let (a, b, hComm?) ←
      if isAdd && b0.cleanupAnnotations.isAppOfArity ``bnAt 2 then
        let aC := a0.cleanupAnnotations
        if aC.isAppOfArity ``simdMul8h 2 && parseDup16Lit? (aC.getArg! 1) == some 0xf9c0 then
          Pure.pure (b0, a0, some (mkApp2 (mkConst ``add_mulF9c0_comm) (aC.getArg! 0) b0))
        else if aC.isAppOfArity ``simdMontMul8h 2 then
          Pure.pure (b0, a0, some (mkApp3 (mkConst ``add_montMul_comm) (aC.getArg! 0) (aC.getArg! 1) b0))
        else Pure.pure (a0, b0, none)
      else Pure.pure (a0, b0, none)
    let bC := b.cleanupAnnotations
    if let some (stgA, uA, i) := parseBnAt? a then
      if stgA == 0 && bC.isAppOfArity ``simdMul8h 2 && parseDup16Lit? (bC.getArg! 1) == some 0xf9c0 then
        if let some (0, uB, j) := parseBnAt? (bC.getArg! 0) then
          if uA == uB && i < 16 && j == i + 16 then
            let hi ← mkDec (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit 16])
            let hj ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit j))
              (← mkEq (mkNatLit j) (← mkAppM ``HAdd.hAdd #[mkNatLit i, mkNatLit 16]))
            let lem := if isAdd then ``fold_l7_add else ``fold_l7_sub
            let prf0 := mkAppN (mkConst lem) #[uA, mkNatLit i, mkNatLit j, hi, hj]
            let rhsE := (← inferType prf0).appArg!
            let prf ← match hComm? with | some hc => mkEqTrans hc prf0 | none => Pure.pure prf0
            return some (rhsE, prf)
      if stgA == 0 && bC.isAppOfArity ``simdMontMul8h 2 then
        if let (some (0, uB, j), some zVal) := (parseBnAt? (bC.getArg! 0), parseDup16Lit? (bC.getArg! 1)) then
          if uA == uB && i < 16 && j == i + 16 && zVal == 0xfd0a then
            let hi ← mkDec (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit 16])
            let hj ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit j))
              (← mkEq (mkNatLit j) (← mkAppM ``HAdd.hAdd #[mkNatLit i, mkNatLit 16]))
            let lem := if isAdd then ``fold_8h16_add else ``fold_8h16_sub
            let prf0 := mkAppN (mkConst lem) #[uA, mkNatLit i, mkNatLit j, hi, hj]
            let rhsE := (← inferType prf0).appArg!
            let prf ← match hComm? with | some hc => mkEqTrans hc prf0 | none => Pure.pure prf0
            return some (rhsE, prf)
      if 1 ≤ stgA && stgA ≤ 4 && bC.isAppOfArity ``simdMontMul8h 2 then
        if let (some (stgB, uB, j), some zVal) := (parseBnAt? (bC.getArg! 0), parseDup16Lit? (bC.getArg! 1)) then
          if stgA == stgB && uA == uB then
            let (vCnt, kInit, hvConst) :=
              match stgA with
              | 1 => (8, 2, ``hv8) | 2 => (4, 4, ``hv4) | 3 => (2, 8, ``hv2) | _ => (1, 16, ``hv1)
            let k := kInit + i / (2 * vCnt)
            if j == i + vCnt && j < 32 && i % (2 * vCnt) < vCnt then
              let mut zMatch := false
              for (tk, tz, _) in montTable do if tk == k && tz == zVal then zMatch := true
              if zMatch then
                let hj ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit j))
                  (← mkEq (mkNatLit j) (← mkAppM ``HAdd.hAdd #[mkNatLit i, mkNatLit vCnt]))
                let hj32 ← mkDec (← mkAppM ``LT.lt #[mkNatLit j, mkNatLit 32])
                let hrem ← mkDec (← mkAppM ``LT.lt #[← mkAppM ``HMod.hMod #[mkNatLit i, ← mkAppM ``HMul.hMul #[mkNatLit 2, mkNatLit vCnt]], mkNatLit vCnt])
                let hk ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit k))
                  (← mkEq (mkNatLit k) (← mkAppM ``HAdd.hAdd #[mkNatLit kInit, ← mkAppM ``HDiv.hDiv #[mkNatLit i, ← mkAppM ``HMul.hMul #[mkNatLit 2, mkNatLit vCnt]]]))
                let hz := mkConst (fsPureConst s!"zeta_{twoDig k}")
                let lem := if isAdd then ``fold_8h_add else ``fold_8h_sub
                let prf0 := mkAppN (mkConst lem)
                  #[uA, mkNatLit vCnt, mkNatLit kInit, mkNatLit i, mkNatLit j, mkNatLit k, mkBv16Lit zVal,
                    mkConst hvConst, hj, hj32, hrem, hk, hz]
                let rhsE := (← inferType prf0).appArg!
                let prf ← match hComm? with | some hc => mkEqTrans hc prf0 | none => Pure.pure prf0
                return some (rhsE, prf)
  return none

private meta partial def foldVecExpr (dCache : IO.Ref (ExprMap Expr)) (e : Expr) :
    FoldM (Expr × Option Expr) := do
  if let some res := (← get).get? e then return res
  let ec := e.cleanupAnnotations
  let (eMid, hMid?) ←
    if ec.isAppOfArity ``simdAdd8h 2 || ec.isAppOfArity ``simdSub8h 2 ||
       ec.isAppOfArity ``simdMul8h 2 || ec.isAppOfArity ``simdSqdmulh8h 2 ||
       ec.isAppOfArity ``simdMontMul8h 2 then
      let fn := ec.getAppFn; let a := ec.getArg! 0; let b := ec.getArg! 1
      let (a', ha?) ← foldVecExpr dCache a; let (b', hb?) ← foldVecExpr dCache b
      match ha?, hb? with
      | none, none => Pure.pure (e, none)
      | some ha, none => Pure.pure (mkApp2 fn a' b, some (mkAppN (mkConst ``bv128_op2_l) #[fn, a, a', b, ha]))
      | none, some hb => Pure.pure (mkApp2 fn a b', some (mkAppN (mkConst ``bv128_op2_r) #[fn, a, b, b', hb]))
      | some ha, some hb => Pure.pure (mkApp2 fn a' b', some (mkAppN (mkConst ``bv128_op2_lr) #[fn, a, a', b, b', ha, hb]))
    else if ec.isAppOfArity ``simdSshr8h 2 then
      let (a, k) := (ec.getArg! 0, ec.getArg! 1)
      let (v', hv?) ← foldVecExpr dCache a
      match hv? with
      | none => Pure.pure (e, none)
      | some hv => Pure.pure (mkApp2 (mkConst ``simdSshr8h) v' k, some (mkAppN (mkConst ``sshr_congr) #[a, v', k, hv]))
    else Pure.pure (e, none)
  let topRes? ← liftM (foldVecTop dCache eMid)
  let final ← match hMid?, topRes? with
    | none, none => Pure.pure (e, none)
    | some h1, none => Pure.pure (eMid, some h1)
    | none, some (eTop, h2) =>
      if let some (eTop2, h3) ← liftM (foldVecTop dCache eTop) then
        Pure.pure (eTop2, some (mkAppN (mkConst ``bv128_trans) #[e, eTop, eTop2, h2, h3]))
      else Pure.pure (eTop, some h2)
    | some h1, some (eTop, h2) =>
      let h12 := mkAppN (mkConst ``bv128_trans) #[e, eMid, eTop, h1, h2]
      if let some (eTop2, h3) ← liftM (foldVecTop dCache eTop) then
        Pure.pure (eTop2, some (mkAppN (mkConst ``bv128_trans) #[e, eTop, eTop2, h12, h3]))
      else Pure.pure (eTop, some h12)
  modify (·.insert e final)
  return final

private meta partial def foldSepPre (dCache : IO.Ref (ExprMap Expr)) (e : Expr) :
    FoldM (Expr × Option Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let (l', hl?) ← foldSepPre dCache l; let (r', hr?) ← foldSepPre dCache r
    let fn := mkConst ``AtomSep.sepConj
    match hl?, hr? with
    | none, none => return (e, none)
    | some hl, none => return (mkApp2 fn l' r, some (mkAppN (mkConst ``sep_congr_l) #[l, l', r, hl]))
    | none, some hr => return (mkApp2 fn l r', some (mkAppN (mkConst ``sep_congr_r) #[l, r, r', hr]))
    | some hl, some hr => return (mkApp2 fn l' r', some (mkAppN (mkConst ``sep_congr_lr) #[l, l', r, r', hl, hr]))
  if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let (addr, dq, bs) := (ec.getArg! 0, ec.getArg! 1, (ec.getArg! 2).cleanupAnnotations)
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      let v := bs.getArg! 0; let (v', hv?) ← foldVecExpr dCache v
      if let some hv := hv? then
        return (mkApp3 (mkConst ``AtomSep.ptsTo) addr dq (mkApp (mkConst ``Arm64.leBytes128) v'),
          some (mkAppN (mkConst ``ptsTo128_congr) #[addr, dq, v, v', hv]))
    return (e, none)
  if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rb := (ec.getArg! 0).cleanupAnnotations
    if rb.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let rbArgs := rb.getAppArgs; let simd := rbArgs[34]!.cleanupAnnotations
      if simd.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
        let sArgs := simd.getAppArgs
        let mut curOrig := mkConst ``AtomSep.SimdRegs.mk
        let mut curNew := mkConst ``AtomSep.SimdRegs.mk
        let mut hSimd? : Option Expr := none
        for k in [:32] do
          let vk := sArgs[k]!; let (vk', hvk?) ← foldVecExpr dCache vk
          hSimd? ← match hSimd?, hvk? with
            | none, none => Pure.pure none
            | some hf, none => Pure.pure (some (← liftM (mkCongrFun hf vk)))
            | none, some hx => Pure.pure (some (← liftM (mkCongrArg curOrig hx)))
            | some hf, some hx => Pure.pure (some (← liftM (mkCongr hf hx)))
          curOrig := mkApp curOrig vk; curNew := mkApp curNew vk'
        if let some hSimd := hSimd? then
          let mkHead := mkAppN (mkConst ``AtomSep.MachineRegs.mk) (rbArgs.extract 0 34)
          let hRb ← liftM (mkCongrArg mkHead hSimd)
          let hRo ← liftM (mkCongrArg (mkConst ``AtomSep.regsOwn) hRb)
          return (mkApp (mkConst ``AtomSep.regsOwn) (mkApp mkHead curNew), some hRo)
    return (e, none)
  return (e, none)

meta def foldGoalBinomNtt (dCache : IO.Ref (ExprMap Expr)) (mvarId : MVarId) : MetaM MVarId :=
  mvarId.withContext do
    let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do return mvarId
    let (onExit, pc, pre, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
    let ((pre', hEq?), _) ← (foldSepPre dCache pre).run {}
    let some hEq := hEq? | return mvarId
    let hImp := mkApp3 (mkConst ``AtomSep.Entails.of_eq) pre pre' hEq
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
    mvarId.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hImp, mNext])
    return mNext.mvarId!

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
