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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNttStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNttStep
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Unrolled Stages 3–7 NEON `InvNTT` for `ReencU` (`[0x9f28 .. 0xb4e4]`) (`Decaps768ReencUInvNtt37`)

Provides the `O(1)` congruence-combinator `MetaM` `InvNTT` DAG folder (`u_invntt37_steps`), steps
the `1,391`-instruction straight-line NEON `InvNTT` Stages 3–7 + final Barrett block
`[0x9f28 .. 0xb4e4]` across 8 relocation-free sub-atoms, and proves the post-`InvNTT` normalization
lemmas (`invNttNormOut16`, `postInvNtt_vec_eq`, `invNttNormOut16_spec`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37

open Lean Meta Elab Tactic
open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs Reaches SepProp emp ptsTo ptsToUninit regsOwn)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon.SymExecImpl (
  parseAtomPc? evalClosedBitVecNat? normGoalRegsInPlace
  withStepperRecDepth withDeepSliceMode fmtHexOff)
open Carbon.BlockChunkImpl (isGoalAtAtomStopOff)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyAdd polyInvNtt vecDotNtt
  neonBarrettReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 ext_lane16 lane16_dup8x16 PolyVec128 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h lane16_simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  simdMontMul8h lane16_simdMontMul8h neonBarrettReducePoly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 polyAdd16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h simdBarrett8h_eq_mla lane16_simdBarrett8h
  vecDotNtt_canonical neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (getD_ofFn_256)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len Decaps768LoadedCtx
  reaches_with_subCtx poly16ToBytes vec32ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (neonInvNttStage16_size)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (ctx_decapsNeon)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (uninitSlots16 ptsToUninit_eq_uninitSlots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 st1 st2 st3 st4 st5 stOut polyVec128_eq_st0 fold_stOut stOut_eq_inv_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNttStep (
  simdAdd8h_comm simdTwistedMont_1441 bind_regs2 runInvNttChunkCut)

/-! ## 1. `O(1)` Congruence Combinators & Memoized `InvNTT` DAG Folder -/

private theorem sep_congr_l {a a' : SepProp} (b : SepProp) (h : a = a') : (a ∗ b) = (a' ∗ b) :=
  congrArg (· ∗ b) h
private theorem sep_congr_r (a : SepProp) {b b' : SepProp} (h : b = b') : (a ∗ b) = (a ∗ b') :=
  congrArg (a ∗ ·) h
private theorem sep_congr_lr {a a' b b' : SepProp} (h1 : a = a') (h2 : b = b') : (a ∗ b) = (a' ∗ b') :=
  h1 ▸ h2 ▸ rfl
private theorem ptsTo128_congr (addr : BitVec 64) (dq : Dfrac) {v v' : BitVec 128} (h : v = v') :
    ptsTo addr dq (leBytes128 v) = ptsTo addr dq (leBytes128 v') :=
  congrArg (fun x => ptsTo addr dq (leBytes128 x)) h
private theorem bv128_trans {a b c : BitVec 128} (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2
private theorem bv128_op1 (op : BitVec 128 → BitVec 128) {a a' : BitVec 128} (h : a = a') :
    op a = op a' := congrArg op h
private theorem bv128_op2_l (op : BitVec 128 → BitVec 128 → BitVec 128)
    {a a' : BitVec 128} (b : BitVec 128) (h : a = a') : op a b = op a' b := congrArg (op · b) h
private theorem bv128_op2_r (op : BitVec 128 → BitVec 128 → BitVec 128)
    (a : BitVec 128) {b b' : BitVec 128} (h : b = b') : op a b = op a b' := congrArg (op a) h
private theorem bv128_op2_lr (op : BitVec 128 → BitVec 128 → BitVec 128)
    {a a' b b' : BitVec 128} (h1 : a = a') (h2 : b = b') : op a b = op a' b' := h1 ▸ h2 ▸ rfl
private theorem sshr_congr {a a' : BitVec 128} (k : Nat) (h : a = a') :
    simdSshr8h a k = simdSshr8h a' k := congrArg (simdSshr8h · k) h
private theorem bv16_trans {a b c : BitVec 16} (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2
private theorem trunc16_zext {w v : Nat} (hw : 16 ≤ w) (c : BitVec v) :
    BitVec.truncate 16 (BitVec.zeroExtend w c) = BitVec.truncate 16 c := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)
private theorem trunc16_zext64 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 c) = BitVec.truncate 16 c := trunc16_zext (by decide) c
private theorem trunc16_zext32 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 c) = BitVec.truncate 16 c := trunc16_zext (by decide) c
private theorem trunc16_setW64 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.setWidth 64 c) = BitVec.truncate 16 c := trunc16_zext64 c
private theorem trunc16_setW32 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.setWidth 32 c) = BitVec.truncate 16 c := trunc16_zext32 c
private theorem trunc16_bv_ofNat {v : Nat} (hv : 16 ≤ v) (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat v n) = BitVec.ofNat 16 m := by
  subst hm; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hv)]
  change n % 65536 = (n % 65536) % 65536
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm
private theorem trunc16_bv16_ofNat (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat 16 n) = BitVec.ofNat 16 m := trunc16_bv_ofNat (by decide) n m hm
private theorem trunc16_ofNat16 (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (OfNat.ofNat n : BitVec 16) = BitVec.ofNat 16 m := trunc16_bv16_ofNat n m hm
private theorem trunc16_bv32_ofNat (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat 32 n) = BitVec.ofNat 16 m := trunc16_bv_ofNat (by decide) n m hm
private theorem trunc16_ofNat32 (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (OfNat.ofNat n : BitVec 32) = BitVec.ofNat 16 m := trunc16_bv32_ofNat n m hm
private theorem trunc16_bv64_ofNat (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 m := trunc16_bv_ofNat (by decide) n m hm
private theorem trunc16_ofNat64 (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (OfNat.ofNat n : BitVec 64) = BitVec.ofNat 16 m := trunc16_bv64_ofNat n m hm
private theorem bv16_ofNat_mod (n m : Nat) (hm : m = n % 65536) :
    BitVec.ofNat 16 n = BitVec.ofNat 16 m := by
  subst hm; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  change n % 65536 = (n % 65536) % 65536
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm
private theorem bv16_ofNat_canon (n m : Nat) (hm : m = n % 65536) :
    (OfNat.ofNat n : BitVec 16) = BitVec.ofNat 16 m := bv16_ofNat_mod n m hm
private theorem dup128_1024 :
    BitVec.ofNat 128 0x04000400040004000400040004000400 = dup8x16 (BitVec.ofNat 16 1024) := rfl
private theorem dup128_1024_ofNat :
    (0x04000400040004000400040004000400#128) = dup8x16 (BitVec.ofNat 16 1024) := rfl

private meta abbrev FoldMemo := Std.HashMap Expr (Expr × Option Expr)
private meta abbrev FoldM := StateRefT FoldMemo MetaM
private meta def pureConst (s : String) : Name :=
  Name.mkStr6 "LibsignalBinary" "Proofs" "Crypto" "MlKem" "Encaps2InvNttPure" s

private meta def parseClosedNat? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if let some n := ec.rawNatLit? then some n
  else if ec.isAppOfArity ``OfNat.ofNat 3 then (ec.getArg! 1).cleanupAnnotations.rawNatLit?
  else none

private meta def mkBv16Lit (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit (n % 65536))

private meta def parseBv16Lit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if parseClosedNat? (ec.getArg! 0) == some 16 then (parseClosedNat? (ec.getArg! 1)).map (· % 65536)
    else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then (ec.getArg! 1).cleanupAnnotations.rawNatLit?.map (· % 65536)
  else none

private meta def parseDup16Lit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``dup8x16 1 then parseBv16Lit? (ec.getArg! 0) else none

private meta def parseZetaDup? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``dup8x16 1 then
    let ac := (ec.getArg! 0).cleanupAnnotations
    if ac.isAppOfArity ``zetaTableAt 1 then parseClosedNat? (ac.getArg! 0) else none
  else none

private meta def parseStVec? (e : Expr) : Option (Nat × Expr × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.getAppNumArgs != 2 then none
  else
    let fn := ec.getAppFn
    let g? :=
      if fn.isConstOf ``st0 then some 0 else if fn.isConstOf ``st1 then some 1
      else if fn.isConstOf ``st2 then some 2 else if fn.isConstOf ``st3 then some 3
      else if fn.isConstOf ``st4 then some 4 else if fn.isConstOf ``st5 then some 5 else none
    match g?, parseClosedNat? (ec.getArg! 1) with
    | some g, some idx => if idx < 32 then some (g, ec.getArg! 0, idx) else none
    | _, _ => none

private meta def montZetaTable : Array (Nat × Nat × Nat) := #[
  (31, 63965, 49373), (30, 65331, 26675), (29, 411, 8859),  (28, 63994, 18426),
  (27, 608, 8800),    (26, 732, 55004),   (25, 1017, 24313),(24, 64855, 37463),
  (23, 65406, 39294), (22, 63934, 21438), (21, 1458, 64434),(20, 64707, 5571),
  (19, 383, 36479),   (18, 264, 39176),   (17, 64211, 17363),(16, 573, 59709),
  (15, 1468, 31164),  (14, 64062, 54334), (13, 64334, 1358),(12, 962, 10690),
  (11, 182, 49846),   (10, 1577, 61737),  (9, 622, 27758),  (8, 65365, 44629),
  (7, 202, 48842),    (6, 287, 28191),    (5, 1422, 53134), (4, 1493, 13525),
  (3, 64019, 787),    (2, 65177, 14745),  (1, 64778, 31498)]

private meta def mkNatMod65536Refl (n : Nat) : Expr × Expr :=
  let mE := mkNatLit (n % 65536)
  (mE, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) mE)

private meta partial def normTrunc16Inner? (inner : Expr) : MetaM (Option (Expr × Expr)) := do
  let ic := inner.cleanupAnnotations
  if ic.isAppOfArity ``BitVec.zeroExtend 3 || ic.isAppOfArity ``BitVec.setWidth 3 then
    let (srcW, dstW?, sub) := (ic.getArg! 0, parseClosedNat? (ic.getArg! 1), ic.getArg! 2)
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
    match parseClosedNat? (ic.getArg! 0), parseClosedNat? (ic.getArg! 1) with
    | some 16, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv16_ofNat) (ic.getArg! 1) mE hm)
    | some 32, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv32_ofNat) (ic.getArg! 1) mE hm)
    | some 64, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv64_ofNat) (ic.getArg! 1) mE hm)
    | _, _ => return none
  if ic.isAppOfArity ``OfNat.ofNat 3 then
    let (ty, nE) := ((ic.getArg! 0).cleanupAnnotations, ic.getArg! 1)
    if ty.isAppOfArity ``BitVec 1 then
      match parseClosedNat? (ty.getArg! 0), parseClosedNat? nE with
      | some 16, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat16) nE mE hm)
      | some 32, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat32) nE mE hm)
      | some 64, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat64) nE mE hm)
      | _, _ => return none
  return none

private meta def normBv16Arg? (arg : Expr) : MetaM (Option (Expr × Expr)) := do
  let ac := arg.cleanupAnnotations
  if ac.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat? (ac.getArg! 0) == some 16 then
    if let some n := parseClosedNat? (ac.getArg! 1) then
      if n < 65536 && (ac.getArg! 1).cleanupAnnotations.rawNatLit?.isSome then return none
      let (mE, hm) := mkNatMod65536Refl n
      return some (mkBv16Lit n, mkApp3 (mkConst ``bv16_ofNat_mod) (ac.getArg! 1) mE hm)
  if ac.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := parseClosedNat? (ac.getArg! 1) then
      let (mE, hm) := mkNatMod65536Refl n
      return some (mkBv16Lit n, mkApp3 (mkConst ``bv16_ofNat_canon) (ac.getArg! 1) mE hm)
  if (ac.isAppOfArity ``BitVec.truncate 3 || ac.isAppOfArity ``BitVec.setWidth 3) &&
     parseClosedNat? (ac.getArg! 1) == some 16 then
    return (← normTrunc16Inner? (ac.getArg! 2))
  return none

private meta partial def foldVecTop (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if !ec.hasFVar && !ec.hasMVar && (ec.isAppOfArity ``BitVec.ofNat 2 || ec.isAppOfArity ``OfNat.ofNat 3) then
    if ec.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat? (ec.getArg! 0) == some 128 &&
       parseClosedNat? (ec.getArg! 1) == some 0x04000400040004000400040004000400 then
      return some (mkApp (mkConst ``dup8x16) (mkBv16Lit 1024), mkConst ``dup128_1024)
    if ec.isAppOfArity ``OfNat.ofNat 3 &&
       parseClosedNat? (ec.getArg! 1) == some 0x04000400040004000400040004000400 then
      return some (mkApp (mkConst ``dup8x16) (mkBv16Lit 1024), mkConst ``dup128_1024_ofNat)
    if let some bv128 ← evalClosedBitVecNat? 128 ec then
      let lane0 := bv128.toNat % 65536
      if bv128.toNat == lane0 * 0x00010001000100010001000100010001 then
        let dupE := mkApp (mkConst ``dup8x16) (mkBv16Lit lane0)
        return some (dupE, ← mkExpectedTypeHint (← mkEqRefl dupE) (← mkEq e dupE))
  if ec.isAppOfArity ``dup8x16 1 then
    let arg := ec.getArg! 0
    if (parseZetaDup? ec).isNone then
      if let some (lit16, hArg) ← normBv16Arg? arg then
        return some (mkApp (mkConst ``dup8x16) lit16, ← mkCongrArg (mkConst ``dup8x16) hArg)
  if ec.isAppOfArity ``simdSub8h 2 then
    let (lhs, rhs) := ((ec.getArg! 0).cleanupAnnotations, (ec.getArg! 1).cleanupAnnotations)
    if lhs.isAppOfArity ``simdSshr8h 2 && rhs.isAppOfArity ``simdSshr8h 2 &&
       parseClosedNat? (lhs.getArg! 1) == some 1 && parseClosedNat? (rhs.getArg! 1) == some 1 then
      let (sq1, sq2) := ((lhs.getArg! 0).cleanupAnnotations, (rhs.getArg! 0).cleanupAnnotations)
      if sq1.isAppOfArity ``simdSqdmulh8h 2 && sq2.isAppOfArity ``simdSqdmulh8h 2 then
        let mulE := (sq2.getArg! 0).cleanupAnnotations
        if mulE.isAppOfArity ``simdMul8h 2 then
          let d1 := sq1.getArg! 0; let d2 := mulE.getArg! 0
          if d1 == d2 && parseDup16Lit? (sq2.getArg! 1) == some 3329 then
            if let (some zVal, some klVal) := (parseDup16Lit? (sq1.getArg! 1), parseDup16Lit? (mulE.getArg! 1)) then
              if zVal == 1441 && klVal == 55457 then
                let prf := mkApp (mkConst ``simdTwistedMont_1441) d1
                return some ((← inferType prf).appArg!, prf)
              for (k, tz, tkl) in montZetaTable do
                if zVal == tz && klVal == tkl then
                  let prf := mkApp (mkConst (pureConst s!"mont_k{k}")) d1
                  return some ((← inferType prf).appArg!, prf)
  if ec.isAppOfArity ``simdMla8h 3 then
    let (v, sh, c3) := (ec.getArg! 0, (ec.getArg! 1).cleanupAnnotations, ec.getArg! 2)
    if parseDup16Lit? c3 == some 0xf2ff && sh.isAppOfArity ``simdSshr8h 2 &&
       parseClosedNat? (sh.getArg! 1) == some 11 then
      let addE := (sh.getArg! 0).cleanupAnnotations
      if addE.isAppOfArity ``simdAdd8h 2 then
        let (a0, a1) := ((addE.getArg! 0).cleanupAnnotations, (addE.getArg! 1).cleanupAnnotations)
        if parseDup16Lit? a1 == some 1024 && a0.isAppOfArity ``simdSqdmulh8h 2 &&
           a0.getArg! 0 == v && parseDup16Lit? (a0.getArg! 1) == some 20159 then
          let bE := mkApp (mkConst ``simdBarrett8h) v
          let hB := mkApp (mkConst ``simdBarrett8h_eq_mla) v
          if let some (finE, hFin) ← foldVecTop bE then return some (finE, ← mkEqTrans hB hFin)
          return some (bE, hB)
        if parseDup16Lit? a0 == some 1024 && a1.isAppOfArity ``simdSqdmulh8h 2 &&
           a1.getArg! 0 == v && parseDup16Lit? (a1.getArg! 1) == some 20159 then
          let hComm := mkApp2 (mkConst ``simdAdd8h_comm) (addE.getArg! 0) (addE.getArg! 1)
          let hSh ← mkCongrFun (← mkCongrArg (mkConst ``simdSshr8h) hComm) (sh.getArg! 1)
          let hMla ← mkCongrFun (← mkCongrArg (mkApp (mkConst ``simdMla8h) v) hSh) c3
          let bE := mkApp (mkConst ``simdBarrett8h) v
          let hB ← mkEqTrans hMla (mkApp (mkConst ``simdBarrett8h_eq_mla) v)
          if let some (finE, hFin) ← foldVecTop bE then return some (finE, ← mkEqTrans hB hFin)
          return some (bE, hB)
  if ec.isAppOfArity ``simdAdd8h 2 then
    if let (some (0, p1, ia), some (0, p2, ib)) := (parseStVec? (ec.getArg! 0), parseStVec? (ec.getArg! 1)) then
      if p1 == p2 then
        if ia % 2 == 0 && ib == ia + 1 then
          let prf := mkApp (mkConst (pureConst s!"st1_{ia}")) p1
          return some ((← inferType prf).appArg!, prf)
        if ib % 2 == 0 && ia == ib + 1 then
          let hComm := mkApp2 (mkConst ``simdAdd8h_comm) (ec.getArg! 0) (ec.getArg! 1)
          let prf := mkApp (mkConst (pureConst s!"st1_{ib}")) p1
          return some ((← inferType prf).appArg!, ← mkEqTrans hComm prf)
  if ec.isAppOfArity ``simdBarrett8h 1 then
    let inner := (ec.getArg! 0).cleanupAnnotations
    if let some (5, p, idx) := parseStVec? inner then
      let prf := mkApp2 (mkConst ``fold_stOut) p (mkNatLit idx)
      return some ((← inferType prf).appArg!, prf)
    if inner.isAppOfArity ``simdAdd8h 2 then
      if let (some (g1, p1, ia), some (g2, p2, ib)) :=
          (parseStVec? (inner.getArg! 0), parseStVec? (inner.getArg! 1)) then
        if g1 == g2 && 1 ≤ g1 && g1 ≤ 4 && p1 == p2 then
          let step := 1 <<< g1
          if ib % (2 * step) < step && ia == ib + step then
            let prf := mkApp (mkConst (pureConst s!"st{g1 + 1}_{ib}_c")) p1
            return some ((← inferType prf).appArg!, prf)
          if ia % (2 * step) < step && ib == ia + step then
            let hComm ← mkCongrArg (mkConst ``simdBarrett8h)
              (mkApp2 (mkConst ``simdAdd8h_comm) (inner.getArg! 0) (inner.getArg! 1))
            let prf := mkApp (mkConst (pureConst s!"st{g1 + 1}_{ia}_c")) p1
            return some ((← inferType prf).appArg!, ← mkEqTrans hComm prf)
  if ec.isAppOfArity ``simdMontMul8h 2 then
    let subE := (ec.getArg! 0).cleanupAnnotations
    if subE.isAppOfArity ``simdSub8h 2 then
      if let (some (g1, p1, j), some (g2, p2, i), some k) :=
          (parseStVec? (subE.getArg! 0), parseStVec? (subE.getArg! 1), parseZetaDup? (ec.getArg! 1)) then
        if g1 == g2 && g1 ≤ 4 && p1 == p2 then
          let step := 1 <<< g1; let kInit := (32 / step) - 1
          if i % (2 * step) < step && j == i + step && k == kInit - (i / (2 * step)) then
            let prf := mkApp (mkConst (pureConst s!"st{g1 + 1}_{j}")) p1
            return some ((← inferType prf).appArg!, prf)
  return none

private meta partial def foldVecExpr (e : Expr) : FoldM (Expr × Option Expr) := do
  if let some res := (← get).get? e then return res
  let ec := e.cleanupAnnotations
  let (eMid, hMid?) ←
    if ec.isAppOfArity ``simdAdd8h 2 || ec.isAppOfArity ``simdSub8h 2 ||
       ec.isAppOfArity ``simdMul8h 2 || ec.isAppOfArity ``simdSqdmulh8h 2 ||
       ec.isAppOfArity ``simdMontMul8h 2 then
      let fn := ec.getAppFn; let a := ec.getArg! 0; let b := ec.getArg! 1
      let (a', ha?) ← foldVecExpr a; let (b', hb?) ← foldVecExpr b
      match ha?, hb? with
      | none, none => Pure.pure (e, none)
      | some ha, none => Pure.pure (mkApp2 fn a' b, some (mkAppN (mkConst ``bv128_op2_l) #[fn, a, a', b, ha]))
      | none, some hb => Pure.pure (mkApp2 fn a b', some (mkAppN (mkConst ``bv128_op2_r) #[fn, a, b, b', hb]))
      | some ha, some hb => Pure.pure (mkApp2 fn a' b', some (mkAppN (mkConst ``bv128_op2_lr) #[fn, a, a', b, b', ha, hb]))
    else if ec.isAppOfArity ``simdMla8h 3 then
      let (fn, a0, a1, a2) := (ec.getAppFn, ec.getArg! 0, ec.getArg! 1, ec.getArg! 2)
      let foldStep (f f' : Expr) (hf? : Option Expr) (x : Expr) : FoldM (Expr × Option Expr) := do
        let (x', hx?) ← foldVecExpr x
        match hf?, hx? with
        | none, none => return (mkApp f x, none)
        | some hf, none => return (mkApp f' x, some (← liftM (mkCongrFun hf x)))
        | none, some hx => return (mkApp f x', some (← liftM (mkCongrArg f hx)))
        | some hf, some hx => return (mkApp f' x', some (← liftM (mkCongr hf hx)))
      let (f1, hf1?) ← foldStep fn fn none a0
      let (f2, hf2?) ← foldStep (mkApp fn a0) f1 hf1? a1
      foldStep (mkApp2 fn a0 a1) f2 hf2? a2
    else if ec.isAppOfArity ``simdSshr8h 2 then
      let (a, k) := (ec.getArg! 0, ec.getArg! 1)
      let (v', hv?) ← foldVecExpr a
      match hv? with
      | none => Pure.pure (e, none)
      | some hv => Pure.pure (mkApp2 (mkConst ``simdSshr8h) v' k, some (mkAppN (mkConst ``sshr_congr) #[a, v', k, hv]))
    else if ec.isAppOfArity ``simdBarrett8h 1 then
      let a := ec.getArg! 0; let (v', hv?) ← foldVecExpr a
      match hv? with
      | none => Pure.pure (e, none)
      | some hv => Pure.pure (mkApp (mkConst ``simdBarrett8h) v', some (mkAppN (mkConst ``bv128_op1) #[mkConst ``simdBarrett8h, a, v', hv]))
    else Pure.pure (e, none)
  let topRes? ← liftM (foldVecTop eMid)
  let final ← match hMid?, topRes? with
    | none, none => Pure.pure (e, none)
    | some h1, none => Pure.pure (eMid, some h1)
    | none, some (eTop, h2) =>
      if let some (eTop2, h3) ← liftM (foldVecTop eTop) then
        Pure.pure (eTop2, some (mkAppN (mkConst ``bv128_trans) #[e, eTop, eTop2, h2, h3]))
      else Pure.pure (eTop, some h2)
    | some h1, some (eTop, h2) =>
      let h12 := mkAppN (mkConst ``bv128_trans) #[e, eMid, eTop, h1, h2]
      if let some (eTop2, h3) ← liftM (foldVecTop eTop) then
        Pure.pure (eTop2, some (mkAppN (mkConst ``bv128_trans) #[e, eTop, eTop2, h12, h3]))
      else Pure.pure (eTop, some h12)
  modify (·.insert e final)
  return final

private meta partial def foldSepPre (e : Expr) : FoldM (Expr × Option Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let (l', hl?) ← foldSepPre l; let (r', hr?) ← foldSepPre r
    let fn := mkConst ``Carbon.sepConj
    match hl?, hr? with
    | none, none => return (e, none)
    | some hl, none => return (mkApp2 fn l' r, some (mkAppN (mkConst ``sep_congr_l) #[l, l', r, hl]))
    | none, some hr => return (mkApp2 fn l r', some (mkAppN (mkConst ``sep_congr_r) #[l, r, r', hr]))
    | some hl, some hr => return (mkApp2 fn l' r', some (mkAppN (mkConst ``sep_congr_lr) #[l, l', r, r', hl, hr]))
  if ec.isAppOfArity ``Carbon.ptsTo 3 then
    let (addr, dq, bs) := (ec.getArg! 0, ec.getArg! 1, (ec.getArg! 2).cleanupAnnotations)
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      let v := bs.getArg! 0; let (v', hv?) ← foldVecExpr v
      if let some hv := hv? then
        return (mkApp3 (mkConst ``Carbon.ptsTo) addr dq (mkApp (mkConst ``Arm64.leBytes128) v'),
          some (mkAppN (mkConst ``ptsTo128_congr) #[addr, dq, v, v', hv]))
    return (e, none)
  if ec.isAppOfArity ``Carbon.regsOwn 1 then
    let rb := (ec.getArg! 0).cleanupAnnotations
    if rb.isAppOfArity ``Carbon.MachineRegs.mk 35 then
      let rbArgs := rb.getAppArgs; let simd := rbArgs[34]!.cleanupAnnotations
      if simd.isAppOfArity ``Carbon.SimdRegs.mk 32 then
        let sArgs := simd.getAppArgs
        let mut curOrig := mkConst ``Carbon.SimdRegs.mk
        let mut curNew := mkConst ``Carbon.SimdRegs.mk
        let mut hSimd? : Option Expr := none
        for k in [:32] do
          let vk := sArgs[k]!; let (vk', hvk?) ← foldVecExpr vk
          hSimd? ← match hSimd?, hvk? with
            | none, none => Pure.pure none
            | some hf, none => Pure.pure (some (← liftM (mkCongrFun hf vk)))
            | none, some hx => Pure.pure (some (← liftM (mkCongrArg curOrig hx)))
            | some hf, some hx => Pure.pure (some (← liftM (mkCongr hf hx)))
          curOrig := mkApp curOrig vk; curNew := mkApp curNew vk'
        if let some hSimd := hSimd? then
          let mkHead := mkAppN (mkConst ``Carbon.MachineRegs.mk) (rbArgs.extract 0 34)
          let hRb ← liftM (mkCongrArg mkHead hSimd)
          let hRo ← liftM (mkCongrArg (mkConst ``Carbon.regsOwn) hRb)
          return (mkApp (mkConst ``Carbon.regsOwn) (mkApp mkHead curNew), some hRo)
    return (e, none)
  return (e, none)

meta def latchFpsrOnly (curGoal : MVarId) : MetaM MVarId := do
  let fpsrCand? ← curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let P := gTy.getArg! 2
    let some (_, rbExpr) := Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return none
    let rbC := rbExpr.cleanupAnnotations
    unless rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 do return none
    let fp := rbC.getArg! 33
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return curGoal
  let (gIntro, fid) ← curGoal.withContext do
    let freshNm ← Carbon.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← curGoal.define freshNm (mkApp (mkConst ``BitVec) (mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let rbArgs := oldRb.cleanupAnnotations.getAppArgs
    let rbNew := mkAppN (mkConst ``Carbon.MachineRegs.mk) (rbArgs.set! 33 (mkFVar fid))
    let (PNew, _) := (Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (mkApp4 (mkConst ``Carbon.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

meta def foldGoalInvNtt (mvarId0 : MVarId) : MetaM MVarId := do
  let mvarId ← latchFpsrOnly mvarId0
  mvarId.withContext do
    let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Carbon.Reaches 4 do return mvarId
    let (onExit, pc, pre, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
    let ((pre', hEq?), _) ← (foldSepPre pre).run {}
    let some hEq := hEq? | return mvarId
    let hImp := mkApp3 (mkConst ``Carbon.Entails.of_eq) pre pre' hEq
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pre' post)
    mvarId.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hImp, mNext])
    return mNext.mvarId!

meta def invntt37ChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 128) (maxChunks : Nat := 32)
    (stopOff? : Option Nat := none) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let cached? ← Ntt768Step.buildCachedAtomFacts? curGoal
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "u_invntt37_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
      Pure.pure (mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
    let mut chunksDone := 0; let mut totalSteps := 0; let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runInvNttChunkCut curGoal initBaseExpr stopOff? chunkSize .never cached?
      curGoal ← foldGoalInvNtt nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then
          if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk; chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < chunkSize then break
    if let some stopOff := stopOff? then
      unless (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) do
        curGoal.withContext do
          let endPc := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations.getArg! 1
          let atMsg ← match ← parseAtomPc? endPc with
            | some (_, _, curOff, _) => Pure.pure m!"offset {fmtHexOff curOff}"
            | none => Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err => throwError "u_invntt37_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none => throwError "u_invntt37_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    return curGoal

elab "u_invntt37_steps" "to" off:num : tactic => withMainContext do
  replaceMainGoal [← invntt37ChunkStepsCore (← getMainGoal) 32 8 (some off.getNat)]

/-! ## 2. 8-Slice Unrolled NEON `InvNTT` Stages 3–7 (`+0x9f28 .. +0xb4e4`) -/

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => emp
  | k, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (16 * k)) .full (leBytes128 (f k)) ∗
      natVecSlotsFrom base f (k + 1) n

section Inv37Irred
attribute [local irreducible] PolyVec128 neonInvNttMontgomery16 neonInvNttStage16

set_option maxRecDepth 262144 in
private theorem ptsTo_poly16_eq_st0_slots (base : BitVec 64) (p : Poly16) :
    ptsTo base .full (poly16ToBytes p) = natVecSlotsFrom base (st0 p) 0 32 := by
  change ptsTo base .full (vec32ToBytes (PolyVec128 p)) = _
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      vec32SlotsFrom base .full (PolyVec128 p) k n = natVecSlotsFrom base (st0 p) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vec32SlotsFrom, natVecSlotsFrom]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, polyVec128_eq_st0 p k hk]
  exact haux 0 32 (by decide)

set_option maxRecDepth 262144 in
private theorem stOut_slots_eq_ptsTo_poly16 (base : BitVec 64) {dot p2 : Poly16}
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) :
    natVecSlotsFrom base (stOut p2) 0 32 =
      ptsTo base .full (poly16ToBytes (neonInvNttMontgomery16 dot)) := by
  subst hp2
  change _ = ptsTo base .full (vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 dot)))
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      natVecSlotsFrom base (stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) k n =
        vec32SlotsFrom base .full (PolyVec128 (neonInvNttMontgomery16 dot)) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [natVecSlotsFrom, vec32SlotsFrom]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, stOut_eq_inv_polyVec128 hdot k hk]
  exact haux 0 32 (by decide)

/-- Preserved GPRs across `+0x9f28 .. +0xb4e4` (every GPR except `x0`, `x9`, `x13`). -/
@[expose] def UInv37Preserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.simd.v0 = rb.simd.v0

private def uInv37s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9f28 0x2b8
private def uInv37s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa1e0 0x2b8
private def uInv37s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa498 0x2b8
private def uInv37s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa750 0x2b8
private def uInv37s4 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xaa08 0x2b8
private def uInv37s5 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xacc0 0x2b8
private def uInv37s6 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xaf78 0x2b8
private def uInv37s7 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb230 0x2b4

private theorem cal_uInv37s0 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 620 uInv37s0) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 620) (start := 0x9f28) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uInv37s1 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 621 uInv37s1) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa1e0#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 621) (start := 0xa1e0) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uInv37s2 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 622 uInv37s2) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa498#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 622) (start := 0xa498) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uInv37s3 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 623 uInv37s3) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa750#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 623) (start := 0xa750) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uInv37s4 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 624 uInv37s4) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaa08#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 624) (start := 0xaa08) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uInv37s5 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 625 uInv37s5) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xacc0#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 625) (start := 0xacc0) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uInv37s6 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 626 uInv37s6) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaf78#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 626) (start := 0xaf78) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uInv37s7 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 627 uInv37s7) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb230#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 627) (start := 0xb230) (len := 0x2b4) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

private theorem sub_pc_advance (pl : LinkPlacement) (idx : Nat) (bs : List (BitVec 8))
    (s len e : BitVec 64) (h : s + len = e) :
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + s)).atomAddr (subAtom idx bs).id + len =
      pl.atomAddr decapsulateNeonAtom.id + e := by
  change (pl.atomAddr decapsulateNeonAtom.id + s) + len = _
  rw [BitVec.add_assoc, h]

attribute [local irreducible] Decaps768LoadedCtx zetaTableAt

private theorem add_subCtx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {newCode P : SepProp} {post : BitVec 64 → SepProp}
    (hCal : Decaps768LoadedCtx pl ⊢ newCode)
    (hDup : P ⊢ Decaps768LoadedCtx pl ∗ P)
    (hCont : Reaches onExit pc (newCode ∗ P) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (hDup.trans (Carbon.sepConj_mono hCal (.refl P))) hCont

private theorem bind_regs1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc (regsOwn rb ∗ R) post := h rb rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 262144 in
/-- Steps the `1,391`-instruction NEON `InvNTT` Stages 3–7 + final Barrett block (`+0x9f28 -> +0xb4e4`). -/
theorem step_reencU_invntt_37 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr : BitVec 64} {rb : MachineRegs} {dot p2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx21 : rb.x21 = 31498#64) (hx26 : rb.x26 = uAddr)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1)
    (hcont : ∀ rb' : MachineRegs, UInv37Preserved rb rb' →
      rb'.x0 = 16#64 → rb'.x9 = rb.x10 → rb'.x13 = rb.x12 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 0xd01#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo uAddr .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ∗
          ptsToUninit (sp + 0x7c0#64) 0x190 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo uAddr .full (poly16ToBytes p2) ∗
        ptsToUninit (sp + 0x7c0#64) 0x190 ∗ R) post := by
  rw [ptsTo_poly16_eq_st0_slots uAddr p2,
      show (0x190 : Nat) = 16 * 25 from rfl,
      ptsToUninit_eq_uninitSlots16 sp 0x7c0 25 (by decide)]
  dsimp only [natVecSlotsFrom, uninitSlots16, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only [hsp, hx21, hx26, hv11, hv16, hv17] at *
  subst hsp hx21 hx26 hv11 hv16 hv17
  refine reaches_with_subCtx (cal_uInv37s0 pl) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)).atomAddr (subAtom 620 uInv37s0).id from rfl]
  u_invntt37_steps to 0x2b8
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 620 uInv37s0 0x9f28#64 0x2b8#64 0xa1e0#64 rfl]
  refine add_subCtx (cal_uInv37s1 pl) (by sep_cancel) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xa1e0#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa1e0#64)).atomAddr (subAtom 621 uInv37s1).id from rfl]
  u_invntt37_steps to 0x2b8
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 621 uInv37s1 0xa1e0#64 0x2b8#64 0xa498#64 rfl]
  refine add_subCtx (cal_uInv37s2 pl) (by sep_cancel) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xa498#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa498#64)).atomAddr (subAtom 622 uInv37s2).id from rfl]
  u_invntt37_steps to 0x2b8
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 622 uInv37s2 0xa498#64 0x2b8#64 0xa750#64 rfl]
  refine add_subCtx (cal_uInv37s3 pl) (by sep_cancel) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xa750#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa750#64)).atomAddr (subAtom 623 uInv37s3).id from rfl]
  u_invntt37_steps to 0x2b8
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 623 uInv37s3 0xa750#64 0x2b8#64 0xaa08#64 rfl]
  refine add_subCtx (cal_uInv37s4 pl) (by sep_cancel) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xaa08#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaa08#64)).atomAddr (subAtom 624 uInv37s4).id from rfl]
  u_invntt37_steps to 0x2b8
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 624 uInv37s4 0xaa08#64 0x2b8#64 0xacc0#64 rfl]
  refine add_subCtx (cal_uInv37s5 pl) (by sep_cancel) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xacc0#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xacc0#64)).atomAddr (subAtom 625 uInv37s5).id from rfl]
  u_invntt37_steps to 0x2b8
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 625 uInv37s5 0xacc0#64 0x2b8#64 0xaf78#64 rfl]
  refine add_subCtx (cal_uInv37s6 pl) (by sep_cancel) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xaf78#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaf78#64)).atomAddr (subAtom 626 uInv37s6).id from rfl]
  u_invntt37_steps to 0x2b8
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 626 uInv37s6 0xaf78#64 0x2b8#64 0xb230#64 rfl]
  refine add_subCtx (cal_uInv37s7 pl) (by sep_cancel) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xb230#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb230#64)).atomAddr (subAtom 627 uInv37s7).id from rfl]
  u_invntt37_steps to 0x2b4
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_; rw [sub_pc_advance pl 627 uInv37s7 0xb230#64 0x2b4#64 0xb4e4#64 rfl]
  apply bind_regs1; intro rb' hrb'
  sponge_free_range spR 0x7c0 0x950
  have hfold_u : natVecSlotsFrom x26 (stOut p2) 0 32 =
      ptsTo x26 .full (poly16ToBytes (neonInvNttMontgomery16 dot)) :=
    stOut_slots_eq_ptsTo_poly16 x26 hdot hp2
  dsimp only [natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hfold_u; simp only [Carbon.sepConj_emp] at hfold_u
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [UInv37Preserved]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [← hfold_u]
  u_invntt_frame

end Inv37Irred

/-! ## 3. Post-`InvNTT` + `e1[i]` Pure Normalization Lemmas -/

@[expose] def invNttNormOut16 (dot e : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e).map neonBarrettReduce16

theorem postInvNtt_vec_eq {dot e : Poly16} (hdot : dot.size = 256) (k : Fin 32) :
    simdBarrett8h (simdAdd8h (PolyVec128 e k)
      (simdMontMul8h (PolyVec128 (neonInvNttMontgomery16 dot) k) (dup8x16 1441#16))) =
    PolyVec128 (invNttNormOut16 dot e) k := by
  have hinv_sz : (neonInvNttMontgomery16 dot).size = 256 := by
    unfold neonInvNttMontgomery16
    have s1 := neonInvNttStage16_size (len := 2) (kInit := 127) (barrettFirst := true) hdot (by decide) ⟨64, rfl⟩
    rcases e1 : neonInvNttStage16 2 127 true dot with ⟨p1, k1⟩; rw [e1] at s1; dsimp only at s1 ⊢
    have s2 := neonInvNttStage16_size (len := 4) (kInit := k1) (barrettFirst := false) s1 (by decide) ⟨32, rfl⟩
    rcases e2 : neonInvNttStage16 4 k1 false p1 with ⟨p2, k2⟩; rw [e2] at s2; dsimp only at s2 ⊢
    have s3 := neonInvNttStage16_size (len := 8) (kInit := k2) (barrettFirst := false) s2 (by decide) ⟨16, rfl⟩
    rcases e3 : neonInvNttStage16 8 k2 false p2 with ⟨p3, k3⟩; rw [e3] at s3; dsimp only at s3 ⊢
    have s4 := neonInvNttStage16_size (len := 16) (kInit := k3) (barrettFirst := true) s3 (by decide) ⟨8, rfl⟩
    rcases e4 : neonInvNttStage16 16 k3 true p3 with ⟨p4, k4⟩; rw [e4] at s4; dsimp only at s4 ⊢
    have s5 := neonInvNttStage16_size (len := 32) (kInit := k4) (barrettFirst := true) s4 (by decide) ⟨4, rfl⟩
    rcases e5 : neonInvNttStage16 32 k4 true p4 with ⟨p5, k5⟩; rw [e5] at s5; dsimp only at s5 ⊢
    have s6 := neonInvNttStage16_size (len := 64) (kInit := k5) (barrettFirst := true) s5 (by decide) ⟨2, rfl⟩
    rcases e6 : neonInvNttStage16 64 k5 true p5 with ⟨p6, k6⟩; rw [e6] at s6; dsimp only at s6 ⊢
    have s7 := neonInvNttStage16_size (len := 128) (kInit := k6) (barrettFirst := true) s6 (by decide) ⟨1, rfl⟩
    rcases e7 : neonInvNttStage16 128 k6 true p6 with ⟨p7, k7⟩; rw [e7] at s7; dsimp only
    rw [Array.size_map]; exact s7
  apply ext_lane16; intro i
  have hlt : 8 * k.val + i.val < 256 := by have := k.isLt; have := i.isLt; omega
  rw [lane16_simdBarrett8h, lane16_simdAdd8h, lane16_simdMontMul8h, lane16_dup8x16,
      lane16_polyVec128, lane16_polyVec128, lane16_polyVec128]
  unfold invNttNormOut16 neonPolyInvNttFromMontInv16
  have hadd_sz : (polyAdd16 ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)) e).size = 256 := by simp [polyAdd16]
  have hmap1 : (((polyAdd16 ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)) e).map neonBarrettReduce16).getD (8 * k.val + i.val) 0#16) =
      neonBarrettReduce16 ((polyAdd16 ((neonInvNttMontgomery16 dot).map
        (fun c => neonMontgomeryMul16 c 1441#16)) e).getD (8 * k.val + i.val) 0#16) := by
    simp [Array.getD, hadd_sz, hlt]
  rw [hmap1, polyAdd16, getD_ofFn_256 _ _ _ hlt]; dsimp only
  have hmap2 : ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)).getD (8 * k.val + i.val) 0#16 =
      neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD (8 * k.val + i.val) 0#16) 1441#16 := by
    simp [Array.getD, hinv_sz, hlt]
  rw [hmap2, BitVec.add_comm]

theorem invNttNormOut16_spec {dot e : Poly16} {aRow rHat : Array Poly} {fe : Poly}
    (hdot_b : PolyBounded16 6528 dot)
    (hdot_r : PolyRepresentsMontInv dot (vecDotNtt 3 aRow rHat))
    (he_b : PolyBounded16 2 e) (he_r : PolyRepresents e fe) :
    PolyBounded16 1664 (invNttNormOut16 dot e) ∧
    PolyRepresents (invNttNormOut16 dot e) (polyAdd (polyInvNtt (vecDotNtt 3 aRow rHat)) fe) := by
  have hmono : PolyBounded16 8704 dot :=
    ⟨hdot_b.1, fun i hi => ⟨by have := (hdot_b.2 i hi).1; omega, by have := (hdot_b.2 i hi).2; omega⟩⟩
  obtain ⟨_, hinv_b, hinv_r⟩ := neonPolyInvNttFromMontInv16_spec hmono hdot_r (vecDotNtt_canonical 3 aRow rHat)
  obtain ⟨_, hadd_r⟩ := polyAdd16_spec hinv_b he_b (by decide) hinv_r he_r
  exact neonBarrettReducePoly16_spec hadd_r

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37
