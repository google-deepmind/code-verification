/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Arm64.V4.Arm64V4Arch
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.IPM
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs

/-!
# Pure Computational Reflection V5 Engine for 24-Round NEON `Keccak-f[1600]` Loops (`KeccakNeonPermute`)

Provides a self-contained, `0-sorry`, `0-maxHeartbeats`, kernel-verified computational reflection
checker `checkKeccakLoop` and 24-round loop theorem `wpBlockTerm_keccak24_of_check` over ProofLib V5
`V4Fn` (`wpBlockTerm`) covering all multi-block split dual-lane NEON `Keccak-f[1600]` loops across
`keccak2<72, 0x06>`, `keccak2<136, 0x06>`, and `keccak2<136, 0x1f>` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open ProofLib.V4 (
  BlockId AllocaId VarId RawId CorePureOp Op Term V4Block V4Fn Val V4Arch
  envGet envGetList evalCorePureOp wpOps wpTerm wpBlockTerm
)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg arm64V4Arch arm64RawTable arm64RawRel
  SimdRawKey arm64RawSimdEval simdReplicateVal evalSimdThreeSameVal evalSimdImmShiftVal
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakRhoOffset laneGet keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdAdd2d simdShl2d simdUsra2d ext_lane64
  lane64_xor lane64_and lane64_not lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
  zipSimdLanes_add_2d mapSimdLanes_shl_2d
  shl_add_ushr_eq_rotateLeft add_self_add_ushr63_eq_rotateLeft1
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (
  zipSimdLanes_true_64 lane64_lo_mask lane64_hi_mask uint64_ushr_eq
  zeroExtend128_add_mask64 or_lo_hi_eq_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane ld1r_2d_pack
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  keccakRoundFrom keccakRoundFrom_zero keccakRoundFrom_24 keccakRoundFrom_step
  roData_keccakRc_ptsTo bv64_eight_mul_succ bne_0xc0_true_of_lt bne_0xc0_false_23
)

/-! ## 1. V5 AdvSIMD Raw Evaluator Bridges (`ADD.2D`, `SHL.2D`, `USRA.2D`, `LD1R.2D`) -/

private theorem arm64RawSimdEval_ld1r2d (w : BitVec 64) :
    arm64RawSimdEval 0x137 [.int .w64 w] = some [.v128 (pack2x64 (fun _ => w))] := by
  have hk : (SimdRawKey.simdReplicate true 3#2).toRawId = 0x137 := rfl
  rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  change some [Val.v128 (AsmCore.mapSimdLanes true 64 0#128 fun _ => BitVec.zeroExtend 128 w)] = _
  rw [ld1r_2d_pack]

private theorem arm64RawSimdEval_add2d (vn vm : BitVec 128) :
    arm64RawSimdEval 0x370 [.v128 vn, .v128 vm] = some [.v128 (simdAdd2d vn vm)] := by
  have hk : (SimdRawKey.threeSame true false 3#2 16#5).toRawId = 0x370 := rfl
  rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  have hv : ProofLib.Arm64.V4.simdThreeSameValid true false 3#2 16#5 = true := by decide
  have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd false 3#2 16#5 = false := by decide
  simp only [hv, hr, ↓reduceIte, Bool.false_eq_true]
  have hev : evalSimdThreeSameVal true false 3#2 16#5 0#128 vn vm = some (simdAdd2d vn vm) := by
    unfold evalSimdThreeSameVal
    simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, beq_self_eq_true,
      ↓reduceIte, show (3#2 : BitVec 2).toNat = 3 from rfl, show 8 <<< 3 = 64 from rfl,
      show (16#5 == (0b00011#5 : BitVec 5)) = false by decide,
      zipSimdLanes_add_2d]
  rw [hev]; rfl

private theorem immhb_toNat_decode (immh : BitVec 4) (immb : BitVec 3) :
    (immh ++ immb).toNat = immh.toNat * 8 + immb.toNat := by
  revert immh immb; decide

private theorem immh_ne_zero_of_ge64 {immh : BitVec 4} {immb : BitVec 3}
    (hge : 64 ≤ (immh ++ immb).toNat) : (immh == 0#4) = false := by
  apply beq_false_of_ne; intro h; subst h
  rw [immhb_toNat_decode] at hge; have := immb.isLt; simp at hge; omega

private theorem evalSimdImmShiftVal_shl2d (immh : BitVec 4) (immb : BitVec 3)
    (vn : BitVec 128) (hge : 64 ≤ (immh ++ immb).toNat) :
    evalSimdImmShiftVal true false immh immb 10#5 0#128 vn =
      some (simdShl2d vn ((immh ++ immb).toNat - 64)) := by
  unfold evalSimdImmShiftVal
  have hge' : (immh ++ immb).toNat ≥ 64 := hge
  simp only [immh_ne_zero_of_ge64 hge, Bool.false_eq_true, ↓reduceIte, hge', Bool.not_false,
    Bool.not_true, Bool.and_false, Bool.true_and, beq_self_eq_true, mapSimdLanes_shl_2d]

private theorem evalSimdImmShiftVal_usra2d (immh : BitVec 4) (immb : BitVec 3)
    (vd vn : BitVec 128) (hge : 64 ≤ (immh ++ immb).toNat) :
    evalSimdImmShiftVal true true immh immb 2#5 vd vn =
      some (simdUsra2d vd vn (128 - (immh ++ immb).toNat)) := by
  have hsh_le : 128 - (immh ++ immb).toNat ≤ 64 := by have := (immh ++ immb).isLt; omega
  have h1 : evalSimdImmShiftVal true true immh immb 2#5 vd vn =
      some (Arm64.zipSimdLanes true 64 vn vd (fun lane acc =>
        acc + Arm64.intToSimdLane 64
          (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) (128 - (immh ++ immb).toNat) false))) := by
    unfold evalSimdImmShiftVal
    have hge' : (immh ++ immb).toNat ≥ 64 := hge
    simp only [immh_ne_zero_of_ge64 hge, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      Bool.not_false, Bool.and_false, Bool.false_and, Bool.or_false,
      show (2#5 == (0b01010#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10100#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b00000#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b01000#5 : BitVec 5)) = false by decide]
    unfold Arm64.evalSimdImmShiftNonZeroExt
    simp only [hge', ↓reduceIte, Bool.not_true, Bool.not_false, Bool.and_false, Bool.true_and,
      show (2#5 == (0b00010#5 : BitVec 5)) = true by decide,
      show (2#5 == (0b00100#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b00110#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b01110#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10000#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10010#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10001#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10011#5 : BitVec 5)) = false by decide,
      
      
      
      show (2#5 == (0b11111#5 : BitVec 5)) = false by decide]
    rfl
  rw [h1]; congr 1
  rw [zipSimdLanes_true_64, lane64_lo_mask vn, lane64_lo_mask vd,
    lane64_hi_mask vn, lane64_hi_mask vd, uint64_ushr_eq _ hsh_le, uint64_ushr_eq _ hsh_le,
    zeroExtend128_add_mask64, zeroExtend128_add_mask64, or_lo_hi_eq_pack2x64]
  apply ext_lane64 <;> simp [simdUsra2d]

private theorem arm64RawId_ofRawId_none_of_ge {r : Nat} (hge : 0x100 ≤ r) :
    ProofLib.Arm64.V4.Arm64RawId.ofRawId? r = none := by
  unfold ProofLib.Arm64.V4.Arm64RawId.ofRawId?
  split <;> first | rfl | omega

private theorem arm64RawSimdEval_shl2d {r : Nat} (hlo : 0x6800 ≤ r) (hhi : r < 0x7000)
    (hmod : r % 32 = 10) (vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 (simdShl2d vn ((r - 0x6800) / 32))] ∧
    ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys) := by
  let immh : BitVec 4 := BitVec.ofNat 4 ((r - 0x6000) / 256)
  let immb : BitVec 3 := BitVec.ofNat 3 (((r - 0x6000) % 256) / 32)
  have hh_toNat : immh.toNat = (r - 0x6000) / 256 := by
    simp only [immh, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb_toNat : immb.toNat = ((r - 0x6000) % 256) / 32 := by
    simp only [immb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr : r = (SimdRawKey.immShift true false immh immb 10#5).toRawId := by
    simp only [SimdRawKey.toRawId, ProofLib.Arm64.V4.boolToNat, ↓reduceIte, Bool.false_eq_true,
      hh_toNat, hb_toNat, show (10#5 : BitVec 5).toNat = 10 from rfl]; omega
  have hge : 64 ≤ (immh ++ immb).toNat := by rw [immhb_toNat_decode, hh_toNat, hb_toNat]; omega
  have hsh : (immh ++ immb).toNat - 64 = (r - 0x6800) / 32 := by
    rw [immhb_toNat_decode, hh_toNat, hb_toNat]; omega
  have hValid : ProofLib.Arm64.V4.simdImmShiftValid true false immh 10#5 = true := by
    simp [ProofLib.Arm64.V4.simdImmShiftValid, immh_ne_zero_of_ge64 hge]
  have hNoRd : ProofLib.Arm64.V4.simdImmShiftReadsRd true false 10#5 = false := by decide
  constructor
  · conv => lhs; rw [hr, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; dsimp only
    simp only [hValid, hNoRd, ↓reduceIte, Bool.false_eq_true,
      evalSimdImmShiftVal_shl2d immh immb vn hge, hsh]; rfl
  · refine ⟨.pureDet, .ditSafe, [.v128], ?_⟩
    rw [ProofLib.Arm64.V4.arm64RawTable, arm64RawId_ofRawId_none_of_ge (by omega), hr,
      ProofLib.Arm64.V4.arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
    simp only [hValid, ↓reduceIte]

private theorem arm64RawSimdEval_usra2d {r : Nat} (hlo : 0x7800 ≤ r) (hhi : r < 0x8000)
    (hmod : r % 32 = 2) (vd vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdUsra2d vd vn (64 - (r - 0x7800) / 32))] ∧
    ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys) := by
  let immh : BitVec 4 := BitVec.ofNat 4 ((r - 0x7000) / 256)
  let immb : BitVec 3 := BitVec.ofNat 3 (((r - 0x7000) % 256) / 32)
  have hh_toNat : immh.toNat = (r - 0x7000) / 256 := by
    simp only [immh, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb_toNat : immb.toNat = ((r - 0x7000) % 256) / 32 := by
    simp only [immb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr : r = (SimdRawKey.immShift true true immh immb 2#5).toRawId := by
    simp only [SimdRawKey.toRawId, ProofLib.Arm64.V4.boolToNat, ↓reduceIte,
      hh_toNat, hb_toNat, show (2#5 : BitVec 5).toNat = 2 from rfl]; omega
  have hge : 64 ≤ (immh ++ immb).toNat := by rw [immhb_toNat_decode, hh_toNat, hb_toNat]; omega
  have hsh : 128 - (immh ++ immb).toNat = 64 - (r - 0x7800) / 32 := by
    rw [immhb_toNat_decode, hh_toNat, hb_toNat]; omega
  have hValid : ProofLib.Arm64.V4.simdImmShiftValid true true immh 2#5 = true := by
    simp [ProofLib.Arm64.V4.simdImmShiftValid, immh_ne_zero_of_ge64 hge]
  have hRd : ProofLib.Arm64.V4.simdImmShiftReadsRd true true 2#5 = true := by decide
  constructor
  · conv => lhs; rw [hr, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; dsimp only
    simp only [hValid, hRd, ↓reduceIte, evalSimdImmShiftVal_usra2d immh immb vd vn hge, hsh]; rfl
  · refine ⟨.pureDet, .ditSafe, [.v128], ?_⟩
    rw [ProofLib.Arm64.V4.arm64RawTable, arm64RawId_ofRawId_none_of_ge (by omega), hr,
      ProofLib.Arm64.V4.arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
    simp only [hValid, ↓reduceIte]

/-! ## 2. Canonical Dual-Lane `KExpr` AST, AC-XOR Normalization, & FIPS 202 Spec -/

/-- Canonical AST for 128-bit dual-lane values inside a `Keccak-f[1600]` round. -/
inductive KExpr where
  | var (k : Nat)
  | rc
  | scratch (id : Nat)
  | xor (a b : KExpr)
  | bic (a b : KExpr)
  | or (a b : KExpr)
  | add2d (a b : KExpr)
  | shl2d (sh : Nat) (a : KExpr)
  | usra2d (sh : Nat) (vd vn : KExpr)
  | rot2d (k : Nat) (a : KExpr)

/-- Fast kernel-friendly `Nat` comparison avoiding `Ord`/`Decidable` dispatch. -/
@[expose] def natCmp (a b : Nat) : Ordering :=
  if Nat.blt a b then .lt else if Nat.beq a b then .eq else .gt

/-- Structural boolean equality on `KExpr` (explicitly `@[expose]`d for fast kernel reduction). -/
@[expose] def KExpr.beq : KExpr → KExpr → Bool
  | .var k1, .var k2 | .scratch k1, .scratch k2 => Nat.beq k1 k2
  | .rc, .rc => true
  | .xor a1 b1, .xor a2 b2 | .bic a1 b1, .bic a2 b2
  | .or a1 b1, .or a2 b2 | .add2d a1 b1, .add2d a2 b2 => a1.beq a2 && b1.beq b2
  | .shl2d s1 a1, .shl2d s2 a2 | .rot2d s1 a1, .rot2d s2 a2 => Nat.beq s1 s2 && a1.beq a2
  | .usra2d s1 d1 n1, .usra2d s2 d2 n2 => Nat.beq s1 s2 && d1.beq d2 && n1.beq n2
  | _, _ => false

@[expose] def KExpr.tag : KExpr → Nat
  | .var _ => 0 | .rc => 1 | .scratch _ => 2 | .xor _ _ => 3 | .bic _ _ => 4
  | .or _ _ => 5 | .add2d _ _ => 6 | .shl2d _ _ => 7 | .usra2d _ _ _ => 8 | .rot2d _ _ => 9

/-- Structural ordering on `KExpr` for AC-XOR canonicalization (explicitly `@[expose]`d). -/
@[expose] def KExpr.cmp : KExpr → KExpr → Ordering
  | .var k1, .var k2 | .scratch k1, .scratch k2 => natCmp k1 k2
  | .rc, .rc => .eq
  | .xor a1 b1, .xor a2 b2 | .bic a1 b1, .bic a2 b2
  | .or a1 b1, .or a2 b2 | .add2d a1 b1, .add2d a2 b2 =>
    match a1.cmp a2 with | .eq => b1.cmp b2 | o => o
  | .shl2d s1 a1, .shl2d s2 a2 | .rot2d s1 a1, .rot2d s2 a2 =>
    match natCmp s1 s2 with | .eq => a1.cmp a2 | o => o
  | .usra2d s1 d1 n1, .usra2d s2 d2 n2 =>
    match natCmp s1 s2 with | .eq => (match d1.cmp d2 with | .eq => n1.cmp n2 | o => o) | o => o
  | e1, e2 => natCmp e1.tag e2.tag

instance : BEq KExpr := ⟨KExpr.beq⟩

private theorem KExpr.eq_of_beq {a b : KExpr} (h : a.beq b = true) : a = b := by
  induction a generalizing b with
  | rc => cases b <;> simp [KExpr.beq] at h ⊢
  | var _ | scratch _ => cases b <;> simp [KExpr.beq] at h ⊢; exact h
  | xor _ _ iha ihb | bic _ _ iha ihb | or _ _ iha ihb | add2d _ _ iha ihb =>
    cases b <;> simp [KExpr.beq] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | shl2d _ _ iha | rot2d _ _ iha =>
    cases b <;> simp [KExpr.beq] at h ⊢; exact ⟨h.1, iha h.2⟩
  | usra2d _ _ _ ihd ihn =>
    cases b <;> simp [KExpr.beq] at h ⊢; exact ⟨h.1.1, ihd h.1.2, ihn h.2⟩

instance : LawfulBEq KExpr where
  eq_of_beq := KExpr.eq_of_beq
  rfl {a} := by change a.beq a = true; induction a <;> simp [KExpr.beq, *]

/-- Evaluate a `KExpr` on dual-lane state `lanes`, scratch bank `scr`, and round constant `rcVal`. -/
@[expose] def KExpr.eval (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) : KExpr → BitVec 128
  | .var k => lanes k
  | .rc => pack2x64 (fun _ => rcVal)
  | .scratch id => scr id
  | .xor a b => a.eval lanes scr rcVal ^^^ b.eval lanes scr rcVal
  | .bic a b => a.eval lanes scr rcVal &&& ~~~(b.eval lanes scr rcVal)
  | .or a b => a.eval lanes scr rcVal ||| b.eval lanes scr rcVal
  | .add2d a b => simdAdd2d (a.eval lanes scr rcVal) (b.eval lanes scr rcVal)
  | .shl2d sh a => simdShl2d (a.eval lanes scr rcVal) sh
  | .usra2d sh vd vn => simdUsra2d (vd.eval lanes scr rcVal) (vn.eval lanes scr rcVal) sh
  | .rot2d k a => pack2x64 fun i => (lane64 (a.eval lanes scr rcVal) i).rotateLeft k

@[expose] def flattenXor : KExpr → List KExpr
  | .xor a b => flattenXor a ++ flattenXor b
  | e => [e]

@[expose] def flattenXorAcc : KExpr → List KExpr → List KExpr
  | .xor a b, acc => flattenXorAcc a (flattenXorAcc b acc)
  | e, acc => e :: acc

@[expose] def insertSorted (x : KExpr) : List KExpr → List KExpr
  | [] => [x]
  | y :: ys => match x.cmp y with | .gt => y :: insertSorted x ys | _ => x :: y :: ys

@[expose] def sortKExprs : List KExpr → List KExpr
  | [] => []
  | x :: xs => insertSorted x (sortKExprs xs)

@[expose] def mergeSortedStep (x : KExpr) (xs : List KExpr) (recMerge : List KExpr → List KExpr) :
    List KExpr → List KExpr
  | [] => x :: xs
  | y :: ys =>
    match x.cmp y with
    | .gt => y :: mergeSortedStep x xs recMerge ys
    | _ => x :: recMerge (y :: ys)

@[expose] def mergeSorted : List KExpr → List KExpr → List KExpr
  | [], ys => ys
  | x :: xs, ys => mergeSortedStep x xs (mergeSorted xs) ys

@[expose] def rebuildXor : List KExpr → KExpr
  | [] => .var 0
  | [x] => x
  | x :: y :: rest => .xor x (rebuildXor (y :: rest))

@[expose] def mkXor (a b : KExpr) : KExpr :=
  rebuildXor (mergeSorted (flattenXorAcc a []) (flattenXorAcc b []))
@[expose] def mkOr (a b : KExpr) : KExpr := if a.beq b then a else .or a b
@[expose] def mkRot (k : Nat) (a : KExpr) : KExpr := if Nat.beq k 0 then a else .rot2d k a

@[expose] def mkUsra (sh : Nat) (vd vn : KExpr) : KExpr :=
  match vd with
  | .add2d x y => if Nat.beq sh 63 && x.beq vn && y.beq vn then .rot2d 1 vn else .usra2d sh vd vn
  | .shl2d k x =>
    if x.beq vn && Nat.blt 0 k && Nat.blt k 64 && Nat.beq (k + sh) 64 then .rot2d k vn else .usra2d sh vd vn
  | _ => .usra2d sh vd vn

private def xorFold (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) : List KExpr → BitVec 128
  | [] => 0#128
  | x :: xs => x.eval lanes scr rcVal ^^^ xorFold lanes scr rcVal xs

private theorem xorFold_append (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (xs ys : List KExpr) :
    xorFold lanes scr rcVal (xs ++ ys) = xorFold lanes scr rcVal xs ^^^ xorFold lanes scr rcVal ys := by
  induction xs with | nil => simp [xorFold] | cons _ _ ih => simp [xorFold, ih, BitVec.xor_assoc]

private theorem xorFold_flattenXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (e : KExpr) :
    xorFold lanes scr rcVal (flattenXor e) = e.eval lanes scr rcVal := by
  induction e with
  | xor _ _ iha ihb => simp [flattenXor, xorFold_append, iha, ihb, KExpr.eval]
  | _ => simp [flattenXor, xorFold]

private theorem xorFold_insertSorted (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (x : KExpr) (xs : List KExpr) :
    xorFold lanes scr rcVal (insertSorted x xs) = x.eval lanes scr rcVal ^^^ xorFold lanes scr rcVal xs := by
  induction xs with
  | nil => simp [insertSorted, xorFold]
  | cons y ys ih =>
    unfold insertSorted; cases x.cmp y <;> simp only [xorFold, ih]
    rw [← BitVec.xor_assoc, BitVec.xor_comm (y.eval lanes scr rcVal), BitVec.xor_assoc]

private theorem xorFold_sortKExprs (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (xs : List KExpr) :
    xorFold lanes scr rcVal (sortKExprs xs) = xorFold lanes scr rcVal xs := by
  induction xs with | nil => rfl | cons _ _ ih => simp [sortKExprs, xorFold_insertSorted, xorFold, ih]

private theorem xorFold_flattenXorAcc (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (e : KExpr) (acc : List KExpr) :
    xorFold lanes scr rcVal (flattenXorAcc e acc) = e.eval lanes scr rcVal ^^^ xorFold lanes scr rcVal acc := by
  induction e generalizing acc with
  | xor a b iha ihb => simp [flattenXorAcc, iha, ihb, KExpr.eval, BitVec.xor_assoc]
  | _ => simp [flattenXorAcc, xorFold]

private theorem xorFold_mergeSortedStep (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (x : KExpr) (xs : List KExpr) (recMerge : List KExpr → List KExpr)
    (hRec : ∀ ys, xorFold lanes scr rcVal (recMerge ys) =
      xorFold lanes scr rcVal xs ^^^ xorFold lanes scr rcVal ys) :
    ∀ ys, xorFold lanes scr rcVal (mergeSortedStep x xs recMerge ys) =
      x.eval lanes scr rcVal ^^^ xorFold lanes scr rcVal xs ^^^ xorFold lanes scr rcVal ys
  | [] => by simp [mergeSortedStep, xorFold]
  | y :: ys => by
    unfold mergeSortedStep; cases x.cmp y
    · simp only [xorFold, hRec (y :: ys), BitVec.xor_assoc]
    · simp only [xorFold, hRec (y :: ys), BitVec.xor_assoc]
    · simp only [xorFold, xorFold_mergeSortedStep lanes scr rcVal x xs recMerge hRec ys]
      rw [← BitVec.xor_assoc, BitVec.xor_comm (y.eval lanes scr rcVal), BitVec.xor_assoc,
        BitVec.xor_assoc]

private theorem xorFold_mergeSorted (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) :
    ∀ (xs ys : List KExpr),
      xorFold lanes scr rcVal (mergeSorted xs ys) =
        xorFold lanes scr rcVal xs ^^^ xorFold lanes scr rcVal ys
  | [], ys => by simp [mergeSorted, xorFold]
  | x :: xs, ys => by
    unfold mergeSorted
    simpa [xorFold, BitVec.xor_assoc] using
      xorFold_mergeSortedStep lanes scr rcVal x xs (mergeSorted xs)
        (xorFold_mergeSorted lanes scr rcVal xs) ys

private theorem flattenXorAcc_ne_nil (e : KExpr) (acc : List KExpr) : flattenXorAcc e acc ≠ [] := by
  induction e generalizing acc with
  | xor a b iha _ => exact iha _
  | _ => simp [flattenXorAcc]

private theorem mergeSorted_ne_nil {xs ys : List KExpr} (hx : xs ≠ []) : mergeSorted xs ys ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases ys with
    | nil => simp [mergeSorted, mergeSortedStep]
    | cons y ys => unfold mergeSorted mergeSortedStep; cases x.cmp y <;> simp

private theorem eval_rebuildXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) :
    ∀ {xs : List KExpr}, xs ≠ [] → (rebuildXor xs).eval lanes scr rcVal = xorFold lanes scr rcVal xs
  | [], h => absurd rfl h
  | [_], _ => by simp [rebuildXor, xorFold]
  | _ :: y :: rest, _ => by
    simp only [rebuildXor, KExpr.eval, xorFold, eval_rebuildXor lanes scr rcVal (by simp : y :: rest ≠ [])]

theorem eval_mkXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (a b : KExpr) :
    (mkXor a b).eval lanes scr rcVal = a.eval lanes scr rcVal ^^^ b.eval lanes scr rcVal := by
  rw [mkXor, eval_rebuildXor _ _ _ (mergeSorted_ne_nil (flattenXorAcc_ne_nil a [])),
    xorFold_mergeSorted, xorFold_flattenXorAcc, xorFold_flattenXorAcc]
  simp [xorFold]

private theorem eval_mkOr (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (a b : KExpr) :
    (mkOr a b).eval lanes scr rcVal = a.eval lanes scr rcVal ||| b.eval lanes scr rcVal := by
  unfold mkOr; split
  · next h => rw [KExpr.eq_of_beq h]; exact BitVec.or_self.symm
  · rfl

private theorem eval_mkRot (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (k : Nat) (a : KExpr) :
    (mkRot k a).eval lanes scr rcVal = pack2x64 fun i => (lane64 (a.eval lanes scr rcVal) i).rotateLeft k := by
  unfold mkRot; split
  · next h =>
    rw [Nat.eq_of_beq_eq_true h]
    apply ext_lane64 <;> (simp only [lane64_pack2x64]; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj])
  · rfl

theorem eval_mkUsra (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (sh : Nat) (vd vn : KExpr) :
    (mkUsra sh vd vn).eval lanes scr rcVal = simdUsra2d (vd.eval lanes scr rcVal) (vn.eval lanes scr rcVal) sh := by
  cases vd with
  | add2d x y =>
    dsimp only [mkUsra]; split
    · rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨⟨rfl, hx⟩, hy⟩
      rw [KExpr.eq_of_beq hx, KExpr.eq_of_beq hy]
      apply ext_lane64 <;> simp [KExpr.eval, lane64_simdUsra2d, lane64_simdAdd2d]
    · rfl
  | shl2d k x =>
    dsimp only [mkUsra]; split
    · rename_i hc; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
      rcases hc with ⟨⟨⟨hx, hk0⟩, hk64⟩, hsum⟩
      rw [KExpr.eq_of_beq hx, show sh = 64 - k by omega]
      apply ext_lane64 <;>
        simp [KExpr.eval, lane64_simdUsra2d, lane64_simdShl2d, shl_add_ushr_eq_rotateLeft _ hk0 hk64]
    · rfl
  | _ => rfl

/-- Column parity AST `C[x]`. -/
@[expose] def keccakCExpr (x : Nat) : KExpr :=
  mkXor (mkXor (mkXor (mkXor (.var x) (.var (x + 5))) (.var (x + 10))) (.var (x + 15)))
    (.var (x + 20))

/-- Theta diffusion AST `D[x]`. -/
@[expose] def keccakDExpr (x : Nat) : KExpr :=
  mkXor (keccakCExpr ((x + 4) % 5)) (mkRot 1 (keccakCExpr ((x + 1) % 5)))

/-- Post-theta lane AST `A_theta[idx]`. -/
@[expose] def keccakAThetaExpr (idx : Nat) : KExpr :=
  mkXor (.var idx) (keccakDExpr (idx % 5))

/-- Post-rho-pi lane AST `B[idx]`. -/
@[expose] def keccakBRhoPiExpr (idx : Nat) : KExpr :=
  let x' := idx % 5
  let y' := idx / 5
  let x := (x' + 3 * y') % 5
  let y := x'
  mkRot (keccakRhoOffset (5 * y + x)) (keccakAThetaExpr (5 * y + x))

/-- Canonical AST for one `Keccak-f[1600]` round on lane `idx ∈ 0..24`. -/
@[expose] def keccakSpecRound (idx : Nat) : KExpr :=
  let x := idx % 5
  let y := idx / 5
  let chi := mkXor (keccakBRhoPiExpr (5 * y + x))
    (.bic (keccakBRhoPiExpr (5 * y + (x + 2) % 5)) (keccakBRhoPiExpr (5 * y + (x + 1) % 5)))
  if idx == 0 then mkXor chi .rc else chi

private theorem lane64_dualLane_sel (s0 s1 : KeccakState) (k : Nat) (i : Fin 2) :
    lane64 (dualLane s0 s1 k) i = (if i.val = 0 then s0 else s1).getD k 0#64 := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> try omega
  · simp [lane64_dualLane]
  · simp [lane64_dualLane]

private theorem lane64_eval_keccakSpecRound (s0 s1 : KeccakState) (scr : Nat → BitVec 128)
    (rcVal : BitVec 64) (i : Fin 2) {idx : Nat} (hidx : idx < 25) :
    lane64 ((keccakSpecRound idx).eval (dualLane s0 s1) scr rcVal) i =
      lane64 (dualLane (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) idx) i := by
  let st : KeccakState := if i.val = 0 then s0 else s1
  let colC (x : Nat) : BitVec 64 :=
    laneGet st x 0 ^^^ laneGet st x 1 ^^^ laneGet st x 2 ^^^ laneGet st x 3 ^^^ laneGet st x 4
  let colD (x : Nat) : BitVec 64 := colC ((x + 4) % 5) ^^^ (colC ((x + 1) % 5)).rotateLeft 1
  have hst_c : ∀ x, lane64 ((keccakCExpr x).eval (dualLane s0 s1) scr rcVal) i = colC x := fun x => by
    simp only [keccakCExpr, eval_mkXor, lane64_xor, KExpr.eval, lane64_dualLane_sel, laneGet, st, colC,
      Nat.mul_zero, Nat.add_comm]; rfl
  have hst_d : ∀ x, lane64 ((keccakDExpr x).eval (dualLane s0 s1) scr rcVal) i = colD x := fun x => by
    simp only [keccakDExpr, eval_mkXor, eval_mkRot, lane64_xor, lane64_pack2x64, hst_c, colD]
  have hst_b : ∀ u v, u < 5 → v < 5 →
      lane64 ((keccakBRhoPiExpr (5 * v + u)).eval (dualLane s0 s1) scr rcVal) i =
      let x := (u + 3 * v) % 5
      (laneGet st x u ^^^ colD x).rotateLeft (keccakRhoOffset (5 * u + x)) := fun u v hu hv => by
    unfold keccakBRhoPiExpr keccakAThetaExpr
    rw [show (5 * v + u) % 5 = u by omega, show (5 * v + u) / 5 = v by omega, eval_mkRot,
      lane64_pack2x64, eval_mkXor, lane64_xor, KExpr.eval, lane64_dualLane_sel, hst_d,
      show (5 * u + (u + 3 * v) % 5) % 5 = (u + 3 * v) % 5 by omega]; rfl
  rw [lane64_dualLane_sel,
    show (if i.val = 0 then keccakF1600Round s0 rcVal else keccakF1600Round s1 rcVal) =
      keccakF1600Round st rcVal by dsimp only [st]; split <;> rfl]
  have hget : ∀ {n} (f : Fin n → BitVec 64) {j} (hj : j < n),
      (Array.ofFn f).getD j 0#64 = f ⟨j, hj⟩ := fun f j hj => by simp [Array.getD, hj]
  unfold keccakF1600Round; dsimp only; rw [hget _ hidx]
  have h_bRhs : ∀ u v, u < 5 → v < 5 →
      laneGet (Array.ofFn (n := 25) fun ⟨j, _⟩ =>
        let x := (j % 5 + 3 * (j / 5)) % 5; let y := j % 5
        (laneGet (Array.ofFn (n := 25) fun ⟨k, _⟩ =>
          laneGet st (k % 5) (k / 5) ^^^
          (Array.ofFn (n := 5) fun ⟨cx, _⟩ =>
            (Array.ofFn (n := 5) fun ⟨cc, _⟩ => colC cc).getD ((cx + 4) % 5) 0#64 ^^^
            ((Array.ofFn (n := 5) fun ⟨cc, _⟩ => colC cc).getD ((cx + 1) % 5) 0#64).rotateLeft 1).getD
            (k % 5) 0#64) x y).rotateLeft (keccakRhoOffset (5 * y + x))) u v =
      lane64 ((keccakBRhoPiExpr (5 * v + u)).eval (dualLane s0 s1) scr rcVal) i := fun u v hu hv => by
    rw [hst_b u v hu hv]; dsimp only [laneGet]
    have hx : (u + 3 * v) % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [hget _ (show 5 * v + u < 25 by omega), show (5 * v + u) % 5 = u by omega,
      show (5 * v + u) / 5 = v by omega, hget _ (show 5 * u + (u + 3 * v) % 5 < 25 by omega),
      show (5 * u + (u + 3 * v) % 5) % 5 = (u + 3 * v) % 5 by omega,
      show (5 * u + (u + 3 * v) % 5) / 5 = u by omega,
      hget _ hx, hget _ (Nat.mod_lt _ (by decide)), hget _ (Nat.mod_lt _ (by decide))]
  have hxm : idx % 5 < 5 := Nat.mod_lt _ (by decide); have hyd : idx / 5 < 5 := by omega
  rw [h_bRhs (idx % 5) (idx / 5) hxm hyd,
    h_bRhs ((idx % 5 + 1) % 5) (idx / 5) (Nat.mod_lt _ (by decide)) hyd,
    h_bRhs ((idx % 5 + 2) % 5) (idx / 5) (Nat.mod_lt _ (by decide)) hyd]
  unfold keccakSpecRound; dsimp only
  split <;> simp only [eval_mkXor, lane64_xor, KExpr.eval, lane64_and, lane64_not, lane64_pack2x64, BitVec.and_comm]

theorem eval_keccakSpecRound (s0 s1 : KeccakState) (scr : Nat → BitVec 128)
    (rcVal : BitVec 64) {idx : Nat} (hidx : idx < 25) :
    (keccakSpecRound idx).eval (dualLane s0 s1) scr rcVal =
      dualLane (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) idx := by
  apply ext_lane64
  · exact lane64_eval_keccakSpecRound s0 s1 scr rcVal ⟨0, by decide⟩ hidx
  · exact lane64_eval_keccakSpecRound s0 s1 scr rcVal ⟨1, by decide⟩ hidx

/-! ## 3. Abstract Symbolic Value & Stack-Slot Simulation over V5 `V4Fn` Ops -/

inductive KVal where
  | const64 (v : BitVec 64)
  | ab (off : BitVec 64)
  | rcBase | rcOff | rcOffNext | rcPtr | rcVal64
  | subNext (c : BitVec 64)
  | cmpEqNext (c : BitVec 64)
  | cmpNeNext (c : BitVec 64)
  | cmpSltSub (c : BitVec 64)
  | cmpUgeNext (c : BitVec 64)
  | ovfSubNext (c : BitVec 64)
  | v128 (e : KExpr)
  | pass (idx : Nat)

@[expose] def KVal.beq : KVal → KVal → Bool
  | .const64 a, .const64 b | .ab a, .ab b
  | .subNext a, .subNext b | .cmpEqNext a, .cmpEqNext b | .cmpNeNext a, .cmpNeNext b
  | .cmpSltSub a, .cmpSltSub b | .cmpUgeNext a, .cmpUgeNext b
  | .ovfSubNext a, .ovfSubNext b => a == b
  | .rcBase, .rcBase | .rcOff, .rcOff | .rcOffNext, .rcOffNext
  | .rcPtr, .rcPtr | .rcVal64, .rcVal64 => true
  | .v128 a, .v128 b => a.beq b
  | .pass a, .pass b => a == b
  | _, _ => false

instance : BEq KVal := ⟨KVal.beq⟩

instance : LawfulBEq KVal where
  eq_of_beq {a b} h := by
    change a.beq b = true at h
    cases a <;> cases b <;> simp [KVal.beq] at h ⊢ <;> first | exact h | exact KExpr.eq_of_beq h
  rfl {a} := by
    change a.beq a = true
    cases a <;> simp [KVal.beq, show ∀ e : KExpr, e.beq e = true from beq_self_eq_true]

/-- Concrete denotation of a `KVal` as a V5 `Val`. -/
@[expose] def KVal.denote (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) : KVal → Val
  | .const64 v => .int .w64 v
  | .ab off => .int .w64 (ab0 + off)
  | .rcBase => .int .w64 rcBaseAddr
  | .rcOff => .int .w64 rcOffVal
  | .rcOffNext => .int .w64 (rcOffVal + 8#64)
  | .rcPtr => .int .w64 (rcBaseAddr + rcOffVal)
  | .rcVal64 => .int .w64 rcVal
  | .subNext c => .int .w64 ((rcOffVal + 8#64) - c)
  | .cmpEqNext c => .bool ((rcOffVal + 8#64) == c)
  | .cmpNeNext c => .bool ((rcOffVal + 8#64) != c)
  | .cmpSltSub c => .bool (ProofLib.V4.evalCmpPred .slt .w64 ((rcOffVal + 8#64) - c) 0#64)
  | .cmpUgeNext c => .bool (ProofLib.V4.evalCmpPred .uge .w64 (rcOffVal + 8#64) c)
  | .ovfSubNext c => .bool (ProofLib.V4.evalOvfPred .subS .w64 (rcOffVal + 8#64) c)
  | .v128 e => .v128 (e.eval lanes scr rcVal)
  | .pass idx => passVals.getD idx (.int .w64 0#64)

/-- De Bruijn lookup on symbolic `List KVal`. -/
@[expose] def kEnvGet : List KVal → Nat → KVal
  | [], _ => .const64 0#64
  | v :: _, 0 => v
  | _ :: rest, i + 1 => kEnvGet rest i

private theorem denote_kEnvGet (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) (env : List KVal) (i : Nat) :
    envGet (env.map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) i =
      (kEnvGet env i).denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals := by
  induction env generalizing i with
  | nil => rfl
  | cons v rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

/-- Pure-op symbolic transfer function for V5 `CorePureOp`s appearing in NEON `Keccak-f[1600]` loops. -/
@[expose] def simKeccakPure (op : CorePureOp) (args : List KVal) : Option KVal :=
  match op with
  | .allocaAddr slot n =>
    if slot == 0 && args.isEmpty then some (.ab (BitVec.ofInt 64 n)) else none
  | .const .w64 v =>
    if args.isEmpty then some (.const64 v) else none
  | .bin .add .w64 =>
    match args with
    | [.ab off, .const64 c] | [.const64 c, .ab off] => some (.ab (off + c))
    | [.rcBase, .rcOff] | [.rcOff, .rcBase] => some .rcPtr
    | [.rcOff, .const64 c] | [.const64 c, .rcOff] => if c == 8#64 then some .rcOffNext else none
    | _ => none
  | .bin .sub .w64 =>
    match args with
    | [.rcOffNext, .const64 c] => some (.subNext c)
    | _ => none
  | .cmp .eq .w64 =>
    match args with
    | [.subNext c, .const64 z] | [.const64 z, .subNext c] =>
      if z == 0#64 then some (.cmpEqNext c) else none
    | [.rcOffNext, .const64 c] | [.const64 c, .rcOffNext] => some (.cmpEqNext c)
    | _ => none
  | .cmp .ne .w64 =>
    match args with
    | [.subNext c, .const64 z] | [.const64 z, .subNext c] =>
      if z == 0#64 then some (.cmpNeNext c) else none
    | [.rcOffNext, .const64 c] | [.const64 c, .rcOffNext] => some (.cmpNeNext c)
    | _ => none
  | .cmp .slt .w64 =>
    match args with
    | [.subNext c, .const64 z] => if z == 0#64 then some (.cmpSltSub c) else none
    | _ => none
  | .cmp .uge .w64 =>
    match args with
    | [.rcOffNext, .const64 c] => some (.cmpUgeNext c)
    | _ => none
  | .ovf .subS .w64 =>
    match args with
    | [.rcOffNext, .const64 c] => some (.ovfSubNext c)
    | _ => none
  | .boolNot =>
    match args with
    | [.cmpEqNext c] => some (.cmpNeNext c)
    | [.cmpNeNext c] => some (.cmpEqNext c)
    | _ => none
  | _ => none

private theorem bv64_sub_eq_zero (a c : BitVec 64) : (a - c = 0#64) ↔ (a = c) :=
  ⟨fun hs => by have := congrArg (· + c) hs; simpa [BitVec.sub_add_cancel] using this,
   fun h => by subst h; simp⟩

private theorem simKeccakPure_sound (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (rcBaseAddr rcOffVal rcVal : BitVec 64) (lanes scr : Nat → BitVec 128) (passVals : List Val)
    {op : CorePureOp} {args : List KVal} {res : KVal}
    (h : simKeccakPure op args = some res) :
    evalCorePureOp symAddr ab tls op
        (args.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)) =
      res.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals := by
  cases op with
  | allocaAddr slot n =>
    dsimp only [simKeccakPure] at h; split at h; swap; · cases h
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    rcases hc with ⟨rfl, rfl⟩; cases h; rfl
  | const w v =>
    cases w <;> simp only [simKeccakPure] at h <;> try cases h
    split at h; swap; · cases h
    rename_i hc; simp only [List.isEmpty_iff] at hc; subst hc; cases h; rfl
  | bin bop w =>
    cases bop <;> cases w <;> simp only [simKeccakPure] at h <;> try cases h
    · match args, h with
      | [.ab off, .const64 c], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, BitVec.add_assoc]
      | [.const64 c, .ab off], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, BitVec.add_comm c, BitVec.add_assoc]
      | [.rcBase, .rcOff], h' => cases h'; rfl
      | [.rcOff, .rcBase], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, BitVec.add_comm]
      | [.rcOff, .const64 c], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hc; rw [eq_of_beq hc]; cases h'; rfl
      | [.const64 c, .rcOff], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hc; rw [eq_of_beq hc]; cases h'
        simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, BitVec.add_comm]
    · match args, h with | [.rcOffNext, .const64 _], h' => cases h'; rfl
  | cmp p w =>
    cases p <;> cases w <;> simp only [simKeccakPure] at h <;> try cases h
    · match args, h with
      | [.subNext c, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, bv64_sub_eq_zero]
      | [.const64 z, .subNext c], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, eq_comm (a := 0#64), bv64_sub_eq_zero]
      | [.rcOffNext, .const64 c], h' => cases h'; rfl
      | [.const64 c, .rcOffNext], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, eq_comm]
    · match args, h with
      | [.subNext c, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, bne, bv64_sub_eq_zero]
      | [.const64 z, .subNext c], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, bne, eq_comm (a := 0#64), bv64_sub_eq_zero]
      | [.rcOffNext, .const64 c], h' => cases h'; rfl
      | [.const64 c, .rcOffNext], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          KVal.denote, bne, eq_comm]
    · match args, h with
      | [.rcOffNext, .const64 _], h' => cases h'; rfl
    · match args, h with
      | [.subNext c, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'; rfl
  | ovf p w =>
    cases p <;> cases w <;> simp only [simKeccakPure] at h <;> try cases h
    match args, h with | [.rcOffNext, .const64 _], h' => cases h'; rfl
  | boolNot =>
    dsimp only [simKeccakPure] at h
    match args, h with
    | [.cmpEqNext c], h' => cases h'; rfl
    | [.cmpNeNext c], h' =>
      cases h'; simp [evalCorePureOp, ProofLib.V4.argAt, KVal.denote, bne]
  | _ => cases h

/-- Symbolic transfer function for V5 NEON `Op.isaRaw` ops in `Keccak-f[1600]` loops. -/
@[expose] def simKeccakRaw (r : RawId) (args : List KVal) : Option KVal :=
  if r == 0x137 then
    match args with | [.rcVal64] => some (.v128 .rc) | _ => none
  else if r == 0x383 then
    match args with | [.v128 a, .v128 b] => some (.v128 (mkXor a b)) | _ => none
  else if r == 0x323 then
    match args with | [.v128 a, .v128 b] => some (.v128 (.bic a b)) | _ => none
  else if r == 0x343 then
    match args with | [.v128 a, .v128 b] => some (.v128 (mkOr a b)) | _ => none
  else if r == 0x370 then
    match args with | [.v128 a, .v128 b] => some (.v128 (.add2d a b)) | _ => none
  else if Nat.ble 0x6800 r && Nat.blt r 0x7000 && r % 32 == 10 then
    match args with | [.v128 a] => some (.v128 (.shl2d ((r - 0x6800) / 32) a)) | _ => none
  else if Nat.ble 0x7800 r && Nat.blt r 0x8000 && r % 32 == 2 then
    match args with | [.v128 vd, .v128 vn] => some (.v128 (mkUsra (64 - (r - 0x7800) / 32) vd vn)) | _ => none
  else none

private theorem simKeccakRaw_sound (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val)
    {r : Nat} {args : List KVal} {res : KVal}
    (h : simKeccakRaw r args = some res) :
    0x100 ≤ r ∧ r ≠ 0x118 ∧
    (∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys)) ∧
    arm64RawSimdEval r (args.map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) =
      some [res.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals] := by
  unfold simKeccakRaw at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  · rw [eq_of_beq h1]
    match args, h with
    | [.rcVal64], h' =>
      cases h'
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simpa [KVal.denote, KExpr.eval] using arm64RawSimdEval_ld1r2d rcVal
  · rw [eq_of_beq h2]
    match args, h with
    | [.v128 a, .v128 b], h' =>
      cases h'
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simp only [List.map, KVal.denote, eval_mkXor]
      have hk : (SimdRawKey.threeSame true true 0#2 3#5).toRawId = 0x383 := rfl
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
      have hv : ProofLib.Arm64.V4.simdThreeSameValid true true 0#2 3#5 = true := by decide
      have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd true 0#2 3#5 = false := by decide
      simp only [hv, hr, ↓reduceIte, Bool.false_eq_true, evalSimdThreeSameVal]
      simp []
  · rw [eq_of_beq h3]
    match args, h with
    | [.v128 a, .v128 b], h' =>
      cases h'
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simp only [List.map, KVal.denote]
      have hk : (SimdRawKey.threeSame true false 1#2 3#5).toRawId = 0x323 := rfl
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
      have hv : ProofLib.Arm64.V4.simdThreeSameValid true false 1#2 3#5 = true := by decide
      have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd false 1#2 3#5 = false := by decide
      simp only [hv, hr, ↓reduceIte, Bool.false_eq_true, evalSimdThreeSameVal]
      simp [KExpr.eval]
  · rw [eq_of_beq h4]
    match args, h with
    | [.v128 a, .v128 b], h' =>
      cases h'
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simp only [List.map, KVal.denote, eval_mkOr]
      have hk : (SimdRawKey.threeSame true false 2#2 3#5).toRawId = 0x343 := rfl
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
      have hv : ProofLib.Arm64.V4.simdThreeSameValid true false 2#2 3#5 = true := by decide
      have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd false 2#2 3#5 = false := by decide
      simp only [hv, hr, ↓reduceIte, Bool.false_eq_true, evalSimdThreeSameVal]
      simp []
  · rw [eq_of_beq h5]
    match args, h with
    | [.v128 a, .v128 b], h' =>
      cases h'
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simpa [KVal.denote, KExpr.eval] using arm64RawSimdEval_add2d _ _
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h6
    rcases h6 with ⟨⟨hlo, hhi⟩, hmod⟩
    match args, h with
    | [.v128 a], h' =>
      cases h'
      obtain ⟨hev, htbl⟩ := arm64RawSimdEval_shl2d hlo hhi hmod (a.eval lanes scr rcVal)
      exact ⟨by omega, by omega, htbl, hev⟩
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h7
    rcases h7 with ⟨⟨hlo, hhi⟩, hmod⟩
    match args, h with
    | [.v128 vd, .v128 vn], h' =>
      cases h'
      obtain ⟨hev, htbl⟩ := arm64RawSimdEval_usra2d hlo hhi hmod
        (vd.eval lanes scr rcVal) (vn.eval lanes scr rcVal)
      refine ⟨by omega, by omega, htbl, ?_⟩
      simpa [KVal.denote, eval_mkUsra] using hev

/-- Remove the first slot matching offset `off`, returning its value and remaining slots. -/
@[expose] def slotPull {α : Type} (off : BitVec 64) :
    List (BitVec 64 × α) → Option (α × List (BitVec 64 × α))
  | [] => none
  | (k, v) :: rest =>
    if k == off then some (v, rest)
    else (slotPull off rest).map fun (v', rem) => (v', (k, v) :: rem)

/-- Separating conjunction of all 16-byte stack slots in `slots`. -/
@[expose] def slotsProp (ab0 : BitVec 64) (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) :
    List (BitVec 64 × KExpr) → SepProp
  | [] => emp
  | (off, e) :: rest =>
    ptsTo (ab0 + off) .full (leBytes128 (e.eval lanes scr rcVal)) ∗
    slotsProp ab0 lanes scr rcVal rest

private theorem slotsProp_pull (ab0 : BitVec 64) (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    {off : BitVec 64} {slots rem : List (BitVec 64 × KExpr)} {e : KExpr}
    (hpull : slotPull off slots = some (e, rem)) :
    slotsProp ab0 lanes scr rcVal slots =
      (ptsTo (ab0 + off) .full (leBytes128 (e.eval lanes scr rcVal)) ∗
       slotsProp ab0 lanes scr rcVal rem) := by
  induction slots generalizing rem with
  | nil => simp [slotPull] at hpull
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold slotPull at hpull
    split at hpull
    · next heq =>
      have hk : k = off := eq_of_beq heq
      injection hpull with hpair
      have hv : v = e := congrArg Prod.fst hpair
      have hr : tl = rem := congrArg Prod.snd hpair
      subst hk; subst hv; subst hr; rfl
    · cases htl : slotPull off tl with
      | none => simp [htl] at hpull
      | some p =>
        rcases p with ⟨e', rem'⟩
        simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpull
        rcases hpull with ⟨rfl, rfl⟩
        simp only [slotsProp, ih htl]
        rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo (ab0 + k) _ _),
          AtomSep.sepConj_assoc]

/-- Symbolic stepper for a list of V5 `Op`s inside a `Keccak-f[1600]` round block. -/
@[expose] def simKeccakOps :
    List Op → List KVal → List (BitVec 64 × KExpr) →
      Option (List KVal × List (BitVec 64 × KExpr))
  | [], env, slots => some (env, slots)
  | op :: rest, env, slots =>
    match op with
    | .pure pOp argIdxs =>
      match simKeccakPure pOp (argIdxs.map (kEnvGet env)) with
      | some v => simKeccakOps rest (v :: env) slots
      | none => none
    | .isaRaw r argIdxs =>
      match simKeccakRaw r (argIdxs.map (kEnvGet env)) with
      | some v => simKeccakOps rest (v :: env) slots
      | none => none
    | .load .w64 addrIdx =>
      match kEnvGet env addrIdx with
      | .rcPtr => simKeccakOps rest (.rcVal64 :: env) slots
      | _ => none
    | .load .w128 addrIdx =>
      match kEnvGet env addrIdx with
      | .ab off =>
        match slotPull off slots with
        | some (e, _) => simKeccakOps rest (.v128 e :: env) slots
        | none => none
      | _ => none
    | .store .w128 addrIdx valIdx =>
      match kEnvGet env addrIdx, kEnvGet env valIdx with
      | .ab off, .v128 eNew =>
        match slotPull off slots with
        | some (_, rem) => simKeccakOps rest env ((off, eNew) :: rem)
        | none => none
      | _, _ => none
    | _ => none

private theorem map_kEnvGet_eq_envGetList (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val)
    (env : List KVal) (idxs : List Nat) :
    (idxs.map (kEnvGet env)).map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals) =
      envGetList (env.map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) idxs := by
  induction idxs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, envGetList, ih, denote_kEnvGet]

private theorem wpOps_of_simKeccakOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rcBaseAddr rcOffVal rcVal : BitVec 64}
    {lanes scr : Nat → BitVec 128} {passVals : List Val}
    {ops : List Op} {env env' : List KVal} {slots slots' : List (BitVec 64 × KExpr)}
    {K : List Val → SepProp}
    (hsim : simKeccakOps ops env slots = some (env', slots')) :
    (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
     slotsProp (ab 0) lanes scr rcVal slots ∗
     (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
      slotsProp (ab 0) lanes scr rcVal slots' -∗
      K (env'.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)))) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops
      (env.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)) K := by
  induction ops generalizing env slots with
  | nil =>
    simp only [simKeccakOps, Option.some.injEq, Prod.mk.injEq] at hsim; rcases hsim with ⟨rfl, rfl⟩
    refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
    ipm enter as [hrc, hslots, hK]; ipm goal apply hyp hK; ipm frame
  | cons op rest ih =>
    match op, hsim with
    | .pure pOp argIdxs, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i v hp
      have heval := simKeccakPure_sound envCtx.symAddr ab cfg.tlsBase
        rcBaseAddr rcOffVal rcVal lanes scr passVals hp
      rw [map_kEnvGet_eq_envGetList] at heval
      exact ProofLib.Arm64.V4.wpOps_cons_pure_val_erased heval (ih hsim)
    | .isaRaw r argIdxs, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i v hr
      obtain ⟨hge, hne, ⟨eff, timing, retTys, htbl⟩, hev⟩ :=
        simKeccakRaw_sound (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals hr
      rw [map_kEnvGet_eq_envGetList] at hev
      exact ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 hge hne htbl rfl hev (ih hsim)
    | .load .w64 addrIdx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i ha
      refine ProofLib.Arm64.V4.wpOps_cons_load_val_erased
        (by rw [denote_kEnvGet, ha]; rfl) (AtomSep.Pure.leBytes64_length rcVal)
        (ProofLib.V4.Tactics.val_decodeLE_w64 rcVal) ?_
      exact Entails.trans (by sep_perm) (ih hsim)
    | .load .w128 addrIdx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i off ha; split at hsim <;> try cases hsim
      rename_i e rem hp
      have hsp := slotsProp_pull (ab 0) lanes scr rcVal hp
      refine Entails.trans (by rw [hsp]; sep_perm)
        (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (w := .w128)
          (addr := ab 0 + off) (dq := .full) (bs := leBytes128 (e.eval lanes scr rcVal))
          (P := ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
            slotsProp (ab 0) lanes scr rcVal rem ∗
            (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
             slotsProp (ab 0) lanes scr rcVal slots' -∗
             K (env'.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals))))
          (by rw [denote_kEnvGet, ha]; rfl) (AtomSep.Pure.leBytes128_length _)
          (ProofLib.V4.Tactics.val_decodeLE_w128 _)
          (Entails.trans (by rw [hsp]; sep_perm) (ih hsim)))
    | .store .w128 addrIdx valIdx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i off eNew ha hv; split at hsim <;> try cases hsim
      rename_i eOld rem hp
      have hsp := slotsProp_pull (ab 0) lanes scr rcVal hp
      refine Entails.trans (by rw [hsp]; sep_perm)
        (ProofLib.Arm64.V4.wpOps_cons_store_full_erased (w := .w128)
          (addr := ab 0 + off) (oldBs := leBytes128 (eOld.eval lanes scr rcVal))
          (P := ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
            slotsProp (ab 0) lanes scr rcVal rem ∗
            (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
             slotsProp (ab 0) lanes scr rcVal slots' -∗
             K (env'.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals))))
          (by rw [denote_kEnvGet, ha]; rfl) (AtomSep.Pure.leBytes128_length _) ?_)
      rw [denote_kEnvGet, hv]; dsimp only [KVal.denote]
      rw [ProofLib.V4.Tactics.val_encodeLE_w128]
      exact Entails.trans (by dsimp only [slotsProp]; sep_perm) (ih hsim)

/-! ## 4. Loop Specification, Multi-Block Decidable Checker, & 24-Round Master Theorem -/

/-- Existentially quantified 16-byte initialized stack scratch slot. -/
@[expose] def scratchSlot128 (addr : BitVec 64) : SepProp :=
  ∃ₛ v : BitVec 128, ptsTo addr .full (leBytes128 v)

theorem ptsTo_to_scratchSlot128 (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (leBytes128 v) ⊢ scratchSlot128 addr :=
  AtomSep.sepExists_intro (fun y => ptsTo addr .full (leBytes128 y)) v

theorem scratchSlot128_bupd_uninit (addr : BitVec 64) :
    scratchSlot128 addr ⊢ |==> ptsToUninit addr 16 := by
  unfold scratchSlot128
  exact AtomSep.sepExists_elim fun v => by
    rw [← AtomSep.Pure.leBytes128_length v]; exact AtomSep.ptsTo_uninit_of_full addr (leBytes128 v)

/-- Block-parameter descriptor for a `Keccak-f[1600]` loop header. -/
inductive KParamDesc where
  | lane (k : Nat) | rcBase | rcOff | abOff (off : BitVec 64) | pass (idx : Nat)

/-- Exit-argument descriptor for the exit edge of a `Keccak-f[1600]` loop. -/
inductive KExitDesc where
  | lane (k : Nat) | rcBase | abOff (off : BitVec 64) | pass (idx : Nat)

/-- Declarative specification of a 24-round `Keccak-f[1600]` V5 loop. -/
structure KeccakLoopSpec where
  params : List KParamDesc
  slots : List (BitVec 64 × Option Nat)
  exitArgs : List KExitDesc

/-- Evaluate loop-header parameter list for states `(s0, s1)`, alloca base `ab0`, and round offset `rcOffVal`. -/
@[expose] def evalLoopParams (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (rcBaseAddr rcOffVal : BitVec 64) (passVals : List Val) : List KParamDesc → List Val
  | [] => []
  | .lane k :: rest =>
    .v128 (dualLane s0 s1 k) :: evalLoopParams ab0 s0 s1 rcBaseAddr rcOffVal passVals rest
  | .rcBase :: rest =>
    .int .w64 rcBaseAddr :: evalLoopParams ab0 s0 s1 rcBaseAddr rcOffVal passVals rest
  | .rcOff :: rest =>
    .int .w64 rcOffVal :: evalLoopParams ab0 s0 s1 rcBaseAddr rcOffVal passVals rest
  | .abOff off :: rest =>
    .int .w64 (ab0 + off) :: evalLoopParams ab0 s0 s1 rcBaseAddr rcOffVal passVals rest
  | .pass i :: rest =>
    passVals.getD i (.int .w64 0#64) :: evalLoopParams ab0 s0 s1 rcBaseAddr rcOffVal passVals rest

/-- Evaluate exit-edge argument list for final states `(s0, s1)`. -/
@[expose] def evalLoopExitArgs (ab0 : BitVec 64) (s0 s1 : KeccakState) (rcBaseAddr : BitVec 64)
    (passVals : List Val) : List KExitDesc → List Val
  | [] => []
  | .lane k :: rest =>
    .v128 (dualLane s0 s1 k) :: evalLoopExitArgs ab0 s0 s1 rcBaseAddr passVals rest
  | .rcBase :: rest =>
    .int .w64 rcBaseAddr :: evalLoopExitArgs ab0 s0 s1 rcBaseAddr passVals rest
  | .abOff off :: rest =>
    .int .w64 (ab0 + off) :: evalLoopExitArgs ab0 s0 s1 rcBaseAddr passVals rest
  | .pass i :: rest =>
    passVals.getD i (.int .w64 0#64) :: evalLoopExitArgs ab0 s0 s1 rcBaseAddr passVals rest

/-- Spatial predicate for all 16-byte loop slots (live lanes + existential scratches). -/
@[expose] def loopSlotsProp (ab0 : BitVec 64) (s0 s1 : KeccakState) :
    List (BitVec 64 × Option Nat) → SepProp
  | [] => emp
  | (off, some k) :: rest =>
    ptsTo (ab0 + off) .full (leBytes128 (dualLane s0 s1 k)) ∗ loopSlotsProp ab0 s0 s1 rest
  | (off, none) :: rest =>
    scratchSlot128 (ab0 + off) ∗ loopSlotsProp ab0 s0 s1 rest

/-- Build initial abstract `KVal` for a loop parameter. -/
@[expose] def KParamDesc.initKVal : KParamDesc → KVal
  | .lane k => .v128 (.var k)
  | .rcBase => .rcBase
  | .rcOff => .rcOff
  | .abOff off => .ab off
  | .pass i => .pass i

/-- Expected post-round abstract `KVal` for a loop back-edge parameter. -/
@[expose] def KParamDesc.nextKVal : KParamDesc → KVal
  | .lane k => .v128 (keccakSpecRound k)
  | .rcBase => .rcBase
  | .rcOff => .rcOffNext
  | .abOff off => .ab off
  | .pass i => .pass i

/-- Expected post-round abstract `KVal` for a loop exit-edge argument. -/
@[expose] def KExitDesc.nextKVal : KExitDesc → KVal
  | .lane k => .v128 (keccakSpecRound k)
  | .rcBase => .rcBase
  | .abOff off => .ab off
  | .pass i => .pass i

/-- Build initial symbolic stack slots (assigning distinct scratch IDs `0, 1, ...`). -/
@[expose] def initSymSlots (nextId : Nat) :
    List (BitVec 64 × Option Nat) → List (BitVec 64 × KExpr)
  | [] => []
  | (off, some k) :: rest => (off, .var k) :: initSymSlots nextId rest
  | (off, none) :: rest => (off, .scratch nextId) :: initSymSlots (nextId + 1) rest

/-- Check that every lane index in `spec` is `< 25`. -/
@[expose] def checkLaneBounds (spec : KeccakLoopSpec) : Bool :=
  spec.params.all (fun | .lane k => Nat.blt k 25 | _ => true) &&
  spec.slots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) &&
  spec.exitArgs.all (fun | .lane k => Nat.blt k 25 | _ => true)

/-- Check that final symbolic slots match `spec.slots` with every live lane updated to `keccakSpecRound k`. -/
@[expose] def checkFinalSlots :
    List (BitVec 64 × Option Nat) → List (BitVec 64 × KExpr) → Bool
  | [], cur => cur.isEmpty
  | (off, optLane) :: rest, cur =>
    match slotPull off cur with
    | none => false
    | some (e, rem) =>
      (match optLane with | none => true | some k => e == keccakSpecRound k) &&
      checkFinalSlots rest rem

/-- Follow a `.br`-chain of split round blocks up to the terminating `.condBr` back-edge/exit. -/
@[expose] def simKeccakChain (fn : V4Fn) (hdrBid exitBid : BlockId) (spec : KeccakLoopSpec) :
    Nat → BlockId → List KVal → List (BitVec 64 × KExpr) → Bool
  | 0, _, _, _ => false
  | fuel + 1, bid, env, slots =>
    match fn.blocks[bid]? with
    | none => false
    | some blk =>
      match simKeccakOps blk.ops env slots with
      | none => false
      | some (env', slots') =>
        match blk.term with
        | .br tgt argIdxs =>
          simKeccakChain fn hdrBid exitBid spec fuel tgt (argIdxs.map (kEnvGet env')).reverse slots'
        | .condBr cIdx tBid tArgs fBid fArgs =>
          (tBid == hdrBid) && (fBid == exitBid) &&
          (kEnvGet env' cIdx == .cmpNeNext 0xc0#64) &&
          (tArgs.map (kEnvGet env') == spec.params.map KParamDesc.nextKVal) &&
          (fArgs.map (kEnvGet env') == spec.exitArgs.map KExitDesc.nextKVal) &&
          checkFinalSlots spec.slots slots'
        | _ => false

/-- Pure decidable checker verifying that `fn` starting at `bid` implements 1 round of `Keccak-f[1600]`
    (across any 64-insn block splits) with `0xc0` (`24 * 8`) loop termination and exact exit args. -/
@[expose] def checkKeccakLoop (fn : V4Fn) (bid exitBid : BlockId) (spec : KeccakLoopSpec)
    (fuel : Nat := 8) : Bool :=
  checkLaneBounds spec &&
  simKeccakChain fn bid exitBid spec fuel bid (spec.params.map KParamDesc.initKVal).reverse
    (initSymSlots 0 spec.slots)

private theorem map_denote_initKVal (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val)
    (ps : List KParamDesc) :
    (ps.map KParamDesc.initKVal).map
        (KVal.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopParams ab0 s0 s1 rcBaseAddr rcOffVal passVals ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => cases p <;> simp [KParamDesc.initKVal, KVal.denote, KExpr.eval, evalLoopParams, ih]

private theorem map_denote_nextKVal (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val)
    (ps : List KParamDesc) (hbd : ps.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    (ps.map KParamDesc.nextKVal).map
        (KVal.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopParams ab0 (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
        rcBaseAddr (rcOffVal + 8#64) passVals ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    cases p with
    | lane k =>
      simp only [Nat.blt_eq] at hbd
      simp only [List.map_cons, KParamDesc.nextKVal, KVal.denote, evalLoopParams,
        eval_keccakSpecRound s0 s1 scr rcVal hbd.1, ih hbd.2]
    | rcBase | rcOff | abOff _ | pass _ =>
      simp [KParamDesc.nextKVal, KVal.denote, evalLoopParams, ih hbd.2]

private theorem map_denote_exitKVal (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val)
    (es : List KExitDesc) (hbd : es.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    (es.map KExitDesc.nextKVal).map
        (KVal.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopExitArgs ab0 (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
        rcBaseAddr passVals es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    cases e with
    | lane k =>
      simp only [Nat.blt_eq] at hbd
      simp only [List.map_cons, KExitDesc.nextKVal, KVal.denote, evalLoopExitArgs,
        eval_keccakSpecRound s0 s1 scr rcVal hbd.1, ih hbd.2]
    | rcBase | abOff _ | pass _ =>
      simp [KExitDesc.nextKVal, KVal.denote, evalLoopExitArgs, ih hbd.2]

private theorem slotsProp_of_checkFinalSlots (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (specSlots : List (BitVec 64 × Option Nat)) (cur : List (BitVec 64 × KExpr))
    (hbd : specSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true)
    (hchk : checkFinalSlots specSlots cur = true) :
    slotsProp ab0 (dualLane s0 s1) scr rcVal cur ⊢
      loopSlotsProp ab0 (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) specSlots := by
  induction specSlots generalizing cur with
  | nil => cases cur with | nil => exact Entails.rfl | cons _ _ => simp [checkFinalSlots] at hchk
  | cons hd tl ih =>
    rcases hd with ⟨off, optLane⟩; simp only [List.all_cons, Bool.and_eq_true] at hbd
    unfold checkFinalSlots at hchk
    cases hp : slotPull off cur with
    | none => simp [hp] at hchk
    | some p =>
      rcases p with ⟨e, rem⟩; simp only [hp, Bool.and_eq_true] at hchk
      rw [slotsProp_pull ab0 (dualLane s0 s1) scr rcVal hp]
      cases optLane with
      | none => exact AtomSep.sepConj_mono (ptsTo_to_scratchSlot128 (ab0 + off) _) (ih rem hbd.2 hchk.2)
      | some k =>
        simp only [Nat.blt_eq] at hbd; rw [eq_of_beq hchk.1]
        dsimp only [loopSlotsProp]; rw [eval_keccakSpecRound s0 s1 scr rcVal hbd.1]
        exact AtomSep.sepConj_mono Entails.rfl (ih rem hbd.2 hchk.2)

private theorem open_loopSlotsProp {P : SepProp} (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (rcVal : BitVec 64) (specSlots : List (BitVec 64 × Option Nat)) (nextId : Nat)
    (scr0 : Nat → BitVec 128)
    (hbody : ∀ scr : Nat → BitVec 128,
      (∀ id, id < nextId → scr id = scr0 id) →
      slotsProp ab0 (dualLane s0 s1) scr rcVal (initSymSlots nextId specSlots) ⊢ P) :
    loopSlotsProp ab0 s0 s1 specSlots ⊢ P := by
  induction specSlots generalizing P nextId scr0 with
  | nil => exact hbody scr0 (fun _ _ => rfl)
  | cons hd tl ih =>
    rcases hd with ⟨off, optLane⟩
    cases optLane with
    | some k =>
      dsimp only [loopSlotsProp]; ipm enter as [h1, hrest]
      ipm have hrun consuming hrest by ih nextId scr0 (fun scr hscr => by
        ipm enter as htl; ipm intro hhd; ipm goal apply by hbody scr hscr
        dsimp only [initSymSlots, slotsProp, KExpr.eval]; ipm frame)
        (P := ptsTo (ab0 + off) .full (leBytes128 (dualLane s0 s1 k)) -∗ P)
      ipm goal apply hyp hrun; ipm goal exact h1
    | none =>
      dsimp only [loopSlotsProp, scratchSlot128]; ipm enter as [exists v, h1, hrest]
      ipm have hrun consuming hrest by ih (nextId + 1) (fun id => if id = nextId then v else scr0 id)
        (fun scr hscr => by
          ipm enter as htl; ipm intro hhd
          have hspec := hbody scr (fun id hid => by
            have h1 := hscr id (Nat.lt_trans hid (Nat.lt_succ_self nextId))
            simpa [show id ≠ nextId by omega] using h1)
          dsimp only [initSymSlots, slotsProp, KExpr.eval] at hspec
          rw [show scr nextId = v by simpa using hscr nextId (Nat.lt_succ_self nextId)] at hspec
          ipm goal apply by hspec; ipm frame)
        (P := ptsTo (ab0 + off) .full (leBytes128 v) -∗ P)
      ipm goal apply hyp hrun; ipm goal exact h1

private theorem simKeccakChain_sound
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {hdrBid exitBid : BlockId} {spec : KeccakLoopSpec}
    (hbdP : spec.params.all (fun | .lane k => Nat.blt k 25 | _ => true) = true)
    (hbdS : spec.slots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true)
    (hbdE : spec.exitArgs.all (fun | .lane k => Nat.blt k 25 | _ => true) = true)
    {rcBaseAddr rcOffVal rcVal : BitVec 64} {s0 s1 : KeccakState}
    {scr : Nat → BitVec 128} {passVals : List Val} :
    ∀ (fuel : Nat) (bid : BlockId) (sargs : List KVal) (slots : List (BitVec 64 × KExpr)),
      simKeccakChain fn hdrBid exitBid spec fuel bid sargs.reverse slots = true →
      (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
       slotsProp (ab 0) (dualLane s0 s1) scr rcVal slots ∗
       (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
        loopSlotsProp (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) spec.slots -∗
        if (rcOffVal + 8#64) != 0xc0#64 then
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit hdrBid
            (evalLoopParams (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
              rcBaseAddr (rcOffVal + 8#64) passVals spec.params)
        else
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
            (evalLoopExitArgs (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
              rcBaseAddr passVals spec.exitArgs))) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid
        (sargs.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals))
  | 0, _, _, _, hchk => by simp [simKeccakChain] at hchk
  | fuel + 1, bid, sargs, slots, hchk => by
    simp only [simKeccakChain] at hchk
    cases hblk : fn.blocks[bid]? with
    | none => simp [hblk] at hchk
    | some blk =>
      simp only [hblk] at hchk
      cases hsim : simKeccakOps blk.ops sargs.reverse slots with
      | none => simp [hsim] at hchk
      | some st =>
        rcases st with ⟨env', slots'⟩
        simp only [hsim] at hchk
        rw [← ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
        refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased hblk ?_
        rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails, ← List.map_reverse]
        ipm enter as [hrc, hslots, hcont]
        ipm goal apply by wpOps_of_simKeccakOps hsim
        ipm goal split left [hrc]; · ipm goal exact hrc
        ipm goal split left [hslots]; · ipm goal exact hslots
        ipm intro [hrc, hslots']
        cases hterm : blk.term with
        | br tgt argIdxs =>
          simp only [hterm] at hchk
          ipm exit
          rw [← ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
          refine ProofLib.V4.Tactics.wpTerm_br_erased ?_
          rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails, ← map_kEnvGet_eq_envGetList]
          ipm enter as [_, [hcont, hrc], hslots']
          ipm goal apply by simKeccakChain_sound hbdP hbdS hbdE fuel tgt (argIdxs.map (kEnvGet env')) slots' hchk
          ipm frame
        | condBr cIdx tBid tArgs fBid fArgs =>
          simp only [hterm, Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨rfl, rfl⟩, hc⟩, htargs⟩, hfargs⟩, hfinalSlots⟩
          ipm exit
          rw [← ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
          refine ProofLib.V4.Tactics.wpTerm_condBr_split_erased ?_ ?_ <;> intro hbr
          · rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
            rw [denote_kEnvGet, hc] at hbr
            have hne : ((rcOffVal + 8#64) != 0xc0#64) = true := hbr
            rw [← map_kEnvGet_eq_envGetList, htargs, map_denote_nextKVal _ _ _ _ _ _ _ _ _ hbdP]
            simp only [hne, ↓reduceIte]
            ipm enter as [_, [hcont, hrc], hslots']
            ipm have hslotsNext consuming hslots' by
              slotsProp_of_checkFinalSlots (ab 0) s0 s1 scr rcVal spec.slots slots' hbdS hfinalSlots
            ipm goal apply hyp hcont; ipm frame
          · rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
            rw [denote_kEnvGet, hc] at hbr
            have hne : ((rcOffVal + 8#64) != 0xc0#64) = false := hbr
            rw [← map_kEnvGet_eq_envGetList, hfargs, map_denote_exitKVal _ _ _ _ _ _ _ _ _ hbdE]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            ipm enter as [_, [hcont, hrc], hslots']
            ipm have hslotsNext consuming hslots' by
              slotsProp_of_checkFinalSlots (ab 0) s0 s1 scr rcVal spec.slots slots' hbdS hfinalSlots
            ipm goal apply hyp hcont; ipm frame
        | _ => simp [hterm] at hchk

/-- Master 24-round `Keccak-f[1600]` V5 loop theorem discharged by a single `by decide +kernel` check. -/
theorem wpBlockTerm_keccak24_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {pl : LinkPlacement} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bid exitBid : BlockId} {fuel : Nat}
    (spec : KeccakLoopSpec)
    (hchk : checkKeccakLoop fn bid exitBid spec fuel = true)
    (s0 s1 : KeccakState) (passVals : List Val) :
    (RODataAtomLoaded keccakRcAtom pl ∗
     loopSlotsProp (ab 0) s0 s1 spec.slots ∗
     ((RODataAtomLoaded keccakRcAtom pl ∗
       loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) spec.slots) -∗
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
        (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1)
          (pl.atomAddr keccakRcAtom.id) passVals spec.exitArgs))) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid
      (evalLoopParams (ab 0) s0 s1 (pl.atomAddr keccakRcAtom.id) 0#64 passVals spec.params) := by
  simp only [checkKeccakLoop, checkLaneBounds, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hbdP, hbdS⟩, hbdE⟩, hchain⟩
  let rcA := pl.atomAddr keccakRcAtom.id
  let contProp := (RODataAtomLoaded keccakRcAtom pl ∗
    loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) spec.slots) -∗
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
      (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcA passVals spec.exitArgs)
  let Inv : Nat → List Val → SepProp := fun n a =>
    ∃ₛ r : Nat, ∃ₛ st0 : KeccakState, ∃ₛ st1 : KeccakState,
      ⌜r < 24 ∧ n = 24 - r ∧
        a = evalLoopParams (ab 0) st0 st1 rcA (BitVec.ofNat 64 (8 * r)) passVals spec.params ∧
        keccakRoundFrom r st0 = keccakF1600 s0 ∧ keccakRoundFrom r st1 = keccakF1600 s1⌝ ∗
      RODataAtomLoaded keccakRcAtom pl ∗ loopSlotsProp (ab 0) st0 st1 spec.slots ∗ contProp
  have hloop : ∀ n a, Inv n a ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid a := by
    intro n a
    rw [← ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
    refine ProofLib.Core.V5.wpBlockTerm_loop_gen bid Inv (fun n a ih => ?_) n a
    rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
    dsimp only [Inv]
    ipm enter as exists r, exists st0, exists st1, [pure hp, hrc, hslots, hcont]
    rcases hp with ⟨hr, hn, rfl, hfin0, hfin1⟩
    let rcVal := keccakRoundConstants.getD r 0#64
    ipm have [hrc, hrcSlot] consuming hrc by roData_keccakRc_ptsTo pl hr
    ipm have hrun consuming hslots by
      open_loopSlotsProp (ab 0) st0 st1 rcVal spec.slots 0 (fun _ => 0#128) (fun scr _ => by
        ipm enter as hslots'; ipm intro [hrc, hrcSlot, hcont]
        rw [← map_denote_initKVal (ab 0) rcA (BitVec.ofNat 64 (8 * r)) rcVal st0 st1 scr passVals spec.params]
        ipm goal apply by simKeccakChain_sound hbdP hbdS hbdE fuel bid (spec.params.map KParamDesc.initKVal) _ hchain
        ipm goal split left [hrcSlot]; · ipm goal exact hrcSlot
        ipm goal split left [hslots']; · ipm goal exact hslots'
        ipm intro [_hrcSlot, hslotsNext]
        by_cases hlast : r = 23
        · have hne : (BitVec.ofNat 64 (8 * r) + 8#64 != 0xc0#64) = false := by
            subst hlast; exact bne_0xc0_false_23
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hfin0' : keccakF1600Round st0 rcVal = keccakF1600 s0 := by
            rw [← hfin0, keccakRoundFrom_step hr st0]; simp only [hlast, rcVal]; exact (keccakRoundFrom_24 _).symm
          have hfin1' : keccakF1600Round st1 rcVal = keccakF1600 s1 := by
            rw [← hfin1, keccakRoundFrom_step hr st1]; simp only [hlast, rcVal]; exact (keccakRoundFrom_24 _).symm
          rw [hfin0', hfin1']; dsimp only [contProp] at *; ipm goal apply hyp hcont; ipm frame
        · have hr1 : r + 1 < 24 := by omega
          have hne : (BitVec.ofNat 64 (8 * r) + 8#64 != 0xc0#64) = true := bne_0xc0_true_of_lt hr1
          simp only [hne, ↓reduceIte]
          rw [bv64_eight_mul_succ]
          have hih := ih (24 - (r + 1))
            (evalLoopParams (ab 0) (keccakF1600Round st0 rcVal) (keccakF1600Round st1 rcVal)
              rcA (BitVec.ofNat 64 (8 * (r + 1))) passVals spec.params) (by omega)
          rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails] at hih
          ipm goal apply by hih
          dsimp only [Inv]
          ipm goal exists (r + 1), (keccakF1600Round st0 rcVal), (keccakF1600Round st1 rcVal)
          ipm goal split left []; · ipm goal pure; exact ⟨hr1, rfl, rfl,
            by rw [← keccakRoundFrom_step hr st0]; exact hfin0,
            by rw [← keccakRoundFrom_step hr st1]; exact hfin1⟩
          ipm frame)
      (P := (RODataAtomLoaded keccakRcAtom pl ∗
          ptsTo (rcA + BitVec.ofNat 64 (8 * r)) .discarded (leBytes64 rcVal) ∗ contProp) -∗
        wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid
          (evalLoopParams (ab 0) st0 st1 rcA (BitVec.ofNat 64 (8 * r)) passVals spec.params))
    ipm goal apply hyp hrun; ipm frame
  ipm enter as [hrc, hslots, hcont]
  ipm goal apply by hloop 24 _
  dsimp only [Inv]; ipm goal exists 0, s0, s1
  ipm goal split left []; · ipm goal pure; exact ⟨by decide, rfl, rfl, keccakRoundFrom_zero s0, keccakRoundFrom_zero s1⟩
  ipm frame

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
