/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Math
public import VerifiedLibraries.Musl.Proofs.Math.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.MathFabsV4
import VerifiedLibraries.Musl.Generated.MathInvalidV4
import VerifiedLibraries.Musl.Generated.MathXflowV4
import VerifiedLibraries.Musl.Generated.MathOflowV4
import VerifiedLibraries.Musl.Generated.MathUflowV4
import VerifiedLibraries.Musl.Generated.MathScalbnV4
import VerifiedLibraries.Musl.Generated.MathLdexpV4

/-!
# ProofLib V5 Basic `<math.h>` Proofs (`VerifiedLibraries.Musl.Proofs.Math.Basic`)

Canonical ProofLib V5 (Tier 0 `MidProg`) proofs for stock Zig 0.17.1 / musl 1.2.5 and `compiler_rt`
basic `binary64` math routines backed by out-of-source generated `NoTpidr` V4/V5 certificates:
1. `fabs` (`5` insns, `0` relocs): `fabsSpec`, `fabs_{codeAtom,atom,codeAtom_sym,sym}_ok`
2. `__math_invalid` (`3` insns, `0` relocs): `mathInvalidSpec`, `mathInvalidNaNSpec`,
   `mathInvalid_{codeAtom,atom,codeAtom_sym,sym}_ok`, `mathInvalid_isNaN_*`
3. `__math_xflow` (`5` insns, `0` relocs): `mathXflowSpec`,
   `mathXflow_{codeAtom,atom,codeAtom_sym,sym}_ok`
4. `__math_oflow` (`3` insns, `1` tail-call reloc to `__math_xflow`): `mathOflowSpec`,
   parametric `mathOflow_of_xflow_*` + turnkey bundled `mathOflow_{codeAtom,codeAtom_sym}_ok`
5. `__math_uflow` (`3` insns, `1` tail-call reloc to `__math_xflow`): `mathUflowSpec`,
   parametric `mathUflow_of_xflow_*` + turnkey bundled `mathUflow_{codeAtom,codeAtom_sym}_ok`
6. `scalbn` (`35` insns, `0` relocs): `scalbnSpec`, `scalbn_{codeAtom,atom,codeAtom_sym,sym}_ok`
7. `ldexp` (`1` insn, `1` tail-call reloc to `scalbn`): `ldexpSpec`,
   parametric `ldexp_of_scalbn_*` + turnkey bundled `ldexp_{codeAtom,codeAtom_sym}_ok`

Also exports bit-exact pure-to-ISA bridges `f64{Add,Sub,Mul,Div}Arm_eq_fp{Add,Sub,Mul,Div}64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Math

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.MathFabsV4
open VerifiedLibraries.Musl.Generated.MathInvalidV4
open VerifiedLibraries.Musl.Generated.MathXflowV4
open VerifiedLibraries.Musl.Generated.MathOflowV4
open VerifiedLibraries.Musl.Generated.MathUflowV4
open VerifiedLibraries.Musl.Generated.MathScalbnV4
open VerifiedLibraries.Musl.Generated.MathLdexpV4

/-! ## 1. Pure-to-ISA IEEE-754 `binary64` Bridges -/

private theorem fpProcessNaNs2_eq_map_fst (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) :
    fpProcessNaNs2 fmt a b = (Arm64.processNaNs2 fmt a b).map Prod.fst := by
  unfold fpProcessNaNs2 Arm64.processNaNs2
  cases fmt.unpackFp a with
  | nan s =>
    cases s
    · cases fmt.unpackFp b with
      | nan s' => cases s' <;> rfl
      | inf _ | zero _ | finite _ _ _ => rfl
    · cases fmt.unpackFp b <;> rfl
  | inf _ | zero _ | finite _ _ _ =>
    cases fmt.unpackFp b with
    | nan s' => cases s' <;> rfl
    | inf _ | zero _ | finite _ _ _ => rfl

private theorem fpRoundDyadicRN_eq_fst (fmt : AsmCore.FpFormat) (sign : Bool) (sig : Nat)
    (exp2 : Int) (stickyIn : Bool) :
    fpRoundDyadicRN fmt sign sig exp2 stickyIn =
      (Arm64.roundDyadic fmt .RNE sign sig exp2 stickyIn).1 := by
  unfold fpRoundDyadicRN Arm64.roundDyadic
  by_cases h0 : (sig == 0 && !stickyIn) = true
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hAux : ∀ {a : Prop} [Decidable a] {b : Prop} [Decidable b] (x y z : Nat)
        (f1 f2 : BitVec 32),
        (if a then x else if b then y else z) =
          (if a then (x, f1) else if b then (y, f2) else (z, f2)).1 :=
      fun {a} _ {b} _ _ _ _ _ _ => by by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
    exact hAux _ _ _ _ _

private theorem fpAddFiniteDyadicRN_eq_fst (fmt : AsmCore.FpFormat)
    (signA : Bool) (sigA : Nat) (expA : Int)
    (signB : Bool) (sigB : Nat) (expB : Int) :
    fpAddFiniteDyadicRN fmt signA sigA expA signB sigB expB =
      (Arm64.addFiniteDyadic fmt .RNE signA sigA expA signB sigB expB).1 := by
  unfold fpAddFiniteDyadicRN Arm64.addFiniteDyadic
  dsimp only
  generalize
    (if expA ≥ expB then (signA, sigA, expA, signB, sigB, expB)
     else (signB, sigB, expB, signA, sigA, expA)) = p
  rcases p with ⟨s1, m1, e1, s2, m2, e2⟩
  dsimp only
  generalize
    (if (e1 - e2).toNat ≤ 2 * fmt.fracBits + 6 then (m1 <<< (e1 - e2).toNat, m2, e2, false)
     else
       let rshift := (e1 - e2).toNat - (2 * fmt.fracBits + 6)
       (m1 <<< (2 * fmt.fracBits + 6),
        if rshift > 256 then 0 else m2 >>> rshift,
        e1 - Int.ofNat (2 * fmt.fracBits + 6),
        if rshift > 256 then m2 != 0 else (m2 &&& ((1 <<< rshift) - 1)) != 0)) = q
  rcases q with ⟨m1A, m2A, eA, st⟩
  dsimp only
  split
  · exact fpRoundDyadicRN_eq_fst ..
  · split
    · split
      · rfl
      · split <;> exact fpRoundDyadicRN_eq_fst ..
    · exact fpRoundDyadicRN_eq_fst ..

private theorem fpAddRN_eq_fst (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) :
    fpAddRN fmt a b = (Arm64.fpAdd fmt .RNE a b).1 := by
  unfold fpAddRN Arm64.fpAdd
  rw [fpProcessNaNs2_eq_map_fst]
  cases Arm64.processNaNs2 fmt a b with
  | some res => rfl
  | none =>
    dsimp only [Option.map]
    cases fmt.unpackFp a with
    | inf sA =>
      cases fmt.unpackFp b with
      | inf sB => cases sA <;> cases sB <;> rfl
      | nan _ | zero _ | finite _ _ _ => rfl
    | zero sA =>
      cases fmt.unpackFp b with
      | zero sB => cases sA <;> cases sB <;> rfl
      | nan _ | inf _ | finite _ _ _ => rfl
    | finite sA sigA expA =>
      cases fmt.unpackFp b with
      | finite sB sigB expB =>
        dsimp only
        rw [fpAddFiniteDyadicRN_eq_fst]
      | nan _ | inf _ | zero _ => rfl
    | nan _ =>
      cases fmt.unpackFp b <;> rfl

private theorem fpSubRN_eq_fst (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) :
    fpSubRN fmt a b = (Arm64.fpSub fmt .RNE a b).1 := by
  unfold fpSubRN Arm64.fpSub
  rw [fpProcessNaNs2_eq_map_fst]
  cases Arm64.processNaNs2 fmt a b with
  | some res => rfl
  | none =>
    dsimp only [Option.map]
    exact fpAddRN_eq_fst fmt a (fpNegPure fmt b)

private theorem fpMulRN_eq_fst (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) :
    fpMulRN fmt a b = (Arm64.fpMul fmt .RNE a b).1 := by
  unfold fpMulRN Arm64.fpMul
  rw [fpProcessNaNs2_eq_map_fst]
  cases Arm64.processNaNs2 fmt a b with
  | some res => rfl
  | none =>
    dsimp only [Option.map]
    cases fmt.unpackFp a with
    | finite _ sigA expA =>
      cases fmt.unpackFp b with
      | finite _ sigB expB =>
        dsimp only
        rw [fpRoundDyadicRN_eq_fst]
      | nan _ | inf _ | zero _ => rfl
    | nan _ | inf _ | zero _ =>
      cases fmt.unpackFp b <;> rfl

private theorem fpDivRN_eq_fst (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) :
    fpDivRN fmt a b = (Arm64.fpDiv fmt .RNE a b).1 := by
  unfold fpDivRN Arm64.fpDiv
  rw [fpProcessNaNs2_eq_map_fst]
  cases Arm64.processNaNs2 fmt a b with
  | some res => rfl
  | none =>
    dsimp only [Option.map]
    cases fmt.unpackFp a with
    | finite _ sigA expA =>
      cases fmt.unpackFp b with
      | finite _ sigB expB =>
        dsimp only
        rw [fpRoundDyadicRN_eq_fst]
      | nan _ | inf _ | zero _ => rfl
    | nan _ | inf _ | zero _ =>
      cases fmt.unpackFp b <;> rfl

public section

/-- Bit-exact equality between pure `f64AddArm` and architectural `Arm64.fpAdd64`. -/
theorem f64AddArm_eq_fpAdd64 (a b : BitVec 64) : f64AddArm a b = Arm64.fpAdd64 a b :=
  fpAddRN_eq_fst AsmCore.fpFormat64 a b

/-- Bit-exact equality between pure `f64SubArm` and architectural `Arm64.fpSub64`. -/
theorem f64SubArm_eq_fpSub64 (a b : BitVec 64) : f64SubArm a b = Arm64.fpSub64 a b :=
  fpSubRN_eq_fst AsmCore.fpFormat64 a b

/-- Bit-exact equality between pure `f64MulArm` and architectural `Arm64.fpMul64`. -/
theorem f64MulArm_eq_fpMul64 (a b : BitVec 64) : f64MulArm a b = Arm64.fpMul64 a b :=
  fpMulRN_eq_fst AsmCore.fpFormat64 a b

/-- Bit-exact equality between pure `f64DivArm` and architectural `Arm64.fpDiv64`. -/
theorem f64DivArm_eq_fpDiv64 (a b : BitVec 64) : f64DivArm a b = Arm64.fpDiv64 a b :=
  fpDivRN_eq_fst AsmCore.fpFormat64 a b

end

private theorem evalFp1Op64_fabs (x : BitVec 64) :
    evalFp1Op64 0b000001#6 x = f64Abs x := rfl

private theorem evalFp1Op64_fneg (x : BitVec 64) :
    evalFp1Op64 0b000010#6 x = f64Neg x := rfl

private theorem evalFp2Op64_fmul (a b : BitVec 64) :
    evalFp2Op64 0b0000#4 a b = f64MulArm a b :=
  (f64MulArm_eq_fpMul64 a b).symm

private theorem evalFp2Op64_fdiv (a b : BitVec 64) :
    evalFp2Op64 0b0001#4 a b = f64DivArm a b :=
  (f64DivArm_eq_fpDiv64 a b).symm

private theorem evalFp2Op64_fsub (a b : BitVec 64) :
    evalFp2Op64 0b0011#4 a b = f64SubArm a b :=
  (f64SubArm_eq_fpSub64 a b).symm

private theorem truncate64_zeroExtend128 (x : BitVec 64) :
    (x.zeroExtend 128).truncate 64 = x := by
  ext i hi
  simp [BitVec.truncate, BitVec.zeroExtend]

/-! ## 2. Template-Matching Helpers -/

private theorem matches_fabsAtomOf (id : AtomId) :
    matchesNoRelocAtom fabsCanonAtom (fabsAtomOf id) = true := by
  simp [matchesNoRelocAtom, fabsAtomOf, fabsCanonAtom]

private theorem matches_mathInvalidAtomOf (id : AtomId) :
    matchesNoRelocAtom mathInvalidCanonAtom (mathInvalidAtomOf id) = true := by
  simp [matchesNoRelocAtom, mathInvalidAtomOf, mathInvalidCanonAtom]

private theorem matches_mathXflowAtomOf (id : AtomId) :
    matchesNoRelocAtom mathXflowCanonAtom (mathXflowAtomOf id) = true := by
  simp [matchesNoRelocAtom, mathXflowAtomOf, mathXflowCanonAtom]

private theorem matches_scalbnAtomOf (id : AtomId) :
    matchesNoRelocAtom scalbnCanonAtom (scalbnAtomOf id) = true := by
  simp [matchesNoRelocAtom, scalbnAtomOf, scalbnCanonAtom]

/-! ## 3. `fabs` (`5` insns, `stackNeed = 16`, `0` relocs) -/

public section

/-- `fabs(double x)` contract: clears the IEEE-754 sign bit of `d0` (`f64Abs`). -/
@[expose] def fabsSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = f64Abs (rb.simd.v0.truncate 64)⌝

#derive_abi_frames fabsSpec

end

private def fabsV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.v128 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.v128 v0], [.v128 r0] => ⌜r0.truncate 64 = f64Abs (v0.truncate 64)⌝
    | _, _ => ⌜False⌝

private theorem fabs_wp (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (args : List Val) :
    fabsV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := fabs_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 args (fabsV4Spec.post args) := by
  match args with
  | [.v128 v0] =>
    prog_inline
    intro ab _
    prog_steps
    simp only [fabsV4Spec, evalFp1Op64_fabs, truncate64_zeroExtend128]
    exact pure_intro trivial
  | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
    exact pure_elim False.elim

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `fabs`. -/
theorem fabs_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom fabsCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) fabsSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => pl'.atomAddr fabsCanonAtom.id) fabs_ccTable
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := fun _ => 16) (sym := 0) (ccId := 0) (fn := fabs_l2)
    (spec := fabsV4Spec) (flavor := .sysv)
    (arm64ExtSound_empty _ _ _) rfl rfl
    (fun envCtx _ _ _ _ =>
      fabs_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fabs_wp ext onExit)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- `AtomId`-parametric ProofLib V5 proof for `fabs` over `fabsAtomOf id`. -/
theorem fabs_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (fabsAtomOf id) pl) fabsSpec :=
  fabs_codeAtom_ok onExit (fabsAtomOf id) pl (matches_fabsAtomOf id)

/-- Symbol-address ProofLib V5 proof for `fabs` over any matching `CodeAtom`. -/
theorem fabs_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "fabs" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom fabsCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "fabs") ctx fabsSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (fabs_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `fabs` over `fabsAtomOf id`. -/
theorem fabs_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "fabs" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (fabsAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "fabs") ctx fabsSpec :=
  fabs_codeAtom_sym_ok hsym hcode (matches_fabsAtomOf id)

end

/-! ## 4. `__math_invalid` (`3` insns, `stackNeed = 0`, `0` relocs) -/

public section

/-- `__math_invalid(double x)` contract: returns `(x - x) / (x - x)` (`mathInvalidModel`). -/
@[expose] def mathInvalidSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = mathInvalidModel (rb.simd.v0.truncate 64)⌝

#derive_abi_frames mathInvalidSpec

/-- Corollary `AbiSpec` for `__math_invalid(double x)`: always produces a `binary64` NaN. -/
@[expose] def mathInvalidNaNSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' =>
    ⌜f64IsNaN (rb'.simd.v0.truncate 64) = true⌝

#derive_abi_frames mathInvalidNaNSpec

end

private def mathInvalidV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.v128 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.v128 v0], [.v128 r0] => ⌜r0.truncate 64 = mathInvalidModel (v0.truncate 64)⌝
    | _, _ => ⌜False⌝

private theorem mathInvalid_wp (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (args : List Val) :
    mathInvalidV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := mathInvalid_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 args (mathInvalidV4Spec.post args) := by
  match args with
  | [.v128 v0] =>
    prog_inline
    intro ab _
    prog_steps
    simp only [mathInvalidV4Spec, evalFp2Op64_fsub, evalFp2Op64_fdiv,
      truncate64_zeroExtend128, mathInvalidModel, mathInvalidModelOf]
    exact pure_intro trivial
  | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
    exact pure_elim False.elim

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `__math_invalid`. -/
theorem mathInvalid_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom mathInvalidCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) mathInvalidSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl'.atomAddr mathInvalidCanonAtom.id) mathInvalid_ccTable
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0) (fn := mathInvalid_l2)
    (spec := mathInvalidV4Spec) (flavor := .sysv)
    (arm64ExtSound_empty _ _ _) rfl rfl
    (fun envCtx _ _ _ _ =>
      mathInvalid_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (mathInvalid_wp ext onExit)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- `AtomId`-parametric ProofLib V5 proof for `__math_invalid` over `mathInvalidAtomOf id`. -/
theorem mathInvalid_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (mathInvalidAtomOf id) pl) mathInvalidSpec :=
  mathInvalid_codeAtom_ok onExit (mathInvalidAtomOf id) pl (matches_mathInvalidAtomOf id)

/-- Symbol-address ProofLib V5 proof for `__math_invalid` over any matching `CodeAtom`. -/
theorem mathInvalid_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__math_invalid" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom mathInvalidCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__math_invalid") ctx mathInvalidSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (mathInvalid_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `__math_invalid` over `mathInvalidAtomOf id`. -/
theorem mathInvalid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__math_invalid" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (mathInvalidAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__math_invalid") ctx mathInvalidSpec :=
  mathInvalid_codeAtom_sym_ok hsym hcode (matches_mathInvalidAtomOf id)

/-- `f64IsNaN` corollary for `__math_invalid` over any matching `CodeAtom`. -/
theorem mathInvalid_isNaN_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom mathInvalidCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) mathInvalidNaNSpec :=
  AbiCallOk.conseq (spec := mathInvalidSpec) (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb _ => pure_elim fun hEq => pure_intro (by rw [hEq]; exact f64IsNaN_mathInvalid _))
    (mathInvalid_codeAtom_ok onExit atom pl hMatch)

/-- `f64IsNaN` corollary for `__math_invalid` over `mathInvalidAtomOf id`. -/
theorem mathInvalid_isNaN_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (mathInvalidAtomOf id) pl) mathInvalidNaNSpec :=
  mathInvalid_isNaN_codeAtom_ok onExit (mathInvalidAtomOf id) pl (matches_mathInvalidAtomOf id)

/-- `f64IsNaN` corollary for `__math_invalid` at symbol address `"__math_invalid"`. -/
theorem mathInvalid_isNaN_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__math_invalid" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom mathInvalidCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__math_invalid") ctx mathInvalidNaNSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (mathInvalid_isNaN_codeAtom_ok onExit atom pl hMatch)

/-- `f64IsNaN` corollary for `__math_invalid` over `mathInvalidAtomOf id` at `"__math_invalid"`. -/
theorem mathInvalid_isNaN_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__math_invalid" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (mathInvalidAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__math_invalid") ctx mathInvalidNaNSpec :=
  mathInvalid_isNaN_codeAtom_sym_ok hsym hcode (matches_mathInvalidAtomOf id)

end

/-! ## 5. `__math_xflow` (`5` insns, `stackNeed = 0`, `0` relocs) -/

public section

/-- `__math_xflow(uint32_t sign, double y)` contract: returns `(sign == 0 ? y : -y) * y`. -/
@[expose] def mathXflowSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = mathXflowModel (rb.x0.truncate 32) (rb.simd.v0.truncate 64)⌝

#derive_abi_frames mathXflowSpec

end

private def mathXflowV4Spec (ccId : CallConvId := 0) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 _, .v128 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0, .v128 v0], [.v128 r0] =>
      ⌜r0.truncate 64 = mathXflowModel (x0.truncate 32) (v0.truncate 64)⌝
    | _, _ => ⌜False⌝

private theorem mathXflow_wp (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (args : List Val) :
    (mathXflowV4Spec 0).pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := mathXflow_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 args ((mathXflowV4Spec 0).post args) := by
  match args with
  | [.int .w64 x0, .v128 v0] =>
    prog_inline
    intro ab _
    prog_steps
    by_cases h : (x0.truncate 32 == 0#32) = true
    · simp only [mathXflowV4Spec, mathXflowModel, mathXflowModelOf, h, ↓reduceIte,
        evalFp2Op64_fmul, truncate64_zeroExtend128]
      exact pure_intro trivial
    · have hf : (x0.truncate 32 == 0#32) = false := Bool.eq_false_iff.mpr h
      simp only [mathXflowV4Spec, mathXflowModel, mathXflowModelOf, hf, Bool.false_eq_true,
        ↓reduceIte, evalFp1Op64_fneg, evalFp2Op64_fmul, truncate64_zeroExtend128]
      exact pure_intro trivial
  | [] | .v128 _ :: _ | .bool _ :: _ | .int _ _ :: [] | .int _ _ :: .int _ _ :: _
  | .int _ _ :: .bool _ :: _ | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: .v128 _ :: _ :: _ =>
    simp only [mathXflowV4Spec]
    exact pure_elim False.elim

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `__math_xflow`. -/
theorem mathXflow_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom mathXflowCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) mathXflowSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl'.atomAddr mathXflowCanonAtom.id) mathXflow_ccTable
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0) (fn := mathXflow_l2)
    (spec := mathXflowV4Spec 0) (flavor := .sysv)
    (arm64ExtSound_empty _ _ _) rfl rfl
    (fun envCtx _ _ _ _ =>
      mathXflow_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (mathXflow_wp ext onExit)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- `AtomId`-parametric ProofLib V5 proof for `__math_xflow` over `mathXflowAtomOf id`. -/
theorem mathXflow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (mathXflowAtomOf id) pl) mathXflowSpec :=
  mathXflow_codeAtom_ok onExit (mathXflowAtomOf id) pl (matches_mathXflowAtomOf id)

/-- Symbol-address ProofLib V5 proof for `__math_xflow` over any matching `CodeAtom`. -/
theorem mathXflow_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__math_xflow" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom mathXflowCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__math_xflow") ctx mathXflowSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (mathXflow_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `__math_xflow` over `mathXflowAtomOf id`. -/
theorem mathXflow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__math_xflow" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (mathXflowAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__math_xflow") ctx mathXflowSpec :=
  mathXflow_codeAtom_sym_ok hsym hcode (matches_mathXflowAtomOf id)

end

/-! ## 6. `__math_oflow` (`3` insns, `1` tail-call reloc to `__math_xflow`) -/

public section

/-- `__math_oflow(uint32_t sign)` contract: returns `mathOflowModel sign` (`±∞`). -/
@[expose] def mathOflowSpec (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = mathOflowModel (rb.x0.truncate 32)⌝

#derive_abi_frames mathOflowSpec

end

private def mathOflowV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.v128 r0] => ⌜r0.truncate 64 = mathOflowModel (x0.truncate 32)⌝
    | _, _ => ⌜False⌝

private theorem mathOflow_wp (symAddr : SymId → BitVec 64) (onExit : ProcessOutcome → Prop)
    (args : List Val) :
    let ext := (Arm64EnvCtx.empty symAddr mathOflow_ccTable).withCall 0 1 (mathXflowV4Spec 1)
    mathOflowV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := mathOflow_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 args (mathOflowV4Spec.post args) := by
  intro ext
  match args with
  | [.int .w64 x0] =>
    prog_inline
    intro ab _
    prog_steps
    refine arm64WpProgTerm_tailCall_ext (F := emp) (spec := mathXflowV4Spec 1)
      rfl (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        simp only [mathOflowV4Spec, mathXflowV4Spec, envGetList, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        sep_perm) ?_
    intro rets
    match rets with
    | [.v128 r0] =>
      simp only [mathXflowV4Spec, mathOflowV4Spec, mathOflowModel, envGetList, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        truncate64_zeroExtend128]
      sep_perm
    | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
      simp only [mathXflowV4Spec, envGetList, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      exact pure_sepConj_elim_left False.elim
  | [] | .v128 _ :: _ | .bool _ :: _
  | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: _ :: _ =>
    simp only [mathOflowV4Spec]
    exact pure_elim False.elim

public section

/-- Parametric ProofLib V5 proof for `__math_oflow` over any matching `CodeAtom` and
    `__math_xflow` `AbiCallOk` contract. -/
theorem mathOflow_of_xflow_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x8 = none)
    (calleeStack : Nat)
    (hXflow : AbiCallOk onExit (pl.symAddr "__math_xflow") ctx
      { mathXflowSpec with stackNeed := calleeStack })
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) mathOflowCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (mathOflowSpec calleeStack) := by
  let idMap : AtomId → AtomId := fun _ => atom.id
  let pl' := remapAtomPlacement idMap pl
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "__math_xflow" else pl.atomAddr atom.id
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr mathOflow_ccTable).withCall 0 1 (mathXflowV4Spec 1)
  have hVen' : ctx ⊢ AtomVeneersLoaded mathOflowCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => by
      simp only [mathOflowCanonAtom, List.mem_singleton] at hr
      subst hr
      simpa [pl', remapAtomPlacement, idMap] using hven)
  have hCode' : ctx ⊢ CodeAtomLoaded mathOflowCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hExtSound : Arm64ExtSound onExit ctx ext (fun _ => calleeStack) .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 1 0 1 1 false)
      (arm64ExtSound_empty _ _ _) rfl rfl
      (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 1 1 false) rfl (Nat.le_refl _)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hOk := hXflow))
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := fun _ => calleeStack) (sym := 1) (ccId := 0) (fn := mathOflow_l2)
    (spec := mathOflowV4Spec) (flavor := .sysv)
    hExtSound rfl rfl
    (fun envCtx _ _ _ hCalls => by
      have hL := mathOflow_lowerSoundWith onExit pl' ctx envCtx calleeStack (fun _ => calleeStack)
        hCode' hVen' (fun _ _ => Nat.le_refl _) (fun desc calleeCc sig spec hMem hCc hSig hCall => by
          simp only [mathOflow_hints, List.mem_singleton] at hMem
          subst hMem
          refine ⟨rfl, ?_⟩
          have hRes : ctx ⊢ FnSpecAt onExit (pl.symAddr "__math_xflow")
              (V4CallSpec.toCallSpec sig spec) :=
            hCalls 0 1 calleeCc sig spec hCc hSig hCall
          simpa [pl', remapAtomPlacement, LinkPlacement.resolveTarget] using hRes)
      have hF : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
          mathOflow_cc calleeStack .sysv mathOflow_l2 := by
        simpa [pl', remapAtomPlacement, idMap, mathOflow_hints, Nat.zero_add] using hL.forget
      exact hF)
    (mathOflow_wp symAddr onExit)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- Parametric symbol-address ProofLib V5 proof for `__math_oflow`. -/
theorem mathOflow_of_xflow_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__math_oflow" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x8 = none)
    (calleeStack : Nat)
    (hXflow : AbiCallOk onExit (pl.symAddr "__math_xflow") ctx
      { mathXflowSpec with stackNeed := calleeStack })
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) mathOflowCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__math_oflow") ctx (mathOflowSpec calleeStack) := by
  rw [hsym]
  exact mathOflow_of_xflow_codeAtom_ok atom hcode hven calleeStack hXflow hMatch

/-- Turnkey bundled ProofLib V5 proof for `__math_oflow` combining `mathOflowCanonAtom` and
    `mathXflowCanonAtom`. -/
theorem mathOflow_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (oflowAtom xflowAtom : CodeAtom) (pl : LinkPlacement)
    (hsym_xflow : pl.symAddr "__math_xflow" = pl.atomAddr xflowAtom.id)
    (hven_oflow : pl.veneerAt oflowAtom.id 0x8 = none)
    (hMatchOflow : matchesCodeAtomTemplate (fun _ => oflowAtom.id) mathOflowCanonAtom oflowAtom = true := by decide)
    (hMatchXflow : matchesNoRelocAtom mathXflowCanonAtom xflowAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr oflowAtom.id)
      (CodeAtomLoaded oflowAtom pl ∗ CodeAtomLoaded xflowAtom pl) (mathOflowSpec 0) :=
  mathOflow_of_xflow_codeAtom_ok oflowAtom (by sep_cancel) hven_oflow 0
    (mathXflow_codeAtom_sym_ok hsym_xflow (by sep_cancel) hMatchXflow) hMatchOflow

/-- Turnkey bundled symbol-address ProofLib V5 proof for `__math_oflow` combining
    `mathOflowCanonAtom` and `mathXflowCanonAtom`. -/
theorem mathOflow_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {oflowAtom xflowAtom : CodeAtom}
    (hsym_oflow : pl.symAddr "__math_oflow" = pl.atomAddr oflowAtom.id)
    (hsym_xflow : pl.symAddr "__math_xflow" = pl.atomAddr xflowAtom.id)
    (hcode_oflow : ctx ⊢ CodeAtomLoaded oflowAtom pl)
    (hcode_xflow : ctx ⊢ CodeAtomLoaded xflowAtom pl)
    (hven_oflow : pl.veneerAt oflowAtom.id 0x8 = none)
    (hMatchOflow : matchesCodeAtomTemplate (fun _ => oflowAtom.id) mathOflowCanonAtom oflowAtom = true := by decide)
    (hMatchXflow : matchesNoRelocAtom mathXflowCanonAtom xflowAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__math_oflow") ctx (mathOflowSpec 0) :=
  mathOflow_of_xflow_codeAtom_sym_ok hsym_oflow hcode_oflow hven_oflow 0
    (mathXflow_codeAtom_sym_ok hsym_xflow hcode_xflow hMatchXflow) hMatchOflow

end

/-! ## 7. `__math_uflow` (`3` insns, `1` tail-call reloc to `__math_xflow`) -/

public section

/-- `__math_uflow(uint32_t sign)` contract: returns `mathUflowModel sign` (`±0.0`). -/
@[expose] def mathUflowSpec (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = mathUflowModel (rb.x0.truncate 32)⌝

#derive_abi_frames mathUflowSpec

end

private def mathUflowV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.v128 r0] => ⌜r0.truncate 64 = mathUflowModel (x0.truncate 32)⌝
    | _, _ => ⌜False⌝

private theorem mathUflow_wp (symAddr : SymId → BitVec 64) (onExit : ProcessOutcome → Prop)
    (args : List Val) :
    let ext := (Arm64EnvCtx.empty symAddr mathUflow_ccTable).withCall 0 1 (mathXflowV4Spec 1)
    mathUflowV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := mathUflow_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 args (mathUflowV4Spec.post args) := by
  intro ext
  match args with
  | [.int .w64 x0] =>
    prog_inline
    intro ab _
    prog_steps
    refine arm64WpProgTerm_tailCall_ext (F := emp) (spec := mathXflowV4Spec 1)
      rfl (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        simp only [mathUflowV4Spec, mathXflowV4Spec, envGetList, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        sep_perm) ?_
    intro rets
    match rets with
    | [.v128 r0] =>
      simp only [mathXflowV4Spec, mathUflowV4Spec, mathUflowModel, envGetList, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        truncate64_zeroExtend128]
      sep_perm
    | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
      simp only [mathXflowV4Spec, envGetList, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      exact pure_sepConj_elim_left False.elim
  | [] | .v128 _ :: _ | .bool _ :: _
  | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: _ :: _ =>
    simp only [mathUflowV4Spec]
    exact pure_elim False.elim

public section

/-- Parametric ProofLib V5 proof for `__math_uflow` over any matching `CodeAtom` and
    `__math_xflow` `AbiCallOk` contract. -/
theorem mathUflow_of_xflow_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x8 = none)
    (calleeStack : Nat)
    (hXflow : AbiCallOk onExit (pl.symAddr "__math_xflow") ctx
      { mathXflowSpec with stackNeed := calleeStack })
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) mathUflowCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (mathUflowSpec calleeStack) := by
  let idMap : AtomId → AtomId := fun _ => atom.id
  let pl' := remapAtomPlacement idMap pl
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "__math_xflow" else pl.atomAddr atom.id
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr mathUflow_ccTable).withCall 0 1 (mathXflowV4Spec 1)
  have hVen' : ctx ⊢ AtomVeneersLoaded mathUflowCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => by
      simp only [mathUflowCanonAtom, List.mem_singleton] at hr
      subst hr
      simpa [pl', remapAtomPlacement, idMap] using hven)
  have hCode' : ctx ⊢ CodeAtomLoaded mathUflowCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hExtSound : Arm64ExtSound onExit ctx ext (fun _ => calleeStack) .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 1 0 1 1 false)
      (arm64ExtSound_empty _ _ _) rfl rfl
      (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 1 1 false) rfl (Nat.le_refl _)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hOk := hXflow))
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := fun _ => calleeStack) (sym := 1) (ccId := 0) (fn := mathUflow_l2)
    (spec := mathUflowV4Spec) (flavor := .sysv)
    hExtSound rfl rfl
    (fun envCtx _ _ _ hCalls => by
      have hL := mathUflow_lowerSoundWith onExit pl' ctx envCtx calleeStack (fun _ => calleeStack)
        hCode' hVen' (fun _ _ => Nat.le_refl _) (fun desc calleeCc sig spec hMem hCc hSig hCall => by
          simp only [mathUflow_hints, List.mem_singleton] at hMem
          subst hMem
          refine ⟨rfl, ?_⟩
          have hRes : ctx ⊢ FnSpecAt onExit (pl.symAddr "__math_xflow")
              (V4CallSpec.toCallSpec sig spec) :=
            hCalls 0 1 calleeCc sig spec hCc hSig hCall
          simpa [pl', remapAtomPlacement, LinkPlacement.resolveTarget] using hRes)
      have hF : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
          mathUflow_cc calleeStack .sysv mathUflow_l2 := by
        simpa [pl', remapAtomPlacement, idMap, mathUflow_hints, Nat.zero_add] using hL.forget
      exact hF)
    (mathUflow_wp symAddr onExit)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- Parametric symbol-address ProofLib V5 proof for `__math_uflow`. -/
theorem mathUflow_of_xflow_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__math_uflow" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x8 = none)
    (calleeStack : Nat)
    (hXflow : AbiCallOk onExit (pl.symAddr "__math_xflow") ctx
      { mathXflowSpec with stackNeed := calleeStack })
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) mathUflowCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__math_uflow") ctx (mathUflowSpec calleeStack) := by
  rw [hsym]
  exact mathUflow_of_xflow_codeAtom_ok atom hcode hven calleeStack hXflow hMatch

/-- Turnkey bundled ProofLib V5 proof for `__math_uflow` combining `mathUflowCanonAtom` and
    `mathXflowCanonAtom`. -/
theorem mathUflow_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (uflowAtom xflowAtom : CodeAtom) (pl : LinkPlacement)
    (hsym_xflow : pl.symAddr "__math_xflow" = pl.atomAddr xflowAtom.id)
    (hven_uflow : pl.veneerAt uflowAtom.id 0x8 = none)
    (hMatchUflow : matchesCodeAtomTemplate (fun _ => uflowAtom.id) mathUflowCanonAtom uflowAtom = true := by decide)
    (hMatchXflow : matchesNoRelocAtom mathXflowCanonAtom xflowAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr uflowAtom.id)
      (CodeAtomLoaded uflowAtom pl ∗ CodeAtomLoaded xflowAtom pl) (mathUflowSpec 0) :=
  mathUflow_of_xflow_codeAtom_ok uflowAtom (by sep_cancel) hven_uflow 0
    (mathXflow_codeAtom_sym_ok hsym_xflow (by sep_cancel) hMatchXflow) hMatchUflow

/-- Turnkey bundled symbol-address ProofLib V5 proof for `__math_uflow` combining
    `mathUflowCanonAtom` and `mathXflowCanonAtom`. -/
theorem mathUflow_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {uflowAtom xflowAtom : CodeAtom}
    (hsym_uflow : pl.symAddr "__math_uflow" = pl.atomAddr uflowAtom.id)
    (hsym_xflow : pl.symAddr "__math_xflow" = pl.atomAddr xflowAtom.id)
    (hcode_uflow : ctx ⊢ CodeAtomLoaded uflowAtom pl)
    (hcode_xflow : ctx ⊢ CodeAtomLoaded xflowAtom pl)
    (hven_uflow : pl.veneerAt uflowAtom.id 0x8 = none)
    (hMatchUflow : matchesCodeAtomTemplate (fun _ => uflowAtom.id) mathUflowCanonAtom uflowAtom = true := by decide)
    (hMatchXflow : matchesNoRelocAtom mathXflowCanonAtom xflowAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__math_uflow") ctx (mathUflowSpec 0) :=
  mathUflow_of_xflow_codeAtom_sym_ok hsym_uflow hcode_uflow hven_uflow 0
    (mathXflow_codeAtom_sym_ok hsym_xflow hcode_xflow hMatchXflow) hMatchUflow

end

/-! ## 8. `scalbn` (`35` insns, `stackNeed = 0`, `0` relocs) -/

private theorem slt_1024_iff (n : BitVec 32) :
    n.slt 1024#32 = true ↔ ¬(1023 < n.toInt) := by
  rw [BitVec.slt_iff_toInt_lt]
  have h : (1024#32).toInt = 1024 := by decide
  omega

private theorem cmn_1023_gt_iff (n : BitVec 32) (hLt : n.toInt < 1024) :
    ((n + 1023#32 != 0#32) &&
      !((n + 1023#32).slt 0#32 != evalOvfPred .addS .w32 n 1023#32)) = true ↔
      -1022 ≤ n.toInt := by
  have hRange : -(2 ^ 31 : Int) ≤ n.toInt := by simpa using n.le_toInt
  have hRange' : n.toInt < (2 ^ 31 : Int) := by simpa using n.toInt_lt
  have h1023 : (1023#32).toInt = 1023 := by decide
  have hOvf : evalOvfPred .addS .w32 n 1023#32 = false := by
    simp only [evalOvfPred, W.bits, h1023, decide_eq_false_iff_not]
    omega
  have hSumToInt : (n + 1023#32).toInt = n.toInt + 1023 := by
    rw [BitVec.toInt_add]
    have hMod : (n.toInt + (1023#32).toInt).bmod (2 ^ 32) = n.toInt + 1023 := by
      rw [h1023, Int.bmod_eq_of_le] <;> omega
    exact hMod
  rw [hOvf]
  have hSlt0 : (n + 1023#32).slt 0#32 = true ↔ n.toInt + 1023 < 0 := by
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, hSumToInt]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.bne_false,
    Bool.eq_false_iff, hSlt0]
  constructor
  · rintro ⟨hNe, hNotNeg⟩
    have hZero : (n + 1023#32).toInt ≠ 0 := by
      intro h0
      apply hNe
      exact BitVec.eq_of_toInt_eq (by rw [h0]; decide)
    omega
  · intro hGe
    refine ⟨?_, by omega⟩
    intro h0
    have : (n + 1023#32).toInt = 0 := by rw [h0]; decide
    omega

private theorem cmn_hi_iff (n : BitVec 32) (c : BitVec 32) (hNeg : n.toInt < 0)
    (hc : c.toNat < 2 ^ 31) :
    (evalOvfPred .addU .w32 n c && !(n + c == 0#32)) = true ↔ 0 < n.toInt + c.toNat := by
  have hToNat : n.toInt = (n.toNat : Int) - (2 ^ 32 : Nat) := by
    have hC := BitVec.toInt_eq_toNat_cond n
    split at hC <;> omega
  simp only [evalOvfPred, W.bits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  have hAddNat : (n + c).toNat = (n.toNat + c.toNat) % 2 ^ 32 := BitVec.toNat_add n c
  have hLt := n.isLt
  constructor
  · rintro ⟨hCarry, hNe⟩
    have hNe0 : (n + c).toNat ≠ 0 := by
      intro h0
      apply hNe
      exact BitVec.eq_of_toNat_eq h0
    omega
  · intro hPos
    refine ⟨by omega, ?_⟩
    intro h0
    have : (n + c).toNat = 0 := by rw [h0]; rfl
    omega

private theorem ule_2047_iff (n : BitVec 32) (hGt : 1023 < n.toInt) :
    (2047#32).ule n = true ↔ ¬(n.toInt ≤ 2046) := by
  have hToInt := BitVec.toInt_eq_toNat_cond n
  have hLt := n.isLt
  have hNonNeg : n.toInt = n.toNat := by
    split at hToInt <;> omega
  rw [BitVec.ule_iff_le]
  change 2047 ≤ n.toNat ↔ _
  omega

private theorem clamp_high_eq (n : BitVec 32) (hGt : 2046 < n.toInt) :
    (if n.ult 3069#32 = true then n else 3069#32) + 4294966273#32 =
      (if n.toInt - 2046 ≤ 1023 then n - 2046#32 else 1023#32) + 1023#32 := by
  have hToInt := BitVec.toInt_eq_toNat_cond n
  have hLt := n.isLt
  have hNonNeg : n.toInt = n.toNat := by
    split at hToInt <;> omega
  have h3069 : (3069#32).toNat = 3069 := rfl
  by_cases h : n.ult 3069#32 = true
  · have hUlt : n.toNat < 3069 := by
      have := (BitVec.ult_iff_lt.mp h)
      rw [BitVec.lt_def, h3069] at this
      exact this
    have hLe : n.toInt - 2046 ≤ 1023 := by omega
    simp only [h, ↓reduceIte, hLe]
    bv_omega
  · have hNotUlt : ¬(n.toNat < 3069) := by
      intro hlt
      apply h
      apply BitVec.ult_iff_lt.mpr
      rw [BitVec.lt_def, h3069]
      exact hlt
    by_cases hEq : n.toNat = 3069
    · have hN : n = 3069#32 := BitVec.eq_of_toNat_eq hEq
      subst hN
      decide
    · have hNotLe : ¬(n.toInt - 2046 ≤ 1023) := by omega
      have hf : n.ult 3069#32 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hNotLe]
      decide

private theorem clamp_low_eq (n : BitVec 32) (hNeg : n.toInt < -1022) :
    (if (evalOvfPred .addU .w32 n 2960#32 && (n + 2960#32 != 0#32)) = true then n
     else 4294964336#32) + 2961#32 =
      (if -1022 ≤ n.toInt + 1938 then n + 1938#32 else BitVec.ofInt 32 (-1022)) + 1023#32 := by
  have hIff := cmn_hi_iff n 2960#32 (by omega) (by decide)
  have h2960 : (2960#32).toNat = 2960 := rfl
  have hBne : ∀ x : BitVec 32, (x != 0#32) = !(x == 0#32) := fun _ => rfl
  rw [hBne]
  by_cases hEq : n.toInt = -2960
  · have hN : n = BitVec.ofInt 32 (-2960) := BitVec.eq_of_toInt_eq (by rw [hEq]; decide)
    subst hN
    decide
  · by_cases h : -1022 ≤ n.toInt + 1938
    · have hCond : (evalOvfPred .addU .w32 n 2960#32 && !(n + 2960#32 == 0#32)) = true :=
        hIff.mpr (by omega)
      simp only [hCond, ↓reduceIte, h]
      bv_omega
    · have hCond : (evalOvfPred .addU .w32 n 2960#32 && !(n + 2960#32 == 0#32)) = false :=
        Bool.eq_false_iff.mpr fun hc => h (by have := hIff.mp hc; omega)
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, h]
      decide

public section

/-- `scalbn(double x, int n)` contract: scales `d0` by `2^(w0 : int32)` per `scalbnF64Model`. -/
@[expose] def scalbnSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = scalbnF64Model (rb.simd.v0.truncate 64) (rb.x0.truncate 32)⌝

#derive_abi_frames scalbnSpec

end

private def scalbnV4Spec (ccId : CallConvId := 0) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 _, .v128 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0, .v128 v0], [.v128 r0] =>
      ⌜r0.truncate 64 = scalbnF64Model (v0.truncate 64) (x0.truncate 32)⌝
    | _, _ => ⌜False⌝

private theorem scalbn_wp (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (args : List Val) :
    (scalbnV4Spec 0).pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := scalbn_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 args ((scalbnV4Spec 0).post args) := by
  match args with
  | [.int .w64 x0, .v128 v0] =>
    prog_inline
    intro ab _
    prog_steps_block
    split
    · rename_i hSlt
      have hNotGt : ¬(1023 < (x0.truncate 32).toInt) := (slt_1024_iff _).mp hSlt
      prog_steps_block
      split
      · rename_i hGtNeg
        have hGe : -1022 ≤ (x0.truncate 32).toInt :=
          (cmn_1023_gt_iff _ (by omega)).mp hGtNeg
        prog_steps
        simp only [scalbnV4Spec, scalbnF64Model, scalbnF64ModelOf, pow2F64Bits,
          hNotGt, hGe, ↓reduceIte, evalFp2Op64_fmul, truncate64_zeroExtend128]
        exact pure_intro trivial
      · rename_i hNotGtNeg
        have hLtNeg : ¬(-1022 ≤ (x0.truncate 32).toInt) :=
          fun h => hNotGtNeg ((cmn_1023_gt_iff _ (by omega)).mpr h)
        prog_steps_block
        split
        · rename_i hHi
          have hGe969 : -1022 ≤ (x0.truncate 32).toInt + 969 := by
            have := (cmn_hi_iff (x0.truncate 32) 1992#32 (by omega) (by decide)).mp hHi
            have h1992 : (1992#32).toNat = 1992 := rfl
            omega
          prog_steps
          simp only [scalbnV4Spec, scalbnF64Model, scalbnF64ModelOf, pow2F64Bits,
            hNotGt, hLtNeg, hGe969, ↓reduceIte, evalFp2Op64_fmul, truncate64_zeroExtend128]
          exact pure_intro trivial
        · rename_i hNotHi
          have hLt969 : ¬(-1022 ≤ (x0.truncate 32).toInt + 969) := by
            intro h
            apply hNotHi
            apply (cmn_hi_iff (x0.truncate 32) 1992#32 (by omega) (by decide)).mpr
            have h1992 : (1992#32).toNat = 1992 := rfl
            omega
          prog_steps
          simp only [scalbnV4Spec, scalbnF64Model, scalbnF64ModelOf, pow2F64Bits,
            hNotGt, hLtNeg, hLt969, ↓reduceIte, evalFp2Op64_fmul, truncate64_zeroExtend128]
          rw [clamp_low_eq (x0.truncate 32) (by omega)]
          exact pure_intro rfl
    · rename_i hNotSlt
      have hGt : 1023 < (x0.truncate 32).toInt :=
        Classical.byContradiction fun hLe => hNotSlt ((slt_1024_iff _).mpr hLe)
      prog_steps_block
      split
      · rename_i hUle
        have hGt2046 : ¬((x0.truncate 32).toInt ≤ 2046) := (ule_2047_iff _ hGt).mp hUle
        prog_steps
        simp only [scalbnV4Spec, scalbnF64Model, scalbnF64ModelOf, pow2F64Bits,
          hGt, hGt2046, ↓reduceIte, evalFp2Op64_fmul, truncate64_zeroExtend128]
        rw [clamp_high_eq (x0.truncate 32) (by omega)]
        exact pure_intro rfl
      · rename_i hNotUle
        have hLe2046 : (x0.truncate 32).toInt ≤ 2046 :=
          Classical.byContradiction fun hNotLe => hNotUle ((ule_2047_iff _ hGt).mpr hNotLe)
        prog_steps
        simp only [scalbnV4Spec, scalbnF64Model, scalbnF64ModelOf, pow2F64Bits,
          hGt, hLe2046, ↓reduceIte, evalFp2Op64_fmul, truncate64_zeroExtend128]
        exact pure_intro trivial
  | [] | .v128 _ :: _ | .bool _ :: _ | .int _ _ :: [] | .int _ _ :: .int _ _ :: _
  | .int _ _ :: .bool _ :: _ | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: .v128 _ :: _ :: _ =>
    simp only [scalbnV4Spec]
    exact pure_elim False.elim

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `scalbn`. -/
theorem scalbn_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom scalbnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) scalbnSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl'.atomAddr scalbnCanonAtom.id) scalbn_ccTable
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0) (fn := scalbn_l2)
    (spec := scalbnV4Spec 0) (flavor := .sysv)
    (arm64ExtSound_empty _ _ _) rfl rfl
    (fun envCtx _ _ _ _ =>
      scalbn_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (scalbn_wp ext onExit)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- `AtomId`-parametric ProofLib V5 proof for `scalbn` over `scalbnAtomOf id`. -/
theorem scalbn_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (scalbnAtomOf id) pl) scalbnSpec :=
  scalbn_codeAtom_ok onExit (scalbnAtomOf id) pl (matches_scalbnAtomOf id)

/-- Symbol-address ProofLib V5 proof for `scalbn` over any matching `CodeAtom`. -/
theorem scalbn_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "scalbn" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom scalbnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "scalbn") ctx scalbnSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (scalbn_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `scalbn` over `scalbnAtomOf id`. -/
theorem scalbn_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "scalbn" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (scalbnAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "scalbn") ctx scalbnSpec :=
  scalbn_codeAtom_sym_ok hsym hcode (matches_scalbnAtomOf id)

end

/-! ## 9. `ldexp` (`1` insn, `1` tail-call reloc to `scalbn`) -/

public section

/-- `ldexp(double x, int n)` contract: identical to `scalbn` (`scalbnF64Model`). -/
@[expose] def ldexpSpec (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = scalbnF64Model (rb.simd.v0.truncate 64) (rb.x0.truncate 32)⌝

#derive_abi_frames ldexpSpec

end

private theorem ldexp_wp (symAddr : SymId → BitVec 64) (onExit : ProcessOutcome → Prop)
    (args : List Val) :
    let ext := (Arm64EnvCtx.empty symAddr ldexp_ccTable).withCall 0 1 (scalbnV4Spec 1)
    (scalbnV4Spec 0).pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := ldexp_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 args ((scalbnV4Spec 0).post args) := by
  intro ext
  match args with
  | [.int .w64 x0, .v128 v0] =>
    prog_inline
    intro ab _
    prog_steps
    refine arm64WpProgTerm_tailCall_ext (F := emp) (spec := scalbnV4Spec 1)
      rfl (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        simp only [scalbnV4Spec, envGetList, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        sep_perm) ?_
    intro rets
    simp only [scalbnV4Spec, envGetList, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    sep_perm
  | [] | .v128 _ :: _ | .bool _ :: _ | .int _ _ :: [] | .int _ _ :: .int _ _ :: _
  | .int _ _ :: .bool _ :: _ | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: .v128 _ :: _ :: _ =>
    simp only [scalbnV4Spec]
    exact pure_elim False.elim

public section

/-- Parametric ProofLib V5 proof for `ldexp` over any matching `CodeAtom` and
    `scalbn` `AbiCallOk` contract. -/
theorem ldexp_of_scalbn_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (calleeStack : Nat)
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx
      { scalbnSpec with stackNeed := calleeStack })
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) ldexpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (ldexpSpec calleeStack) := by
  let idMap : AtomId → AtomId := fun _ => atom.id
  let pl' := remapAtomPlacement idMap pl
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "scalbn" else pl.atomAddr atom.id
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr ldexp_ccTable).withCall 0 1 (scalbnV4Spec 1)
  have hVen' : ctx ⊢ AtomVeneersLoaded ldexpCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => by
      simp only [ldexpCanonAtom, List.mem_singleton] at hr
      subst hr
      simpa [pl', remapAtomPlacement, idMap] using hven)
  have hCode' : ctx ⊢ CodeAtomLoaded ldexpCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hExtSound : Arm64ExtSound onExit ctx ext (fun _ => calleeStack) .sysv :=
    arm64ExtSound_withCall (cc := aapcs64CallConv 1 0 1 1 false)
      (arm64ExtSound_empty _ _ _) rfl rfl
      (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 1 1 false) rfl (Nat.le_refl _)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hOk := hScalbn))
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := fun _ => calleeStack) (sym := 1) (ccId := 0) (fn := ldexp_l2)
    (spec := scalbnV4Spec 0) (flavor := .sysv)
    hExtSound rfl rfl
    (fun envCtx _ _ _ hCalls => by
      have hL := ldexp_lowerSoundWith onExit pl' ctx envCtx calleeStack (fun _ => calleeStack)
        hCode' hVen' (fun _ _ => Nat.le_refl _) (fun desc calleeCc sig spec hMem hCc hSig hCall => by
          simp only [ldexp_hints, List.mem_singleton] at hMem
          subst hMem
          refine ⟨rfl, ?_⟩
          have hRes : ctx ⊢ FnSpecAt onExit (pl.symAddr "scalbn")
              (V4CallSpec.toCallSpec sig spec) :=
            hCalls 0 1 calleeCc sig spec hCc hSig hCall
          simpa [pl', remapAtomPlacement, LinkPlacement.resolveTarget] using hRes)
      have hF : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
          ldexp_cc calleeStack .sysv ldexp_l2 := by
        simpa [pl', remapAtomPlacement, idMap, ldexp_hints, Nat.zero_add] using hL.forget
      exact hF)
    (ldexp_wp symAddr onExit)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- Parametric symbol-address ProofLib V5 proof for `ldexp`. -/
theorem ldexp_of_scalbn_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "ldexp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (calleeStack : Nat)
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx
      { scalbnSpec with stackNeed := calleeStack })
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) ldexpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "ldexp") ctx (ldexpSpec calleeStack) := by
  rw [hsym]
  exact ldexp_of_scalbn_codeAtom_ok atom hcode hven calleeStack hScalbn hMatch

/-- Turnkey bundled ProofLib V5 proof for `ldexp` combining `ldexpCanonAtom` and
    `scalbnCanonAtom`. -/
theorem ldexp_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (ldexpAtom scalbnAtom : CodeAtom) (pl : LinkPlacement)
    (hsym_scalbn : pl.symAddr "scalbn" = pl.atomAddr scalbnAtom.id)
    (hven_ldexp : pl.veneerAt ldexpAtom.id 0x0 = none)
    (hMatchLdexp : matchesCodeAtomTemplate (fun _ => ldexpAtom.id) ldexpCanonAtom ldexpAtom = true := by decide)
    (hMatchScalbn : matchesNoRelocAtom scalbnCanonAtom scalbnAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr ldexpAtom.id)
      (CodeAtomLoaded ldexpAtom pl ∗ CodeAtomLoaded scalbnAtom pl) (ldexpSpec 0) :=
  ldexp_of_scalbn_codeAtom_ok ldexpAtom (by sep_cancel) hven_ldexp 0
    (scalbn_codeAtom_sym_ok hsym_scalbn (by sep_cancel) hMatchScalbn) hMatchLdexp

/-- Turnkey bundled symbol-address ProofLib V5 proof for `ldexp` combining `ldexpCanonAtom` and
    `scalbnCanonAtom`. -/
theorem ldexp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ldexpAtom scalbnAtom : CodeAtom}
    (hsym_ldexp : pl.symAddr "ldexp" = pl.atomAddr ldexpAtom.id)
    (hsym_scalbn : pl.symAddr "scalbn" = pl.atomAddr scalbnAtom.id)
    (hcode_ldexp : ctx ⊢ CodeAtomLoaded ldexpAtom pl)
    (hcode_scalbn : ctx ⊢ CodeAtomLoaded scalbnAtom pl)
    (hven_ldexp : pl.veneerAt ldexpAtom.id 0x0 = none)
    (hMatchLdexp : matchesCodeAtomTemplate (fun _ => ldexpAtom.id) ldexpCanonAtom ldexpAtom = true := by decide)
    (hMatchScalbn : matchesNoRelocAtom scalbnCanonAtom scalbnAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "ldexp") ctx (ldexpSpec 0) :=
  ldexp_of_scalbn_codeAtom_sym_ok hsym_ldexp hcode_ldexp hven_ldexp 0
    (scalbn_codeAtom_sym_ok hsym_scalbn hcode_scalbn hMatchScalbn) hMatchLdexp

end

end VerifiedLibraries.Musl.Math
