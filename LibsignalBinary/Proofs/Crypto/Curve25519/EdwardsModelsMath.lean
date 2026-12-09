/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Pure Curve-Model Bridges, Twisted Edwards Doubling/Niels Algebra, & Layout Helpers (`EdwardsModelsMath`)

Proves `0-sorry` pure mathematical bridge lemmas (`completedAsProjective_valid`,
`completedAsExtended_valid`, `edAsProjNiels_valid`), algebraic soundness theorems for
`ProjectivePoint::double` and the four Niels `add`/`sub` operations, and shared `ptsTo` / `BitVec`
lemmas for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath

open AtomSep (SepProp Dfrac ptsTo ptsToU64 ptsToU128)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpNeg fpMul fpSq edD edD2
  EdPoint edOnCurve edAdd edSub edNeg
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (
  p25519_pos fpAdd_lt fpSub_lt fpMul_lt fpMul_one
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp edOnCurve_fp_eq edAdd_fp_x edAdd_fp_y
  edAdd_fp_denom_add_ne_zero edAdd_fp_denom_sub_ne_zero
  edOnCurve_edAdd edOnCurve_edNeg edOnCurve_edSub
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51Val fe51ToFp fe51ToFp_lt Fe51Tight Fe51Wide
  fe51One fe51One_tight fe51ToFp_one
  fe51Add fe51ToFp_fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Fe51Med Ed51Point Ed51Valid
  Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq
)

/-! ## 1. Radix-51 Limb Bounds, `fe51Double`, & `EDWARDS_D2` Constant -/

/-- `EDWARDS_D2 = 2 * d mod p25519` (`lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom`). -/
@[expose] def fe51EdD2 : Fe51 :=
  ⟨0x00069b9426b2f159#64, 0x00035050762add7a#64, 0x0003cf44c0038052#64,
   0x0006738cc7407977#64, 0x0002406d9dc56dff#64⟩

theorem fe51EdD2_tight : Fe51Tight fe51EdD2 := by
  unfold Fe51Tight fe51EdD2
  decide

theorem fe51ToFp_edD2 : fe51ToFp fe51EdD2 = edD2 := by
  decide

/-- Limbwise shift-left by 1 (`2 * a` without carry propagation). -/
@[expose] def fe51Double (a : Fe51) : Fe51 :=
  ⟨a.l0 <<< 1, a.l1 <<< 1, a.l2 <<< 1, a.l3 <<< 1, a.l4 <<< 1⟩

theorem fe51Add_med_of_tight {a b : Fe51} (ha : Fe51Tight a) (hb : Fe51Tight b) :
    Fe51Med (fe51Add a b) ∧ fe51ToFp (fe51Add a b) = fpAdd (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨a0, a1, a2, a3, a4⟩
  rcases hb with ⟨b0, b1, b2, b3, b4⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    fe51ToFp_fe51Add (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  all_goals
    dsimp only [fe51Add]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem fe51Add_med_tight_props {a b : Fe51} (ha : Fe51Med a) (hb : Fe51Tight b) :
    Fe51Wide (fe51Add a b) ∧ fe51ToFp (fe51Add a b) = fpAdd (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨a0, a1, a2, a3, a4⟩
  rcases hb with ⟨b0, b1, b2, b3, b4⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    fe51ToFp_fe51Add (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  all_goals
    dsimp only [fe51Add]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem fe51Double_props {a : Fe51} (ha : Fe51Tight a) :
    Fe51Med (fe51Double a) ∧ fe51ToFp (fe51Double a) = fpAdd (fe51ToFp a) (fe51ToFp a) := by
  rcases ha with ⟨a0, a1, a2, a3, a4⟩
  have hsh : ∀ x : BitVec 64, x.toNat < 2 ^ 52 → (x <<< 1).toNat = x.toNat + x.toNat := by
    intro x hx
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [fe51Double]; rw [hsh _ a0]; omega
  · dsimp only [fe51Double]; rw [hsh _ a1]; omega
  · dsimp only [fe51Double]; rw [hsh _ a2]; omega
  · dsimp only [fe51Double]; rw [hsh _ a3]; omega
  · dsimp only [fe51Double]; rw [hsh _ a4]; omega
  · unfold fe51ToFp fe51Val fe51Double fpAdd
    dsimp only []
    rw [hsh _ a0, hsh _ a1, hsh _ a2, hsh _ a3, hsh _ a4, ← Nat.add_mod]
    congr 1
    omega

/-! ## 2. `Fp` Ring Identities & Curve-Model Conversion Lemmas -/

private theorem fp_ofNat_ne_zero {x : Nat} (hlt : x < p25519) (hne : x ≠ 0) :
    Fp.ofNat x ≠ 0 := by
  intro h
  apply hne
  exact Fp.eq_of_ofNat_eq hlt p25519_pos (by simpa using h)

private theorem fp_ne_zero_of_ofNat {x : Nat} (h : Fp.ofNat x ≠ 0) : x % p25519 ≠ 0 := by
  intro hz
  apply h
  apply Fp.ext
  simpa [Fp.val_ofNat] using hz

private theorem completed_proj_ring (px py cX cY cZ cT : Fp)
    (hx : px * cZ = cX) (hy : py * cT = cY) :
    px * (cZ * cT) = cX * cT ∧
    py * (cZ * cT) = cY * cZ ∧
    (px * py) * (cZ * cT) = cX * cY := by
  grind

private theorem ed_as_niels_ring (px py X Y Z T d2 : Fp)
    (hx : px * Z = X) (hy : py * Z = Y) (hxy : (px * py) * Z = T) :
    (py + px) * Z = Y + X ∧
    (py - px) * Z = Y - X ∧
    (d2 * (px * py)) * Z = T * d2 := by
  grind

/-- Convert a `Completed51Point` `(X : Z, Y : T)` into a `Proj51Point` `(X·T, Y·Z, Z·T)`. -/
theorem completedAsProjective_valid {c : Completed51Point} {P : EdPoint}
    (hc : Completed51Valid c P)
    {X' Y' Z' : Fe51}
    (hX' : Fe51Tight X') (hY' : Fe51Tight Y') (hZ' : Fe51Tight Z')
    (hX_fp : fe51ToFp X' = fpMul (fe51ToFp c.X) (fe51ToFp c.T))
    (hY_fp : fe51ToFp Y' = fpMul (fe51ToFp c.Y) (fe51ToFp c.Z))
    (hZ_fp : fe51ToFp Z' = fpMul (fe51ToFp c.Z) (fe51ToFp c.T)) :
    Proj51Valid ⟨X', Y', Z'⟩ P := by
  rcases hc with ⟨_, hcurve, hZ0, hT0, hxZ, hyT⟩
  have hZ_fp_ne : Fp.ofNat (fe51ToFp c.Z) ≠ 0 := fp_ofNat_ne_zero (fe51ToFp_lt c.Z) hZ0
  have hT_fp_ne : Fp.ofNat (fe51ToFp c.T) ≠ 0 := fp_ofNat_ne_zero (fe51ToFp_lt c.T) hT0
  have hxZ' : Fp.ofNat P.x * Fp.ofNat (fe51ToFp c.Z) = Fp.ofNat (fe51ToFp c.X) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hxZ
  have hyT' : Fp.ofNat P.y * Fp.ofNat (fe51ToFp c.T) = Fp.ofNat (fe51ToFp c.Y) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hyT
  have hr := completed_proj_ring _ _ _ _ _ _ hxZ' hyT'
  refine ⟨⟨hX', hY', hZ'⟩, hcurve, ?_, ?_, ?_⟩
  · change fe51ToFp Z' ≠ 0
    rw [← Field51Base.fe51ToFp_mod_p Z']
    apply fp_ne_zero_of_ofNat
    rw [hZ_fp, Fp.ofNat_fpMul]
    exact Fp.mul_ne_zero hZ_fp_ne hT_fp_ne
  · change fpMul P.x (fe51ToFp Z') = fe51ToFp X'
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt X')
    rw [hX_fp, hZ_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul]
    exact hr.1
  · change fpMul P.y (fe51ToFp Z') = fe51ToFp Y'
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt Y')
    rw [hY_fp, hZ_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul]
    exact hr.2.1

/-- Convert a `Completed51Point` `(X : Z, Y : T)` into an `Ed51Point` `(X·T, Y·Z, Z·T, X·Y)`. -/
theorem completedAsExtended_valid {c : Completed51Point} {P : EdPoint}
    (hc : Completed51Valid c P)
    {X' Y' Z' T' : Fe51}
    (hX' : Fe51Tight X') (hY' : Fe51Tight Y') (hZ' : Fe51Tight Z') (hT' : Fe51Tight T')
    (hX_fp : fe51ToFp X' = fpMul (fe51ToFp c.X) (fe51ToFp c.T))
    (hY_fp : fe51ToFp Y' = fpMul (fe51ToFp c.Y) (fe51ToFp c.Z))
    (hZ_fp : fe51ToFp Z' = fpMul (fe51ToFp c.Z) (fe51ToFp c.T))
    (hT_fp : fe51ToFp T' = fpMul (fe51ToFp c.X) (fe51ToFp c.Y)) :
    Ed51Valid ⟨X', Y', Z', T'⟩ P := by
  have hproj := completedAsProjective_valid hc hX' hY' hZ' hX_fp hY_fp hZ_fp
  rcases hc with ⟨_, _, _, _, hxZ, hyT⟩
  have hxZ' : Fp.ofNat P.x * Fp.ofNat (fe51ToFp c.Z) = Fp.ofNat (fe51ToFp c.X) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hxZ
  have hyT' : Fp.ofNat P.y * Fp.ofNat (fe51ToFp c.T) = Fp.ofNat (fe51ToFp c.Y) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hyT
  have hr := completed_proj_ring _ _ _ _ _ _ hxZ' hyT'
  refine ⟨⟨hX', hY', hZ', hT'⟩, hproj.2.1, hproj.2.2.1, hproj.2.2.2.1, hproj.2.2.2.2, ?_⟩
  change fpMul (fpMul P.x P.y) (fe51ToFp Z') = fe51ToFp T'
  apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt T')
  rw [hT_fp, hZ_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul]
  exact hr.2.2

/-- Convert an `Ed51Point` `(X, Y, Z, T)` into a `ProjNiels51` `(Y+X, Y-X, Z, T·2d)`. -/
theorem edAsProjNiels_valid {pt : Ed51Point} {P : EdPoint}
    (hpt : Ed51Valid pt P)
    {T2d : Fe51} (hT2d : Fe51Tight T2d)
    (hT2d_fp : fe51ToFp T2d = fpMul (fe51ToFp pt.T) edD2) :
    ProjNiels51Valid ⟨fe51Add pt.Y pt.X, fe51Sub pt.Y pt.X, pt.Z, T2d⟩ P := by
  rcases hpt with ⟨⟨hX, hY, hZ, _⟩, hcurve, hZ0, hxZ, hyZ, hxyZ⟩
  have hadd := fe51Add_med_of_tight hY hX
  have hsub := fe51Sub_props (Field51Base.Fe51Tight.toWide hY) (Field51Base.Fe51Tight.toWide hX)
  have hxZ' : Fp.ofNat P.x * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.X) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hxZ
  have hyZ' : Fp.ofNat P.y * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.Y) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hyZ
  have hxyZ' :
      (Fp.ofNat P.x * Fp.ofNat P.y) * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.T) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hxyZ
  have hr := ed_as_niels_ring _ _ _ _ _ _ (Fp.ofNat edD2) hxZ' hyZ' hxyZ'
  refine ⟨⟨hadd.1, EdwardsDefs.Fe51Tight.toMed hsub.1, hZ, hT2d⟩, hcurve, hZ0, ?_, ?_, ?_⟩
  · change fpMul (fpAdd P.y P.x) (fe51ToFp pt.Z) = fe51ToFp (fe51Add pt.Y pt.X)
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [hadd.2, Fp.ofNat_fpMul, Fp.ofNat_fpAdd, Fp.ofNat_fpAdd]
    exact hr.1
  · change fpMul (fpSub P.y P.x) (fe51ToFp pt.Z) = fe51ToFp (fe51Sub pt.Y pt.X)
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [hsub.2, Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSub]
    exact hr.2.1
  · change fpMul (fpMul edD2 (fpMul P.x P.y)) (fe51ToFp pt.Z) = fe51ToFp T2d
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [hT2d_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul]
    exact hr.2.2

/-! ## 3. Twisted Edwards Curve-Model Algebraic Soundness (`double`, `add`, `sub`) -/

private theorem projDouble_ring (d px py X Y Z : Fp)
    (hcurve : -(px * px) + py * py = 1 + d * ((px * px) * (py * py)))
    (hxZ : px * Z = X) (hyZ : py * Z = Y)
    (hdp : 1 + d * ((px * px) * (py * py)) ≠ 0)
    (hdm : 1 - d * ((px * px) * (py * py)) ≠ 0) :
    let dp := 1 + d * ((px * px) * (py * py))
    let dm := 1 - d * ((px * px) * (py * py));
    Y * Y - X * X = dp * (Z * Z) ∧
    (Z * Z + Z * Z) - dp * (Z * Z) = dm * (Z * Z) ∧
    ((px * py + py * px) * dp⁻¹) * (dp * (Z * Z)) =
      (Y + X) * (Y + X) - (X * X + Y * Y) ∧
    ((py * py + px * px) * dm⁻¹) * (dm * (Z * Z)) = X * X + Y * Y := by
  grind

/-- Algebraic soundness of `ProjectivePoint::double` producing a `Completed51Point` for `edAdd P P`. -/
theorem projDouble_completed_valid {pt : Proj51Point} {P : EdPoint}
    (hpt : Proj51Valid pt P)
    {XX YY ZZ B : Fe51}
    (hXX : Fe51Tight XX) (hYY : Fe51Tight YY) (hZZ : Fe51Tight ZZ) (hB : Fe51Tight B)
    (hXX_fp : fe51ToFp XX = iterFpSq 1 (fe51ToFp pt.X))
    (hYY_fp : fe51ToFp YY = iterFpSq 1 (fe51ToFp pt.Y))
    (hZZ_fp : fe51ToFp ZZ = iterFpSq 1 (fe51ToFp pt.Z))
    (hB_fp : fe51ToFp B = iterFpSq 1 (fe51ToFp (fe51Add pt.Y pt.X))) :
    Completed51Valid
      ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX,
       fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩
      (edAdd P P) := by
  rcases hpt with ⟨⟨hX, hY, _⟩, hP, hZ0, hxZ, hyZ⟩
  have hyx_add := fe51Add_wide_of_tight hY hX
  have hypx := fe51Add_wide_of_tight hXX hYY
  have hymx := fe51Sub_props (Field51Base.Fe51Tight.toWide hYY) (Field51Base.Fe51Tight.toWide hXX)
  have hzz2 := fe51Double_props hZZ
  have houtX := fe51Sub_props (Field51Base.Fe51Tight.toWide hB) hypx.1
  have houtT :=
    fe51Sub_props (EdwardsDefs.Fe51Med.toWide hzz2.1) (Field51Base.Fe51Tight.toWide hymx.1)
  have hdp := edAdd_fp_denom_add_ne_zero hP hP
  have hdm := edAdd_fp_denom_sub_ne_zero hP hP
  have hZ_ne : Fp.ofNat (fe51ToFp pt.Z) ≠ 0 := fp_ofNat_ne_zero (fe51ToFp_lt pt.Z) hZ0
  have hxZ' : Fp.ofNat P.x * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.X) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hxZ
  have hyZ' : Fp.ofNat P.y * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.Y) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hyZ
  have hXX' : Fp.ofNat (fe51ToFp XX) = Fp.ofNat (fe51ToFp pt.X) * Fp.ofNat (fe51ToFp pt.X) := by
    rw [hXX_fp]; dsimp only [iterFpSq]; rw [Fp.ofNat_mod, Fp.ofNat_fpSq]
  have hYY' : Fp.ofNat (fe51ToFp YY) = Fp.ofNat (fe51ToFp pt.Y) * Fp.ofNat (fe51ToFp pt.Y) := by
    rw [hYY_fp]; dsimp only [iterFpSq]; rw [Fp.ofNat_mod, Fp.ofNat_fpSq]
  have hZZ' : Fp.ofNat (fe51ToFp ZZ) = Fp.ofNat (fe51ToFp pt.Z) * Fp.ofNat (fe51ToFp pt.Z) := by
    rw [hZZ_fp]; dsimp only [iterFpSq]; rw [Fp.ofNat_mod, Fp.ofNat_fpSq]
  have hB' : Fp.ofNat (fe51ToFp B) =
      (Fp.ofNat (fe51ToFp pt.Y) + Fp.ofNat (fe51ToFp pt.X)) *
        (Fp.ofNat (fe51ToFp pt.Y) + Fp.ofNat (fe51ToFp pt.X)) := by
    rw [hB_fp]; dsimp only [iterFpSq]
    rw [Fp.ofNat_mod, Fp.ofNat_fpSq, hyx_add.2, Fp.ofNat_fpAdd]
  have hr := projDouble_ring (Fp.ofNat edD) (Fp.ofNat P.x) (Fp.ofNat P.y)
    (Fp.ofNat (fe51ToFp pt.X)) (Fp.ofNat (fe51ToFp pt.Y)) (Fp.ofNat (fe51ToFp pt.Z))
    (edOnCurve_fp_eq hP) hxZ' hyZ' hdp hdm
  have hymx_eq :
      Fp.ofNat (fe51ToFp (fe51Sub YY XX)) =
        (1 + Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat P.x) * (Fp.ofNat P.y * Fp.ofNat P.y))) *
          (Fp.ofNat (fe51ToFp pt.Z) * Fp.ofNat (fe51ToFp pt.Z)) := by
    rw [hymx.2, Fp.ofNat_fpSub, hYY', hXX']; exact hr.1
  have houtT_eq :
      Fp.ofNat (fe51ToFp (fe51Sub (fe51Double ZZ) (fe51Sub YY XX))) =
        (1 - Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat P.x) * (Fp.ofNat P.y * Fp.ofNat P.y))) *
          (Fp.ofNat (fe51ToFp pt.Z) * Fp.ofNat (fe51ToFp pt.Z)) := by
    rw [houtT.2, Fp.ofNat_fpSub, hzz2.2, Fp.ofNat_fpAdd, hZZ', hymx_eq]; exact hr.2.1
  refine ⟨⟨Field51Base.Fe51Tight.toWide houtX.1, hypx.1,
    Field51Base.Fe51Tight.toWide hymx.1, Field51Base.Fe51Tight.toWide houtT.1⟩,
    edOnCurve_edAdd hP hP, ?_, ?_, ?_, ?_⟩
  · change fe51ToFp (fe51Sub YY XX) ≠ 0
    rw [← Field51Base.fe51ToFp_mod_p (fe51Sub YY XX)]
    apply fp_ne_zero_of_ofNat
    rw [hymx_eq]
    exact Fp.mul_ne_zero hdp (Fp.mul_ne_zero hZ_ne hZ_ne)
  · change fe51ToFp (fe51Sub (fe51Double ZZ) (fe51Sub YY XX)) ≠ 0
    rw [← Field51Base.fe51ToFp_mod_p (fe51Sub (fe51Double ZZ) (fe51Sub YY XX))]
    apply fp_ne_zero_of_ofNat
    rw [houtT_eq]
    exact Fp.mul_ne_zero hdm (Fp.mul_ne_zero hZ_ne hZ_ne)
  · change fpMul (edAdd P P).x (fe51ToFp (fe51Sub YY XX)) = fe51ToFp (fe51Sub B (fe51Add XX YY))
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [Fp.ofNat_fpMul, edAdd_fp_x, hymx_eq, houtX.2, Fp.ofNat_fpSub, hB', hypx.2,
        Fp.ofNat_fpAdd, hXX', hYY']
    exact hr.2.2.1
  · change fpMul (edAdd P P).y (fe51ToFp (fe51Sub (fe51Double ZZ) (fe51Sub YY XX))) =
      fe51ToFp (fe51Add XX YY)
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [Fp.ofNat_fpMul, edAdd_fp_y, houtT_eq, hypx.2, Fp.ofNat_fpAdd, hXX', hYY']
    exact hr.2.2.2

private theorem edAddNiels_ring (d x1 y1 x2 y2 X1 Y1 Z1 T1 ypx2 ymx2 Z2 t2d2 : Fp)
    (hx1 : x1 * Z1 = X1) (hy1 : y1 * Z1 = Y1) (ht1 : (x1 * y1) * Z1 = T1)
    (hypx : (y2 + x2) * Z2 = ypx2) (hymx : (y2 - x2) * Z2 = ymx2)
    (ht2d : (2 * d * (x2 * y2)) * Z2 = t2d2)
    (hdp : 1 + d * ((x1 * x2) * (y1 * y2)) ≠ 0)
    (hdm : 1 - d * ((x1 * x2) * (y1 * y2)) ≠ 0) :
    let dp := 1 + d * ((x1 * x2) * (y1 * y2))
    let dm := 1 - d * ((x1 * x2) * (y1 * y2))
    let pp := (X1 + Y1) * ypx2
    let mm := (Y1 - X1) * ymx2
    let zz2 := Z1 * Z2 + Z1 * Z2
    let tt := T1 * t2d2;
    zz2 + tt = 2 * (Z1 * Z2) * dp ∧
    zz2 - tt = 2 * (Z1 * Z2) * dm ∧
    ((x1 * y2 + y1 * x2) * dp⁻¹) * (2 * (Z1 * Z2) * dp) = pp - mm ∧
    ((y1 * y2 + x1 * x2) * dm⁻¹) * (2 * (Z1 * Z2) * dm) = mm + pp := by
  grind

/-- Algebraic soundness of `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add`. -/
theorem edAddProjNiels_completed_valid {pt : Ed51Point} {n : ProjNiels51} {P Q : EdPoint}
    (hpt : Ed51Valid pt P) (hn : ProjNiels51Valid n Q)
    {PP MM TT2d ZZ : Fe51}
    (hPP : Fe51Tight PP) (hMM : Fe51Tight MM) (hTT2d : Fe51Tight TT2d) (hZZ : Fe51Tight ZZ)
    (hPP_fp : fe51ToFp PP = fpMul (fe51ToFp (fe51Add pt.X pt.Y)) (fe51ToFp n.Y_plus_X))
    (hMM_fp : fe51ToFp MM = fpMul (fe51ToFp (fe51Sub pt.Y pt.X)) (fe51ToFp n.Y_minus_X))
    (hTT2d_fp : fe51ToFp TT2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.T2d))
    (hZZ_fp : fe51ToFp ZZ = fpMul (fe51ToFp pt.Z) (fe51ToFp n.Z)) :
    Completed51Valid
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double ZZ) TT2d, fe51Sub (fe51Double ZZ) TT2d⟩
      (edAdd P Q) := by
  rcases hpt with ⟨⟨hX1, hY1, _, _⟩, hP, hZ1_0, hx1Z, hy1Z, hxy1Z⟩
  rcases hn with ⟨_, hQ, hZ2_0, hypx2, hymx2, ht2d2⟩
  have hxy1_add := fe51Add_wide_of_tight hX1 hY1
  have hyx1_sub := fe51Sub_props (Field51Base.Fe51Tight.toWide hY1) (Field51Base.Fe51Tight.toWide hX1)
  have hzz2 := fe51Double_props hZZ
  have houtX := fe51Sub_props (Field51Base.Fe51Tight.toWide hPP) (Field51Base.Fe51Tight.toWide hMM)
  have houtY := fe51Add_wide_of_tight hMM hPP
  have houtZ := fe51Add_med_tight_props hzz2.1 hTT2d
  have houtT := fe51Sub_props (EdwardsDefs.Fe51Med.toWide hzz2.1) (Field51Base.Fe51Tight.toWide hTT2d)
  have hdp := edAdd_fp_denom_add_ne_zero hP hQ
  have hdm := edAdd_fp_denom_sub_ne_zero hP hQ
  have hZ1_ne : Fp.ofNat (fe51ToFp pt.Z) ≠ 0 := fp_ofNat_ne_zero (fe51ToFp_lt pt.Z) hZ1_0
  have hZ2_ne : Fp.ofNat (fe51ToFp n.Z) ≠ 0 := fp_ofNat_ne_zero (fe51ToFp_lt n.Z) hZ2_0
  have hx1Z' : Fp.ofNat P.x * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.X) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hx1Z
  have hy1Z' : Fp.ofNat P.y * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.Y) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hy1Z
  have hxy1Z' :
      (Fp.ofNat P.x * Fp.ofNat P.y) * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.T) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hxy1Z
  have hypx2' :
      (Fp.ofNat Q.y + Fp.ofNat Q.x) * Fp.ofNat (fe51ToFp n.Z) =
        Fp.ofNat (fe51ToFp n.Y_plus_X) := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpAdd] using congrArg Fp.ofNat hypx2
  have hymx2' :
      (Fp.ofNat Q.y - Fp.ofNat Q.x) * Fp.ofNat (fe51ToFp n.Z) =
        Fp.ofNat (fe51ToFp n.Y_minus_X) := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpSub] using congrArg Fp.ofNat hymx2
  have ht2d2' :
      (2 * Fp.ofNat edD * (Fp.ofNat Q.x * Fp.ofNat Q.y)) * Fp.ofNat (fe51ToFp n.Z) =
        Fp.ofNat (fe51ToFp n.T2d) := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_edD2] using congrArg Fp.ofNat ht2d2
  have hr := edAddNiels_ring (Fp.ofNat edD) (Fp.ofNat P.x) (Fp.ofNat P.y)
    (Fp.ofNat Q.x) (Fp.ofNat Q.y)
    (Fp.ofNat (fe51ToFp pt.X)) (Fp.ofNat (fe51ToFp pt.Y))
    (Fp.ofNat (fe51ToFp pt.Z)) (Fp.ofNat (fe51ToFp pt.T))
    (Fp.ofNat (fe51ToFp n.Y_plus_X)) (Fp.ofNat (fe51ToFp n.Y_minus_X))
    (Fp.ofNat (fe51ToFp n.Z)) (Fp.ofNat (fe51ToFp n.T2d))
    hx1Z' hy1Z' hxy1Z' hypx2' hymx2' ht2d2' hdp hdm
  have houtZ_eq :
      Fp.ofNat (fe51ToFp (fe51Add (fe51Double ZZ) TT2d)) =
        2 * (Fp.ofNat (fe51ToFp pt.Z) * Fp.ofNat (fe51ToFp n.Z)) *
          (1 + Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat Q.x) * (Fp.ofNat P.y * Fp.ofNat Q.y))) := by
    rw [houtZ.2, Fp.ofNat_fpAdd, hzz2.2, Fp.ofNat_fpAdd, hZZ_fp, hTT2d_fp,
        Fp.ofNat_fpMul, Fp.ofNat_fpMul]
    exact hr.1
  have houtT_eq :
      Fp.ofNat (fe51ToFp (fe51Sub (fe51Double ZZ) TT2d)) =
        2 * (Fp.ofNat (fe51ToFp pt.Z) * Fp.ofNat (fe51ToFp n.Z)) *
          (1 - Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat Q.x) * (Fp.ofNat P.y * Fp.ofNat Q.y))) := by
    rw [houtT.2, Fp.ofNat_fpSub, hzz2.2, Fp.ofNat_fpAdd, hZZ_fp, hTT2d_fp,
        Fp.ofNat_fpMul, Fp.ofNat_fpMul]
    exact hr.2.1
  refine ⟨⟨Field51Base.Fe51Tight.toWide houtX.1, houtY.1, houtZ.1,
    Field51Base.Fe51Tight.toWide houtT.1⟩, edOnCurve_edAdd hP hQ, ?_, ?_, ?_, ?_⟩
  · change fe51ToFp (fe51Add (fe51Double ZZ) TT2d) ≠ 0
    rw [← Field51Base.fe51ToFp_mod_p (fe51Add (fe51Double ZZ) TT2d)]
    apply fp_ne_zero_of_ofNat
    rw [houtZ_eq]
    exact Fp.mul_ne_zero (Fp.mul_ne_zero Fp.two_ne_zero (Fp.mul_ne_zero hZ1_ne hZ2_ne)) hdp
  · change fe51ToFp (fe51Sub (fe51Double ZZ) TT2d) ≠ 0
    rw [← Field51Base.fe51ToFp_mod_p (fe51Sub (fe51Double ZZ) TT2d)]
    apply fp_ne_zero_of_ofNat
    rw [houtT_eq]
    exact Fp.mul_ne_zero (Fp.mul_ne_zero Fp.two_ne_zero (Fp.mul_ne_zero hZ1_ne hZ2_ne)) hdm
  · change fpMul (edAdd P Q).x (fe51ToFp (fe51Add (fe51Double ZZ) TT2d)) = fe51ToFp (fe51Sub PP MM)
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [Fp.ofNat_fpMul, edAdd_fp_x, houtZ_eq, houtX.2, Fp.ofNat_fpSub,
        hPP_fp, hMM_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul,
        hxy1_add.2, hyx1_sub.2, Fp.ofNat_fpAdd, Fp.ofNat_fpSub]
    exact hr.2.2.1
  · change fpMul (edAdd P Q).y (fe51ToFp (fe51Sub (fe51Double ZZ) TT2d)) = fe51ToFp (fe51Add MM PP)
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [Fp.ofNat_fpMul, edAdd_fp_y, houtT_eq, houtY.2, Fp.ofNat_fpAdd,
        hPP_fp, hMM_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul,
        hxy1_add.2, hyx1_sub.2, Fp.ofNat_fpAdd, Fp.ofNat_fpSub]
    exact hr.2.2.2

private theorem edSubNiels_ring (d x1 y1 x2 y2 X1 Y1 Z1 T1 ypx2 ymx2 Z2 t2d2 : Fp)
    (hx1 : x1 * Z1 = X1) (hy1 : y1 * Z1 = Y1) (ht1 : (x1 * y1) * Z1 = T1)
    (hypx : (y2 + x2) * Z2 = ypx2) (hymx : (y2 - x2) * Z2 = ymx2)
    (ht2d : (2 * d * (x2 * y2)) * Z2 = t2d2)
    (hdp : 1 + d * ((x1 * (-x2)) * (y1 * y2)) ≠ 0)
    (hdm : 1 - d * ((x1 * (-x2)) * (y1 * y2)) ≠ 0) :
    let dp := 1 + d * ((x1 * (-x2)) * (y1 * y2))
    let dm := 1 - d * ((x1 * (-x2)) * (y1 * y2))
    let pm := (X1 + Y1) * ymx2
    let mp := (Y1 - X1) * ypx2
    let zz2 := Z1 * Z2 + Z1 * Z2
    let tt := T1 * t2d2;
    zz2 - tt = 2 * (Z1 * Z2) * dp ∧
    zz2 + tt = 2 * (Z1 * Z2) * dm ∧
    ((x1 * y2 + y1 * (-x2)) * dp⁻¹) * (2 * (Z1 * Z2) * dp) = pm - mp ∧
    ((y1 * y2 + x1 * (-x2)) * dm⁻¹) * (2 * (Z1 * Z2) * dm) = mp + pm := by
  grind

/-- Algebraic soundness of `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub`. -/
theorem edSubProjNiels_completed_valid {pt : Ed51Point} {n : ProjNiels51} {P Q : EdPoint}
    (hpt : Ed51Valid pt P) (hn : ProjNiels51Valid n Q)
    {PM MP TT2d ZZ : Fe51}
    (hPM : Fe51Tight PM) (hMP : Fe51Tight MP) (hTT2d : Fe51Tight TT2d) (hZZ : Fe51Tight ZZ)
    (hPM_fp : fe51ToFp PM = fpMul (fe51ToFp (fe51Add pt.X pt.Y)) (fe51ToFp n.Y_minus_X))
    (hMP_fp : fe51ToFp MP = fpMul (fe51ToFp (fe51Sub pt.Y pt.X)) (fe51ToFp n.Y_plus_X))
    (hTT2d_fp : fe51ToFp TT2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.T2d))
    (hZZ_fp : fe51ToFp ZZ = fpMul (fe51ToFp pt.Z) (fe51ToFp n.Z)) :
    Completed51Valid
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ZZ) TT2d, fe51Add (fe51Double ZZ) TT2d⟩
      (edSub P Q) := by
  rcases hpt with ⟨⟨hX1, hY1, _, _⟩, hP, hZ1_0, hx1Z, hy1Z, hxy1Z⟩
  rcases hn with ⟨_, hQ, hZ2_0, hypx2, hymx2, ht2d2⟩
  have hnQ := edOnCurve_edNeg hQ
  have hxy1_add := fe51Add_wide_of_tight hX1 hY1
  have hyx1_sub := fe51Sub_props (Field51Base.Fe51Tight.toWide hY1) (Field51Base.Fe51Tight.toWide hX1)
  have hzz2 := fe51Double_props hZZ
  have houtX := fe51Sub_props (Field51Base.Fe51Tight.toWide hPM) (Field51Base.Fe51Tight.toWide hMP)
  have houtY := fe51Add_wide_of_tight hMP hPM
  have houtZ := fe51Sub_props (EdwardsDefs.Fe51Med.toWide hzz2.1) (Field51Base.Fe51Tight.toWide hTT2d)
  have houtT := fe51Add_med_tight_props hzz2.1 hTT2d
  have hneg_x : Fp.ofNat (edNeg Q).x = -Fp.ofNat Q.x := by
    change Fp.ofNat (fpNeg Q.x) = -Fp.ofNat Q.x; exact Fp.ofNat_fpNeg Q.x
  have hneg_y : Fp.ofNat (edNeg Q).y = Fp.ofNat Q.y := by
    change Fp.ofNat (Q.y % p25519) = Fp.ofNat Q.y; exact Fp.ofNat_mod Q.y
  have hdp := edAdd_fp_denom_add_ne_zero hP hnQ
  have hdm := edAdd_fp_denom_sub_ne_zero hP hnQ
  rw [hneg_x, hneg_y] at hdp hdm
  have hZ1_ne : Fp.ofNat (fe51ToFp pt.Z) ≠ 0 := fp_ofNat_ne_zero (fe51ToFp_lt pt.Z) hZ1_0
  have hZ2_ne : Fp.ofNat (fe51ToFp n.Z) ≠ 0 := fp_ofNat_ne_zero (fe51ToFp_lt n.Z) hZ2_0
  have hx1Z' : Fp.ofNat P.x * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.X) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hx1Z
  have hy1Z' : Fp.ofNat P.y * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.Y) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hy1Z
  have hxy1Z' :
      (Fp.ofNat P.x * Fp.ofNat P.y) * Fp.ofNat (fe51ToFp pt.Z) = Fp.ofNat (fe51ToFp pt.T) := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat hxy1Z
  have hypx2' :
      (Fp.ofNat Q.y + Fp.ofNat Q.x) * Fp.ofNat (fe51ToFp n.Z) =
        Fp.ofNat (fe51ToFp n.Y_plus_X) := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpAdd] using congrArg Fp.ofNat hypx2
  have hymx2' :
      (Fp.ofNat Q.y - Fp.ofNat Q.x) * Fp.ofNat (fe51ToFp n.Z) =
        Fp.ofNat (fe51ToFp n.Y_minus_X) := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpSub] using congrArg Fp.ofNat hymx2
  have ht2d2' :
      (2 * Fp.ofNat edD * (Fp.ofNat Q.x * Fp.ofNat Q.y)) * Fp.ofNat (fe51ToFp n.Z) =
        Fp.ofNat (fe51ToFp n.T2d) := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_edD2] using congrArg Fp.ofNat ht2d2
  have hr := edSubNiels_ring (Fp.ofNat edD) (Fp.ofNat P.x) (Fp.ofNat P.y)
    (Fp.ofNat Q.x) (Fp.ofNat Q.y)
    (Fp.ofNat (fe51ToFp pt.X)) (Fp.ofNat (fe51ToFp pt.Y))
    (Fp.ofNat (fe51ToFp pt.Z)) (Fp.ofNat (fe51ToFp pt.T))
    (Fp.ofNat (fe51ToFp n.Y_plus_X)) (Fp.ofNat (fe51ToFp n.Y_minus_X))
    (Fp.ofNat (fe51ToFp n.Z)) (Fp.ofNat (fe51ToFp n.T2d))
    hx1Z' hy1Z' hxy1Z' hypx2' hymx2' ht2d2' hdp hdm
  have houtZ_eq :
      Fp.ofNat (fe51ToFp (fe51Sub (fe51Double ZZ) TT2d)) =
        2 * (Fp.ofNat (fe51ToFp pt.Z) * Fp.ofNat (fe51ToFp n.Z)) *
          (1 + Fp.ofNat edD *
            ((Fp.ofNat P.x * (-Fp.ofNat Q.x)) * (Fp.ofNat P.y * Fp.ofNat Q.y))) := by
    rw [houtZ.2, Fp.ofNat_fpSub, hzz2.2, Fp.ofNat_fpAdd, hZZ_fp, hTT2d_fp,
        Fp.ofNat_fpMul, Fp.ofNat_fpMul]
    exact hr.1
  have houtT_eq :
      Fp.ofNat (fe51ToFp (fe51Add (fe51Double ZZ) TT2d)) =
        2 * (Fp.ofNat (fe51ToFp pt.Z) * Fp.ofNat (fe51ToFp n.Z)) *
          (1 - Fp.ofNat edD *
            ((Fp.ofNat P.x * (-Fp.ofNat Q.x)) * (Fp.ofNat P.y * Fp.ofNat Q.y))) := by
    rw [houtT.2, Fp.ofNat_fpAdd, hzz2.2, Fp.ofNat_fpAdd, hZZ_fp, hTT2d_fp,
        Fp.ofNat_fpMul, Fp.ofNat_fpMul]
    exact hr.2.1
  refine ⟨⟨Field51Base.Fe51Tight.toWide houtX.1, houtY.1,
    Field51Base.Fe51Tight.toWide houtZ.1, houtT.1⟩, edOnCurve_edSub hP hQ, ?_, ?_, ?_, ?_⟩
  · change fe51ToFp (fe51Sub (fe51Double ZZ) TT2d) ≠ 0
    rw [← Field51Base.fe51ToFp_mod_p (fe51Sub (fe51Double ZZ) TT2d)]
    apply fp_ne_zero_of_ofNat
    rw [houtZ_eq]
    exact Fp.mul_ne_zero (Fp.mul_ne_zero Fp.two_ne_zero (Fp.mul_ne_zero hZ1_ne hZ2_ne)) hdp
  · change fe51ToFp (fe51Add (fe51Double ZZ) TT2d) ≠ 0
    rw [← Field51Base.fe51ToFp_mod_p (fe51Add (fe51Double ZZ) TT2d)]
    apply fp_ne_zero_of_ofNat
    rw [houtT_eq]
    exact Fp.mul_ne_zero (Fp.mul_ne_zero Fp.two_ne_zero (Fp.mul_ne_zero hZ1_ne hZ2_ne)) hdm
  · change fpMul (edAdd P (edNeg Q)).x (fe51ToFp (fe51Sub (fe51Double ZZ) TT2d)) =
      fe51ToFp (fe51Sub PM MP)
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [Fp.ofNat_fpMul, edAdd_fp_x, hneg_x, hneg_y, houtZ_eq, houtX.2, Fp.ofNat_fpSub,
        hPM_fp, hMP_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul,
        hxy1_add.2, hyx1_sub.2, Fp.ofNat_fpAdd, Fp.ofNat_fpSub]
    exact hr.2.2.1
  · change fpMul (edAdd P (edNeg Q)).y (fe51ToFp (fe51Add (fe51Double ZZ) TT2d)) =
      fe51ToFp (fe51Add MP PM)
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fe51ToFp_lt _)
    rw [Fp.ofNat_fpMul, edAdd_fp_y, hneg_x, hneg_y, houtT_eq, houtY.2, Fp.ofNat_fpAdd,
        hPM_fp, hMP_fp, Fp.ofNat_fpMul, Fp.ofNat_fpMul,
        hxy1_add.2, hyx1_sub.2, Fp.ofNat_fpAdd, Fp.ofNat_fpSub]
    exact hr.2.2.2

private theorem affineNiels_as_projNiels {n : AffineNiels51} {Q : EdPoint}
    (hn : AffineNiels51Valid n Q) :
    ProjNiels51Valid ⟨n.y_plus_x, n.y_minus_x, fe51One, n.xy2d⟩ Q := by
  rcases hn with ⟨⟨h1, h2, h3⟩, hQ, he1, he2, he3⟩
  refine ⟨⟨EdwardsDefs.Fe51Tight.toMed h1, EdwardsDefs.Fe51Tight.toMed h2, fe51One_tight, h3⟩,
    hQ, ?_, ?_, ?_, ?_⟩
  · change fe51ToFp fe51One ≠ 0
    rw [fe51ToFp_one]; decide
  · change fpMul (fpAdd Q.y Q.x) (fe51ToFp fe51One) = fe51ToFp n.y_plus_x
    rw [fe51ToFp_one, fpMul_one, he1, Nat.mod_eq_of_lt (fpAdd_lt _ _)]
  · change fpMul (fpSub Q.y Q.x) (fe51ToFp fe51One) = fe51ToFp n.y_minus_x
    rw [fe51ToFp_one, fpMul_one, he2, Nat.mod_eq_of_lt (fpSub_lt _ _)]
  · change fpMul (fpMul edD2 (fpMul Q.x Q.y)) (fe51ToFp fe51One) = fe51ToFp n.xy2d
    rw [fe51ToFp_one, fpMul_one, he3, Nat.mod_eq_of_lt (fpMul_lt _ _)]

/-- Algebraic soundness of `<&EdwardsPoint as Add<&AffineNielsPoint>>::add`. -/
theorem edAddAffineNiels_completed_valid {pt : Ed51Point} {n : AffineNiels51} {P Q : EdPoint}
    (hpt : Ed51Valid pt P) (hn : AffineNiels51Valid n Q)
    {PP MM Txy2d : Fe51}
    (hPP : Fe51Tight PP) (hMM : Fe51Tight MM) (hTxy2d : Fe51Tight Txy2d)
    (hPP_fp : fe51ToFp PP = fpMul (fe51ToFp (fe51Add pt.X pt.Y)) (fe51ToFp n.y_plus_x))
    (hMM_fp : fe51ToFp MM = fpMul (fe51ToFp (fe51Sub pt.Y pt.X)) (fe51ToFp n.y_minus_x))
    (hTxy2d_fp : fe51ToFp Txy2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.xy2d)) :
    Completed51Valid
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double pt.Z) Txy2d, fe51Sub (fe51Double pt.Z) Txy2d⟩
      (edAdd P Q) := by
  have hZ_mul : fe51ToFp pt.Z = fpMul (fe51ToFp pt.Z) (fe51ToFp fe51One) := by
    rw [fe51ToFp_one, fpMul_one, Nat.mod_eq_of_lt (fe51ToFp_lt pt.Z)]
  exact edAddProjNiels_completed_valid hpt (affineNiels_as_projNiels hn)
    hPP hMM hTxy2d hpt.1.2.2.1 hPP_fp hMM_fp hTxy2d_fp hZ_mul

/-- Algebraic soundness of `<&EdwardsPoint as Sub<&AffineNielsPoint>>::sub`. -/
theorem edSubAffineNiels_completed_valid {pt : Ed51Point} {n : AffineNiels51} {P Q : EdPoint}
    (hpt : Ed51Valid pt P) (hn : AffineNiels51Valid n Q)
    {PM MP Txy2d : Fe51}
    (hPM : Fe51Tight PM) (hMP : Fe51Tight MP) (hTxy2d : Fe51Tight Txy2d)
    (hPM_fp : fe51ToFp PM = fpMul (fe51ToFp (fe51Add pt.X pt.Y)) (fe51ToFp n.y_minus_x))
    (hMP_fp : fe51ToFp MP = fpMul (fe51ToFp (fe51Sub pt.Y pt.X)) (fe51ToFp n.y_plus_x))
    (hTxy2d_fp : fe51ToFp Txy2d = fpMul (fe51ToFp pt.T) (fe51ToFp n.xy2d)) :
    Completed51Valid
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double pt.Z) Txy2d, fe51Add (fe51Double pt.Z) Txy2d⟩
      (edSub P Q) := by
  have hZ_mul : fe51ToFp pt.Z = fpMul (fe51ToFp pt.Z) (fe51ToFp fe51One) := by
    rw [fe51ToFp_one, fpMul_one, Nat.mod_eq_of_lt (fe51ToFp_lt pt.Z)]
  exact edSubProjNiels_completed_valid hpt (affineNiels_as_projNiels hn)
    hPM hMP hTxy2d hpt.1.2.2.1 hPM_fp hMP_fp hTxy2d_fp hZ_mul

/-! ## 4. `ptsTo` Splitting & `BitVec` / SIMD Normalization Helpers -/

theorem ptsTo_proj51Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (pt : Proj51Point) :
    ptsTo ptr dq (proj51Bytes pt) =
      (ptsTo ptr dq (fe51Bytes pt.X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes pt.Z)) := by
  dsimp only [proj51Bytes]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

theorem ptsTo_completed51Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (pt : Completed51Point) :
    ptsTo ptr dq (completed51Bytes pt) =
      (ptsTo ptr dq (fe51Bytes pt.X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes pt.Z) ∗
       ptsTo (ptr + 120#64) dq (fe51Bytes pt.T)) := by
  dsimp only [completed51Bytes]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

theorem ptsTo_projNiels51Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (n : ProjNiels51) :
    ptsTo ptr dq (projNiels51Bytes n) =
      (ptsTo ptr dq (fe51Bytes n.Y_plus_X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes n.Y_minus_X) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes n.Z) ∗
       ptsTo (ptr + 120#64) dq (fe51Bytes n.T2d)) := by
  dsimp only [projNiels51Bytes]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

theorem ptsTo_affineNiels51Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (n : AffineNiels51) :
    ptsTo ptr dq (affineNiels51Bytes n) =
      (ptsTo ptr dq (fe51Bytes n.y_plus_x) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes n.y_minus_x) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes n.xy2d)) := by
  dsimp only [affineNiels51Bytes]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

theorem ptsToU128_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64]
  have hlo : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp only [hi_lt, decide_true, Bool.true_and, ↓reduceIte]
  have hhi : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    have hge : ¬(64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp only [hi_lt, decide_true, Bool.true_and, hge, ↓reduceIte, hsub]
  rw [hlo, hhi]

theorem ptsTo_fe51Bytes_u128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
       ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq]
  dsimp only [fe51PtsTo]
  rw [ptsToU128_pair64, ptsToU128_pair64]
  have h24 : ptr + 16#64 + 8#64 = ptr + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h24]
  simp only [AtomSep.sepConj_assoc]

theorem bv64_sub_add_eq (a b c : BitVec 64) : a - b + c = a + c - b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  exact BitVec.add_comm _ _

theorem bv64_zext32_trunc32_shr51 (d : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (d >>> 51)) = d >>> 51 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h32 : i < 32
  · simp only [hi, h32, decide_true, Bool.true_and]
  · simp only [hi, h32, decide_true, decide_false, Bool.true_and, Bool.false_and]
    exact (BitVec.getLsbD_of_ge d (51 + i) (by omega)).symm

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
