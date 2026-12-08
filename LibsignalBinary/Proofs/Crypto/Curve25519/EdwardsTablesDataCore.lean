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
# Core Parser, Eager WHNF Recurrence, & Soundness for `.rodata` Tables (`EdwardsTablesDataCore`)

Provides `AtomSep.Process.withNat`-forced byte parsers and `fpInv`-free extended-coordinate table
checkers (`Nat.blt` / `Nat.beq` + `bif`, zero `DecidableEq` / `BEq` thunks) for `.rodata`
basepoint table certification in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore

open AtomSep (
  SepProp Dfrac Entails emp ptsTo
  pers_dup sepConj_mono sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.Process (withNat withNat_eq)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  dataAtomRealizesSlice_bounds roDataAtomLoaded_noRelocs
)
open VerifiedLibraries.Common (
  fpAdd fpSub fpMul edD2
  EdPoint EdExtPoint edBasepoint edOnCurve edAdd edSmul
  edExtOfAffine edExtToAffine edExtAdd
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (
  fpAdd_lt fpSub_lt fpMul_lt
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp EdExtValid edOnCurve_edBasepoint
  edExtToAffine_edExtOfAffine edExtValid_edExtOfAffine
  edExtToAffine_fp_x edExtToAffine_fp_y edExtAdd_toAffine edExtValid_edExtAdd
  edAdd_comm
  edNatSmul edNatSmul_one edNatSmul_two edNatSmul_add edNatSmul_mul
  edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51ToFp fe51ToFp_lt Fe51Tight
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  affineNielsTableBytes basepointRadix16TableBytes fe51AffineNielsZero
  AffineNielsTable8 AffineNielsNafTable64 BasepointRadix16Table32
)

/-! ## 1. Eager `withNat` `AffineNiels51` Byte Parser & Round-Trip Theorems -/

@[expose] def packU64Nat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Nat :=
  b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
    256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val))))))

private theorem leBytes64_packU64Nat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (BitVec.ofNat 64 (packU64Nat b0 b1 b2 b3 b4 b5 b6 b7)) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  let v := packU64Nat b0 b1 b2 b3 b4 b5 b6 b7
  have hv_def : v = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
      256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))) := rfl
  have hv : (BitVec.ofNat 64 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hextr (s : Nat) (b : BitVec 8) (heq : (v / 2 ^ s) % 256 = b.toNat) :
      (BitVec.ofNat 64 v).extractLsb' s 8 = b := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 8 ((BitVec.ofNat 64 v).toNat >>> s)).toNat = b.toNat
    rw [BitVec.toNat_ofNat, hv, Nat.shiftRight_eq_div_pow]
    exact heq
  unfold Arm64.leBytes64
  rw [hextr 0 b0 (by omega), hextr 8 b1 (by omega), hextr 16 b2 (by omega), hextr 24 b3 (by omega),
      hextr 32 b4 (by omega), hextr 40 b5 (by omega), hextr 48 b6 (by omega), hextr 56 b7 (by omega)]

@[expose] def parseU64LE : List (BitVec 8) → Option (BitVec 64 × List (BitVec 8))
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      withNat (packU64Nat b0 b1 b2 b3 b4 b5 b6 b7) fun v => some (BitVec.ofNat 64 v, rest)
  | _ => none

private theorem parseU64LE_bytes {bs rest : List (BitVec 8)} {w : BitVec 64}
    (h : parseU64LE bs = some (w, rest)) :
    bs = Arm64.leBytes64 w ++ rest := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =>
    dsimp only [parseU64LE] at h
    rw [withNat_eq] at h
    injection h with hp
    injection hp with hw htail
    subst hw htail
    rw [leBytes64_packU64Nat]
    rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => contradiction

@[expose] def parseFe51 (bs : List (BitVec 8)) : Option (Fe51 × List (BitVec 8)) :=
  match parseU64LE bs with
  | none => none
  | some (l0, bs1) =>
  match parseU64LE bs1 with
  | none => none
  | some (l1, bs2) =>
  match parseU64LE bs2 with
  | none => none
  | some (l2, bs3) =>
  match parseU64LE bs3 with
  | none => none
  | some (l3, bs4) =>
  match parseU64LE bs4 with
  | none => none
  | some (l4, bs5) => some (⟨l0, l1, l2, l3, l4⟩, bs5)

private theorem parseFe51_bytes {bs rest : List (BitVec 8)} {fe : Fe51}
    (h : parseFe51 bs = some (fe, rest)) :
    bs = fe51Bytes fe ++ rest := by
  dsimp only [parseFe51] at h
  cases h0 : parseU64LE bs with
  | none => rw [h0] at h; contradiction
  | some p0 =>
    rcases p0 with ⟨l0, bs1⟩; rw [h0] at h; dsimp only at h
    cases h1 : parseU64LE bs1 with
    | none => rw [h1] at h; contradiction
    | some p1 =>
      rcases p1 with ⟨l1, bs2⟩; rw [h1] at h; dsimp only at h
      cases h2 : parseU64LE bs2 with
      | none => rw [h2] at h; contradiction
      | some p2 =>
        rcases p2 with ⟨l2, bs3⟩; rw [h2] at h; dsimp only at h
        cases h3 : parseU64LE bs3 with
        | none => rw [h3] at h; contradiction
        | some p3 =>
          rcases p3 with ⟨l3, bs4⟩; rw [h3] at h; dsimp only at h
          cases h4 : parseU64LE bs4 with
          | none => rw [h4] at h; contradiction
          | some p4 =>
            rcases p4 with ⟨l4, bs5⟩; rw [h4] at h; dsimp only at h
            injection h with hp; injection hp with hfe hrest; subst hfe hrest
            rw [parseU64LE_bytes h0, parseU64LE_bytes h1, parseU64LE_bytes h2,
                parseU64LE_bytes h3, parseU64LE_bytes h4]
            simp only [fe51Bytes, List.append_assoc]

@[expose] def parseAffineNiels1 (bs : List (BitVec 8)) : Option (AffineNiels51 × List (BitVec 8)) :=
  match parseFe51 bs with
  | none => none
  | some (ypx, bs1) =>
  match parseFe51 bs1 with
  | none => none
  | some (ymx, bs2) =>
  match parseFe51 bs2 with
  | none => none
  | some (xy2d, bs3) => some (⟨ypx, ymx, xy2d⟩, bs3)

private theorem parseAffineNiels1_bytes {bs rest : List (BitVec 8)} {n : AffineNiels51}
    (h : parseAffineNiels1 bs = some (n, rest)) :
    bs = affineNiels51Bytes n ++ rest := by
  dsimp only [parseAffineNiels1] at h
  cases h0 : parseFe51 bs with
  | none => rw [h0] at h; contradiction
  | some p0 =>
    rcases p0 with ⟨ypx, bs1⟩; rw [h0] at h; dsimp only at h
    cases h1 : parseFe51 bs1 with
    | none => rw [h1] at h; contradiction
    | some p1 =>
      rcases p1 with ⟨ymx, bs2⟩; rw [h1] at h; dsimp only at h
      cases h2 : parseFe51 bs2 with
      | none => rw [h2] at h; contradiction
      | some p2 =>
        rcases p2 with ⟨xy2d, bs3⟩; rw [h2] at h; dsimp only at h
        injection h with hp; injection hp with hn hrest; subst hn hrest
        rw [parseFe51_bytes h0, parseFe51_bytes h1, parseFe51_bytes h2]
        simp only [affineNiels51Bytes, List.append_assoc]

@[expose] def parseAffineNielsLoop :
    Nat → List (BitVec 8) → List AffineNiels51 → Option (List AffineNiels51 × List (BitVec 8))
  | 0, bs, acc => some (acc.reverse, bs)
  | k + 1, bs, acc =>
      match parseAffineNiels1 bs with
      | none => none
      | some (n, rest) => parseAffineNielsLoop k rest (n :: acc)

private theorem parseAffineNielsLoop_spec (k : Nat) :
    ∀ (bs rest : List (BitVec 8)) (acc ns : List AffineNiels51),
      parseAffineNielsLoop k bs acc = some (ns, rest) →
      affineNielsTableBytes acc.reverse ++ bs = affineNielsTableBytes ns ++ rest ∧
      ns.length = acc.length + k := by
  induction k with
  | zero =>
    intro bs rest acc ns h
    dsimp only [parseAffineNielsLoop] at h
    injection h with hp; injection hp with hns hrest; subst hns hrest
    exact ⟨rfl, by simp⟩
  | succ k ih =>
    intro bs rest acc ns h
    dsimp only [parseAffineNielsLoop] at h
    cases h1 : parseAffineNiels1 bs with
    | none => rw [h1] at h; contradiction
    | some p =>
      rcases p with ⟨n, bs1⟩; rw [h1] at h; dsimp only at h
      obtain ⟨hb, hlen⟩ := ih bs1 rest (n :: acc) ns h
      refine ⟨?_, ?_⟩
      · rw [parseAffineNiels1_bytes h1, ← List.append_assoc]
        have hcat : affineNielsTableBytes acc.reverse ++ affineNiels51Bytes n =
            affineNielsTableBytes (n :: acc).reverse := by
          simp [affineNielsTableBytes, List.flatMap_append]
        rw [hcat]; exact hb
      · simp only [List.length_cons] at hlen; omega

@[expose] def parseRadix16Loop :
    Nat → List (BitVec 8) → List (List AffineNiels51) →
      Option (List (List AffineNiels51) × List (BitVec 8))
  | 0, bs, acc => some (acc.reverse, bs)
  | m + 1, bs, acc =>
      match parseAffineNielsLoop 8 bs [] with
      | none => none
      | some (row, rest) => parseRadix16Loop m rest (row :: acc)

private theorem parseRadix16Loop_spec (m : Nat) :
    ∀ (bs rest : List (BitVec 8)) (acc tabs : List (List AffineNiels51)),
      parseRadix16Loop m bs acc = some (tabs, rest) →
      basepointRadix16TableBytes acc.reverse ++ bs = basepointRadix16TableBytes tabs ++ rest ∧
      tabs.length = acc.length + m := by
  induction m with
  | zero =>
    intro bs rest acc tabs h
    dsimp only [parseRadix16Loop] at h
    injection h with hp; injection hp with htabs hrest; subst htabs hrest
    exact ⟨rfl, by simp⟩
  | succ m ih =>
    intro bs rest acc tabs h
    dsimp only [parseRadix16Loop] at h
    cases h1 : parseAffineNielsLoop 8 bs [] with
    | none => rw [h1] at h; contradiction
    | some p =>
      rcases p with ⟨row, bs1⟩; rw [h1] at h; dsimp only at h
      obtain ⟨hrow_b, _⟩ := parseAffineNielsLoop_spec 8 bs bs1 [] row h1
      simp only [List.reverse_nil, affineNielsTableBytes, List.flatMap_nil, List.nil_append] at hrow_b
      obtain ⟨hb, hlen⟩ := ih bs1 rest (row :: acc) tabs h
      refine ⟨?_, ?_⟩
      · rw [hrow_b, ← List.append_assoc]
        have hcat : basepointRadix16TableBytes acc.reverse ++ row.flatMap affineNiels51Bytes =
            basepointRadix16TableBytes (row :: acc).reverse := by
          simp [basepointRadix16TableBytes, affineNielsTableBytes, List.flatMap_append]
        rw [hcat]; exact hb
      · simp only [List.length_cons] at hlen; omega

/-! ## 2. Eager Extended-Coordinate Recurrences & `Nat.blt`/`Nat.beq` `bif` Checker -/

private theorem cond_true_iff {c t : Bool} :
    (bif c then t else false) = true ↔ c = true ∧ t = true := by
  cases c <;> cases t <;> decide

/-- Force all four `EdExtPoint` coordinates to ground `Nat` literals in kernel WHNF. -/
@[expose] def forceExt (Q : EdExtPoint) : EdExtPoint :=
  withNat Q.X fun x =>
  withNat Q.Y fun y =>
  withNat Q.Z fun z =>
  withNat Q.T fun t => ⟨x, y, z, t⟩

private theorem forceExt_eq (Q : EdExtPoint) : forceExt Q = Q := by
  unfold forceExt
  rw [withNat_eq, withNat_eq, withNat_eq, withNat_eq]

@[expose] def edExtAddFast (P Q : EdExtPoint) : EdExtPoint :=
  forceExt (edExtAdd P Q)

private theorem edExtAddFast_eq (P Q : EdExtPoint) : edExtAddFast P Q = edExtAdd P Q :=
  forceExt_eq (edExtAdd P Q)

@[expose] def fe51ToFpFast (fe : Fe51) : Nat :=
  withNat (fe51ToFp fe) fun v => v

private theorem fe51ToFpFast_eq (fe : Fe51) : fe51ToFpFast fe = fe51ToFp fe := by
  unfold fe51ToFpFast
  rw [withNat_eq]

@[expose] def checkFe51Tight (fe : Fe51) : Bool :=
  bif Nat.blt fe.l0.toFin.val 4503599627370496 then
  bif Nat.blt fe.l1.toFin.val 4503599627370496 then
  bif Nat.blt fe.l2.toFin.val 4503599627370496 then
  bif Nat.blt fe.l3.toFin.val 4503599627370496 then
    Nat.blt fe.l4.toFin.val 4503599627370496
  else false else false else false else false

@[expose] def checkAffineNielsVsExt (n : AffineNiels51) (Q : EdExtPoint) : Bool :=
  bif checkFe51Tight n.y_plus_x then
  bif checkFe51Tight n.y_minus_x then
  bif checkFe51Tight n.xy2d then
  bif Nat.beq (fpMul (fe51ToFpFast n.y_plus_x) Q.Z) (fpAdd Q.Y Q.X) then
  bif Nat.beq (fpMul (fe51ToFpFast n.y_minus_x) Q.Z) (fpSub Q.Y Q.X) then
    Nat.beq (fpMul (fe51ToFpFast n.xy2d) Q.Z) (fpMul edD2 Q.T)
  else false else false else false else false else false

private theorem checkFe51Tight_sound {fe : Fe51} (h : checkFe51Tight fe = true) :
    Fe51Tight fe := by
  unfold checkFe51Tight at h
  simp only [cond_true_iff, Nat.blt_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  have h52 : (4503599627370496 : Nat) = 2 ^ 52 := by decide
  change fe.l0.toNat < _ at h0; change fe.l1.toNat < _ at h1
  change fe.l2.toNat < _ at h2; change fe.l3.toNat < _ at h3; change fe.l4.toNat < _ at h4
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem niels_ext_ring (v1 v2 v3 X Y Z T ax ay d2 : Fp)
    (hZ : Z ≠ 0) (htz : T * Z = X * Y)
    (hax : ax = X * Z⁻¹) (hay : ay = Y * Z⁻¹)
    (e1 : v1 * Z = Y + X) (e2 : v2 * Z = Y - X) (e3 : v3 * Z = d2 * T) :
    v1 = ay + ax ∧ v2 = ay - ax ∧ v3 = d2 * (ax * ay) := by
  grind

private theorem checkAffineNielsVsExt_sound {n : AffineNiels51} {Q : EdExtPoint}
    (hQ : EdExtValid Q) (hchk : checkAffineNielsVsExt n Q = true) :
    AffineNiels51Valid n (edExtToAffine Q) := by
  unfold checkAffineNielsVsExt at hchk
  rw [cond_true_iff, cond_true_iff, cond_true_iff, cond_true_iff, cond_true_iff] at hchk
  rcases hchk with ⟨ht1, ht2, ht3, e1, e2, e3⟩
  rw [Nat.beq_eq, fe51ToFpFast_eq] at e1 e2 e3
  have e1' : Fp.ofNat (fe51ToFp n.y_plus_x) * Fp.ofNat Q.Z = Fp.ofNat Q.Y + Fp.ofNat Q.X := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpAdd] using congrArg Fp.ofNat e1
  have e2' : Fp.ofNat (fe51ToFp n.y_minus_x) * Fp.ofNat Q.Z = Fp.ofNat Q.Y - Fp.ofNat Q.X := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpSub] using congrArg Fp.ofNat e2
  have e3' : Fp.ofNat (fe51ToFp n.xy2d) * Fp.ofNat Q.Z = Fp.ofNat edD2 * Fp.ofNat Q.T := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat e3
  have hr := niels_ext_ring
    (Fp.ofNat (fe51ToFp n.y_plus_x)) (Fp.ofNat (fe51ToFp n.y_minus_x)) (Fp.ofNat (fe51ToFp n.xy2d))
    (Fp.ofNat Q.X) (Fp.ofNat Q.Y) (Fp.ofNat Q.Z) (Fp.ofNat Q.T)
    (Fp.ofNat (edExtToAffine Q).x) (Fp.ofNat (edExtToAffine Q).y) (Fp.ofNat edD2)
    hQ.z_ne_zero hQ.tz_eq_xy (edExtToAffine_fp_x Q) (edExtToAffine_fp_y Q) e1' e2' e3'
  refine ⟨⟨checkFe51Tight_sound ht1, checkFe51Tight_sound ht2, checkFe51Tight_sound ht3⟩,
    hQ.on_curve, ?_, ?_, ?_⟩
  · change fe51ToFp n.y_plus_x = fpAdd (edExtToAffine Q).y (edExtToAffine Q).x
    apply Fp.eq_of_ofNat_eq (fe51ToFp_lt _) (fpAdd_lt _ _)
    rw [Fp.ofNat_fpAdd]; exact hr.1
  · change fe51ToFp n.y_minus_x = fpSub (edExtToAffine Q).y (edExtToAffine Q).x
    apply Fp.eq_of_ofNat_eq (fe51ToFp_lt _) (fpSub_lt _ _)
    rw [Fp.ofNat_fpSub]; exact hr.2.1
  · change fe51ToFp n.xy2d = fpMul edD2 (fpMul (edExtToAffine Q).x (edExtToAffine Q).y)
    apply Fp.eq_of_ofNat_eq (fe51ToFp_lt _) (fpMul_lt _ _)
    rw [Fp.ofNat_fpMul, Fp.ofNat_fpMul]; exact hr.2.2

@[expose] def edExtDouble1 (Q : EdExtPoint) : EdExtPoint :=
  edExtAddFast Q Q

@[expose] def iterEdExtDouble (Q : EdExtPoint) : Nat → EdExtPoint
  | 0 => forceExt Q
  | k + 1 => edExtDouble1 (iterEdExtDouble Q k)

@[expose] def baseRowExt : Nat → EdExtPoint
  | 0 => forceExt (edExtOfAffine edBasepoint)
  | i + 1 => iterEdExtDouble (baseRowExt i) 8

section SymbolicSoundness

attribute [local irreducible] edExtToAffine edSmul edBasepoint edExtAdd edExtOfAffine

private theorem congr_edAdd {a1 a2 b1 b2 : EdPoint} (ha : a1 = a2) (hb : b1 = b2) :
    edAdd a1 b1 = edAdd a2 b2 := by
  cases ha; cases hb; rfl

private theorem iterEdExtDouble_spec {Q : EdExtPoint} (hQ : EdExtValid Q) (k : Nat) :
    EdExtValid (iterEdExtDouble Q k) ∧
    edExtToAffine (iterEdExtDouble Q k) = edNatSmul (2 ^ k) (edExtToAffine Q) := by
  induction k with
  | zero =>
    dsimp only [iterEdExtDouble]; rw [forceExt_eq]
    exact ⟨hQ, (edNatSmul_one hQ.on_curve).symm⟩
  | succ k ih =>
    dsimp only [iterEdExtDouble, edExtDouble1]; rw [edExtAddFast_eq]
    have hv : EdExtValid (edExtAdd (iterEdExtDouble Q k) (iterEdExtDouble Q k)) :=
      edExtValid_edExtAdd ih.1 ih.1
    have h1 := edExtAdd_toAffine ih.1 ih.1
    have h2 := congr_edAdd ih.2 ih.2
    have h3 := (edNatSmul_add (2 ^ k) (2 ^ k) hQ.on_curve).symm
    have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    exact ⟨hv, (h1.trans (h2.trans h3)).trans
      (congrArg (fun n => edNatSmul n (edExtToAffine Q)) hpow)⟩

private theorem baseRowExt_spec (i : Nat) (hi : i < 32) :
    EdExtValid (baseRowExt i) ∧
    edExtToAffine (baseRowExt i) = edSmul (256 ^ i) edBasepoint := by
  have hnat : ∀ m : Nat,
      EdExtValid (baseRowExt m) ∧
      edExtToAffine (baseRowExt m) = edNatSmul (256 ^ m) edBasepoint := by
    intro m
    induction m with
    | zero =>
      dsimp only [baseRowExt]; rw [forceExt_eq]
      exact ⟨edExtValid_edExtOfAffine edOnCurve_edBasepoint,
        (edExtToAffine_edExtOfAffine edOnCurve_edBasepoint).trans
          (edNatSmul_one edOnCurve_edBasepoint).symm⟩
    | succ m ihm =>
      obtain ⟨hv, heq⟩ := iterEdExtDouble_spec ihm.1 8
      have hpow : 2 ^ 8 * 256 ^ m = 256 ^ (m + 1) := by
        rw [show (2 ^ 8 : Nat) = 256 from rfl, Nat.pow_succ, Nat.mul_comm]
      exact ⟨hv, (heq.trans (congrArg (edNatSmul (2 ^ 8)) ihm.2)).trans
        ((edNatSmul_mul (2 ^ 8) (256 ^ m) edOnCurve_edBasepoint).symm.trans
          (congrArg (fun n => edNatSmul n edBasepoint) hpow))⟩
  obtain ⟨hv, heq⟩ := hnat i
  have hlt : 256 ^ i < 2 ^ 256 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact ⟨hv, heq.trans (edSmul_eq_edNatSmul hlt edOnCurve_edBasepoint).symm⟩

@[expose] def checkRowEntries : List AffineNiels51 → EdExtPoint → EdExtPoint → Bool
  | [], _, _ => true
  | n :: ns, cur, base =>
      bif checkAffineNielsVsExt n cur then
        checkRowEntries ns (edExtAddFast cur base) base
      else false

private theorem checkRowEntries_sound (ns : List AffineNiels51) (base : EdExtPoint)
    (hbase : EdExtValid base) :
    ∀ (k : Nat) (cur : EdExtPoint),
      EdExtValid cur →
      edExtToAffine cur = edNatSmul (k + 1) (edExtToAffine base) →
      checkRowEntries ns cur base = true →
      ∀ j, j < ns.length →
        AffineNiels51Valid (ns.getD j fe51AffineNielsZero)
          (edNatSmul (k + 1 + j) (edExtToAffine base)) := by
  induction ns with
  | nil => intro _ _ _ _ _ j hj; simp at hj
  | cons n ns ih =>
    intro k cur hcur hcur_eq hchk j hj
    dsimp only [checkRowEntries] at hchk
    rw [cond_true_iff] at hchk
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero, ← hcur_eq]
      exact checkAffineNielsVsExt_sound hcur hchk.1
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      simp only [List.getD_cons_succ]
      rw [edExtAddFast_eq] at hchk
      have hnext_v := edExtValid_edExtAdd hcur hbase
      have hnext_eq :
          edExtToAffine (edExtAdd cur base) = edNatSmul (k + 2) (edExtToAffine base) := by
        refine (edExtAdd_toAffine hcur hbase).trans ?_
        have hstep : edAdd (edExtToAffine cur) (edExtToAffine base) =
            edAdd (edNatSmul (k + 1) (edExtToAffine base)) (edExtToAffine base) :=
          congrArg (fun X => edAdd X (edExtToAffine base)) hcur_eq
        exact hstep.trans (edAdd_comm (edNatSmul (k + 1) (edExtToAffine base)) (edExtToAffine base))
      have hih := ih (k + 1) (edExtAdd cur base) hnext_v hnext_eq hchk.2 j hj
      have hidx : k + 1 + 1 + j = k + 1 + (j + 1) := by omega
      rwa [hidx] at hih

@[expose] def checkBasepointRows : List (List AffineNiels51) → EdExtPoint → Bool
  | [], _ => true
  | row :: rows, base =>
      bif Nat.beq row.length 8 then
      bif checkRowEntries row base base then
        checkBasepointRows rows (iterEdExtDouble base 8)
      else false else false

private theorem checkBasepointRows_sound (rows : List (List AffineNiels51)) :
    ∀ (idx : Nat),
      checkBasepointRows rows (baseRowExt idx) = true →
      ∀ d, d < rows.length →
        idx + d < 32 →
        AffineNielsTable8 (rows.getD d []) (edSmul (256 ^ (idx + d)) edBasepoint) := by
  induction rows with
  | nil => intro _ _ d hd _; simp at hd
  | cons row rows ih =>
    intro idx hchk d hd hlt32
    dsimp only [checkBasepointRows] at hchk
    simp only [cond_true_iff, Nat.beq_eq] at hchk
    rcases hchk with ⟨hlen8, hrow, hrest⟩
    cases d with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      obtain ⟨hbase_v, hbase_eq⟩ := baseRowExt_spec idx (by omega)
      refine ⟨hlen8, fun j hj => ?_⟩
      have h1 : edExtToAffine (baseRowExt idx) = edNatSmul 1 (edExtToAffine (baseRowExt idx)) :=
        (edNatSmul_one hbase_v.on_curve).symm
      have hv := checkRowEntries_sound row (baseRowExt idx) hbase_v
        0 (baseRowExt idx) hbase_v h1 hrow j (by omega)
      have hj_lt : j + 1 < 2 ^ 256 := by omega
      have hcurve_smul : edOnCurve (edSmul (256 ^ idx) edBasepoint) = true := by
        rw [← hbase_eq]; exact hbase_v.on_curve
      have hpt_eq :
          edNatSmul (0 + 1 + j) (edExtToAffine (baseRowExt idx)) =
            edSmul (j + 1) (edSmul (256 ^ idx) edBasepoint) := by
        rw [show 0 + 1 + j = j + 1 by omega]
        exact (congrArg (edNatSmul (j + 1)) hbase_eq).trans
          (edSmul_eq_edNatSmul hj_lt hcurve_smul).symm
      rwa [hpt_eq] at hv
    | succ d =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hd
      simp only [List.getD_cons_succ]
      have hstep : iterEdExtDouble (baseRowExt idx) 8 = baseRowExt (idx + 1) := rfl
      rw [hstep] at hrest
      have hih := ih (idx + 1) hrest d hd (by omega)
      have hidx : idx + 1 + d = idx + (d + 1) := by omega
      rwa [hidx] at hih

@[expose] def checkOddEntries : List AffineNiels51 → EdExtPoint → EdExtPoint → Bool
  | [], _, _ => true
  | n :: ns, cur, step2 =>
      bif checkAffineNielsVsExt n cur then
        checkOddEntries ns (edExtAddFast cur step2) step2
      else false

private theorem checkOddEntries_sound (ns : List AffineNiels51) (step2 : EdExtPoint) (P : EdPoint)
    (hP : edOnCurve P = true) (hstep2 : EdExtValid step2)
    (hstep2_eq : edExtToAffine step2 = edNatSmul 2 P) :
    ∀ (k : Nat) (cur : EdExtPoint),
      EdExtValid cur →
      edExtToAffine cur = edNatSmul (2 * k + 1) P →
      checkOddEntries ns cur step2 = true →
      ∀ j, j < ns.length →
        AffineNiels51Valid (ns.getD j fe51AffineNielsZero) (edNatSmul (2 * (k + j) + 1) P) := by
  induction ns with
  | nil => intro _ _ _ _ _ j hj; simp at hj
  | cons n ns ih =>
    intro k cur hcur hcur_eq hchk j hj
    dsimp only [checkOddEntries] at hchk
    rw [cond_true_iff] at hchk
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero, ← hcur_eq]
      exact checkAffineNielsVsExt_sound hcur hchk.1
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      simp only [List.getD_cons_succ]
      rw [edExtAddFast_eq] at hchk
      have hnext_v := edExtValid_edExtAdd hcur hstep2
      have hnext_eq : edExtToAffine (edExtAdd cur step2) = edNatSmul (2 * (k + 1) + 1) P := by
        refine (edExtAdd_toAffine hcur hstep2).trans ?_
        have hstep : edAdd (edExtToAffine cur) (edExtToAffine step2) =
            edAdd (edNatSmul (2 * k + 1) P) (edNatSmul 2 P) := by
          rw [hcur_eq, hstep2_eq]
        refine hstep.trans ((edNatSmul_add (2 * k + 1) 2 hP).symm.trans ?_)
        exact congrArg (fun n => edNatSmul n P) (by omega)
      have hih := ih (k + 1) (edExtAdd cur step2) hnext_v hnext_eq hchk.2 j hj
      have hidx : 2 * (k + 1 + j) + 1 = 2 * (k + (j + 1)) + 1 := by omega
      rwa [hidx] at hih

/-! ## 3. Parameterized Parse-and-Certify Soundness & `.rodata` Bounds Helper -/

@[expose] def decodeRadix16Tables32 (bs : List (BitVec 8)) : List (List AffineNiels51) :=
  match parseRadix16Loop 32 bs [] with
  | some (tabs, _) => tabs
  | none => []

@[expose] def parseAndCheckBasepoint32 (bs : List (BitVec 8)) : Bool :=
  match parseRadix16Loop 32 bs [] with
  | some (tabs, []) => checkBasepointRows tabs (baseRowExt 0)
  | _ => false

theorem parseAndCheckBasepoint32_sound {bs : List (BitVec 8)}
    (hok : parseAndCheckBasepoint32 bs = true) :
    basepointRadix16TableBytes (decodeRadix16Tables32 bs) = bs ∧
    BasepointRadix16Table32 (decodeRadix16Tables32 bs) := by
  unfold parseAndCheckBasepoint32 at hok
  unfold decodeRadix16Tables32
  cases hp : parseRadix16Loop 32 bs [] with
  | none => rw [hp] at hok; contradiction
  | some p =>
    rcases p with ⟨tabs, rest⟩; rw [hp] at hok
    cases rest with
    | cons _ _ => contradiction
    | nil =>
      dsimp only at hok ⊢
      obtain ⟨hb, hlen⟩ := parseRadix16Loop_spec 32 bs [] [] tabs hp
      simp only [List.reverse_nil, basepointRadix16TableBytes, List.flatMap_nil,
        List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hb hlen
      refine ⟨hb.symm, hlen, fun i hi => ?_⟩
      simpa using checkBasepointRows_sound tabs 0 hok i (by omega) (by omega)

@[expose] def decodeOddTable64 (bs : List (BitVec 8)) : List AffineNiels51 :=
  match parseAffineNielsLoop 64 bs [] with
  | some (ns, _) => ns
  | none => []

@[expose] def parseAndCheckOdd64 (bs : List (BitVec 8)) (P : EdPoint) : Bool :=
  match parseAffineNielsLoop 64 bs [] with
  | some (ns, []) =>
      let B := forceExt (edExtOfAffine P)
      checkOddEntries ns B (edExtAddFast B B)
  | _ => false

theorem parseAndCheckOdd64_sound {bs : List (BitVec 8)} {P : EdPoint}
    (hP : edOnCurve P = true)
    (hok : parseAndCheckOdd64 bs P = true) :
    affineNielsTableBytes (decodeOddTable64 bs) = bs ∧
    AffineNielsNafTable64 (decodeOddTable64 bs) P := by
  unfold parseAndCheckOdd64 at hok
  unfold decodeOddTable64
  cases hp : parseAffineNielsLoop 64 bs [] with
  | none => rw [hp] at hok; contradiction
  | some p =>
    rcases p with ⟨ns, rest⟩; rw [hp] at hok
    cases rest with
    | cons _ _ => contradiction
    | nil =>
      dsimp only at hok ⊢
      rw [edExtAddFast_eq, forceExt_eq] at hok
      obtain ⟨hb, hlen⟩ := parseAffineNielsLoop_spec 64 bs [] [] ns hp
      simp only [List.reverse_nil, affineNielsTableBytes, List.flatMap_nil,
        List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hb hlen
      have hB_v := edExtValid_edExtOfAffine hP
      have hB_eq := edExtToAffine_edExtOfAffine hP
      have hB1 : edExtToAffine (edExtOfAffine P) = edNatSmul 1 P :=
        hB_eq.trans (edNatSmul_one hP).symm
      have hB2_v := edExtValid_edExtAdd hB_v hB_v
      have hB2_eq : edExtToAffine (edExtAdd (edExtOfAffine P) (edExtOfAffine P)) = edNatSmul 2 P := by
        refine (edExtAdd_toAffine hB_v hB_v).trans ?_
        exact (congr_edAdd hB_eq hB_eq).trans (edNatSmul_two hP).symm
      refine ⟨hb.symm, hlen, fun j hj => ?_⟩
      have hv := checkOddEntries_sound ns
        (edExtAdd (edExtOfAffine P) (edExtOfAffine P)) P hP hB2_v hB2_eq
        0 (edExtOfAffine P) hB_v hB1 hok j (by omega)
      have hj_lt : 2 * j + 1 < 2 ^ 256 := by omega
      rw [edSmul_eq_edNatSmul hj_lt hP]
      simpa using hv

end SymbolicSoundness

/-- Extract persistent `ptsTo` and 48-bit address bounds for a relocation-free `RODataAtomLoaded`. -/
theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp)))

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore
