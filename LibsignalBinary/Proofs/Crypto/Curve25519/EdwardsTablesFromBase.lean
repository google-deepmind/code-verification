/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Contracts -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

/-!
# Shared Algebra & Memory Layout Helpers (`EdwardsTablesFromBase`)

Provides `.rodata` `edD2` materialization, Twisted Edwards scalar-multiple table soundness lemmas,
and `ptsTo` / `ptsToUninit` layout combinators for `EdwardsTablesFromLookup`,
`EdwardsTablesFromNaf`, `EdwardsMulScalar`, and `EdwardsMulVartime`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToUninit ptsToU64 ptsToU128
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  ptsTo_append ptsToUninit_add bupd_sepConj bupd_intro
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edAdd edSmul fpMul)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Generated.Crypto (lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edNatSmul_one edNatSmul_two edNatSmul_add edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes length_fe51Bytes ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide fe51Add fe51Sub
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes length_projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projNielsTableBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51ToFp_edD2 edAsProjNiels_valid completedAsExtended_valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (fe51Add_comm)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  roDataAtomLoaded_ptsTo_bounds ed51Valid_to_proj51Valid slot_bnd_of_userVa bupd_uninit
  ptsTo_4x40 ptsTo_ed51_fields ptsTo_completed51_fields ptsTo_proj51_fields
  bv128_extract_lo bv128_extract_hi fe51Bytes_ptsToU128_eq
)

/-! ## 1. `.rodata` `edD2` & Pure Curve-Model Lemmas -/

theorem roData_edD2_ent (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded
        (fe51Bytes fe51EdD2) := by
  have hb := roDataAtomLoaded_ptsTo_bounds
    (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom) (pl := pl) rfl (by decide)
  rw [show lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.bytes = fe51Bytes fe51EdD2 by decide] at hb
  refine Entails.trans hb (AtomSep.pure_sepConj_elim_left fun ⟨_, h48⟩ => ?_)
  have hsz : lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.size = 40 := rfl
  have h64 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
  exact AtomSep.pure_sepConj_intro_left (by omega) Entails.rfl

theorem ed51Valid_onCurve {pt : Ed51Point} {P : EdPoint} (h : Ed51Valid pt P) :
    edOnCurve P = true := h.2.1

theorem ed51Valid_T_wide {pt : Ed51Point} {P : EdPoint} (h : Ed51Valid pt P) :
    Fe51Wide pt.T := h.1.2.2.2.toWide

theorem completed51Valid_wide {c : Completed51Point} {Q : EdPoint} (h : Completed51Valid c Q) :
    Fe51Wide c.X ∧ Fe51Wide c.Y ∧ Fe51Wide c.Z ∧ Fe51Wide c.T :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩

theorem edAsProjNiels_addXY_valid {pt : Ed51Point} {P : EdPoint}
    (hpt : Ed51Valid pt P) {T2d : Fe51} (hT2d : Fe51Tight T2d)
    (hT2d_fp : fe51ToFp T2d = fpMul (fe51ToFp pt.T) (fe51ToFp fe51EdD2)) :
    ProjNiels51Valid ⟨fe51Add pt.X pt.Y, fe51Sub pt.Y pt.X, pt.Z, T2d⟩ P := by
  rw [fe51Add_comm pt.X pt.Y]
  exact edAsProjNiels_valid hpt hT2d (by rwa [fe51ToFp_edD2] at hT2d_fp)

theorem edSmul_one_eq {P : EdPoint} (hP : edOnCurve P = true) : edSmul 1 P = P := by
  rw [edSmul_eq_edNatSmul (by decide) hP, edNatSmul_one hP]

theorem edAdd_edSmul_succ {P : EdPoint} (hP : edOnCurve P = true) (k : Nat) (hk : k < 7) :
    edAdd P (edSmul (k + 1) P) = edSmul (k + 2) P := by
  rw [edSmul_eq_edNatSmul (by omega) hP, edSmul_eq_edNatSmul (by omega) hP,
      show k + 2 = 1 + (k + 1) by omega, edNatSmul_add 1 (k + 1) hP, edNatSmul_one hP]

theorem edAdd_two_edSmul_naf {P : EdPoint} (hP : edOnCurve P = true) (k : Nat) (hk : k < 7) :
    edAdd (edAdd P P) (edSmul (2 * k + 1) P) = edSmul (2 * (k + 1) + 1) P := by
  rw [edSmul_eq_edNatSmul (by omega) hP, edSmul_eq_edNatSmul (by omega) hP,
      show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega,
      edNatSmul_add 2 (2 * k + 1) hP, edNatSmul_two hP]

theorem ab_slot_bnd {base : BitVec 64} {total off sz : Nat}
    (hb : base.toNat + total ≤ 2 ^ 48) (ho : off + sz ≤ total) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  slot_bnd_of_userVa hb ho

theorem bv64_mul160_succ (k : Nat) :
    BitVec.ofNat 64 (160 * k) + 160#64 = BitVec.ofNat 64 (160 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_mod]

private theorem mul160_ne_1120_iff {k : Nat} (hk : k ≤ 6) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * k) + 160#64) 1120#64) =
      decide (k < 6) :=
  (by decide : ∀ j : Fin 7,
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * j.val) + 160#64) 1120#64) =
      decide (j.val < 6)) ⟨k, by omega⟩

theorem mul160_ne_1120_true {k : Nat} (hk : k ≤ 6)
    (h : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * k) + 160#64) 1120#64) = true) :
    k < 6 := by rw [mul160_ne_1120_iff hk] at h; exact of_decide_eq_true h

theorem mul160_ne_1120_false {k : Nat} (hk : k ≤ 6)
    (h : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * k) + 160#64) 1120#64) = false) :
    k = 6 := by rw [mul160_ne_1120_iff hk] at h; have := of_decide_eq_false h; omega

theorem bias16_0_lit_eq :
    ((18446744073709551312#64 &&& 281474976710655#64 ||| 35747322042253312#64) : BitVec 64) =
      Field51Base.bias16_0 := rfl

theorem mod64_51_eq : 51 % 64 = 51 := rfl
theorem zext64_19_eq : BitVec.zeroExtend 64 (19#32 : BitVec 32) = 19#64 := by decide

/-! ## 2. `ptsTo` / `ptsToUninit` Layout Helpers -/

private theorem ptsToU128_eq_pair64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64, bv128_extract_lo, bv128_extract_hi]

theorem ptsTo_fe51_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗ ptsToU64 (p + 8#64) dq fe.l1 ∗
       ptsToU64 (p + 16#64) dq fe.l2 ∗ ptsToU64 (p + 24#64) dq fe.l3 ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq]; rfl

theorem ptsTo_projNiels51_10u128 (p : BitVec 64) (dq : Dfrac) (n : ProjNiels51) :
    ptsTo p dq (projNiels51Bytes n) =
      (ptsToU128 p dq (n.Y_plus_X.l1 ++ n.Y_plus_X.l0) ∗
       ptsToU128 (p + 16#64) dq (n.Y_plus_X.l3 ++ n.Y_plus_X.l2) ∗
       ptsToU128 (p + 32#64) dq (n.Y_minus_X.l0 ++ n.Y_plus_X.l4) ∗
       ptsToU128 (p + 48#64) dq (n.Y_minus_X.l2 ++ n.Y_minus_X.l1) ∗
       ptsToU128 (p + 64#64) dq (n.Y_minus_X.l4 ++ n.Y_minus_X.l3) ∗
       ptsToU128 (p + 80#64) dq (n.Z.l1 ++ n.Z.l0) ∗
       ptsToU128 (p + 96#64) dq (n.Z.l3 ++ n.Z.l2) ∗
       ptsToU128 (p + 112#64) dq (n.T2d.l0 ++ n.Z.l4) ∗
       ptsToU128 (p + 128#64) dq (n.T2d.l2 ++ n.T2d.l1) ∗
       ptsToU128 (p + 144#64) dq (n.T2d.l4 ++ n.T2d.l3)) := by
  rw [show projNiels51Bytes n =
        fe51Bytes n.Y_plus_X ++ fe51Bytes n.Y_minus_X ++ fe51Bytes n.Z ++ fe51Bytes n.T2d from rfl,
      ptsTo_4x40, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5]
  simp only [ptsToU128_eq_pair64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsTo_z4_fe51_3le128 (p : BitVec 64) (z4 : BitVec 64) (t : Fe51) :
    (ptsToU64 p .full z4 ∗ ptsTo (p + 8#64) .full (fe51Bytes t)) =
      (ptsTo p .full (Arm64.leBytes128 (t.l0 ++ z4)) ∗
       ptsTo (p + 16#64) .full (Arm64.leBytes128 (t.l2 ++ t.l1)) ∗
       ptsTo (p + 32#64) .full (Arm64.leBytes128 (t.l4 ++ t.l3))) := by
  rw [ptsTo_fe51_u64x5 (p + 8#64) .full t]
  change _ = (ptsToU128 p .full _ ∗ ptsToU128 (p + 16#64) .full _ ∗ ptsToU128 (p + 32#64) .full _)
  simp only [ptsToU128_eq_pair64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsTo_2u64_le128 (p : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) = ptsTo p dq (Arm64.leBytes128 (hi ++ lo)) :=
  (ptsToU128_eq_pair64 p dq hi lo).symm

theorem ptsTo_ed51_init_view (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsToU64 p dq pt.X.l0 ∗ ptsToU64 (p + 8#64) dq pt.X.l1 ∗
       ptsToU64 (p + 16#64) dq pt.X.l2 ∗ ptsToU64 (p + 24#64) dq pt.X.l3 ∗
       ptsToU64 (p + 32#64) dq pt.X.l4 ∗
       ptsToU64 (p + 40#64) dq pt.Y.l0 ∗ ptsToU64 (p + 48#64) dq pt.Y.l1 ∗
       ptsToU64 (p + 56#64) dq pt.Y.l2 ∗ ptsToU64 (p + 64#64) dq pt.Y.l3 ∗
       ptsToU64 (p + 72#64) dq pt.Y.l4 ∗
       ptsToU128 (p + 80#64) dq (pt.Z.l1 ++ pt.Z.l0) ∗
       ptsToU128 (p + 96#64) dq (pt.Z.l3 ++ pt.Z.l2) ∗
       ptsToU64 (p + 112#64) dq pt.Z.l4 ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51_fields, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, fe51Bytes_ptsToU128_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsTo_ed51_u128_view (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsToU128 p dq (pt.X.l1 ++ pt.X.l0) ∗ ptsToU128 (p + 16#64) dq (pt.X.l3 ++ pt.X.l2) ∗
       ptsToU64 (p + 32#64) dq pt.X.l4 ∗
       ptsToU128 (p + 40#64) dq (pt.Y.l1 ++ pt.Y.l0) ∗ ptsToU128 (p + 56#64) dq (pt.Y.l3 ++ pt.Y.l2) ∗
       ptsToU64 (p + 72#64) dq pt.Y.l4 ∗
       ptsToU128 (p + 80#64) dq (pt.Z.l1 ++ pt.Z.l0) ∗ ptsToU128 (p + 96#64) dq (pt.Z.l3 ++ pt.Z.l2) ∗
       ptsToU64 (p + 112#64) dq pt.Z.l4 ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51_fields, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem length_projNielsTableBytes (xs : List ProjNiels51) :
    (projNielsTableBytes xs).length = 160 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [projNielsTableBytes, List.flatMap_cons, List.length_append, length_projNiels51Bytes,
      List.length_cons] at ih ⊢; omega

theorem projNielsTableBytes_singleton (n : ProjNiels51) :
    projNielsTableBytes [n] = projNiels51Bytes n := by unfold projNielsTableBytes; simp

private theorem ptsTo_projNielsTable_append (p : BitVec 64) (dq : Dfrac)
    (xs ys : List ProjNiels51) (hlen : 160 * xs.length + 160 * ys.length ≤ 2 ^ 64) :
    ptsTo p dq (projNielsTableBytes (xs ++ ys)) =
      (ptsTo p dq (projNielsTableBytes xs) ∗
       ptsTo (p + BitVec.ofNat 64 (160 * xs.length)) dq (projNielsTableBytes ys)) := by
  rw [show projNielsTableBytes (xs ++ ys) = projNielsTableBytes xs ++ projNielsTableBytes ys by
        unfold projNielsTableBytes; simp [List.flatMap_append],
      ptsTo_append (by rw [length_projNielsTableBytes, length_projNielsTableBytes]; exact hlen),
      length_projNielsTableBytes]

theorem projNielsTable_split_last {p : BitVec 64} {ns : List ProjNiels51}
    (h1 : 1 ≤ ns.length) (h7 : ns.length ≤ 7) :
    let k := ns.length - 1
    let prev := ns[k]'(by omega)
    ptsTo p .full (projNielsTableBytes ns) =
      (ptsTo p .full (projNielsTableBytes ns.dropLast) ∗
       ptsTo (p + BitVec.ofNat 64 (160 * k)) .full (projNiels51Bytes prev)) := by
  intro k prev
  have hsplit : ns = ns.dropLast ++ [prev] := by
    rw [List.dropLast_eq_take]
    have htake := List.take_add_one (l := ns) (i := k)
    rw [List.take_of_length_le (by omega), List.getElem?_eq_getElem (by omega)] at htake
    simpa [k, prev] using htake
  have hdl : ns.dropLast.length = k := by simp [List.length_dropLast, k]
  conv => lhs; rw [hsplit]
  rw [ptsTo_projNielsTable_append p .full ns.dropLast [prev] (by simp [hdl]; omega),
      hdl, projNielsTableBytes_singleton]

theorem projNielsTable_rem_split {p : BitVec 64} {ns : List ProjNiels51}
    (h1 : 1 ≤ ns.length) (h7 : ns.length ≤ 7) :
    let k := ns.length - 1
    ptsToUninit (p + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) =
      (ptsToUninit (p + BitVec.ofNat 64 (160 * k) + 160#64) 160 ∗
       ptsToUninit (p + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1)))) := by
  intro k
  have hk : ns.length = k + 1 := by omega
  have ha : p + BitVec.ofNat 64 (160 * ns.length) = p + BitVec.ofNat 64 (160 * k) + 160#64 := by
    rw [hk, BitVec.add_assoc, bv64_mul160_succ]
  rw [show 160 * (8 - ns.length) = 160 + 160 * (8 - (ns.length + 1)) by omega,
      ptsToUninit_add (by omega), ha, BitVec.add_assoc, BitVec.add_assoc,
      bv64_mul160_succ, bv64_mul160_succ, ← hk]

theorem projNielsTable_join_10u128 {p : BitVec 64} {ns : List ProjNiels51}
    (h1 : 1 ≤ ns.length) (h7 : ns.length ≤ 7) (nNext : ProjNiels51) :
    let k := ns.length - 1
    let prev := ns[k]'(by omega)
    (ptsTo p .full (projNielsTableBytes ns.dropLast) ∗
     ptsTo (p + BitVec.ofNat 64 (160 * k)) .full (projNiels51Bytes prev) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 160#64) .full (nNext.Y_plus_X.l1 ++ nNext.Y_plus_X.l0) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 176#64) .full (nNext.Y_plus_X.l3 ++ nNext.Y_plus_X.l2) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 192#64) .full (nNext.Y_minus_X.l0 ++ nNext.Y_plus_X.l4) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 208#64) .full (nNext.Y_minus_X.l2 ++ nNext.Y_minus_X.l1) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 224#64) .full (nNext.Y_minus_X.l4 ++ nNext.Y_minus_X.l3) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 240#64) .full (nNext.Z.l1 ++ nNext.Z.l0) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 256#64) .full (nNext.Z.l3 ++ nNext.Z.l2) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 272#64) .full (nNext.T2d.l0 ++ nNext.Z.l4) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 288#64) .full (nNext.T2d.l2 ++ nNext.T2d.l1) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 304#64) .full (nNext.T2d.l4 ++ nNext.T2d.l3)) =
    ptsTo p .full (projNielsTableBytes (ns ++ [nNext])) := by
  intro k prev
  have h10 := ptsTo_projNiels51_10u128 (p + BitVec.ofNat 64 (160 * k) + 160#64) .full nNext
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h10
  rw [ptsTo_projNielsTable_append p .full ns [nNext] (by simp; omega),
      projNielsTable_split_last h1 h7, projNielsTableBytes_singleton,
      show p + BitVec.ofNat 64 (160 * ns.length) = p + BitVec.ofNat 64 (160 * k) + 160#64 by
        rw [show ns.length = k + 1 by omega, BitVec.add_assoc, bv64_mul160_succ]]
  simp only [BitVec.add_assoc]; rw [h10]; simp only [sepConj_assoc]; rfl

theorem ptsToUninit_160_4x40 (p : BitVec 64) :
    ptsToUninit p 160 = (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗
      ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40) := by
  rw [show (160 : Nat) = 40 + (40 + (40 + 40)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_120_3x40 (p : BitVec 64) :
    ptsToUninit p 120 = (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40) := by
  rw [show (120 : Nat) = 40 + (40 + 40) from rfl]
  iterate 2 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
