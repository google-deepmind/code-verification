/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath -- proof-setup: allow-public-import
public import ProofLib.VDec.IR.WP
public import ProofLib.VDec.IR.Focus
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore
public meta import Lean
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.VDec.IR.WP
public meta import ProofLib.VDec.IR.Focus
public meta import ProofLib.VDec.IR.Tactics

/-!
# Shared Algebra, Memory, & VDec Q-Register Helpers for Window-Table Construction (`EdwardsTablesFromBase`)

Provides `.rodata` `edD2` materialization, Twisted Edwards scalar-multiple table soundness lemmas,
`ptsTo` / `ptsToUninit` / `bupd` layout combinators, and the `ir_steps_q` VDec `LowIR` stepper
(extending `ir_step_mem` with `loadQ`, `loadPairQ`, `storeQ`, `storePairQ`, and `store .X64` into
`ptsToUninit 8`) shared by `EdwardsTablesFromLookup` and `EdwardsTablesFromNaf`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128
  sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_sepConj bupd_intro
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edAdd edSmul fpMul)
open LibsignalBinary.Generated.Crypto (lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edNatSmul_one edNatSmul_two edNatSmul_add edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes length_fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide
  fe51Add fe51Sub
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes length_ed51Bytes Ed51Valid
  Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes length_projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ProjNielsTable8 ProjNielsNafTable8 projNielsTableBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51ToFp_edD2 edAsProjNiels_valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (fe51Add_comm)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore (
  roDataAtomLoaded_ptsTo_bounds
)

/-! ## 1. `.rodata` `edD2` & Pure Curve-Model Lemmas -/

theorem lanon_22_eq :
    lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.bytes = fe51Bytes fe51EdD2 := by
  decide

theorem roData_edD2_ent (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded
        (fe51Bytes fe51EdD2) := by
  have hb := roDataAtomLoaded_ptsTo_bounds
    (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom) (pl := pl) rfl (by decide)
  rw [lanon_22_eq] at hb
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

theorem edAsProj_valid {pt : Ed51Point} {P : EdPoint} (hpt : Ed51Valid pt P) :
    Proj51Valid ⟨pt.X, pt.Y, pt.Z⟩ P := by
  rcases hpt with ⟨⟨hX, hY, hZ, _⟩, hcurve, hZ0, hxZ, hyZ, _⟩
  exact ⟨⟨hX, hY, hZ⟩, hcurve, hZ0, hxZ, hyZ⟩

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
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h48 : (2 ^ 48 : Nat) < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 2. `ptsTo` / `ptsToUninit` / `bupd` Layout Helpers -/

theorem extractLsb_lo64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]

theorem extractLsb_hi64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi64, show ¬ (64 + i < 64) by omega]

theorem ptsToU128_eq_pair64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64, extractLsb_lo64, extractLsb_hi64]

theorem ptsTo_fe51_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗ ptsToU64 (p + 8#64) dq fe.l1 ∗
       ptsToU64 (p + 16#64) dq fe.l2 ∗ ptsToU64 (p + 24#64) dq fe.l3 ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq]; rfl

theorem ptsTo_fe51_u128x2_u64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU128 p dq (fe.l1 ++ fe.l0) ∗
       ptsToU128 (p + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51_u64x5, ptsToU128_eq_pair64, ptsToU128_eq_pair64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsTo_ed51Bytes_4 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.X) ∗
       ptsTo (p + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗
       ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  unfold ed51Bytes
  have hlen : ∀ f : Fe51, (fe51Bytes f).length = 40 := length_fe51Bytes
  rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
  simp only [List.length_append, hlen, sepConj_assoc]

theorem ptsTo_completed51Bytes_4 (p : BitVec 64) (dq : Dfrac) (c : Completed51Point) :
    ptsTo p dq (completed51Bytes c) =
      (ptsTo p dq (fe51Bytes c.X) ∗
       ptsTo (p + 40#64) dq (fe51Bytes c.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes c.Z) ∗
       ptsTo (p + 120#64) dq (fe51Bytes c.T)) := by
  unfold completed51Bytes
  have hlen : ∀ f : Fe51, (fe51Bytes f).length = 40 := length_fe51Bytes
  rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
  simp only [List.length_append, hlen, sepConj_assoc]

theorem ptsTo_proj51Bytes_3 (p : BitVec 64) (dq : Dfrac) (q : Proj51Point) :
    ptsTo p dq (proj51Bytes q) =
      (ptsTo p dq (fe51Bytes q.X) ∗
       ptsTo (p + 40#64) dq (fe51Bytes q.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes q.Z)) := by
  unfold proj51Bytes
  have hlen : ∀ f : Fe51, (fe51Bytes f).length = 40 := length_fe51Bytes
  rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
  simp only [List.length_append, hlen, sepConj_assoc]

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
  unfold projNiels51Bytes
  have hlen : ∀ f : Fe51, (fe51Bytes f).length = 40 := length_fe51Bytes
  rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
  simp only [List.length_append, hlen]
  rw [ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5]
  simp only [ptsToU128_eq_pair64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rfl

theorem ptsTo_zt80_5u128 (p : BitVec 64) (dq : Dfrac) (Z T2d : Fe51) :
    (ptsTo p dq (fe51Bytes Z) ∗ ptsTo (p + 40#64) dq (fe51Bytes T2d)) =
      (ptsToU128 p dq (Z.l1 ++ Z.l0) ∗
       ptsToU128 (p + 16#64) dq (Z.l3 ++ Z.l2) ∗
       ptsToU128 (p + 32#64) dq (T2d.l0 ++ Z.l4) ∗
       ptsToU128 (p + 48#64) dq (T2d.l2 ++ T2d.l1) ∗
       ptsToU128 (p + 64#64) dq (T2d.l4 ++ T2d.l3)) := by
  rw [ptsTo_fe51_u64x5, ptsTo_fe51_u64x5]
  simp only [ptsToU128_eq_pair64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem length_projNielsTableBytes (xs : List ProjNiels51) :
    (projNielsTableBytes xs).length = 160 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [projNielsTableBytes, List.flatMap_cons, List.length_append, length_projNiels51Bytes,
      List.length_cons] at ih ⊢
    omega

theorem projNielsTableBytes_append (xs ys : List ProjNiels51) :
    projNielsTableBytes (xs ++ ys) = projNielsTableBytes xs ++ projNielsTableBytes ys := by
  unfold projNielsTableBytes; simp [List.flatMap_append]

theorem projNielsTableBytes_singleton (n : ProjNiels51) :
    projNielsTableBytes [n] = projNiels51Bytes n := by
  unfold projNielsTableBytes; simp

theorem ptsTo_projNielsTable_append (p : BitVec 64) (dq : Dfrac) (xs ys : List ProjNiels51)
    (hlen : 160 * xs.length + 160 * ys.length ≤ 2 ^ 64) :
    ptsTo p dq (projNielsTableBytes (xs ++ ys)) =
      (ptsTo p dq (projNielsTableBytes xs) ∗
       ptsTo (p + BitVec.ofNat 64 (160 * xs.length)) dq (projNielsTableBytes ys)) := by
  rw [projNielsTableBytes_append,
      ptsTo_append (by rw [length_projNielsTableBytes, length_projNielsTableBytes]; exact hlen),
      length_projNielsTableBytes]

theorem ptsToUninit_160_5x32 (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
       ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 32) := by
  rw [show (160 : Nat) = 32 + (32 + (32 + (32 + 32))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_160_10x16 (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
       ptsToUninit (p + 144#64) 16) := by
  rw [show (160 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_160_4x40 (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗
       ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40) := by
  rw [show (160 : Nat) = 40 + (40 + (40 + 40)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_80_10x8 (p : BitVec 64) :
    ptsToUninit p 80 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗
       ptsToUninit (p + 72#64) 8) := by
  rw [show (80 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem bupd_ptsTo_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa [hlen] using ptsTo_uninit_of_full p bs

theorem bupd_u128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  bupd_ptsTo_uninit (AtomSep.Pure.leBytes128_length v)

theorem bupd_u64_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  bupd_ptsTo_uninit (AtomSep.length_leBytes64 v)

theorem bupd_cons {P1 P2 Q1 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    P1 ∗ P2 ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)

theorem bupd_10u128_uninit160 (p : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128) :
    (ptsToU128 p .full v0 ∗ ptsToU128 (p + 16#64) .full v1 ∗
     ptsToU128 (p + 32#64) .full v2 ∗ ptsToU128 (p + 48#64) .full v3 ∗
     ptsToU128 (p + 64#64) .full v4 ∗ ptsToU128 (p + 80#64) .full v5 ∗
     ptsToU128 (p + 96#64) .full v6 ∗ ptsToU128 (p + 112#64) .full v7 ∗
     ptsToU128 (p + 128#64) .full v8 ∗ ptsToU128 (p + 144#64) .full v9) ⊢
      |==> ptsToUninit p 160 := by
  rw [ptsToUninit_160_10x16]
  iterate 9 (apply bupd_cons (bupd_u128_uninit _ _))
  exact bupd_u128_uninit _ _

/-! ## 3. VDec `LowIR` Q-Register & Uninit-64 Step Rules -/

theorem wpOps_store64_uninit_at {callees ab addrIdx valIdx rest env P R addr newV k}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hval : (VDec.IR.envGet env valIdx).as64 = newV)
    (hent : P ⊢ ptsToUninit addr 8 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToU64 addr .full newV ∗ R) k) :
    VDec.IR.wpOps callees ab (.store .X64 addrIdx valIdx :: rest) env P k := by
  refine VDec.IR.wpOps_store64_uninit (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr, hval]; exact hnext

theorem wpOps_loadQ_u128_at {callees ab addrIdx rest env P R addr dq v k}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hent : P ⊢ ptsToU128 addr dq v ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest (.v128 v :: env) (ptsToU128 addr dq v ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadQ addrIdx :: rest) env P k := by
  have h := VDec.IR.wpOps_loadQ_at (callees := callees) (allocaBase := ab) (addrIdx := addrIdx)
    (rest := rest) (env := env) (P := P) (R := R) (addr := addr) (dq := dq)
    (bs := Arm64.leBytes128 v) (k := k) haddr (AtomSep.Pure.leBytes128_length v) hent
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128] at h
  exact h hnext

theorem wpOps_loadQ_u64pair_at {callees ab addrIdx rest env P R addr1 addr2 dq lo hi k}
    (haddr1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 8#64 = addr2)
    (hent : P ⊢ ptsToU64 addr1 dq lo ∗ ptsToU64 addr2 dq hi ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest (.v128 (hi ++ lo) :: env)
      (ptsToU64 addr1 dq lo ∗ ptsToU64 addr2 dq hi ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadQ addrIdx :: rest) env P k := by
  subst haddr2
  have hpair : (ptsToU64 addr1 dq lo ∗ ptsToU64 (addr1 + 8#64) dq hi) =
      ptsToU128 addr1 dq (hi ++ lo) := (ptsToU128_eq_pair64 addr1 dq hi lo).symm
  refine wpOps_loadQ_u128_at (dq := dq) haddr1 (P := P) (R := R) (v := hi ++ lo) ?_ ?_
  · rw [← hpair, sepConj_assoc]; exact hent
  · rw [← hpair, sepConj_assoc]; exact hnext

theorem wpOps_loadPairQ_u128_at {callees ab addrIdx rest env P R addr1 addr2 dq v1 v2 k}
    (haddr1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 16#64 = addr2)
    (hent : P ⊢ ptsToU128 addr1 dq v1 ∗ ptsToU128 addr2 dq v2 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest (.v128 v2 :: .v128 v1 :: env)
      (ptsToU128 addr1 dq v1 ∗ ptsToU128 addr2 dq v2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadPairQ addrIdx :: rest) env P k := by
  subst haddr2
  refine VDec.IR.wpOps_step ⟨dq, Arm64.leBytes128 v1, Arm64.leBytes128 v2, R,
    AtomSep.Pure.leBytes128_length v1, AtomSep.Pure.leBytes128_length v2,
    by rw [haddr1]; exact hent, ?_⟩
  rw [haddr1, AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
  exact hnext

theorem wpOps_loadPairQ_4u64_at {callees ab addrIdx rest env P R a1 a2 a3 a4 dq lo1 hi1 lo2 hi2 k}
    (h1 : (VDec.IR.envGet env addrIdx).as64 = a1)
    (h2 : a1 + 8#64 = a2) (h3 : a1 + 16#64 = a3) (h4 : a3 + 8#64 = a4)
    (hent : P ⊢ ptsToU64 a1 dq lo1 ∗ ptsToU64 a2 dq hi1 ∗ ptsToU64 a3 dq lo2 ∗ ptsToU64 a4 dq hi2 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest (.v128 (hi2 ++ lo2) :: .v128 (hi1 ++ lo1) :: env)
      (ptsToU64 a1 dq lo1 ∗ ptsToU64 a2 dq hi1 ∗ ptsToU64 a3 dq lo2 ∗ ptsToU64 a4 dq hi2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadPairQ addrIdx :: rest) env P k := by
  subst h2; subst h3; subst h4
  have hp1 := (ptsToU128_eq_pair64 a1 dq hi1 lo1).symm
  have hp2 := (ptsToU128_eq_pair64 (a1 + 16#64) dq hi2 lo2).symm
  refine wpOps_loadPairQ_u128_at (dq := dq) h1 rfl (P := P) (R := R) (v1 := hi1 ++ lo1) (v2 := hi2 ++ lo2) ?_ ?_
  · rw [← hp1, ← hp2]; simpa only [sepConj_assoc] using hent
  · rw [← hp1, ← hp2]; simpa only [sepConj_assoc] using hnext

theorem wpOps_loadPairQ_2u64_u128_at {callees ab addrIdx rest env P R a1 a2 a3 dq lo1 hi1 v2 k}
    (h1 : (VDec.IR.envGet env addrIdx).as64 = a1)
    (h2 : a1 + 8#64 = a2) (h3 : a1 + 16#64 = a3)
    (hent : P ⊢ ptsToU64 a1 dq lo1 ∗ ptsToU64 a2 dq hi1 ∗ ptsToU128 a3 dq v2 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest (.v128 v2 :: .v128 (hi1 ++ lo1) :: env)
      (ptsToU64 a1 dq lo1 ∗ ptsToU64 a2 dq hi1 ∗ ptsToU128 a3 dq v2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadPairQ addrIdx :: rest) env P k := by
  subst h2; subst h3
  have hp1 := (ptsToU128_eq_pair64 a1 dq hi1 lo1).symm
  refine wpOps_loadPairQ_u128_at (dq := dq) h1 rfl (P := P) (R := R) (v1 := hi1 ++ lo1) (v2 := v2) ?_ ?_
  · rw [← hp1]; simpa only [sepConj_assoc] using hent
  · rw [← hp1]; simpa only [sepConj_assoc] using hnext

theorem wpOps_loadPairQ_u128_2u64_at {callees ab addrIdx rest env P R a1 a2 a3 dq v1 lo2 hi2 k}
    (h1 : (VDec.IR.envGet env addrIdx).as64 = a1)
    (h2 : a1 + 16#64 = a2) (h3 : a2 + 8#64 = a3)
    (hent : P ⊢ ptsToU128 a1 dq v1 ∗ ptsToU64 a2 dq lo2 ∗ ptsToU64 a3 dq hi2 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest (.v128 (hi2 ++ lo2) :: .v128 v1 :: env)
      (ptsToU128 a1 dq v1 ∗ ptsToU64 a2 dq lo2 ∗ ptsToU64 a3 dq hi2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadPairQ addrIdx :: rest) env P k := by
  subst h2; subst h3
  have hp2 := (ptsToU128_eq_pair64 (a1 + 16#64) dq hi2 lo2).symm
  refine wpOps_loadPairQ_u128_at (dq := dq) h1 rfl (P := P) (R := R) (v1 := v1) (v2 := hi2 ++ lo2) ?_ ?_
  · rw [← hp2]; simpa only [sepConj_assoc] using hent
  · rw [← hp2]; simpa only [sepConj_assoc] using hnext

theorem irReaches_condBr_bupd {P Q : SepProp} {b : Bool} {fn cal ab post tailPost blk1 args1 blk2 args2}
    (hb : P ⊢ |==> Q)
    (h1 : b = true → VDec.IR.IRReaches fn cal ab post blk1 args1 Q tailPost)
    (h2 : b = false → VDec.IR.IRReaches fn cal ab post blk2 args2 Q tailPost) :
    (b = true → VDec.IR.IRReaches fn cal ab post blk1 args1 P tailPost) ∧
    (b = false → VDec.IR.IRReaches fn cal ab post blk2 args2 P tailPost) :=
  ⟨fun h => VDec.IR.IRReaches.bupd hb (h1 h), fun h => VDec.IR.IRReaches.bupd hb (h2 h)⟩

theorem wpOps_storeQ_u128_uninit_at {callees ab addrIdx valIdx rest env P R addr newV k}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hval : (VDec.IR.envGet env valIdx).as128 = newV)
    (hent : P ⊢ ptsToUninit addr 16 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToU128 addr .full newV ∗ R) k) :
    VDec.IR.wpOps callees ab (.storeQ addrIdx valIdx :: rest) env P k :=
  VDec.IR.wpOps_storeQ_uninit_at haddr hval hent hnext

theorem wpOps_storeQ_u128_at {callees ab addrIdx valIdx rest env P R addr oldV newV k}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hval : (VDec.IR.envGet env valIdx).as128 = newV)
    (hent : P ⊢ ptsToU128 addr .full oldV ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToU128 addr .full newV ∗ R) k) :
    VDec.IR.wpOps callees ab (.storeQ addrIdx valIdx :: rest) env P k :=
  VDec.IR.wpOps_bupd
    (Entails.trans hent (Entails.trans (sepConj_mono_left R (bupd_u128_uninit addr oldV))
      (AtomSep.bupd_frame_r _ _)))
    (wpOps_storeQ_u128_uninit_at haddr hval Entails.rfl hnext)

theorem wpOps_storePairQ_u128_uninit32_at {callees ab addrIdx v1Idx v2Idx rest env P R addr new1 new2 k}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hv1 : (VDec.IR.envGet env v1Idx).as128 = new1)
    (hv2 : (VDec.IR.envGet env v2Idx).as128 = new2)
    (hent : P ⊢ ptsToUninit addr 32 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env
      (ptsToU128 addr .full new1 ∗ ptsToU128 (addr + 16#64) .full new2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env P k :=
  VDec.IR.wpOps_storePairQ_uninit_at haddr hv1 hv2 hent hnext

theorem wpOps_storePairQ_u128_uninit16_at {callees ab addrIdx v1Idx v2Idx rest env P R addr1 addr2 new1 new2 k}
    (haddr1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env v1Idx).as128 = new1)
    (hv2 : (VDec.IR.envGet env v2Idx).as128 = new2)
    (hent : P ⊢ ptsToUninit addr1 16 ∗ ptsToUninit addr2 16 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env
      (ptsToU128 addr1 .full new1 ∗ ptsToU128 addr2 .full new2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env P k := by
  subst haddr2
  have hu : ptsToUninit addr1 32 = (ptsToUninit addr1 16 ∗ ptsToUninit (addr1 + 16#64) 16) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by omega)]
  refine wpOps_storePairQ_u128_uninit32_at haddr1 hv1 hv2 ?_ hnext
  rw [hu, sepConj_assoc]; exact hent

theorem wpOps_storePairQ_u128_at {callees ab addrIdx v1Idx v2Idx rest env P R addr1 addr2 old1 old2 new1 new2 k}
    (haddr1 : (VDec.IR.envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env v1Idx).as128 = new1)
    (hv2 : (VDec.IR.envGet env v2Idx).as128 = new2)
    (hent : P ⊢ ptsToU128 addr1 .full old1 ∗ ptsToU128 addr2 .full old2 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env
      (ptsToU128 addr1 .full new1 ∗ ptsToU128 addr2 .full new2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env P k := by
  have hb : (ptsToU128 addr1 .full old1 ∗ ptsToU128 addr2 .full old2 ∗ R) ⊢
      |==> (ptsToUninit addr1 16 ∗ ptsToUninit addr2 16 ∗ R) :=
    bupd_cons (bupd_u128_uninit addr1 old1) (bupd_cons (bupd_u128_uninit addr2 old2) (bupd_intro R))
  exact VDec.IR.wpOps_bupd (Entails.trans hent hb)
    (wpOps_storePairQ_u128_uninit16_at haddr1 haddr2 hv1 hv2 Entails.rfl hnext)

theorem irFnOk_abiSret1 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {s : AtomSep.AbiSpec} {retCount : Nat}
    (h : ∀ ab sret a0,
      VDec.IR.IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0] (s.pre { x8 := sret, x0 := a0 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ VDec.IR.allocasUninit ab [] 0
          | _ => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0] retCount)) :
    VDec.IR.IRFnOk fn callees (VDec.Lift.abiCallSpecSret 1 retCount s) := by
  intro ab args
  match args with
  | [.i64 sret, .i64 a0] => exact h ab sret a0
  | [] | .i32 _ :: _ | .v128 _ :: _ | .flags _ :: _
  | [.i64 _] | [.i64 _, .i32 _] | [.i64 _, .v128 _] | [.i64 _, .flags _] =>
    exact VDec.IR.IRReaches.pure_left False.elim
  | .i64 _ :: v1 :: _ :: _ => cases v1 <;> exact VDec.IR.IRReaches.pure_left False.elim

theorem irReaches_nat_loop_tail {α : Type} (measure : α → Nat)
    {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp} {bid : VDec.IR.BlockId}
    (argsOf : α → List VDec.IR.Val) (invOf : α → SepProp)
    (hstep : ∀ s : α,
      (∀ s' : α, measure s' < measure s →
        VDec.IR.IRReaches fn callees ab post bid (argsOf s') (invOf s') tailPost) →
      VDec.IR.IRReaches fn callees ab post bid (argsOf s) (invOf s) tailPost)
    (s0 : α) :
    VDec.IR.IRReaches fn callees ab post bid (argsOf s0) (invOf s0) tailPost :=
  (InvImage.wf measure Nat.lt_wfRel.wf).induction s0 hstep

theorem bias16_0_lit_eq :
    ((18446744073709551312#64 &&& 281474976710655#64 ||| 35747322042253312#64) : BitVec 64) =
      Field51Base.bias16_0 := rfl

theorem mod64_51_eq : 51 % 64 = 51 := rfl

theorem ptsToUninit_40_16_16_8 (p : BitVec 64) :
    ptsToUninit p 40 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
  rw [show (40 : Nat) = 16 + (16 + 8) from rfl, ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_40_5x8 (p : BitVec 64) :
    ptsToUninit p 40 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8) := by
  rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_32_2x16 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) := by
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by omega)]

theorem ptsToUninit_120_3x40 (p : BitVec 64) :
    ptsToUninit p 120 =
      (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40) := by
  rw [show (120 : Nat) = 40 + (40 + 40) from rfl, ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_80_5x16 (p : BitVec 64) :
    ptsToUninit p 80 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16) := by
  rw [show (80 : Nat) = 16 + (16 + (16 + (16 + 16))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 4. Automated `ir_step_q` / `ir_steps_q` Tactic -/

open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def bv128Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)
private meta def valTy : Expr := mkConst ``VDec.IR.Val
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp

private meta def mkBv64OfNat (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)
private meta def mkSepConj (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkEqRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr := mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc
private meta def mkEqSymm (ty a b hab : Expr) : Expr := mkApp4 (mkConst ``Eq.symm [Level.one]) ty a b hab
private meta def mkEnvCons (v env : Expr) : Expr := mkApp3 (mkConst ``List.cons [Level.zero]) valTy v env

private meta partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e => if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1) else none

private meta def getBv64Lit? (e : Expr) : Option UInt64 :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``OfNat.ofNat 3 then
    (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then (getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then (getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else if i.isAppOfArity ``Int.negSucc 1 then (getNatLit? i.appArg!).map fun n => (0 : UInt64) - UInt64.ofNat (n + 1)
    else none
  else none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) : MetaM (Expr × UInt64 × Bool × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kSum := k0 + k
      let hsum := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kSum.toNat)
      return (root, kSum, isC, mkApp7 (mkConst ``AtomSep.bv64_canon_add) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kSum.toNat) h1 hsum)
    else return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HSub.hSub 6 then
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kDiff := k0 - k
      let hdiff := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kDiff.toNat)
      return (root, kDiff, isC, mkApp7 (mkConst ``AtomSep.bv64_canon_sub) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kDiff.toNat) h1 hdiff)
    else return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else if e.isConstOf ``AtomSep.emp then acc else acc.push e

private meta partial def getEnvElem? (env : Expr) (idx : Nat) : Option Expr :=
  let env := env.cleanupAnnotations
  if env.isAppOfArity ``List.cons 3 then
    if idx == 0 then some (env.getArg! 1) else getEnvElem? (env.getArg! 2) (idx - 1)
  else none

private meta def extractEnvVal (env valIdxExpr : Expr) (projName : Name) : MetaM Expr := do
  let raw := match getNatLit? valIdxExpr with
    | some idx => (getEnvElem? env idx).getD (mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr)
    | none => mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.envGet, ``VDec.IR.Val.as64, ``VDec.IR.Val.as128] do
    thms ← thms.addDeclToUnfold decl
  let ctx ← Simp.mkContext { dsimp := true, beta := true, iota := true, proj := true, zeta := false, zetaDelta := false, decide := false }
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Meta.dsimp (mkApp (mkConst projName) raw) ctx).1

private meta def matchAddr? (targetAddr cellAddr : Expr) : TacticM (Option Expr) := do
  let targetAddr := targetAddr.cleanupAnnotations; let cellAddr := cellAddr.cleanupAnnotations
  if targetAddr == cellAddr || (← withReducible (isDefEq targetAddr cellAddr)) then
    return some (mkEqRefl bv64Ty targetAddr)
  let (rootT, offT, constT, hT) ← canonBv64 targetAddr
  let (rootC, offC, constC, hC) ← canonBv64 cellAddr
  if ← withReducible (isDefEq rootT rootC) then
    if offT == offC then
      return some (mkApp8 (mkConst ``AtomSep.bv64_canon_eq) targetAddr cellAddr rootT rootC (mkNatLit offT.toNat) hT hC (mkEqRefl bv64Ty rootT))
    else if constT && constC then return none
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := decl.type.cleanupAnnotations
    if ty.isAppOfArity ``Eq 3 then
      if (← withReducible (isDefEq (ty.getArg! 1) targetAddr)) && (← withReducible (isDefEq (ty.getArg! 2) cellAddr)) then
        return some decl.toExpr
      if (← withReducible (isDefEq (ty.getArg! 1) cellAddr)) && (← withReducible (isDefEq (ty.getArg! 2) targetAddr)) then
        return some (mkEqSymm bv64Ty (ty.getArg! 1) (ty.getArg! 2) decl.toExpr)
  return none

private meta def findCell {α : Type} (targetAddr : Expr) (cands : Array (Nat × Expr × α)) :
    TacticM (Option (Nat × Expr × α × Expr)) := do
  for (idx, cellAddr, payload) in cands do
    if let some prf ← matchAddr? targetAddr cellAddr then
      return some (idx, cellAddr, payload, prf)
  return none

private meta def pullSingle (P atom : Expr) : MetaM (Expr × Expr) := do
  let res ← AtomSep.pullAtomsToFront P atom (dupPersistent := false)
  return (res.frameExpr, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj atom res.frameExpr) res.eqProof)

private meta def pullPair (P atom1 atom2 : Expr) : MetaM (Expr × Expr) := do
  let pair := mkSepConj atom1 atom2
  let res ← AtomSep.pullAtomsToFront P pair (dupPersistent := false)
  let r := res.frameExpr
  let eqFull := mkEqTrans sepPropTy P (mkSepConj pair r) (mkSepConj atom1 (mkSepConj atom2 r))
    res.eqProof (mkApp3 (mkConst ``AtomSep.sepConj_assoc) atom1 atom2 r)
  return (r, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj atom1 (mkSepConj atom2 r)) eqFull)

private meta def pullTriple (P a1 a2 a3 : Expr) : MetaM (Expr × Expr) := do
  let tri := mkSepConj a1 (mkSepConj a2 a3)
  let res ← AtomSep.pullAtomsToFront P tri (dupPersistent := false)
  let r := res.frameExpr
  let rhs1 := mkSepConj a1 (mkSepConj (mkSepConj a2 a3) r)
  let rhs2 := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 r))
  let eq1 := mkEqTrans sepPropTy P (mkSepConj tri r) rhs1 res.eqProof
    (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 (mkSepConj a2 a3) r)
  let eq2 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) sepPropTy sepPropTy
    (mkSepConj (mkSepConj a2 a3) r) (mkSepConj a2 (mkSepConj a3 r))
    (mkApp (mkConst ``AtomSep.sepConj) a1) (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a2 a3 r)
  return (r, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhs2 (mkEqTrans sepPropTy P rhs1 rhs2 eq1 eq2))

private meta def pullQuad (P a1 a2 a3 a4 : Expr) : MetaM (Expr × Expr) := do
  let quad := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 a4))
  let res ← AtomSep.pullAtomsToFront P quad (dupPersistent := false)
  let r := res.frameExpr
  let t234 := mkSepConj a2 (mkSepConj a3 a4)
  let t34 := mkSepConj a3 a4
  let rhs1 := mkSepConj a1 (mkSepConj t234 r)
  let rhs2 := mkSepConj a1 (mkSepConj a2 (mkSepConj t34 r))
  let rhs3 := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 (mkSepConj a4 r)))
  let eq1 := mkEqTrans sepPropTy P (mkSepConj quad r) rhs1 res.eqProof
    (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 t234 r)
  let eq2 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) sepPropTy sepPropTy
    (mkSepConj t234 r) (mkSepConj a2 (mkSepConj t34 r))
    (mkApp (mkConst ``AtomSep.sepConj) a1) (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a2 t34 r)
  let eq3 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) sepPropTy sepPropTy
    (mkSepConj t34 r) (mkSepConj a3 (mkSepConj a4 r))
    (mkLambda `x .default sepPropTy (mkSepConj a1 (mkSepConj a2 (.bvar 0))))
    (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a3 a4 r)
  let eq12 := mkEqTrans sepPropTy P rhs1 rhs2 eq1 eq2
  return (r, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhs3 (mkEqTrans sepPropTy P rhs2 rhs3 eq12 eq3))

private meta def collectCells (atoms : Array Expr) (head : Name) (requireFull : Bool) :
    MetaM (Array (Nat × Expr × (Expr × Expr × Expr))) := do
  let mut out := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity head 3 then
      let dq := a.getArg! 1
      if !requireFull || (← withReducible (isDefEq dq (mkConst ``AtomSep.Dfrac.full))) then
        out := out.push (i, a.getArg! 0, (a, dq, a.getArg! 2))
  return out

private meta def collectUninit (atoms : Array Expr) (wantLen : Nat) : Array (Nat × Expr × Expr) := Id.run do
  let mut out := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToUninit 2 && getNatLit? (a.getArg! 1) == some wantLen then
      out := out.push (i, a.getArg! 0, a)
  return out

private meta def stepQCore : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then throwError "ir_step_q: not wpOps"
  let callees := tgt.getArg! 0; let ab := tgt.getArg! 1
  let ops := (tgt.getArg! 2).cleanupAnnotations; let env := tgt.getArg! 3
  let P := tgt.getArg! 4; let k := tgt.getArg! 5
  if !ops.isAppOfArity ``List.cons 3 then throwError "ir_step_q: empty ops"
  let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
  let atoms := collectSepAtoms P
  let fullConst := mkConst ``AtomSep.Dfrac.full
  let commit (newEnv newP : Expr) (mkPrf : Expr → Expr) : TacticM Unit := do
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv newP k)
    mvarId.assign (mkPrf next); setGoals [next.mvarId!]
  -- 1. `.store .X64` into `ptsToUninit _ 8`
  if op.isAppOfArity ``VDec.IR.Op.store 3 && (op.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.MemWidth.X64 then
    let addrIdx := op.getArg! 1; let valIdx := op.getArg! 2
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    if let some (_, cellAddr, atom, haddr) ← findCell targetAddr (collectUninit atoms 8) then
      let newV ← extractEnvVal env valIdx ``VDec.IR.Val.as64
      let (frameR, hent) ← pullSingle P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr fullConst newV) frameR
      commit env newP fun next => mkAppN (mkConst ``wpOps_store64_uninit_at)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, newV, k, haddr, mkEqRefl bv64Ty newV, hent, next]
      return
  -- 2. `.loadQ` from `ptsToU128` OR adjacent `ptsToU64` pair
  if op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    if let some (_, cellAddr, (atom, dq, v), haddr) ← findCell targetAddr (← collectCells atoms ``AtomSep.ptsToU128 false) then
      let (frameR, hent) ← pullSingle P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr dq v) frameR
      commit (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v) env) newP fun next =>
        mkAppN (mkConst ``wpOps_loadQ_u128_at)
          #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, v, k, haddr, hent, next]
      return
    let u64s ← collectCells atoms ``AtomSep.ptsToU64 false
    if let some (i1, a1, (atom1, dq1, lo), h1) ← findCell targetAddr u64s then
      let t2 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 8]
      let c2 := u64s.filter fun c => c.1 != i1
      if let some (_, a2, (atom2, dq2, hi), h2) ← findCell t2 c2 then
        if ← withReducible (isDefEq dq1 dq2) then
          let (frameR, hent) ← pullPair P atom1 atom2
          let packed ← mkAppM ``HAppend.hAppend #[hi, lo]
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a1 dq1 lo)
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a2 dq1 hi) frameR)
          commit (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) packed) env) newP fun next =>
            mkAppN (mkConst ``wpOps_loadQ_u64pair_at)
              #[callees, ab, addrIdx, rest, env, P, frameR, a1, a2, dq1, lo, hi, k, h1, h2, hent, next]
          return
  -- 3. `.loadPairQ` from two adjacent `ptsToU128`, `ptsToU128 + 2×u64`, `2×u64 + ptsToU128`, or `4×u64`
  if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let u128s ← collectCells atoms ``AtomSep.ptsToU128 false
    let u64s ← collectCells atoms ``AtomSep.ptsToU64 false
    if let some (i1, a1, (atom1, dq1, v1), h1) ← findCell targetAddr u128s then
      let t2 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]
      if let some (_, a2, (atom2, dq2, v2), h2) ← findCell t2 (u128s.filter fun c => c.1 != i1) then
        if ← withReducible (isDefEq dq1 dq2) then
          let (frameR, hent) ← pullPair P atom1 atom2
          let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v2)
            (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v1) env)
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a1 dq1 v1)
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a2 dq1 v2) frameR)
          commit newEnv newP fun next =>
            mkAppN (mkConst ``wpOps_loadPairQ_u128_at)
              #[callees, ab, addrIdx, rest, env, P, frameR, a1, a2, dq1, v1, v2, k, h1, h2, hent, next]
          return
      if let some (j2, a2, (atom2, dq2, lo2), h2) ← findCell t2 u64s then
        let t3 ← mkAppM ``HAdd.hAdd #[a2, mkBv64OfNat 8]
        if let some (_, a3, (atom3, dq3, hi2), h3) ← findCell t3 (u64s.filter fun c => c.1 != j2) then
          if (← withReducible (isDefEq dq1 dq2)) && (← withReducible (isDefEq dq1 dq3)) then
            let (frameR, hent) ← pullTriple P atom1 atom2 atom3
            let v2 ← mkAppM ``HAppend.hAppend #[hi2, lo2]
            let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v2)
              (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v1) env)
            let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a1 dq1 v1)
              (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a2 dq1 lo2)
                (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a3 dq1 hi2) frameR))
            commit newEnv newP fun next =>
              mkAppN (mkConst ``wpOps_loadPairQ_u128_2u64_at)
                #[callees, ab, addrIdx, rest, env, P, frameR, a1, a2, a3, dq1, v1, lo2, hi2, k, h1, h2, h3, hent, next]
            return
    if let some (j1, a1, (atom1, dq1, lo1), h1) ← findCell targetAddr u64s then
      let t2 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 8]
      if let some (j2, a2, (atom2, dq2, hi1), h2) ← findCell t2 (u64s.filter fun c => c.1 != j1) then
        if ← withReducible (isDefEq dq1 dq2) then
          let t3 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]
          let v1 ← mkAppM ``HAppend.hAppend #[hi1, lo1]
          if let some (_, a3, (atom3, dq3, v2), h3) ← findCell t3 u128s then
            if ← withReducible (isDefEq dq1 dq3) then
              let (frameR, hent) ← pullTriple P atom1 atom2 atom3
              let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v2)
                (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v1) env)
              let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a1 dq1 lo1)
                (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a2 dq1 hi1)
                  (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a3 dq1 v2) frameR))
              commit newEnv newP fun next =>
                mkAppN (mkConst ``wpOps_loadPairQ_2u64_u128_at)
                  #[callees, ab, addrIdx, rest, env, P, frameR, a1, a2, a3, dq1, lo1, hi1, v2, k, h1, h2, h3, hent, next]
              return
          let u64s' := u64s.filter fun c => c.1 != j1 && c.1 != j2
          if let some (j3, a3, (atom3, dq3, lo2), h3) ← findCell t3 u64s' then
            let t4 ← mkAppM ``HAdd.hAdd #[a3, mkBv64OfNat 8]
            if let some (_, a4, (atom4, dq4, hi2), h4) ← findCell t4 (u64s'.filter fun c => c.1 != j3) then
              if (← withReducible (isDefEq dq1 dq3)) && (← withReducible (isDefEq dq1 dq4)) then
                let (frameR, hent) ← pullQuad P atom1 atom2 atom3 atom4
                let v2 ← mkAppM ``HAppend.hAppend #[hi2, lo2]
                let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v2)
                  (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v1) env)
                let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a1 dq1 lo1)
                  (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a2 dq1 hi1)
                    (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a3 dq1 lo2)
                      (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) a4 dq1 hi2) frameR)))
                commit newEnv newP fun next =>
                  mkAppN (mkConst ``wpOps_loadPairQ_4u64_at)
                    #[callees, ab, addrIdx, rest, env, P, frameR, a1, a2, a3, a4, dq1, lo1, hi1, lo2, hi2, k,
                      h1, h2, h3, h4, hent, next]
                return
  -- 4. `.storeQ` into `ptsToUninit _ 16` or `ptsToU128 _ .full`
  if op.isAppOfArity ``VDec.IR.Op.storeQ 2 then
    let addrIdx := op.getArg! 0; let valIdx := op.getArg! 1
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let newV ← extractEnvVal env valIdx ``VDec.IR.Val.as128
    if let some (_, cellAddr, atom, haddr) ← findCell targetAddr (collectUninit atoms 16) then
      let (frameR, hent) ← pullSingle P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr fullConst newV) frameR
      commit env newP fun next => mkAppN (mkConst ``wpOps_storeQ_u128_uninit_at)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, newV, k, haddr, mkEqRefl bv128Ty newV, hent, next]
      return
    if let some (_, cellAddr, (atom, _, oldV), haddr) ← findCell targetAddr (← collectCells atoms ``AtomSep.ptsToU128 true) then
      let (frameR, hent) ← pullSingle P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr fullConst newV) frameR
      commit env newP fun next => mkAppN (mkConst ``wpOps_storeQ_u128_at)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldV, newV, k, haddr, mkEqRefl bv128Ty newV, hent, next]
      return
  -- 5. `.storePairQ` into `ptsToUninit _ 32`, pair of `ptsToUninit _ 16`, or pair of `ptsToU128 _ .full`
  if op.isAppOfArity ``VDec.IR.Op.storePairQ 3 then
    let addrIdx := op.getArg! 0; let v1Idx := op.getArg! 1; let v2Idx := op.getArg! 2
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let new1 ← extractEnvVal env v1Idx ``VDec.IR.Val.as128
    let new2 ← extractEnvVal env v2Idx ``VDec.IR.Val.as128
    if let some (_, cellAddr, atom, haddr) ← findCell targetAddr (collectUninit atoms 32) then
      let (frameR, hent) ← pullSingle P atom
      let cellAddr2 ← mkAppM ``HAdd.hAdd #[cellAddr, mkBv64OfNat 16]
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr fullConst new1)
        (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr2 fullConst new2) frameR)
      commit env newP fun next => mkAppN (mkConst ``wpOps_storePairQ_u128_uninit32_at)
        #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr, new1, new2, k,
          haddr, mkEqRefl bv128Ty new1, mkEqRefl bv128Ty new2, hent, next]
      return
    let u16s := collectUninit atoms 16
    if let some (i1, a1, atom1, h1) ← findCell targetAddr u16s then
      let t2 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]
      if let some (_, a2, atom2, h2) ← findCell t2 (u16s.filter fun c => c.1 != i1) then
        let (frameR, hent) ← pullPair P atom1 atom2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a1 fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a2 fullConst new2) frameR)
        commit env newP fun next => mkAppN (mkConst ``wpOps_storePairQ_u128_uninit16_at)
          #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, a1, a2, new1, new2, k,
            h1, h2, mkEqRefl bv128Ty new1, mkEqRefl bv128Ty new2, hent, next]
        return
    let u128s ← collectCells atoms ``AtomSep.ptsToU128 true
    if let some (i1, a1, (atom1, _, old1), h1) ← findCell targetAddr u128s then
      let t2 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]
      if let some (_, a2, (atom2, _, old2), h2) ← findCell t2 (u128s.filter fun c => c.1 != i1) then
        let (frameR, hent) ← pullPair P atom1 atom2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a1 fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) a2 fullConst new2) frameR)
        commit env newP fun next => mkAppN (mkConst ``wpOps_storePairQ_u128_at)
          #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, a1, a2, old1, old2, new1, new2, k,
            h1, h2, mkEqRefl bv128Ty new1, mkEqRefl bv128Ty new2, hent, next]
        return
  throwError "ir_step_q: stopping at {op}"

syntax (name := irStepQTac) "ir_step_q" : tactic

@[tactic irStepQTac]
meta def evalIrStepQ : Tactic := fun _ => withMainContext stepQCore

/-- Repeatedly step pure, scalar, Q-register (`loadQ`/`loadPairQ`/`storeQ`/`storePairQ`), and
    uninit-64 ops in `wpOps`, reducing an empty trailing `wpOps []` to its terminator. -/
macro "ir_steps_q" : tactic =>
  `(tactic| (
    try dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append]
    repeat (first | ir_step_q | ir_step_mem)
    try (
      (first
        | apply VDec.IR.wpOps_nil_jump_intro
        | apply VDec.IR.wpOps_nil_condBr_intro
        | apply VDec.IR.wpOps_nil_ret_intro
        | apply VDec.IR.wpOps.nil)
      try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
        VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
        List.reverse, List.reverseAux, List.append])))

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
