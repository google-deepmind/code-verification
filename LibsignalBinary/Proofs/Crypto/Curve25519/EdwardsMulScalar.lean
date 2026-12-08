/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalarLoop -- proof-setup: allow-public-import
import GeneratedLean.VDec.EdwardsMulScalarDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `EdwardsPoint * Scalar` (`EdwardsMulScalar`)

Proves `0-sorry` `AbiCallOk` contract `edwards_mul_scalar_atom_ok` (`LibsignalBinary`)
for `<&EdwardsPoint as Mul<&Scalar>>::mul` via verified decompilation
(`GeneratedLean.VDec.EdwardsMulScalarDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edZero edAdd edSmul edOnCurve leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51Zero fe51One fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes fe51EdZero fe51EdZero_valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projLookupSelectSpec projLookupFromSpec
  edwardsMulScalarSpec edSignedSmul projNielsTableBytes ProjNielsTable8
  projDoubleSym edAddProjNielsSym projLookupFromSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16 scalarAsRadix16_props radix16Eval
  byte31_lt_128_of_leBytesToNat_lt_two_pow_255
  scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edZSmul_eq_edSmul edZSmul_double edZSmul_add edSignedSmul_eq_edZSmul
  completed51_as_proj51_valid completed51_as_ed51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsToU128_eq proj51Bytes_ptsToSimd_eq ed51Bytes_ptsToSimd_eq
  ptsTo_bytes_split_at roDataAtomLoaded_ptsTo_bounds lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalarLoop (
  mulScalarCallOffsets
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edAdd_comm edAdd_edZero
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0AtomId
)
open GeneratedLean.VDec.EdwardsMulScalarDecomp (
  edwardsMulScalarMachCFG edwardsMulScalarHints edwardsMulScalarIR
  edwardsMulScalar_decompiled edwardsMulScalar_all64
)
open VDec.IR (CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpec abiCallSpecSret
  calleeAbiEnv_ofList calleeEntryOk_abi_sret calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack irFnOk_abiSret2
)

private abbrev mulScalarAtom :=
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom

private def mulScalarCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl edwardsMulScalarMachCFG.symSigs
    [fun s => ∃ dst src dIn p Q, s = abiCallSpecSret 1 0 (projDoubleSpec dst src dIn p Q),
     fun s => ∃ dst pA pB dA dB a b, s = abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
     fun s => ∃ dst src dIn p Q, s = abiCallSpecSret 1 0 (projLookupFromSpec dst src dIn p Q),
     fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
     fun s => ∃ dst tPtr dTab tab Q d, s = abiCallSpec 3 0 (projLookupSelectSpec dst tPtr dTab tab Q d),
     fun s => ∃ dst src dIn bs, s = abiCallSpec 2 0 (scalarAsRadix16Spec dst src dIn bs),
     fun _ => False]

private theorem mulScalar_relocs_mem :
    ∀ r ∈ mulScalarAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ mulScalarCallOffsets := by
  decide

private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 1952 ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ 1952 := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem out_slot_bnd {outPtr : BitVec 64} (hout : outPtr.toNat + 160 ≤ 2 ^ 64)
    {off : Nat} (hle : off + 40 ≤ 160 := by decide) :
    (outPtr + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  have hlt : outPtr.toNat < 2 ^ 64 := outPtr.isLt
  have h1 : (outPtr + BitVec.ofNat 64 off).toNat = outPtr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bupd_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  have h := ptsTo_uninit_of_full p bs
  rwa [hlen] at h

private theorem length_projNielsTableBytes_of_table8 {ns : List ProjNiels51} {P : EdPoint}
    (h : ProjNielsTable8 ns P) : (projNielsTableBytes ns).length = 1280 := by
  unfold projNielsTableBytes
  rw [EdwardsMulMath.length_flatMap_const _ _ 160 (fun _ _ => EdwardsDefs.length_projNiels51Bytes _), h.1]

private theorem radix16Eval_drop_step (ds : List (BitVec 8)) (idx : Nat) (h : idx < ds.length) :
    radix16Eval (ds.drop idx) = (ds.getD idx 0#8).toInt + 16 * radix16Eval (ds.drop (idx + 1)) := by
  have hcons : ds.drop idx = ds[idx] :: ds.drop (idx + 1) := List.drop_eq_getElem_cons h
  have hgd : ds.getD idx 0#8 = ds[idx] := by simp [List.getD, List.getElem?_eq_getElem h]
  rw [hcons, hgd]; rfl

private theorem radix16Eval_drop_63 (ds : List (BitVec 8)) (hlen : ds.length = 64) :
    radix16Eval (ds.drop 63) = (ds.getD 63 0#8).toInt := by
  rw [radix16Eval_drop_step ds 63 (by omega), List.drop_of_length_le (by omega)]
  simp [radix16Eval]

private theorem edZSmul_init_63 (ds : List (BitVec 8)) (P : EdPoint)
    (hlen : ds.length = 64)
    (hbnd : -8 ≤ (ds.getD 63 0#8).toInt ∧ (ds.getD 63 0#8).toInt ≤ 8)
    (hon : edOnCurve P = true) :
    edAdd edZero (edSignedSmul (ds.getD 63 0#8).toInt P) =
      edZSmul (radix16Eval (ds.drop 63)) P := by
  have habs : (ds.getD 63 0#8).toInt.natAbs < 2 ^ 256 := by omega
  have hon_smul : edOnCurve (edZSmul (ds.getD 63 0#8).toInt P) = true :=
    EdwardsMulMath.edOnCurve_edZSmul _ hon
  rw [edSignedSmul_eq_edZSmul habs hon, edAdd_comm, edAdd_edZero hon_smul,
      radix16Eval_drop_63 ds hlen]

private theorem edZSmul_step_horner (z : Int) (d : BitVec 8) (P : EdPoint)
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hon : edOnCurve P = true) :
    edAdd (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)) (edSignedSmul d.toInt P) =
      edZSmul (d.toInt + 16 * z) P := by
  have habs : d.toInt.natAbs < 2 ^ 256 := by omega
  rw [edZSmul_double (8 * z) hon, edSignedSmul_eq_edZSmul habs hon, ← edZSmul_add _ _ hon]
  congr 1; omega

private theorem addFlags64_sub1_ne_iff (n : Nat) (hlt : n < 2 ^ 64) :
    Arm64.ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 n - 1#64) 1#64) = decide (n ≠ 0) := by
  have hsum : (BitVec.ofNat 64 n - 1#64) + 1#64 = BitVec.ofNat 64 n := by bv_omega
  have h1 : ((BitVec.ofNat 64 n - 1#64) + 1#64 != 0#64) = decide (n ≠ 0) := by
    rw [hsum]
    by_cases h : n = 0
    · subst h; rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  simpa using h1

private theorem ofNat64_sub1 (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem trunc8_zext32_zext8 (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)).truncate 8 = b := by
  bv_omega

private theorem fe51Bytes_ptsTo16_eq (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (p + 32#64) dq fe.l4) :=
  fe51Bytes_ptsToU128_eq p dq fe

private theorem proj51Bytes_ptsTo16_eq (p : BitVec 64) (dq : Dfrac) (pt : Proj51Point) :
    ptsTo p dq (proj51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 48#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 64#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsToU64 (p + 112#64) dq pt.Z.l4) :=
  proj51Bytes_ptsToSimd_eq p dq pt

private theorem ed51Bytes_ptsTo16_eq (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 48#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 64#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsTo (p + 112#64) dq (Arm64.leBytes128 (pt.T.l0 ++ pt.Z.l4)) ∗
       ptsTo (p + 128#64) dq (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
       ptsTo (p + 144#64) dq (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) :=
  ed51Bytes_ptsToSimd_eq p dq pt

private theorem mulScalar_b3_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret ptPtr scalarPtr : BitVec 64)
    (dqPt dqScalar : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (comp : Completed51Point) (Q : EdPoint)
    (hab : (ab 0).toNat + 1952 ≤ Arm64.USER_VA_LIMIT)
    (hout_bnd : sret.toNat + 160 ≤ 2 ^ 64)
    (hns : ProjNielsTable8 ns P) (hds_len : ds.length = 64)
    (hcomp : Completed51Valid comp Q)
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hQ : Qpost [] =
      ((AtomSep.sepExists fun out : Ed51Point =>
          ⌜Ed51Valid out Q⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
        ptsTo ptPtr dqPt (ed51Bytes pt) ∗
        ptsTo scalarPtr dqScalar sBytes) ∗
      ptsToUninit (ab 0) 1952 ∗ emp) :
    IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 3
      [VDec.IR.Val.i64 sret]
      (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
       ptsTo (ab 0 + 1280#64) .full ds ∗
       ptsToUninit (ab 0 + 1344#64) 128 ∗
       ptsToUninit (ab 0 + 1472#64) 160 ∗
       ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp) ∗
       ptsToUninit (ab 0 + 1792#64) 160 ∗
       ptsToUninit sret 160 ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗
       ptsTo scalarPtr dqScalar sBytes) Qtail := by
  ir_enter; ir_steps
  ir_alloca_split sret [40, 40, 40, 40]
  ir_sep_rw [ptsTo_completed51_fields (ab 0 + 1632#64) .full comp]
  simp only [BitVec.add_assoc]
  ir_call (fe51MulSpec sret (ab 0 + 1632#64) (ab 0 + 1752#64) .full .full comp.X comp.T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.1, hcomp.1.2.2.2,
    by simpa using out_slot_bnd hout_bnd (off := 0), ab_slot_bnd hab (off := 1632) (sz := 40), ab_slot_bnd hab (off := 1752) (sz := 40)⟩
  ir_exists xOut; ir_pure_left ⟨hxOut_t, hxOut_fp⟩
  ir_steps
  ir_call (fe51MulSpec (sret + 40#64) (ab 0 + 1672#64) (ab 0 + 1712#64) .full .full comp.Y comp.Z)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.2.1, hcomp.1.2.2.1,
    out_slot_bnd hout_bnd (off := 40), ab_slot_bnd hab (off := 1672) (sz := 40), ab_slot_bnd hab (off := 1712) (sz := 40)⟩
  ir_exists yOut; ir_pure_left ⟨hyOut_t, hyOut_fp⟩
  ir_steps
  ir_call (fe51MulSpec (sret + 80#64) (ab 0 + 1712#64) (ab 0 + 1752#64) .full .full comp.Z comp.T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.2.2.1, hcomp.1.2.2.2,
    out_slot_bnd hout_bnd (off := 80), ab_slot_bnd hab (off := 1712) (sz := 40), ab_slot_bnd hab (off := 1752) (sz := 40)⟩
  ir_exists zOut; ir_pure_left ⟨hzOut_t, hzOut_fp⟩
  ir_steps
  ir_call (fe51MulSpec (sret + 120#64) (ab 0 + 1632#64) (ab 0 + 1672#64) .full .full comp.X comp.Y)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.1, hcomp.1.2.1,
    out_slot_bnd hout_bnd (off := 120), ab_slot_bnd hab (off := 1632) (sz := 40), ab_slot_bnd hab (off := 1672) (sz := 40)⟩
  ir_exists tOut; ir_pure_left ⟨htOut_t, htOut_fp⟩
  have hcomp_fold :
      (ptsTo (ab 0 + 1632#64) .full (fe51Bytes comp.X) ∗
       ptsTo (ab 0 + 1672#64) .full (fe51Bytes comp.Y) ∗
       ptsTo (ab 0 + 1712#64) .full (fe51Bytes comp.Z) ∗
       ptsTo (ab 0 + 1752#64) .full (fe51Bytes comp.T)) =
      ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_completed51_fields (ab 0 + 1632#64) .full comp).symm
  ir_sep_rw [hcomp_fold]
  ir_sep_apply (bupd_uninit (ab 0) (projNielsTableBytes ns) 1280 (length_projNielsTableBytes_of_table8 hns))
  ir_sep_apply (bupd_uninit (ab 0 + 1280#64) ds 64 hds_len)
  ir_sep_apply (bupd_uninit (ab 0 + 1632#64) (completed51Bytes comp) 160 (by simp [completed51Bytes]))
  ir_alloca_reclaim (ab 0)
  ir_steps
  have hout_val : Ed51Valid ⟨xOut, yOut, zOut, tOut⟩ Q :=
    completed51_as_ed51_valid hcomp hxOut_t hxOut_fp hyOut_t hyOut_fp hzOut_t hzOut_fp htOut_t htOut_fp
  have hout_join := (ptsTo_ed51_fields sret .full ⟨xOut, yOut, zOut, tOut⟩).symm
  rw [hQ]
  refine Entails.trans ?_
    (sepConj_mono (sepConj_mono_left _ (AtomSep.sepExists_intro _ ⟨xOut, yOut, zOut, tOut⟩)) (Entails.refl _))
  refine Entails.trans ?_
    (sepConj_mono (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hout_val (Entails.refl _))) (Entails.refl _))
  rw [← hout_join]
  sep_cancel

private theorem wpOps_edAddProjNiels {pl : LinkPlacement} {ab : VDec.IR.AllocaId → BitVec 64}
    {argIdxs : List Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {P R : SepProp}
    {k : List VDec.IR.Val → SepProp → Prop}
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (Ppt Qpt : EdPoint)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 outPtr, .i64 selfPtr, .i64 otherPtr])
    (hpt : Ed51Valid pt Ppt) (hn : EdwardsDefs.ProjNiels51Valid n Qpt)
    (ho : outPtr.toNat + 160 ≤ 2 ^ 64) (hs : selfPtr.toNat + 160 ≤ 2 ^ 64) (ht : otherPtr.toNat + 160 ≤ 2 ^ 64)
    (hframe : P ⊢ ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n) ∗ R)
    (hnext : VDec.IR.wpOps (mulScalarCallees pl) ab rest env
      (((AtomSep.sepExists fun out : Completed51Point =>
          ⌜Completed51Valid out (edAdd Ppt Qpt)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
        ptsTo otherPtr dqOther (projNiels51Bytes n)) ∗ R) k) :
    VDec.IR.wpOps (mulScalarCallees pl) ab (.call 3 argIdxs 0 :: rest) env P k := by
  refine VDec.IR.wpOps_call0
    (spec := abiCallSpecSret 2 0 (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n Ppt Qpt))
    (R := R) ?_ ?_ ?_
  · exact ⟨outPtr, selfPtr, otherPtr, dqSelf, dqOther, pt, n, Ppt, Qpt, rfl⟩
  · rw [hargs]
    change P ⊢ (⌜outPtr = outPtr ∧ selfPtr = selfPtr ∧ otherPtr = otherPtr ∧
      Ed51Valid pt Ppt ∧ EdwardsDefs.ProjNiels51Valid n Qpt ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
      ptsTo otherPtr dqOther (projNiels51Bytes n)) ∗ R
    have hp : outPtr = outPtr ∧ selfPtr = selfPtr ∧ otherPtr = otherPtr ∧
        Ed51Valid pt Ppt ∧ EdwardsDefs.ProjNiels51Valid n Qpt ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧
        otherPtr.toNat + 160 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, rfl, hpt, hn, ho, hs, ht⟩
    exact Entails.trans hframe
      (Entails.trans (AtomSep.pure_sepConj_intro_left hp Entails.rfl) (by sep_perm))
  · rw [hargs]
    exact hnext

private theorem mulScalar_b2_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret ptPtr scalarPtr : BitVec 64)
    (dqPt dqScalar : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (idx : Nat) (edAcc : Ed51Point) (z : Int)
    (hab : (ab 0).toNat + 1952 ≤ Arm64.USER_VA_LIMIT)
    (hon : edOnCurve P = true) (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64) (hidx : idx < 63)
    (hd_bnd : -8 ≤ (ds.getD idx 0#8).toInt ∧ (ds.getD idx 0#8).toInt ≤ 8)
    (hed : Ed51Valid edAcc (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)))
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hcont_loop : idx ≠ 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul ((ds.getD idx 0#8).toInt + 16 * z) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (idx - 1)), VDec.IR.Val.i64 sret]
        (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
         ptsTo (ab 0 + 1280#64) .full ds ∗
         ptsToUninit (ab 0 + 1344#64) 128 ∗
         ptsToUninit (ab 0 + 1472#64) 160 ∗
         ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp) ∗
         ptsToUninit (ab 0 + 1792#64) 160 ∗
         ptsToUninit sret 160 ∗
         ptsTo ptPtr dqPt (ed51Bytes pt) ∗
         ptsTo scalarPtr dqScalar sBytes) Qtail)
    (hcont_done : idx = 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul ((ds.getD idx 0#8).toInt + 16 * z) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 3
        [VDec.IR.Val.i64 sret]
        (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
         ptsTo (ab 0 + 1280#64) .full ds ∗
         ptsToUninit (ab 0 + 1344#64) 128 ∗
         ptsToUninit (ab 0 + 1472#64) 160 ∗
         ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp) ∗
         ptsToUninit (ab 0 + 1792#64) 160 ∗
         ptsToUninit sret 160 ∗
         ptsTo ptPtr dqPt (ed51Bytes pt) ∗
         ptsTo scalarPtr dqScalar sBytes) Qtail) :
    IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 2
      [VDec.IR.Val.i64 (BitVec.ofNat 64 idx), VDec.IR.Val.i64 sret]
      (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
       ptsTo (ab 0 + 1280#64) .full ds ∗
       ptsToUninit (ab 0 + 1344#64) 128 ∗
       ptsToUninit (ab 0 + 1472#64) 160 ∗
       ptsToUninit (ab 0 + 1632#64) 160 ∗
       ptsTo (ab 0 + 1792#64) .full (ed51Bytes edAcc) ∗
       ptsToUninit sret 160 ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗
       ptsTo scalarPtr dqScalar sBytes) Qtail := by
  have hds_bnd : (ab 0 + 1280#64).toNat + ds.length ≤ 2 ^ 64 := by
    rw [hds_len]; exact ab_slot_bnd hab (off := 1280) (sz := 64)
  have hds_split := ptsTo_bytes_split_at (ab 0 + 1280#64) .full ds idx (by omega) hds_bnd
  ir_enter
  ir_alloca_split (ab 0 + 1472#64) [16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  ir_sep_rw [ed51Bytes_ptsTo16_eq (ab 0 + 1792#64) .full edAcc, hds_split]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have h1472_join :
      (ptsTo (ab 0 + 1472#64) .full (Arm64.leBytes128 (edAcc.X.l1 ++ edAcc.X.l0)) ∗
       ptsTo (ab 0 + 1488#64) .full (Arm64.leBytes128 (edAcc.X.l3 ++ edAcc.X.l2)) ∗
       ptsTo (ab 0 + 1504#64) .full (Arm64.leBytes128 (edAcc.Y.l0 ++ edAcc.X.l4)) ∗
       ptsTo (ab 0 + 1520#64) .full (Arm64.leBytes128 (edAcc.Y.l2 ++ edAcc.Y.l1)) ∗
       ptsTo (ab 0 + 1536#64) .full (Arm64.leBytes128 (edAcc.Y.l4 ++ edAcc.Y.l3)) ∗
       ptsTo (ab 0 + 1552#64) .full (Arm64.leBytes128 (edAcc.Z.l1 ++ edAcc.Z.l0)) ∗
       ptsTo (ab 0 + 1568#64) .full (Arm64.leBytes128 (edAcc.Z.l3 ++ edAcc.Z.l2)) ∗
       ptsTo (ab 0 + 1584#64) .full (Arm64.leBytes128 (edAcc.T.l0 ++ edAcc.Z.l4)) ∗
       ptsTo (ab 0 + 1600#64) .full (Arm64.leBytes128 (edAcc.T.l2 ++ edAcc.T.l1)) ∗
       ptsTo (ab 0 + 1616#64) .full (Arm64.leBytes128 (edAcc.T.l4 ++ edAcc.T.l3))) =
      ptsTo (ab 0 + 1472#64) .full (ed51Bytes edAcc) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ed51Bytes_ptsTo16_eq (ab 0 + 1472#64) .full edAcc).symm
  have h1792_join :
      (ptsTo (ab 0 + 1792#64) .full (Arm64.leBytes128 (edAcc.X.l1 ++ edAcc.X.l0)) ∗
       ptsTo (ab 0 + 1808#64) .full (Arm64.leBytes128 (edAcc.X.l3 ++ edAcc.X.l2)) ∗
       ptsTo (ab 0 + 1824#64) .full (Arm64.leBytes128 (edAcc.Y.l0 ++ edAcc.X.l4)) ∗
       ptsTo (ab 0 + 1840#64) .full (Arm64.leBytes128 (edAcc.Y.l2 ++ edAcc.Y.l1)) ∗
       ptsTo (ab 0 + 1856#64) .full (Arm64.leBytes128 (edAcc.Y.l4 ++ edAcc.Y.l3)) ∗
       ptsTo (ab 0 + 1872#64) .full (Arm64.leBytes128 (edAcc.Z.l1 ++ edAcc.Z.l0)) ∗
       ptsTo (ab 0 + 1888#64) .full (Arm64.leBytes128 (edAcc.Z.l3 ++ edAcc.Z.l2)) ∗
       ptsTo (ab 0 + 1904#64) .full (Arm64.leBytes128 (edAcc.T.l0 ++ edAcc.Z.l4)) ∗
       ptsTo (ab 0 + 1920#64) .full (Arm64.leBytes128 (edAcc.T.l2 ++ edAcc.T.l1)) ∗
       ptsTo (ab 0 + 1936#64) .full (Arm64.leBytes128 (edAcc.T.l4 ++ edAcc.T.l3))) =
      ptsTo (ab 0 + 1792#64) .full (ed51Bytes edAcc) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ed51Bytes_ptsTo16_eq (ab 0 + 1792#64) .full edAcc).symm
  have hds_join :
      (ptsTo (ab 0 + 1280#64) .full (ds.take idx) ∗
       ptsTo (ab 0 + (1280#64 + BitVec.ofNat 64 idx)) .full [ds.getD idx 0#8] ∗
       ptsTo (ab 0 + (1280#64 + BitVec.ofNat 64 (idx + 1))) .full (ds.drop (idx + 1))) =
      ptsTo (ab 0 + 1280#64) .full ds := by
    simpa [BitVec.add_assoc] using hds_split.symm
  ir_sep_rw [h1472_join, h1792_join, hds_join]
  ir_sep_apply (bupd_uninit (ab 0 + 1792#64) (ed51Bytes edAcc) 160 (EdwardsDefs.length_ed51Bytes edAcc))
  ir_call (projLookupSelectSpec (ab 0 + 1792#64) (ab 0) .full ns P (ds.getD idx 0#8))
  rotate_left 1; exact ⟨rfl, rfl, trunc8_zext32_zext8 _, hd_bnd.1, hd_bnd.2, hon, hns,
    ab_slot_bnd hab (off := 1792) (sz := 160), by simpa using ab_slot_bnd hab (off := 0) (sz := 1280)⟩
  ir_exists sel; ir_pure_left hsel
  ir_steps
  refine wpOps_edAddProjNiels (ab 0 + 1632#64) (ab 0 + 1472#64) (ab 0 + 1792#64) .full .full
    edAcc sel (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)) (edSignedSmul (ds.getD idx 0#8).toInt P)
    rfl hed hsel
    (ab_slot_bnd hab (off := 1632) (sz := 160)) (ab_slot_bnd hab (off := 1472) (sz := 160))
    (ab_slot_bnd hab (off := 1792) (sz := 160)) (by sep_cancel; exact Entails.rfl) ?_
  ir_exists nextComp; ir_pure_left hnext_raw
  have hnext : Completed51Valid nextComp (edZSmul ((ds.getD idx 0#8).toInt + 16 * z) P) := by
    rwa [edZSmul_step_horner z (ds.getD idx 0#8) P hd_bnd hon] at hnext_raw
  ir_sep_apply (bupd_uninit (ab 0 + 1472#64) (ed51Bytes edAcc) 160 (EdwardsDefs.length_ed51Bytes edAcc))
  ir_sep_apply (bupd_uninit (ab 0 + 1792#64) (projNiels51Bytes sel) 160 (EdwardsDefs.length_projNiels51Bytes sel))
  ir_steps
  rw [addFlags64_sub1_ne_iff idx (by omega)]
  cases idx with
  | zero =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    refine IRReaches.conseq ?_ (hcont_done rfl nextComp hnext)
    sep_cancel
  | succ idx' =>
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    rw [ofNat64_sub1 (idx' + 1) (by omega) (by omega)]
    refine IRReaches.conseq ?_ (hcont_loop (by omega) nextComp hnext)
    sep_cancel

private theorem ptsTo_completed51_1632 (base : BitVec 64) (c : Completed51Point) :
    (ptsTo (base + 1632#64) .full (fe51Bytes c.X) ∗
     ptsTo (base + 1672#64) .full (fe51Bytes c.Y) ∗
     ptsTo (base + 1712#64) .full (fe51Bytes c.Z) ∗
     ptsTo (base + 1752#64) .full (fe51Bytes c.T)) =
    ptsTo (base + 1632#64) .full (completed51Bytes c) := by
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_completed51_fields (base + 1632#64) .full c).symm

private theorem ptsTo_proj51_1792 (base : BitVec 64) (p : Proj51Point) :
    (ptsTo (base + 1792#64) .full (fe51Bytes p.X) ∗
     ptsTo (base + 1832#64) .full (fe51Bytes p.Y) ∗
     ptsTo (base + 1872#64) .full (fe51Bytes p.Z)) =
    ptsTo (base + 1792#64) .full (proj51Bytes p) := by
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_proj51_fields (base + 1792#64) .full p).symm

private theorem proj51Bytes_ptsTo16_1344 (base : BitVec 64) (p : Proj51Point) :
    (ptsTo (base + 1344#64) .full (Arm64.leBytes128 (p.X.l1 ++ p.X.l0)) ∗
     ptsTo (base + 1360#64) .full (Arm64.leBytes128 (p.X.l3 ++ p.X.l2)) ∗
     ptsTo (base + 1376#64) .full (Arm64.leBytes128 (p.Y.l0 ++ p.X.l4)) ∗
     ptsTo (base + 1392#64) .full (Arm64.leBytes128 (p.Y.l2 ++ p.Y.l1)) ∗
     ptsTo (base + 1408#64) .full (Arm64.leBytes128 (p.Y.l4 ++ p.Y.l3)) ∗
     ptsTo (base + 1424#64) .full (Arm64.leBytes128 (p.Z.l1 ++ p.Z.l0)) ∗
     ptsTo (base + 1440#64) .full (Arm64.leBytes128 (p.Z.l3 ++ p.Z.l2)) ∗
     ptsToU64 (base + 1456#64) .full p.Z.l4) =
    ptsTo (base + 1344#64) .full (proj51Bytes p) := by
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using (proj51Bytes_ptsTo16_eq (base + 1344#64) .full p).symm

private theorem proj51Bytes_ptsTo16_1792 (base : BitVec 64) (p : Proj51Point) :
    (ptsTo (base + 1792#64) .full (Arm64.leBytes128 (p.X.l1 ++ p.X.l0)) ∗
     ptsTo (base + 1808#64) .full (Arm64.leBytes128 (p.X.l3 ++ p.X.l2)) ∗
     ptsTo (base + 1824#64) .full (Arm64.leBytes128 (p.Y.l0 ++ p.X.l4)) ∗
     ptsTo (base + 1840#64) .full (Arm64.leBytes128 (p.Y.l2 ++ p.Y.l1)) ∗
     ptsTo (base + 1856#64) .full (Arm64.leBytes128 (p.Y.l4 ++ p.Y.l3)) ∗
     ptsTo (base + 1872#64) .full (Arm64.leBytes128 (p.Z.l1 ++ p.Z.l0)) ∗
     ptsTo (base + 1888#64) .full (Arm64.leBytes128 (p.Z.l3 ++ p.Z.l2)) ∗
     ptsToU64 (base + 1904#64) .full p.Z.l4) =
    ptsTo (base + 1792#64) .full (proj51Bytes p) := by
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using (proj51Bytes_ptsTo16_eq (base + 1792#64) .full p).symm

private theorem ptsToUninit_1792_join (base : BitVec 64) :
    (ptsToUninit (base + 1792#64) 120 ∗ ptsToUninit (base + 1912#64) 40) =
    ptsToUninit (base + 1792#64) 160 := by
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using (@ptsToUninit_add (base + 1792#64) 120 40 (by decide)).symm

private theorem ptsToUninit_1344_join (base : BitVec 64) :
    (ptsToUninit (base + 1344#64) 120 ∗ ptsToUninit (base + 1464#64) 8) =
    ptsToUninit (base + 1344#64) 128 := by
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using (@ptsToUninit_add (base + 1344#64) 120 8 (by decide)).symm

private theorem length_completed51Bytes (c : Completed51Point) : (completed51Bytes c).length = 160 := by
  simp [completed51Bytes]

private theorem length_proj51Bytes (p : Proj51Point) : (proj51Bytes p).length = 120 := by
  simp [proj51Bytes]

local macro "mulScalar_double_round" ab:ident hab:ident comp:ident hcomp:ident Q:term : tactic => `(tactic| (
  ir_alloca_split ($ab 0 + 1792#64) [40, 40, 40, 40]
  ir_sep_rw [← ptsTo_completed51_1632 ($ab 0) $comp]
  ir_steps
  ir_call (fe51MulSpec ($ab 0 + 1792#64) ($ab 0 + 1632#64) ($ab 0 + 1752#64) .full .full ($comp).X ($comp).T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, ($hcomp).1.1, ($hcomp).1.2.2.2,
    ab_slot_bnd $hab (off := 1792) (sz := 40), ab_slot_bnd $hab (off := 1632) (sz := 40), ab_slot_bnd $hab (off := 1752) (sz := 40)⟩
  ir_exists rx; ir_pure_left ⟨hrx_t, hrx_fp⟩
  ir_steps
  ir_call (fe51MulSpec ($ab 0 + 1832#64) ($ab 0 + 1672#64) ($ab 0 + 1712#64) .full .full ($comp).Y ($comp).Z)
  rotate_left 1; exact ⟨rfl, rfl, rfl, ($hcomp).1.2.1, ($hcomp).1.2.2.1,
    ab_slot_bnd $hab (off := 1832) (sz := 40), ab_slot_bnd $hab (off := 1672) (sz := 40), ab_slot_bnd $hab (off := 1712) (sz := 40)⟩
  ir_exists ry; ir_pure_left ⟨hry_t, hry_fp⟩
  ir_steps
  ir_call (fe51MulSpec ($ab 0 + 1872#64) ($ab 0 + 1712#64) ($ab 0 + 1752#64) .full .full ($comp).Z ($comp).T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, ($hcomp).1.2.2.1, ($hcomp).1.2.2.2,
    ab_slot_bnd $hab (off := 1872) (sz := 40), ab_slot_bnd $hab (off := 1712) (sz := 40), ab_slot_bnd $hab (off := 1752) (sz := 40)⟩
  ir_exists rz; ir_pure_left ⟨hrz_t, hrz_fp⟩
  let rproj : Proj51Point := ⟨rx, ry, rz⟩
  have hrproj_val : Proj51Valid rproj $Q :=
    completed51_as_proj51_valid $hcomp hrx_t hrx_fp hry_t hry_fp hrz_t hrz_fp
  ir_alloca_split ($ab 0 + 1344#64) [16, 16, 16, 16, 16, 16, 16, 8, 8]
  ir_sep_rw [ptsTo_proj51_1792 ($ab 0) rproj, ← proj51Bytes_ptsTo16_1792 ($ab 0) rproj, ptsTo_completed51_1632 ($ab 0) $comp]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_rw [proj51Bytes_ptsTo16_1344 ($ab 0) rproj, proj51Bytes_ptsTo16_1792 ($ab 0) rproj]
  ir_sep_apply (bupd_uninit ($ab 0 + 1632#64) (completed51Bytes $comp) 160 (length_completed51Bytes $comp))
  ir_sep_apply (bupd_uninit ($ab 0 + 1792#64) (proj51Bytes rproj) 120 (length_proj51Bytes rproj))
  ir_sep_rw [ptsToUninit_1792_join ($ab 0)]
  ir_call (projDoubleSpec ($ab 0 + 1632#64) ($ab 0 + 1344#64) .full rproj $Q)
  rotate_left 1; exact ⟨rfl, rfl, hrproj_val, ab_slot_bnd $hab (off := 1632) (sz := 160), ab_slot_bnd $hab (off := 1344) (sz := 120)⟩
  ir_exists $comp; ir_pure_left $hcomp
  ir_sep_apply (bupd_uninit ($ab 0 + 1344#64) (proj51Bytes rproj) 120 (length_proj51Bytes rproj))
  ir_sep_rw [ptsToUninit_1344_join ($ab 0)]
))

set_option maxRecDepth 16384 in
private theorem mulScalar_b1_step_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret ptPtr scalarPtr : BitVec 64)
    (dqPt dqScalar : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (idx : Nat) (comp : Completed51Point)
    (hab : (ab 0).toNat + 1952 ≤ Arm64.USER_VA_LIMIT)
    (hon : edOnCurve P = true) (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64) (hidx : idx < 63)
    (hd_bnd : -8 ≤ (ds.getD idx 0#8).toInt ∧ (ds.getD idx 0#8).toInt ≤ 8)
    (hcomp : Completed51Valid comp (edZSmul (radix16Eval (ds.drop (idx + 1))) P))
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hcont_loop : idx ≠ 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop idx)) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (idx - 1)), VDec.IR.Val.i64 sret]
        (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
         ptsTo (ab 0 + 1280#64) .full ds ∗
         ptsToUninit (ab 0 + 1344#64) 128 ∗
         ptsToUninit (ab 0 + 1472#64) 160 ∗
         ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp) ∗
         ptsToUninit (ab 0 + 1792#64) 160 ∗
         ptsToUninit sret 160 ∗
         ptsTo ptPtr dqPt (ed51Bytes pt) ∗
         ptsTo scalarPtr dqScalar sBytes) Qtail)
    (hcont_done : idx = 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop idx)) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 3
        [VDec.IR.Val.i64 sret]
        (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
         ptsTo (ab 0 + 1280#64) .full ds ∗
         ptsToUninit (ab 0 + 1344#64) 128 ∗
         ptsToUninit (ab 0 + 1472#64) 160 ∗
         ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp) ∗
         ptsToUninit (ab 0 + 1792#64) 160 ∗
         ptsToUninit sret 160 ∗
         ptsTo ptPtr dqPt (ed51Bytes pt) ∗
         ptsTo scalarPtr dqScalar sBytes) Qtail) :
    IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
      [VDec.IR.Val.i64 (BitVec.ofNat 64 idx), VDec.IR.Val.i64 sret]
      (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
       ptsTo (ab 0 + 1280#64) .full ds ∗
       ptsToUninit (ab 0 + 1344#64) 128 ∗
       ptsToUninit (ab 0 + 1472#64) 160 ∗
       ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp) ∗
       ptsToUninit (ab 0 + 1792#64) 160 ∗
       ptsToUninit sret 160 ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗
       ptsTo scalarPtr dqScalar sBytes) Qtail := by
  let z := radix16Eval (ds.drop (idx + 1))
  ir_enter
  mulScalar_double_round ab hab comp hcomp (edZSmul z P)
  have hcomp : Completed51Valid comp (edZSmul (2 * z) P) := by
    rwa [edZSmul_double z hon] at hcomp
  mulScalar_double_round ab hab comp hcomp (edZSmul (2 * z) P)
  have hcomp : Completed51Valid comp (edZSmul (4 * z) P) := by
    have h4 : edAdd (edZSmul (2 * z) P) (edZSmul (2 * z) P) = edZSmul (4 * z) P := by
      rw [edZSmul_double (2 * z) hon]; congr 1; omega
    rwa [h4] at hcomp
  mulScalar_double_round ab hab comp hcomp (edZSmul (4 * z) P)
  have hcomp : Completed51Valid comp (edZSmul (8 * z) P) := by
    have h8 : edAdd (edZSmul (4 * z) P) (edZSmul (4 * z) P) = edZSmul (8 * z) P := by
      rw [edZSmul_double (4 * z) hon]; congr 1; omega
    rwa [h8] at hcomp
  mulScalar_double_round ab hab comp hcomp (edZSmul (8 * z) P)
  ir_alloca_split (ab 0 + 1792#64) [40, 40, 40, 40]
  ir_sep_rw [ptsTo_completed51_fields (ab 0 + 1632#64) .full comp]
  simp only [BitVec.add_assoc]
  ir_steps
  ir_call (fe51MulSpec (ab 0 + 1792#64) (ab 0 + 1632#64) (ab 0 + 1752#64) .full .full comp.X comp.T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.1, hcomp.1.2.2.2,
    ab_slot_bnd hab (off := 1792) (sz := 40), ab_slot_bnd hab (off := 1632) (sz := 40), ab_slot_bnd hab (off := 1752) (sz := 40)⟩
  ir_exists ex; ir_pure_left ⟨hex_t, hex_fp⟩
  ir_steps
  ir_call (fe51MulSpec (ab 0 + 1832#64) (ab 0 + 1672#64) (ab 0 + 1712#64) .full .full comp.Y comp.Z)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.2.1, hcomp.1.2.2.1,
    ab_slot_bnd hab (off := 1832) (sz := 40), ab_slot_bnd hab (off := 1672) (sz := 40), ab_slot_bnd hab (off := 1712) (sz := 40)⟩
  ir_exists ey; ir_pure_left ⟨hey_t, hey_fp⟩
  ir_steps
  ir_call (fe51MulSpec (ab 0 + 1872#64) (ab 0 + 1712#64) (ab 0 + 1752#64) .full .full comp.Z comp.T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.2.2.1, hcomp.1.2.2.2,
    ab_slot_bnd hab (off := 1872) (sz := 40), ab_slot_bnd hab (off := 1712) (sz := 40), ab_slot_bnd hab (off := 1752) (sz := 40)⟩
  ir_exists ez; ir_pure_left ⟨hez_t, hez_fp⟩
  ir_steps
  ir_call (fe51MulSpec (ab 0 + 1912#64) (ab 0 + 1632#64) (ab 0 + 1672#64) .full .full comp.X comp.Y)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hcomp.1.1, hcomp.1.2.1,
    ab_slot_bnd hab (off := 1912) (sz := 40), ab_slot_bnd hab (off := 1632) (sz := 40), ab_slot_bnd hab (off := 1672) (sz := 40)⟩
  ir_exists et; ir_pure_left ⟨het_t, het_fp⟩
  ir_steps
  let edAcc : Ed51Point := ⟨ex, ey, ez, et⟩
  have hed_val : Ed51Valid edAcc (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)) :=
    completed51_as_ed51_valid hcomp hex_t hex_fp hey_t hey_fp hez_t hez_fp het_t het_fp
  have hed_1792 :
      (ptsTo (ab 0 + 1792#64) .full (fe51Bytes ex) ∗
       ptsTo (ab 0 + 1832#64) .full (fe51Bytes ey) ∗
       ptsTo (ab 0 + 1872#64) .full (fe51Bytes ez) ∗
       ptsTo (ab 0 + 1912#64) .full (fe51Bytes et)) =
      ptsTo (ab 0 + 1792#64) .full (ed51Bytes edAcc) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_ed51_fields (ab 0 + 1792#64) .full edAcc).symm
  have hcomp_fold :
      (ptsTo (ab 0 + 1632#64) .full (fe51Bytes comp.X) ∗
       ptsTo (ab 0 + 1672#64) .full (fe51Bytes comp.Y) ∗
       ptsTo (ab 0 + 1712#64) .full (fe51Bytes comp.Z) ∗
       ptsTo (ab 0 + 1752#64) .full (fe51Bytes comp.T)) =
      ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_completed51_fields (ab 0 + 1632#64) .full comp).symm
  ir_sep_rw [hed_1792, hcomp_fold]
  ir_sep_apply (bupd_uninit (ab 0 + 1632#64) (completed51Bytes comp) 160 (by simp [completed51Bytes]))
  have hstep := radix16Eval_drop_step ds idx (by omega)
  refine IRReaches.conseq ?_
    (mulScalar_b2_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns idx edAcc z
      hab hon hns hds_len hidx hd_bnd hed_val Qpost Qtail
      (fun hne nextComp hnext => hcont_loop hne nextComp (by rwa [← hstep] at hnext))
      (fun heq nextComp hnext => hcont_done heq nextComp (by rwa [← hstep] at hnext)))
  sep_cancel

private theorem mulScalar_b1_loop_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret ptPtr scalarPtr : BitVec 64)
    (dqPt dqScalar : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (hab : (ab 0).toNat + 1952 ≤ Arm64.USER_VA_LIMIT)
    (hout_bnd : sret.toNat + 160 ≤ 2 ^ 64)
    (hon : edOnCurve P = true) (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ i, i < 64 → -8 ≤ (ds.getD i 0#8).toInt ∧ (ds.getD i 0#8).toInt ≤ 8)
    (Qpost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (idx : Nat) (comp : Completed51Point),
      idx < 63 →
      Completed51Valid comp (edZSmul (radix16Eval (ds.drop (idx + 1))) P) →
      (Qpost [] =
        ((AtomSep.sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edZSmul (radix16Eval ds) P)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
          ptsTo ptPtr dqPt (ed51Bytes pt) ∗
          ptsTo scalarPtr dqScalar sBytes) ∗
        ptsToUninit (ab 0) 1952 ∗ emp) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
        [VDec.IR.Val.i64 (BitVec.ofNat 64 idx), VDec.IR.Val.i64 sret]
        (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
         ptsTo (ab 0 + 1280#64) .full ds ∗
         ptsToUninit (ab 0 + 1344#64) 128 ∗
         ptsToUninit (ab 0 + 1472#64) 160 ∗
         ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp) ∗
         ptsToUninit (ab 0 + 1792#64) 160 ∗
         ptsToUninit sret 160 ∗
         ptsTo ptPtr dqPt (ed51Bytes pt) ∗
         ptsTo scalarPtr dqScalar sBytes) Qtail := by
  intro idx
  induction idx with
  | zero =>
    intro comp hidx hcomp hQ
    exact mulScalar_b1_step_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns 0 comp
      hab hon hns hds_len hidx (hds_bnds 0 (by omega)) hcomp Qpost Qtail
      (fun hne => absurd rfl hne)
      (fun _ nextComp hnext => mulScalar_b3_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns
        nextComp (edZSmul (radix16Eval ds) P) hab hout_bnd hns hds_len (by simpa using hnext) Qpost Qtail hQ)
  | succ idx' ih =>
    intro comp hidx hcomp hQ
    exact mulScalar_b1_step_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns (idx' + 1) comp
      hab hon hns hds_len hidx (hds_bnds (idx' + 1) (by omega)) hcomp Qpost Qtail
      (fun _ nextComp hnext => ih nextComp (by omega) hnext hQ)
      (fun heq => by omega)

/-- `AbiCallOk` contract for `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
theorem edwards_mul_scalar_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hven : ∀ off ∈ mulScalarCallOffsets,
      pl.veneerAt rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by
      decide)
    (hproj_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx (projLookupFromSpec dst src dIn p Q))
    (hproj_sel : ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx
      (edwardsMulScalarSpec outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes) := by
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hro_one)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : CalleeAbiEnv onExit mulScalarAtom pl ctx 2480
      edwardsMulScalarMachCFG.symSigs (mulScalarCallees pl) edwardsMulScalarMachCFG.sretSyms :=
    calleeAbiEnv_ofList fun i _ h => by
      match i with
      | 0 =>
        cases h; exact calleeEntryOk_abi_sret rfl
          (fun r hr hk _ => hven r.offset (mulScalar_relocs_mem r hr hk))
          (by rintro _ ⟨dst, src, dIn, p, Q, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [projDoubleSpec]; decide, hdouble dst src dIn p Q⟩)
      | 1 =>
        cases h; exact calleeEntryOk_abi_sret rfl
          (fun r hr hk _ => hven r.offset (mulScalar_relocs_mem r hr hk))
          (by rintro _ ⟨dst, pA, pB, dA, dB, a, b, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [fe51MulSpec]; decide, hmul dst pA pB dA dB a b⟩)
      | 2 =>
        cases h; exact calleeEntryOk_abi_sret rfl
          (fun r hr hk _ => hven r.offset (mulScalar_relocs_mem r hr hk))
          (by rintro _ ⟨dst, src, dIn, p, Q, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [projLookupFromSpec]; decide, hproj_from dst src dIn p Q⟩)
      | 3 =>
        cases h; exact calleeEntryOk_abi_sret rfl
          (fun r hr hk _ => hven r.offset (mulScalar_relocs_mem r hr hk))
          (by rintro _ ⟨dst, sPtr, oPtr, dS, dO, p, n, Q, R, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj dst sPtr oPtr dS dO p n Q R⟩)
      | 4 =>
        cases h; exact calleeEntryOk_abi_atom rfl
          (fun r hr hk _ => hven r.offset (mulScalar_relocs_mem r hr hk))
          (by rintro _ ⟨dst, tPtr, dTab, tab, Q, d, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [projLookupSelectSpec]; decide, hproj_sel dst tPtr dTab tab Q d⟩)
      | 5 =>
        cases h; exact calleeEntryOk_abi_atom rfl
          (fun r hr hk _ => hven r.offset (mulScalar_relocs_mem r hr hk))
          (by rintro _ ⟨dst, src, dIn, bs, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [scalarAsRadix16Spec]; decide,
                AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl dst src dIn bs)⟩)
      | 6 =>
        cases h; exact calleeEntryOk_data
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack
    mulScalarAtom edwardsMulScalarMachCFG edwardsMulScalarHints edwardsMulScalarIR (mulScalarCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
      (edwardsMulScalarSpec outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes))
    2 0 2480 hcode edwardsMulScalar_decompiled edwardsMulScalar_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, edwardsMulScalarSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret2; intro ab sret a0 a1
  have halloc : allocasUninit ab edwardsMulScalarIR.allocas 0 = ptsToUninit (ab 0) 1952 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, edwardsMulScalarSpec]; rw [halloc]
  ir_sep_apply (roDataAtomLoaded_ptsTo_bounds (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom) (pl := pl) rfl (by decide))
  ir_pure_left ⟨_hro_al, _hro_bnd⟩
  ir_pure_left ⟨rfl, rfl, rfl, hpt_val, hs_len, hs_lt, hout_bnd, hpt_bnd, hscalar_bnd⟩
  have hon : edOnCurve P = true := hpt_val.2.1
  refine IRReaches.conseq
    (P' := ptsToUninit (ab 0) 1952 ∗
           ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes ∗
           ptsToUninit sret 160 ∗
           ptsTo a0 dqPt (ed51Bytes pt) ∗
           ptsTo a1 dqScalar sBytes)
    (by sep_cancel)
    (IRReaches.ptsToUninit_va_bound (len := 1952) (by decide) fun hab => ?_)
  ir_alloca_split (ab 0) [8, 1272, 64, 128, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 160, 160]
  ir_enter; ir_steps
  ir_sep_apply (bupd_uninit (ab 0) (Arm64.leBytes64 0#64) 8 (by simp [Arm64.leBytes64]))
  have h0_1280 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1272) = ptsToUninit (ab 0) 1280 :=
    (@ptsToUninit_add (ab 0) 8 1272 (by decide)).symm
  ir_sep_rw [h0_1280]
  ir_call (projLookupFromSpec (ab 0) a0 dqPt pt P)
  rotate_left 1; exact ⟨rfl, rfl, hpt_val, by simpa using ab_slot_bnd hab (off := 0) (sz := 1280), hpt_bnd⟩
  ir_exists ns; ir_pure_left hns
  ir_steps
  ir_call (scalarAsRadix16Spec (ab 0 + 1280#64) a1 dqScalar sBytes)
  rotate_left 1; exact ⟨rfl, rfl, hs_len, ab_slot_bnd hab (off := 1280) (sz := 64), hscalar_bnd⟩
  have hb31 := byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt
  obtain ⟨hds_len, hds_bnds, hds_eval⟩ := scalarAsRadix16_props hs_len hb31
  let ds := scalarAsRadix16 sBytes
  have hds_bnd : (ab 0 + 1280#64).toNat + ds.length ≤ 2 ^ 64 := by
    rw [hds_len]; exact ab_slot_bnd hab (off := 1280) (sz := 64)
  have hds63 := ptsTo_bytes_split_at (ab 0 + 1280#64) .full ds 63 (by rw [hds_len]; omega) hds_bnd
  have hro_id : pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id = (mulScalarCallees pl).symAddr 6 := by
    simp [mulScalarCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsMulScalarMachCFG,
      AtomSep.ObjLink.LinkPlacement.targetBase]; rfl
  rw [lanon_0Atom_bytes_eq, hro_id]
  ir_sep_rw [fe51Bytes_ptsTo16_eq ((mulScalarCallees pl).symAddr 6) .discarded fe51One,
             hds63]
  simp only [BitVec.add_assoc]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have h1472_zero :
      (ptsTo (ab 0 + 1472#64) .full (Arm64.leBytes128 0#128) ∗
       ptsTo (ab 0 + 1488#64) .full (Arm64.leBytes128 0#128) ∗
       ptsToU64 (ab 0 + 1504#64) .full 0#64 ∗
       ptsTo (ab 0 + 1512#64) .full (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
       ptsTo (ab 0 + 1528#64) .full (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
       ptsToU64 (ab 0 + 1544#64) .full 0#64 ∗
       ptsTo (ab 0 + 1552#64) .full (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
       ptsTo (ab 0 + 1568#64) .full (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
       ptsToU64 (ab 0 + 1584#64) .full 0#64 ∗
       ptsTo (ab 0 + 1592#64) .full (Arm64.leBytes128 0#128) ∗
       ptsTo (ab 0 + 1608#64) .full (Arm64.leBytes128 0#128) ∗
       ptsToU64 (ab 0 + 1624#64) .full 0#64) =
      ptsTo (ab 0 + 1472#64) .full (ed51Bytes fe51EdZero) := by
    rw [ptsTo_ed51_fields (ab 0 + 1472#64) .full fe51EdZero]
    dsimp only [fe51EdZero]
    rw [fe51Bytes_ptsTo16_eq (ab 0 + 1472#64) .full fe51Zero,
        fe51Bytes_ptsTo16_eq (ab 0 + 1472#64 + 40#64) .full fe51One,
        fe51Bytes_ptsTo16_eq (ab 0 + 1472#64 + 80#64) .full fe51One,
        fe51Bytes_ptsTo16_eq (ab 0 + 1472#64 + 120#64) .full fe51Zero]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, fe51Zero, fe51One, AtomSep.sepConj_assoc]
    rfl
  have hds63_join :
      (ptsTo (ab 0 + 1280#64) .full (ds.take 63) ∗
       ptsTo (ab 0 + 1343#64) .full [ds.getD 63 0#8] ∗
       ptsTo (ab 0 + 1344#64) .full (ds.drop 64)) =
      ptsTo (ab 0 + 1280#64) .full ds := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using hds63.symm
  ir_sep_rw [h1472_zero, hds63_join]
  have hd63_bnd := hds_bnds 63 (by decide)
  ir_call (projLookupSelectSpec (ab 0 + 1792#64) (ab 0) .full ns P (ds.getD 63 0#8))
  rotate_left 1; exact ⟨rfl, rfl, trunc8_zext32_zext8 _, hd63_bnd.1, hd63_bnd.2, hon, hns,
    ab_slot_bnd hab (off := 1792) (sz := 160), by simpa using ab_slot_bnd hab (off := 0) (sz := 1280)⟩
  ir_exists sel63; ir_pure_left hsel63
  ir_steps
  refine wpOps_edAddProjNiels (ab 0 + 1632#64) (ab 0 + 1472#64) (ab 0 + 1792#64) .full .full
    fe51EdZero sel63 edZero (edSignedSmul (ds.getD 63 0#8).toInt P)
    rfl fe51EdZero_valid hsel63
    (ab_slot_bnd hab (off := 1632) (sz := 160)) (ab_slot_bnd hab (off := 1472) (sz := 160))
    (ab_slot_bnd hab (off := 1792) (sz := 160)) (by sep_cancel; exact Entails.rfl) ?_
  ir_exists comp63; ir_pure_left hcomp63_raw
  have hcomp63 : Completed51Valid comp63 (edZSmul (radix16Eval (ds.drop 63)) P) := by
    rwa [edZSmul_init_63 ds P hds_len hd63_bnd hon] at hcomp63_raw
  ir_sep_apply (bupd_uninit (ab 0 + 1472#64) (ed51Bytes fe51EdZero) 160 (EdwardsDefs.length_ed51Bytes fe51EdZero))
  ir_sep_apply (bupd_uninit (ab 0 + 1792#64) (projNiels51Bytes sel63) 160 (EdwardsDefs.length_projNiels51Bytes sel63))
  ir_steps
  have hsmul_eq : edZSmul (radix16Eval ds) P = edSmul (leBytesToNat sBytes) P := by
    rw [hds_eval, edZSmul_eq_edSmul (by omega) hon]
  have hQ :
      ((AtomSep.sepExists fun out : Ed51Point =>
          ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) P)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
        ptsTo a0 dqPt (ed51Bytes pt) ∗
        ptsTo a1 dqScalar sBytes) ∗
      ptsToUninit (ab 0) 1952 ∗ emp =
      ((AtomSep.sepExists fun out : Ed51Point =>
          ⌜Ed51Valid out (edZSmul (radix16Eval ds) P)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
        ptsTo a0 dqPt (ed51Bytes pt) ∗
        ptsTo a1 dqScalar sBytes) ∗
      ptsToUninit (ab 0) 1952 ∗ emp := by
    rw [hsmul_eq]
  refine IRReaches.conseq ?_
    (mulScalar_b1_loop_ok ab sret a0 a1 dqPt dqScalar pt P sBytes ds ns
      hab hout_bnd hon hns hds_len hds_bnds _ _ 62 comp63 (by decide) hcomp63 hQ)
  sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar
