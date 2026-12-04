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
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulProjCall
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Shared Invariant & Inner-Loop Continuation for `EdwardsPoint * Scalar` (`EdwardsMulScalarLoop`)

Proves the epilogue (`+0x314..+0x368`) and second half of the Horner radix-16 loop body
(`+0x1fc..+0x310`) of `<&EdwardsPoint as Mul<&Scalar>>::mul` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalarLoop

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU128 sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edZero edAdd edSmul edOnCurve leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 fe51Bytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projLookupSelectSpec
  edSignedSmul projNielsTableBytes ProjNielsTable8
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (radix16Eval)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edSignedSmul_eq_edZSmul edZSmul_add edZSmul_double
  completed51_as_proj51_valid completed51_as_ed51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  proj51Bytes_ptsToSimd_eq ed51Bytes_ptsToSimd_eq
  ptsTo_bytes_split_at reaches_forget_head
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulProjCall (
  pull_proj_call_atoms step_edAddProjNiels sp_sub2016_align16
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edAdd_comm edAdd_edZero
)
open LibsignalBinary.Generated.Crypto (
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7AtomId
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
)

/-- Call-site byte offsets in `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
@[expose] def mulScalarCallOffsets : List Nat :=
  [0x2c, 0x3c, 0x90, 0xa4, 0xb8, 0xc8, 0xd8, 0x118, 0x128, 0x138, 0x148, 0x188,
   0x198, 0x1a8, 0x1b8, 0x1f8, 0x208, 0x218, 0x228, 0x268, 0x278, 0x288, 0x298, 0x2a8,
   0x2f4, 0x304, 0x320, 0x330, 0x340, 0x350]

/-- Low 64-bit preservation of AAPCS64 callee-saved SIMD registers `d8..d15` plus unspilled `x24..x27`. -/
@[expose] def SimdCalleeSaved (a b : MachineRegs) : Prop :=
  b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧ b.x27 = a.x27 ∧
  b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
  b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
  b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
  b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
  b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
  b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
  b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
  b.simd.v15.truncate 64 = a.simd.v15.truncate 64

theorem csp_simd_iff (a b : MachineRegs) :
    CalleeSavedPreserved a b ↔
      (b.x19 = a.x19 ∧ b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧
       b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧
       b.x27 = a.x27 ∧ b.x28 = a.x28 ∧ b.x29 = a.x29 ∧ b.sp = a.sp ∧
       b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
       b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
       b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
       b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
       b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
       b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
       b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
       b.simd.v15.truncate 64 = a.simd.v15.truncate 64) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rbExp →
      Reaches onExit pc (C ∗ regsOwn rbMid ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rbExp ∗ R) post :=
  h rbExp rfl

theorem stack2016_slot_bound {sp : BitVec 64} (off sz : Nat)
    (hsp : 2016 ≤ sp.toNat) (hfit : off + sz ≤ 2016) :
    (sp - 2016#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hsub : (sp - 2016#64).toNat = sp.toNat - 2016 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2016 ≤ sp.toNat; omega)
  have := sp.isLt
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat]
  have hm1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [hm1, Nat.mod_eq_of_lt (by omega)]; omega

theorem sp2016_x29_sub160 (sp : BitVec 64) :
    (sp - 64#64) - 160#64 = (sp - 2016#64) + 1792#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem sp_sub64_sub1952 (sp : BitVec 64) :
    (sp - 64#64) - 1952#64 = sp - 2016#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

theorem ptsToUninit_160_split40 (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 40 ∗ ptsToUninit (ptr + 40#64) 40 ∗
       ptsToUninit (ptr + 80#64) 40 ∗ ptsToUninit (ptr + 120#64) 40) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 120) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 40) (n := 40) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem ptsToUninit_120_split40 (ptr : BitVec 64) :
    ptsToUninit ptr 120 =
      (ptsToUninit ptr 40 ∗ ptsToUninit (ptr + 40#64) 40 ∗ ptsToUninit (ptr + 80#64) 40) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 40) (n := 40) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem ptsToUninit_160_split16 (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗
       ptsToUninit (ptr + 32#64) 16 ∗ ptsToUninit (ptr + 48#64) 16 ∗
       ptsToUninit (ptr + 64#64) 16 ∗ ptsToUninit (ptr + 80#64) 16 ∗
       ptsToUninit (ptr + 96#64) 16 ∗ ptsToUninit (ptr + 112#64) 16 ∗
       ptsToUninit (ptr + 128#64) 16 ∗ ptsToUninit (ptr + 144#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 144) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 128) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 112) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 96) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 64) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 48) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 32) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem ptsToUninit_120_split16 (ptr : BitVec 64) :
    ptsToUninit ptr 120 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗
       ptsToUninit (ptr + 32#64) 16 ∗ ptsToUninit (ptr + 48#64) 16 ∗
       ptsToUninit (ptr + 64#64) 16 ∗ ptsToUninit (ptr + 80#64) 16 ∗
       ptsToUninit (ptr + 96#64) 16 ∗ ptsToUninit (ptr + 112#64) 8) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 112) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 96) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 64) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 48) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 32) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem proj51Bytes_ptsToSimd_1344 (b : BitVec 64) (dq : Dfrac) (p : Proj51Point) :
    (ptsToU128 (b + 1344#64) dq (p.X.l1 ++ p.X.l0) ∗
     ptsToU128 (b + 1360#64) dq (p.X.l3 ++ p.X.l2) ∗
     ptsToU128 (b + 1376#64) dq (p.Y.l0 ++ p.X.l4) ∗
     ptsToU128 (b + 1392#64) dq (p.Y.l2 ++ p.Y.l1) ∗
     ptsToU128 (b + 1408#64) dq (p.Y.l4 ++ p.Y.l3) ∗
     ptsToU128 (b + 1424#64) dq (p.Z.l1 ++ p.Z.l0) ∗
     ptsToU128 (b + 1440#64) dq (p.Z.l3 ++ p.Z.l2) ∗
     Carbon.ptsToU64 (b + 1456#64) dq p.Z.l4) =
    ptsTo (b + 1344#64) dq (proj51Bytes p) := by
  rw [proj51Bytes_ptsToSimd_eq (b + 1344#64) dq p]
  simp only [BitVec.add_assoc]
  rfl

theorem ed51Bytes_ptsToSimd_1472 (b : BitVec 64) (dq : Dfrac) (p : Ed51Point) :
    (ptsToU128 (b + 1472#64) dq (p.X.l1 ++ p.X.l0) ∗
     ptsToU128 (b + 1488#64) dq (p.X.l3 ++ p.X.l2) ∗
     ptsToU128 (b + 1504#64) dq (p.Y.l0 ++ p.X.l4) ∗
     ptsToU128 (b + 1520#64) dq (p.Y.l2 ++ p.Y.l1) ∗
     ptsToU128 (b + 1536#64) dq (p.Y.l4 ++ p.Y.l3) ∗
     ptsToU128 (b + 1552#64) dq (p.Z.l1 ++ p.Z.l0) ∗
     ptsToU128 (b + 1568#64) dq (p.Z.l3 ++ p.Z.l2) ∗
     ptsToU128 (b + 1584#64) dq (p.T.l0 ++ p.Z.l4) ∗
     ptsToU128 (b + 1600#64) dq (p.T.l2 ++ p.T.l1) ∗
     ptsToU128 (b + 1616#64) dq (p.T.l4 ++ p.T.l3)) =
    ptsTo (b + 1472#64) dq (ed51Bytes p) := by
  rw [ed51Bytes_ptsToSimd_eq (b + 1472#64) dq p]
  simp only [BitVec.add_assoc]
  rfl

private theorem ptsToUninit_2016_frame (b : BitVec 64) :
    ptsToUninit b 2016 =
      (ptsToUninit b 1280 ∗ ptsToUninit (b + 1280#64) 64 ∗
       ptsToUninit (b + 1344#64) 120 ∗ ptsToUninit (b + 1464#64) 8 ∗
       ptsToUninit (b + 1472#64) 160 ∗
       ptsToUninit (b + 1632#64) 40 ∗ ptsToUninit (b + 1672#64) 40 ∗
       ptsToUninit (b + 1712#64) 40 ∗ ptsToUninit (b + 1752#64) 40 ∗
       ptsToUninit (b + 1792#64) 160 ∗
       ptsToUninit (b + 1952#64) 16 ∗ ptsToUninit (b + 1968#64) 16 ∗
       ptsToUninit (b + 1984#64) 16 ∗ ptsToUninit (b + 2000#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := b) (m := 2000) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1984) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1968) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1952) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1792) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1752) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1712) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1672) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1632) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1472) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1464) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1344) (n := 120) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1280) (n := 64) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem length_projNielsTableBytes_of_table8 {ns : List ProjNiels51} {P : EdPoint}
    (h : ProjNielsTable8 ns P) : (projNielsTableBytes ns).length = 1280 := by
  unfold projNielsTableBytes
  rw [EdwardsMulMath.length_flatMap_const _ _ 160 (fun _ _ => EdwardsDefs.length_projNiels51Bytes _), h.1]

theorem radix16Eval_drop_step (ds : List (BitVec 8)) (idx : Nat) (h : idx < ds.length) :
    radix16Eval (ds.drop idx) = (ds.getD idx 0#8).toInt + 16 * radix16Eval (ds.drop (idx + 1)) := by
  have hcons : ds.drop idx = ds[idx] :: ds.drop (idx + 1) := List.drop_eq_getElem_cons h
  have hgd : ds.getD idx 0#8 = ds[idx] := by simp [List.getD, List.getElem?_eq_getElem h]
  rw [hcons, hgd]; rfl

theorem radix16Eval_drop_63 (ds : List (BitVec 8)) (hlen : ds.length = 64) :
    radix16Eval (ds.drop 63) = (ds.getD 63 0#8).toInt := by
  rw [radix16Eval_drop_step ds 63 (by omega), List.drop_of_length_le (by omega)]
  simp [radix16Eval]

theorem edZSmul_init_63 (ds : List (BitVec 8)) (P : EdPoint)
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

theorem reaches_forget3_after3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {a1 a2 a3 : BitVec 64} {bs1 bs2 bs3 : List (BitVec 8)} {n1 n2 n3 : Nat}
    {post : BitVec 64 → SepProp}
    (h1 : bs1.length = n1) (h2 : bs2.length = n2) (h3 : bs3.length = n3)
    (h : Reaches onExit pc
      (A ∗ B ∗ C ∗ ptsToUninit a1 n1 ∗ ptsToUninit a2 n2 ∗ ptsToUninit a3 n3 ∗ R) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ ptsTo a3 .full bs3 ∗ R) post := by
  have hp1 : (A ∗ B ∗ C ∗ ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ ptsTo a3 .full bs3 ∗ R) ⊢
      (ptsTo a1 .full bs1 ∗ (ptsTo a2 .full bs2 ∗ ptsTo a3 .full bs3 ∗ A ∗ B ∗ C ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hp1 (reaches_forget_head h1 ?_)
  have hp2 : (ptsToUninit a1 n1 ∗ (ptsTo a2 .full bs2 ∗ ptsTo a3 .full bs3 ∗ A ∗ B ∗ C ∗ R)) ⊢
      (ptsTo a2 .full bs2 ∗ (ptsTo a3 .full bs3 ∗ ptsToUninit a1 n1 ∗ A ∗ B ∗ C ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hp2 (reaches_forget_head h2 ?_)
  have hp3 : (ptsToUninit a2 n2 ∗ (ptsTo a3 .full bs3 ∗ ptsToUninit a1 n1 ∗ A ∗ B ∗ C ∗ R)) ⊢
      (ptsTo a3 .full bs3 ∗ (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2 ∗ A ∗ B ∗ C ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hp3 (reaches_forget_head h3 ?_)
  exact Reaches.mono_pre (by sep_perm) h

/-- Loop spatial invariant for `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
@[expose] def mulScalarInv (ctx : SepProp)
    (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (comp : Completed51Point) (rbOrig rb : MachineRegs) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 2016#64) 2480 ∗
  ptsToUninit (rbOrig.sp - 2016#64 + 1344#64) 120 ∗
  ptsToUninit (rbOrig.sp - 2016#64 + 1472#64) 160 ∗
  ptsToUninit (rbOrig.sp - 2016#64 + 1792#64) 160 ∗
  ptsTo (rbOrig.sp - 2016#64) .full (projNielsTableBytes ns) ∗
  ptsTo (rbOrig.sp - 2016#64 + 1280#64) .full ds ∗
  ptsToUninit (rbOrig.sp - 2016#64 + 1464#64) 8 ∗
  ptsTo (rbOrig.sp - 2016#64 + 1632#64) .full (completed51Bytes comp) ∗
  ptsTo (rbOrig.sp - 2016#64 + 1952#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
  ptsTo (rbOrig.sp - 2016#64 + 1968#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x23) ∗
  ptsTo (rbOrig.sp - 2016#64 + 1984#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
  ptsTo (rbOrig.sp - 2016#64 + 2000#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
  ptsToUninit outPtr 160 ∗
  ptsTo ptPtr dqPt (ed51Bytes pt) ∗
  ptsTo scalarPtr dqScalar sBytes

/-- Function postcondition for `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
@[expose] def mulScalarPost (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8))
    (rbOrig : MachineRegs) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rbOrig.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rbOrig.sp 4496 ∗
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) P)⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo ptPtr dqPt (ed51Bytes pt) ∗
    ptsTo scalarPtr dqScalar sBytes

set_option maxHeartbeats 400000 in
theorem mul_scalar_from_314_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (comp : Completed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hmul : ∀ off ∈ mulScalarCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64)
    (hcomp : Completed51Valid comp (edSmul (leBytesToNat sBytes) P))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 2016 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx21 : rb.x21 = rbOrig.sp - 2016#64 + 1632#64)
    (hsp : rb.sp = rbOrig.sp - 2016#64)
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x314#64)
      (mulScalarInv ctx outPtr ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns comp rbOrig rb)
      (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig) := by
  unfold mulScalarInv mulScalarPost
  have hrb : rb = { rb with
      x19 := outPtr, x21 := rbOrig.sp - 2016#64 + 1632#64, sp := rbOrig.sp - 2016#64 } := by
    cases rb; dsimp only at hx19 hx21 hsp; subst hx19 hx21 hsp; rfl
  rw [hrb]; clear hrb
  have hcode' := hcode
  rw [ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full comp,
      ptsToUninit_160_split40 outPtr]
  simp only [BitVec.add_assoc]
  have ⟨⟨hwX, hwY, hwZ, hwT⟩, _⟩ := hcomp
  sym_block
  sym_call (hmul 0x320 (by decide) outPtr (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full comp.X comp.T)
  sym_open_inv as ⟨X', hX't, hX'fp⟩
  sym_block
  sym_call (hmul 0x330 (by decide) (outPtr + 40#64) (rbOrig.sp - 2016#64 + 1672#64) (rbOrig.sp - 2016#64 + 1712#64) .full .full comp.Y comp.Z)
  sym_open_inv as ⟨Y', hY't, hY'fp⟩
  sym_block
  sym_call (hmul 0x340 (by decide) (outPtr + 80#64) (rbOrig.sp - 2016#64 + 1712#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full comp.Z comp.T)
  sym_open_inv as ⟨Z', hZ't, hZ'fp⟩
  sym_block
  sym_call (hmul 0x350 (by decide) (outPtr + 120#64) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1672#64) .full .full comp.X comp.Y)
  sym_open_inv as ⟨T', hT't, hT'fp⟩
  let outPt : Ed51Point := ⟨X', Y', Z', T'⟩
  have hout_valid : Ed51Valid outPt (edSmul (leBytesToNat sBytes) P) :=
    completed51_as_ed51_valid hcomp hX't hX'fp hY't hY'fp hZ't hZ'fp hT't hT'fp
  sym_block
  apply reaches_bind_regs; intro rbExit hrbExit
  have hsimd_exit : SimdCalleeSaved rbOrig rbExit := by
    rw [hrbExit]; clear hrbExit
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  obtain ⟨hx24, hx25, hx26, hx27, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd_exit
  have hout_join := (ptsTo_ed51_fields outPtr .full outPt).symm
  sep_rw [hout_join]
  have hns_len := length_projNielsTableBytes_of_table8 hns
  refine Reaches.bupd_left
    (Q := StackBelow (rbOrig.sp - 2016#64) 2480 ∗
          ptsToUninit (rbOrig.sp - 2016#64) 2016 ∗
          ctx ∗ regsOwn rbExit ∗
          ptsTo outPtr .full (ed51Bytes outPt) ∗
          ptsTo ptPtr dqPt (ed51Bytes pt) ∗
          ptsTo scalarPtr dqScalar sBytes)
    (by
      rw [ptsToUninit_2016_frame (rbOrig.sp - 2016#64)]
      sep_frame <;> simp [hns_len, hds_len, Field51Base.length_fe51Bytes, Arm64.leBytes64])
    (Carbon.Reaches.free_stack_frame_uninit_eq hsp_bnd (by rfl : 2480 + 2016 = 4496) ?_)
  rw [hrbExit] at hx24 hx25 hx26 hx27 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 ⊢
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rbOrig.x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rbOrig.sp 4496 ∗
        ptsTo outPtr .full (ed51Bytes outPt) ∗
        ptsTo ptPtr dqPt (ed51Bytes pt) ∗
        ptsTo scalarPtr dqScalar sBytes)
    ?hpost ?hreach
  case hreach =>
    sym_ret
  case hpost =>
    intro pc'
    refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_))
    refine Carbon.sepConj_mono_left _ ?_
    exact Carbon.Entails.trans
      (Carbon.pure_sepConj_intro_left hout_valid Carbon.Entails.rfl)
      (Carbon.sepExists_intro
        (fun y => ⌜Ed51Valid y (edSmul (leBytesToNat sBytes) P)⌝ ∗ ptsTo outPtr .full (ed51Bytes y)) outPt)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
private theorem mul_scalar_from_26c_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (idx : Nat) (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (p4 : Proj51Point) (c4 : Completed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hmul : ∀ off ∈ mulScalarCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsel : ∀ off ∈ mulScalarCallOffsets, ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7AtomId 0))
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ off ∈ mulScalarCallOffsets, ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3add" false))
        ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hidx : idx < 63)
    (hon : edOnCurve P = true)
    (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hc4 : Completed51Valid c4
      (edAdd (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P)
             (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P)))
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 2016 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = rbOrig.sp - 2016#64 + 1280#64)
    (hx21 : rb.x21 = rbOrig.sp - 2016#64 + 1632#64)
    (hx22 : rb.x22 = rbOrig.sp - 2016#64 + 1792#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hx29 : rb.x29 = rbOrig.sp - 64#64)
    (hsp : rb.sp = rbOrig.sp - 2016#64)
    (hsimd : SimdCalleeSaved rbOrig rb)
    (hdone : idx = 0 → ∀ nextComp rbNext,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop 0)) P) →
      rbNext.x19 = outPtr →
      rbNext.x21 = rbOrig.sp - 2016#64 + 1632#64 →
      rbNext.sp = rbOrig.sp - 2016#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x314#64)
        (mulScalarInv ctx outPtr ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns nextComp rbOrig rbNext)
        (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig))
    (hcont : idx > 0 → ∀ nextComp rbNext,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop idx)) P) →
      rbNext.x19 = outPtr →
      rbNext.x20 = rbOrig.sp - 2016#64 + 1280#64 →
      rbNext.x21 = rbOrig.sp - 2016#64 + 1632#64 →
      rbNext.x22 = rbOrig.sp - 2016#64 + 1792#64 →
      rbNext.x23 = BitVec.ofNat 64 (idx - 1) →
      rbNext.x29 = rbOrig.sp - 64#64 →
      rbNext.sp = rbOrig.sp - 2016#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x0ac#64)
        (mulScalarInv ctx outPtr ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns nextComp rbOrig rbNext)
        (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig)) :
    Reaches onExit
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x26c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 2016#64) 2480 ∗
       ptsTo (rbOrig.sp - 2016#64 + 1344#64) .full (proj51Bytes p4) ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1472#64) 160 ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1792#64) 120 ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1912#64) 40 ∗
       ptsTo (rbOrig.sp - 2016#64) .full (projNielsTableBytes ns) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1280#64) .full ds ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1464#64) 8 ∗
       ptsTo (rbOrig.sp - 2016#64 + 1632#64) .full (completed51Bytes c4) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1952#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1968#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x23) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1984#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
       ptsTo (rbOrig.sp - 2016#64 + 2000#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
       ptsToUninit outPtr 160 ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗
       ptsTo scalarPtr dqScalar sBytes)
      (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig) := by
  have hrb : rb = { rb with
      x19 := outPtr, x20 := rbOrig.sp - 2016#64 + 1280#64,
      x21 := rbOrig.sp - 2016#64 + 1632#64, x22 := rbOrig.sp - 2016#64 + 1792#64,
      x23 := BitVec.ofNat 64 idx, x29 := rbOrig.sp - 64#64, sp := rbOrig.sp - 2016#64 } := by
    cases rb; dsimp only at hx19 hx20 hx21 hx22 hx23 hx29 hsp
    subst hx19 hx20 hx21 hx22 hx23 hx29 hsp; rfl
  rw [hrb]; clear hrb
  have hcode' := hcode
  have htmp_eq : (rbOrig.sp - 64#64) - 160#64 = (rbOrig.sp - 2016#64) + 1792#64 := sp2016_x29_sub160 rbOrig.sp
  have hb_0 : (rbOrig.sp - 2016#64).toNat + 1280 ≤ 2 ^ 64 := by
    have := stack2016_slot_bound 0 1280 hsp_bnd (by decide); simpa using this
  have hb_1472 := stack2016_slot_bound 1472 160 hsp_bnd (by decide)
  have hb_1632 := stack2016_slot_bound 1632 160 hsp_bnd (by decide)
  have hb_1632_40 := stack2016_slot_bound 1632 40 hsp_bnd (by decide)
  have hb_1672 := stack2016_slot_bound 1672 40 hsp_bnd (by decide)
  have hb_1712 := stack2016_slot_bound 1712 40 hsp_bnd (by decide)
  have hb_1752 := stack2016_slot_bound 1752 40 hsp_bnd (by decide)
  have hb_1792 := stack2016_slot_bound 1792 160 hsp_bnd (by decide)
  have hb_1792_40 := stack2016_slot_bound 1792 40 hsp_bnd (by decide)
  have hb_1832 := stack2016_slot_bound 1832 40 hsp_bnd (by decide)
  have hb_1872 := stack2016_slot_bound 1872 40 hsp_bnd (by decide)
  have hb_1912 := stack2016_slot_bound 1912 40 hsp_bnd (by decide)
  rw [ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c4,
      ptsToUninit_120_split40 (rbOrig.sp - 2016#64 + 1792#64)]
  simp only [BitVec.add_assoc]
  have ⟨hwX4, hwY4, hwZ4, hwT4⟩ := hc4.1
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x278 (by decide) (rbOrig.sp - 2016#64 + 1792#64) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c4.X c4.T)
  sym_open_inv as ⟨Xe, hXet, hXefp⟩
  sym_block
  sym_call (hmul 0x288 (by decide) (rbOrig.sp - 2016#64 + 1832#64) (rbOrig.sp - 2016#64 + 1672#64) (rbOrig.sp - 2016#64 + 1712#64) .full .full c4.Y c4.Z)
  sym_open_inv as ⟨Ye, hYet, hYefp⟩
  sym_block
  sym_call (hmul 0x298 (by decide) (rbOrig.sp - 2016#64 + 1872#64) (rbOrig.sp - 2016#64 + 1712#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c4.Z c4.T)
  sym_open_inv as ⟨Ze, hZet, hZefp⟩
  sym_block
  sym_call (hmul 0x2a8 (by decide) (rbOrig.sp - 2016#64 + 1912#64) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1672#64) .full .full c4.X c4.Y)
  sym_open_inv as ⟨Te, hTet, hTefp⟩
  obtain ⟨e4, he4_eq⟩ : ∃ e4 : Ed51Point, e4 = ⟨Xe, Ye, Ze, Te⟩ := ⟨_, rfl⟩
  have he4 : Ed51Valid e4
      (edAdd (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P)
             (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P)) := by
    rw [he4_eq]; exact completed51_as_ed51_valid hc4 hXet hXefp hYet hYefp hZet hZefp hTet hTefp
  have hjoin_e4_tmp :
      (ptsTo (rbOrig.sp - 2016#64 + 1792#64) .full (fe51Bytes Xe) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1832#64) .full (fe51Bytes Ye) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1872#64) .full (fe51Bytes Ze) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1912#64) .full (fe51Bytes Te)) =
      ptsTo (rbOrig.sp - 2016#64 + 1792#64) .full (ed51Bytes e4) := by
    have h := (ptsTo_ed51_fields (rbOrig.sp - 2016#64 + 1792#64) .full ⟨Xe, Ye, Ze, Te⟩).symm
    simp only [BitVec.add_assoc] at h
    rw [he4_eq]; exact h
  sep_rw [hjoin_e4_tmp]
  clear hjoin_e4_tmp he4_eq hXet hXefp hYet hYefp hZet hZefp hTet hTefp Xe Ye Ze Te hwX4 hwY4 hwZ4 hwT4 hc4
  have hds_bnd : (rbOrig.sp - 2016#64 + 1280#64).toNat + ds.length ≤ 2 ^ 64 := by
    have hsub : (rbOrig.sp - 2016#64).toNat = rbOrig.sp.toNat - 2016 :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2016 ≤ rbOrig.sp.toNat; omega)
    have hsp_lt := rbOrig.sp.isLt
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, hds_len]
    have hmod : (rbOrig.sp.toNat - 2016 + 1280 % 2 ^ 64) % 2 ^ 64 = rbOrig.sp.toNat - 2016 + 1280 :=
      Nat.mod_eq_of_lt (by omega)
    omega
  have hsplit_ds := ptsTo_bytes_split_at (rbOrig.sp - 2016#64 + 1280#64) .full ds idx
    (by rw [hds_len]; omega) hds_bnd
  have haddr_ds : (rbOrig.sp - 2016#64 + 1280#64) + BitVec.ofNat 64 idx =
      rbOrig.sp - 2016#64 + BitVec.ofNat 64 (1280 + idx) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [ed51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full e4,
      ptsToUninit_160_split16 (rbOrig.sp - 2016#64 + 1472#64)]
  simp only [BitVec.add_assoc]
  rw [hsplit_ds, haddr_ds]
  sym_block; rw [htmp_eq]
  have hjoin_c4 := (ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c4).symm
  have hjoin_1792_e4 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full e4).symm
  have hjoin_1472_e4 := ed51Bytes_ptsToSimd_1472 (rbOrig.sp - 2016#64) .full e4
  simp only [BitVec.add_assoc] at hjoin_c4 hjoin_1792_e4
  sep_rw [hjoin_1472_e4, hjoin_1792_e4]
  refine reaches_forget_head (EdwardsDefs.length_ed51Bytes e4) ?_
  sep_rw [hjoin_c4]
  refine reaches_forget_head (EdwardsDefs.length_completed51Bytes c4) ?_
  have hd_bnd := hds_bnds idx (by omega)
  sym_call (hsel 0x2f4 (by decide) (rbOrig.sp - 2016#64 + 1792#64) (rbOrig.sp - 2016#64) .full ns P (ds.getD idx 0#8))
  sym_open_inv as ⟨selPt, hsel_val⟩
  rw [← haddr_ds]
  sep_rw [← hsplit_ds]
  sym_block; rw [htmp_eq]
  apply reaches_bind_regs; intro rbCall hrbCall
  sep_rw [pull_proj_call_atoms ctx rbCall (rbOrig.sp - 2016#64) 2480
    (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1472#64) (rbOrig.sp - 2016#64 + 1792#64)
    .full .full e4 selPt]
  rw [hrbCall]; clear hrbCall rbCall
  refine step_edAddProjNiels
    (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1472#64) (rbOrig.sp - 2016#64 + 1792#64)
    .full .full e4 selPt
    (edAdd (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P)
           (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P))
    (edSignedSmul (ds.getD idx 0#8).toInt P)
    hcode (by decide) (by decide) (by decide)
    (nextPc := pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x308#64)
    (by rw [BitVec.add_assoc]; exact congrArg _ rfl)
    (sp_sub2016_align16 hsp_al hsp_bnd) (by decide)
    (hadd_proj 0x304 (by decide) _ _ _ _ _ _ _ _ _)
    rfl rfl rfl he4 hsel_val hb_1632 hb_1472 hb_1792
    (fun rb308 hcs308 => ?_)
  dsimp only [edAddProjNielsSpec]
  sym_open_inv as ⟨nextComp, hnextComp⟩
  have hnext_val : Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop idx)) P) := by
    rwa [edZSmul_step_horner (radix16Eval (ds.drop (idx + 1))) (ds.getD idx 0#8) P hd_bnd hon,
         ← radix16Eval_drop_step ds idx (by rw [hds_len]; omega)] at hnextComp
  sym_block
  sym_branch hbr
  · have hidx_pos : idx > 0 := by
      rcases idx with _ | idx'
      · exact absurd hbr (by decide)
      · omega
    apply reaches_bind_regs; intro rbNext hnext
    have hx23_next : BitVec.ofNat 64 idx - 1#64 = BitVec.ofNat 64 (idx - 1) := by
      rcases idx with _ | idx'
      · omega
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; change 1 ≤ (idx' + 1) % 2 ^ 64; omega)]
        simp only [BitVec.toNat_ofNat]; omega
    have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
      rw [hnext]; clear hnext
      simp only [csp_simd_iff, SimdCalleeSaved] at *
      simp only [*, and_self]
    have hr := hcont hidx_pos nextComp rbNext hnext_val
      (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
      (by rw [hnext]; exact hx23_next) (by rw [hnext]) (by rw [hnext]) hsimd_next
    unfold mulScalarInv at hr
    have hr' := reaches_forget3_after3
      (EdwardsDefs.length_proj51Bytes p4)
      (EdwardsDefs.length_ed51Bytes e4)
      (EdwardsDefs.length_projNiels51Bytes selPt) hr
    refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hr'
    sep_perm
  · have hidx0 : idx = 0 := by
      rcases idx with _ | idx'
      · rfl
      · exfalso
        have hall : ∀ j : Fin 62, (BitVec.ofNat 64 (j.val + 1) != 0#64) = false → False := by decide
        exact hall ⟨idx', by omega⟩ hbr
    subst hidx0
    apply reaches_bind_regs; intro rbNext hnext
    have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
      rw [hnext]; clear hnext
      simp only [csp_simd_iff, SimdCalleeSaved] at *
      simp only [*, and_self]
    have hr := hdone rfl nextComp rbNext hnext_val
      (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) hsimd_next
    unfold mulScalarInv at hr
    have hr' := reaches_forget3_after3
      (EdwardsDefs.length_proj51Bytes p4)
      (EdwardsDefs.length_ed51Bytes e4)
      (EdwardsDefs.length_projNiels51Bytes selPt) hr
    refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hr'
    sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
theorem mul_scalar_from_1fc_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (idx : Nat) (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (p3 : Proj51Point) (c3 : Completed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hdbl : ∀ off ∈ mulScalarCallOffsets, ∀ dst src dIn p Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6double" false))
        ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ off ∈ mulScalarCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsel : ∀ off ∈ mulScalarCallOffsets, ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7AtomId 0))
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ off ∈ mulScalarCallOffsets, ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3add" false))
        ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hidx : idx < 63)
    (hon : edOnCurve P = true)
    (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hc3 : Completed51Valid c3 (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 2016 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = rbOrig.sp - 2016#64 + 1280#64)
    (hx21 : rb.x21 = rbOrig.sp - 2016#64 + 1632#64)
    (hx22 : rb.x22 = rbOrig.sp - 2016#64 + 1792#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hx29 : rb.x29 = rbOrig.sp - 64#64)
    (hsp : rb.sp = rbOrig.sp - 2016#64)
    (hsimd : SimdCalleeSaved rbOrig rb)
    (hdone : idx = 0 → ∀ nextComp rbNext,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop 0)) P) →
      rbNext.x19 = outPtr →
      rbNext.x21 = rbOrig.sp - 2016#64 + 1632#64 →
      rbNext.sp = rbOrig.sp - 2016#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x314#64)
        (mulScalarInv ctx outPtr ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns nextComp rbOrig rbNext)
        (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig))
    (hcont : idx > 0 → ∀ nextComp rbNext,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop idx)) P) →
      rbNext.x19 = outPtr →
      rbNext.x20 = rbOrig.sp - 2016#64 + 1280#64 →
      rbNext.x21 = rbOrig.sp - 2016#64 + 1632#64 →
      rbNext.x22 = rbOrig.sp - 2016#64 + 1792#64 →
      rbNext.x23 = BitVec.ofNat 64 (idx - 1) →
      rbNext.x29 = rbOrig.sp - 64#64 →
      rbNext.sp = rbOrig.sp - 2016#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x0ac#64)
        (mulScalarInv ctx outPtr ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns nextComp rbOrig rbNext)
        (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig)) :
    Reaches onExit
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x1fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 2016#64) 2480 ∗
       ptsTo (rbOrig.sp - 2016#64 + 1344#64) .full (proj51Bytes p3) ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1472#64) 160 ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1792#64) 160 ∗
       ptsTo (rbOrig.sp - 2016#64) .full (projNielsTableBytes ns) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1280#64) .full ds ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1464#64) 8 ∗
       ptsTo (rbOrig.sp - 2016#64 + 1632#64) .full (completed51Bytes c3) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1952#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1968#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x23) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1984#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
       ptsTo (rbOrig.sp - 2016#64 + 2000#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
       ptsToUninit outPtr 160 ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗
       ptsTo scalarPtr dqScalar sBytes)
      (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig) := by
  have hrb : rb = { rb with
      x19 := outPtr, x20 := rbOrig.sp - 2016#64 + 1280#64,
      x21 := rbOrig.sp - 2016#64 + 1632#64, x22 := rbOrig.sp - 2016#64 + 1792#64,
      x23 := BitVec.ofNat 64 idx, x29 := rbOrig.sp - 64#64, sp := rbOrig.sp - 2016#64 } := by
    cases rb; dsimp only at hx19 hx20 hx21 hx22 hx23 hx29 hsp
    subst hx19 hx20 hx21 hx22 hx23 hx29 hsp; rfl
  rw [hrb]; clear hrb
  have htmp_eq : (rbOrig.sp - 64#64) - 160#64 = (rbOrig.sp - 2016#64) + 1792#64 := sp2016_x29_sub160 rbOrig.sp
  have hb_1632_40 := stack2016_slot_bound 1632 40 hsp_bnd (by decide)
  have hb_1672_40 := stack2016_slot_bound 1672 40 hsp_bnd (by decide)
  have hb_1712_40 := stack2016_slot_bound 1712 40 hsp_bnd (by decide)
  have hb_1752_40 := stack2016_slot_bound 1752 40 hsp_bnd (by decide)
  have hb_1792_40 := stack2016_slot_bound 1792 40 hsp_bnd (by decide)
  have hb_1832_40 := stack2016_slot_bound 1832 40 hsp_bnd (by decide)
  have hb_1872_40 := stack2016_slot_bound 1872 40 hsp_bnd (by decide)
  -- 4th doubling (`+0x1fc..+0x268`)
  rw [ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c3,
      ptsToUninit_160_split40 (rbOrig.sp - 2016#64 + 1792#64)]
  simp only [BitVec.add_assoc]
  have ⟨hwX3, hwY3, hwZ3, hwT3⟩ := hc3.1
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x208 (by decide) (rbOrig.sp - 2016#64 + 1792#64) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c3.X c3.T)
  sym_open_inv as ⟨X4, hX4t, hX4fp⟩
  sym_block
  sym_call (hmul 0x218 (by decide) (rbOrig.sp - 2016#64 + 1832#64) (rbOrig.sp - 2016#64 + 1672#64) (rbOrig.sp - 2016#64 + 1712#64) .full .full c3.Y c3.Z)
  sym_open_inv as ⟨Y4, hY4t, hY4fp⟩
  sym_block
  sym_call (hmul 0x228 (by decide) (rbOrig.sp - 2016#64 + 1872#64) (rbOrig.sp - 2016#64 + 1712#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c3.Z c3.T)
  sym_open_inv as ⟨Z4, hZ4t, hZ4fp⟩
  obtain ⟨p4, hp4_eq⟩ : ∃ p4 : Proj51Point, p4 = ⟨X4, Y4, Z4⟩ := ⟨_, rfl⟩
  obtain ⟨P8, hP8⟩ : ∃ P8 : EdPoint, P8 = edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P := ⟨_, rfl⟩
  have hp4 : Proj51Valid p4 P8 := by
    rw [hp4_eq, hP8]; exact completed51_as_proj51_valid hc3 hX4t hX4fp hY4t hY4fp hZ4t hZ4fp
  have hjoin_p4_tmp :
      (ptsTo (rbOrig.sp - 2016#64 + 1792#64) .full (fe51Bytes X4) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1832#64) .full (fe51Bytes Y4) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1872#64) .full (fe51Bytes Z4)) =
      ptsTo (rbOrig.sp - 2016#64 + 1792#64) .full (proj51Bytes p4) := by
    have h := (ptsTo_proj51_fields (rbOrig.sp - 2016#64 + 1792#64) .full ⟨X4, Y4, Z4⟩).symm
    simp only [BitVec.add_assoc] at h; rw [hp4_eq]; exact h
  sep_rw [hjoin_p4_tmp]
  clear hjoin_p4_tmp hp4_eq hX4t hX4fp hY4t hY4fp hZ4t hZ4fp X4 Y4 Z4
  rw [proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p4,
      proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1344#64) .full p3]
  simp only [BitVec.add_assoc]
  sym_block
  have hjoin_c3 := (ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c3).symm
  have hjoin_1792_p4 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p4).symm
  have hjoin_1344_p4 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1344#64) .full p4).symm
  simp only [BitVec.add_assoc] at hjoin_c3 hjoin_1792_p4 hjoin_1344_p4
  sep_rw [hjoin_1344_p4, hjoin_1792_p4]
  refine reaches_forget_head (EdwardsDefs.length_proj51Bytes p4) ?_
  sep_rw [hjoin_c3]
  refine reaches_forget_head (EdwardsDefs.length_completed51Bytes c3) ?_
  have hb_1344 := stack2016_slot_bound 1344 120 hsp_bnd (by decide)
  have hb_1632 := stack2016_slot_bound 1632 160 hsp_bnd (by decide)
  sym_call (hdbl 0x268 (by decide) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1344#64)
    .full p4 P8)
  sym_open_inv as ⟨c4, hc4_raw⟩
  have hc4 : Completed51Valid c4
      (edAdd (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P)
             (edZSmul (8 * radix16Eval (ds.drop (idx + 1))) P)) := by
    rwa [hP8] at hc4_raw
  clear hP8 P8 hc4_raw hp4
  apply reaches_bind_regs; intro rbMid hmid
  have hsimd_mid : SimdCalleeSaved rbOrig rbMid := by
    rw [hmid]; clear hmid
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  have hr := mul_scalar_from_26c_reaches idx outPtr ptPtr scalarPtr dqPt dqScalar
    pt P sBytes ds ns p4 c4 rbOrig rbMid
    hcode hmul hsel hadd_proj hidx hon hns hds_len hds_bnds hc4 hsp_al hsp_bnd
    (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
    (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) hsimd_mid
    hdone hcont
  refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hr
  sep_perm

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalarLoop
