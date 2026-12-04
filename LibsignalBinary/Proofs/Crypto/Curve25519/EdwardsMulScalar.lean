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
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulProjCall

/-!
# Verification of `EdwardsPoint * Scalar` (`EdwardsMulScalar`)

Proves `0-sorry` `AbiCallOk` contract (`LibsignalBinary`)
for
`<&EdwardsPoint as Mul<&Scalar>>::mul` (`edwards_mul_scalar_atom_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edZero edSmul leBytesToNat)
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
  edZSmul edZSmul_eq_edSmul edZSmul_double
  completed51_as_proj51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsToU128_eq proj51Bytes_ptsToSimd_eq
  ptsTo_bytes_split_at with_roData_ptsTo reaches_forget_head
  lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulProjCall (
  pull_proj_call_atoms step_edAddProjNiels sp_sub2016_align16
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalarLoop (
  mulScalarCallOffsets SimdCalleeSaved csp_simd_iff reaches_bind_regs
  sp2016_x29_sub160 sp_sub64_sub1952
  ptsToUninit_160_split40 ptsToUninit_120_split40 ptsToUninit_120_split16
  edZSmul_init_63 mulScalarInv mulScalarPost
  mul_scalar_from_314_reaches mul_scalar_from_1fc_reaches
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16AtomId
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7AtomId
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)

private theorem stack2016_slot_bound (sp : BitVec 64) (off sz : Nat)
    (hsp : 2016 ≤ sp.toNat) (hend : off + sz ≤ 2016) :
    (sp - 2016#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  EdwardsMulScalarLoop.stack2016_slot_bound off sz hsp hend

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  have hl : ∀ v : BitVec 128, (Arm64.leBytes128 v).length = 16 := fun _ => by simp [Arm64.leBytes128]
  dsimp only [ptsToU128]
  rw [Carbon.ptsTo_append (by simp [hl]), hl]

private theorem reaches_forget1_after5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E R : SepProp} {a1 : BitVec 64} {bs1 : List (BitVec 8)} {n1 : Nat}
    {post : BitVec 64 → SepProp}
    (h1 : bs1.length = n1)
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ptsToUninit a1 n1 ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ptsTo a1 .full bs1 ∗ R) post := by
  have hp1 : (A ∗ B ∗ C ∗ D ∗ E ∗ ptsTo a1 .full bs1 ∗ R) ⊢
      (ptsTo a1 .full bs1 ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp1 (reaches_forget_head h1 ?_)
  exact Reaches.mono_pre (by sep_perm) h

private theorem reaches_forget2_after4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D R : SepProp} {a1 a2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} {n1 n2 : Nat}
    {post : BitVec 64 → SepProp}
    (h1 : bs1.length = n1) (h2 : bs2.length = n2)
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsToUninit a1 n1 ∗ ptsToUninit a2 n2 ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ R) post := by
  have hp1 : (A ∗ B ∗ C ∗ D ∗ ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ R) ⊢
      (ptsTo a1 .full bs1 ∗ (ptsTo a2 .full bs2 ∗ A ∗ B ∗ C ∗ D ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp1 (reaches_forget_head h1 ?_)
  have hp2 : (ptsToUninit a1 n1 ∗ (ptsTo a2 .full bs2 ∗ A ∗ B ∗ C ∗ D ∗ R)) ⊢
      (ptsTo a2 .full bs2 ∗ (ptsToUninit a1 n1 ∗ A ∗ B ∗ C ∗ D ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp2 (reaches_forget_head h2 ?_)
  exact Reaches.mono_pre (by sep_perm) h

private theorem ptsToUninit_2016_prologue_split (b : BitVec 64) :
    ptsToUninit b 2016 =
      (ptsToUninit b 8 ∗ ptsToUninit (b + 8#64) 1272 ∗ ptsToUninit (b + 1280#64) 64 ∗
       ptsToUninit (b + 1344#64) 120 ∗ ptsToUninit (b + 1464#64) 8 ∗
       ptsToUninit (b + 1472#64) 16 ∗ ptsToUninit (b + 1488#64) 16 ∗ ptsToUninit (b + 1504#64) 8 ∗
       ptsToUninit (b + 1512#64) 16 ∗ ptsToUninit (b + 1528#64) 16 ∗ ptsToUninit (b + 1544#64) 8 ∗
       ptsToUninit (b + 1552#64) 16 ∗ ptsToUninit (b + 1568#64) 16 ∗ ptsToUninit (b + 1584#64) 8 ∗
       ptsToUninit (b + 1592#64) 16 ∗ ptsToUninit (b + 1608#64) 16 ∗ ptsToUninit (b + 1624#64) 8 ∗
       ptsToUninit (b + 1632#64) 160 ∗ ptsToUninit (b + 1792#64) 160 ∗
       ptsToUninit (b + 1952#64) 16 ∗ ptsToUninit (b + 1968#64) 16 ∗
       ptsToUninit (b + 1984#64) 16 ∗ ptsToUninit (b + 2000#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := b) (m := 2000) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1984) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1968) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1952) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1792) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1632) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1624) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1608) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1592) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1584) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1568) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1552) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1544) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1528) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1512) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1504) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1488) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1472) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1464) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1344) (n := 120) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 1280) (n := 64) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 8) (n := 1272) (by decide)]
  simp only [Carbon.sepConj_assoc]

/-! ## 1. `<&EdwardsPoint as Mul<&Scalar>>::mul` (`edwards_mul_scalar_atom_ok`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
private theorem mul_scalar_from_18c_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (idx : Nat) (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (p2 : Proj51Point) (c2 : Completed51Point) (rbOrig rb : MachineRegs)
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
    (hon : VerifiedLibraries.Common.edOnCurve P = true)
    (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hc2 : Completed51Valid c2 (edZSmul (4 * radix16Eval (ds.drop (idx + 1))) P))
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
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x18c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 2016#64) 2480 ∗
       ptsTo (rbOrig.sp - 2016#64 + 1344#64) .full (proj51Bytes p2) ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1472#64) 160 ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1792#64) 120 ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1912#64) 40 ∗
       ptsTo (rbOrig.sp - 2016#64) .full (projNielsTableBytes ns) ∗
       ptsTo (rbOrig.sp - 2016#64 + 1280#64) .full ds ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1464#64) 8 ∗
       ptsTo (rbOrig.sp - 2016#64 + 1632#64) .full (completed51Bytes c2) ∗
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
  have hb_1344_120 := stack2016_slot_bound rbOrig.sp 1344 120 hsp_bnd (by decide)
  have hb_1632_160 := stack2016_slot_bound rbOrig.sp 1632 160 hsp_bnd (by decide)
  have hb_1632_40 := stack2016_slot_bound rbOrig.sp 1632 40 hsp_bnd (by decide)
  have hb_1672_40 := stack2016_slot_bound rbOrig.sp 1672 40 hsp_bnd (by decide)
  have hb_1712_40 := stack2016_slot_bound rbOrig.sp 1712 40 hsp_bnd (by decide)
  have hb_1752_40 := stack2016_slot_bound rbOrig.sp 1752 40 hsp_bnd (by decide)
  have hb_1792_40 := stack2016_slot_bound rbOrig.sp 1792 40 hsp_bnd (by decide)
  have hb_1832_40 := stack2016_slot_bound rbOrig.sp 1832 40 hsp_bnd (by decide)
  have hb_1872_40 := stack2016_slot_bound rbOrig.sp 1872 40 hsp_bnd (by decide)
  let z := radix16Eval (ds.drop (idx + 1))
  -- Doubling 3 (`+0x18c..+0x1f8`)
  rw [ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c2,
      ptsToUninit_120_split40 (rbOrig.sp - 2016#64 + 1792#64)]
  simp only [BitVec.add_assoc]
  have ⟨hwX2, hwY2, hwZ2, hwT2⟩ := hc2.1
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x198 (by decide) (rbOrig.sp - 2016#64 + 1792#64) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c2.X c2.T)
  sym_open_inv as ⟨X3, hX3t, hX3fp⟩
  sym_block
  sym_call (hmul 0x1a8 (by decide) (rbOrig.sp - 2016#64 + 1832#64) (rbOrig.sp - 2016#64 + 1672#64) (rbOrig.sp - 2016#64 + 1712#64) .full .full c2.Y c2.Z)
  sym_open_inv as ⟨Y3, hY3t, hY3fp⟩
  sym_block
  sym_call (hmul 0x1b8 (by decide) (rbOrig.sp - 2016#64 + 1872#64) (rbOrig.sp - 2016#64 + 1712#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c2.Z c2.T)
  sym_open_inv as ⟨Z3, hZ3t, hZ3fp⟩
  obtain ⟨p3, hp3_eq⟩ : ∃ p3 : Proj51Point, p3 = ⟨X3, Y3, Z3⟩ := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ P3 : EdPoint, P3 = edZSmul (4 * z) P := ⟨_, rfl⟩
  have hp3 : Proj51Valid p3 P3 := by
    rw [hp3_eq, hP3]
    exact completed51_as_proj51_valid hc2 hX3t hX3fp hY3t hY3fp hZ3t hZ3fp
  have hj_p3 := (ptsTo_proj51_fields (rbOrig.sp - 2016#64 + 1792#64) .full ⟨X3, Y3, Z3⟩).symm
  simp only [BitVec.add_assoc] at hj_p3
  rw [← hp3_eq] at hj_p3; sep_rw [hj_p3]
  rw [proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p3,
      proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1344#64) .full p2]
  simp only [BitVec.add_assoc]
  sym_block
  have hj_c2 := (ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c2).symm
  have hj_1792_3 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p3).symm
  have hj_1344_3 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1344#64) .full p3).symm
  simp only [BitVec.add_assoc] at hj_c2 hj_1792_3 hj_1344_3
  sep_rw [hj_1344_3, hj_1792_3]
  refine reaches_forget_head (EdwardsDefs.length_proj51Bytes p3) ?_
  sep_rw [hj_c2]
  refine reaches_forget_head (EdwardsDefs.length_completed51Bytes c2) ?_
  clear hp3_eq
  sym_call (hdbl 0x1f8 (by decide) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1344#64) .full p3 P3)
  sym_open_inv as ⟨c3, hc3_raw⟩
  have hc3 : Completed51Valid c3 (edZSmul (8 * z) P) := by
    rw [hP3, edZSmul_double (4 * z) hon, show 2 * (4 * z) = 8 * z by omega] at hc3_raw
    exact hc3_raw
  clear hc3_raw hP3 P3 hp3
  apply reaches_bind_regs; intro rbMid hmid
  have hsimd_mid : SimdCalleeSaved rbOrig rbMid := by
    rw [hmid]; clear hmid
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  have hr := mul_scalar_from_1fc_reaches idx outPtr ptPtr scalarPtr dqPt dqScalar
    pt P sBytes ds ns p3 c3 rbOrig rbMid
    hcode hdbl hmul hsel hadd_proj hidx hon hns hds_len hds_bnds hc3 hout_bnd hsp_al hsp_bnd
    (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
    (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) hsimd_mid
    hdone hcont
  have hu1792 : ptsToUninit (rbOrig.sp - 2016#64 + 1792#64) 160 =
      (ptsToUninit (rbOrig.sp - 2016#64 + 1792#64) 120 ∗
       ptsToUninit (rbOrig.sp - 2016#64 + 1912#64) 40) := by
    have h := Carbon.ptsToUninit_add (addr := rbOrig.sp - 2016#64 + 1792#64) (m := 120) (n := 40) (by decide)
    simp only [BitVec.add_assoc] at h
    exact h
  rw [hu1792, Carbon.sepConj_assoc (ptsToUninit (rbOrig.sp - 2016#64 + 1792#64) 120)] at hr
  refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hr
  sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
private theorem mul_scalar_step_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (idx : Nat) (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (comp : Completed51Point) (rbOrig rb : MachineRegs)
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
    (hon : VerifiedLibraries.Common.edOnCurve P = true)
    (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hcomp : Completed51Valid comp (edZSmul (radix16Eval (ds.drop (idx + 1))) P))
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
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x0ac#64)
      (mulScalarInv ctx outPtr ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns comp rbOrig rb)
      (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig) := by
  unfold mulScalarInv
  have hrb : rb = { rb with
      x19 := outPtr, x20 := rbOrig.sp - 2016#64 + 1280#64,
      x21 := rbOrig.sp - 2016#64 + 1632#64, x22 := rbOrig.sp - 2016#64 + 1792#64,
      x23 := BitVec.ofNat 64 idx, x29 := rbOrig.sp - 64#64, sp := rbOrig.sp - 2016#64 } := by
    cases rb; dsimp only at hx19 hx20 hx21 hx22 hx23 hx29 hsp
    subst hx19 hx20 hx21 hx22 hx23 hx29 hsp; rfl
  rw [hrb]; clear hrb
  have htmp_eq : (rbOrig.sp - 64#64) - 160#64 = (rbOrig.sp - 2016#64) + 1792#64 := sp2016_x29_sub160 rbOrig.sp
  have hb_1344_120 := stack2016_slot_bound rbOrig.sp 1344 120 hsp_bnd (by decide)
  have hb_1632_160 := stack2016_slot_bound rbOrig.sp 1632 160 hsp_bnd (by decide)
  have hb_1632_40 := stack2016_slot_bound rbOrig.sp 1632 40 hsp_bnd (by decide)
  have hb_1672_40 := stack2016_slot_bound rbOrig.sp 1672 40 hsp_bnd (by decide)
  have hb_1712_40 := stack2016_slot_bound rbOrig.sp 1712 40 hsp_bnd (by decide)
  have hb_1752_40 := stack2016_slot_bound rbOrig.sp 1752 40 hsp_bnd (by decide)
  have hb_1792_40 := stack2016_slot_bound rbOrig.sp 1792 40 hsp_bnd (by decide)
  have hb_1832_40 := stack2016_slot_bound rbOrig.sp 1832 40 hsp_bnd (by decide)
  have hb_1872_40 := stack2016_slot_bound rbOrig.sp 1872 40 hsp_bnd (by decide)
  let z := radix16Eval (ds.drop (idx + 1))
  -- Doubling 1 (`+0x0ac..+0x118`)
  rw [ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full comp,
      ptsToUninit_160_split40 (rbOrig.sp - 2016#64 + 1792#64),
      ptsToUninit_120_split16 (rbOrig.sp - 2016#64 + 1344#64)]
  simp only [BitVec.add_assoc]
  have ⟨hwX0, hwY0, hwZ0, hwT0⟩ := hcomp.1
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x0b8 (by decide) (rbOrig.sp - 2016#64 + 1792#64) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full comp.X comp.T)
  sym_open_inv as ⟨X1, hX1t, hX1fp⟩
  sym_block
  sym_call (hmul 0x0c8 (by decide) (rbOrig.sp - 2016#64 + 1832#64) (rbOrig.sp - 2016#64 + 1672#64) (rbOrig.sp - 2016#64 + 1712#64) .full .full comp.Y comp.Z)
  sym_open_inv as ⟨Y1, hY1t, hY1fp⟩
  sym_block
  sym_call (hmul 0x0d8 (by decide) (rbOrig.sp - 2016#64 + 1872#64) (rbOrig.sp - 2016#64 + 1712#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full comp.Z comp.T)
  sym_open_inv as ⟨Z1, hZ1t, hZ1fp⟩
  obtain ⟨p1, hp1_eq⟩ : ∃ p1 : Proj51Point, p1 = ⟨X1, Y1, Z1⟩ := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : EdPoint, P0 = edZSmul z P := ⟨_, rfl⟩
  have hp1 : Proj51Valid p1 P0 := by
    rw [hp1_eq, hP0]
    exact completed51_as_proj51_valid hcomp hX1t hX1fp hY1t hY1fp hZ1t hZ1fp
  have hj_p1 := (ptsTo_proj51_fields (rbOrig.sp - 2016#64 + 1792#64) .full ⟨X1, Y1, Z1⟩).symm
  simp only [BitVec.add_assoc] at hj_p1
  rw [← hp1_eq] at hj_p1; sep_rw [hj_p1]
  rw [proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p1]
  simp only [BitVec.add_assoc]
  sym_block
  have hj_c0 := (ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full comp).symm
  have hj_1792_1 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p1).symm
  have hj_1344_1 := EdwardsMulScalarLoop.proj51Bytes_ptsToSimd_1344 (rbOrig.sp - 2016#64) .full p1
  simp only [BitVec.add_assoc] at hj_c0 hj_1792_1
  sep_rw [hj_1344_1, hj_1792_1]
  refine reaches_forget_head (EdwardsDefs.length_proj51Bytes p1) ?_
  sep_rw [hj_c0]
  refine reaches_forget_head (EdwardsDefs.length_completed51Bytes comp) ?_
  clear hp1_eq
  sym_call (hdbl 0x118 (by decide) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1344#64) .full p1 P0)
  sym_open_inv as ⟨c1, hc1_raw⟩
  have hc1 : Completed51Valid c1 (edZSmul (2 * z) P) := by
    rw [hP0, edZSmul_double z hon] at hc1_raw; exact hc1_raw
  clear hc1_raw hP0 P0 hp1
  -- Doubling 2 (`+0x11c..+0x188`)
  rw [ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c1,
      ptsToUninit_120_split40 (rbOrig.sp - 2016#64 + 1792#64)]
  simp only [BitVec.add_assoc]
  have ⟨hwX1, hwY1, hwZ1, hwT1⟩ := hc1.1
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x128 (by decide) (rbOrig.sp - 2016#64 + 1792#64) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c1.X c1.T)
  sym_open_inv as ⟨X2, hX2t, hX2fp⟩
  sym_block
  sym_call (hmul 0x138 (by decide) (rbOrig.sp - 2016#64 + 1832#64) (rbOrig.sp - 2016#64 + 1672#64) (rbOrig.sp - 2016#64 + 1712#64) .full .full c1.Y c1.Z)
  sym_open_inv as ⟨Y2, hY2t, hY2fp⟩
  sym_block
  sym_call (hmul 0x148 (by decide) (rbOrig.sp - 2016#64 + 1872#64) (rbOrig.sp - 2016#64 + 1712#64) (rbOrig.sp - 2016#64 + 1752#64) .full .full c1.Z c1.T)
  sym_open_inv as ⟨Z2, hZ2t, hZ2fp⟩
  obtain ⟨p2, hp2_eq⟩ : ∃ p2 : Proj51Point, p2 = ⟨X2, Y2, Z2⟩ := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : EdPoint, P2 = edZSmul (2 * z) P := ⟨_, rfl⟩
  have hp2 : Proj51Valid p2 P2 := by
    rw [hp2_eq, hP2]
    exact completed51_as_proj51_valid hc1 hX2t hX2fp hY2t hY2fp hZ2t hZ2fp
  have hj_p2 := (ptsTo_proj51_fields (rbOrig.sp - 2016#64 + 1792#64) .full ⟨X2, Y2, Z2⟩).symm
  simp only [BitVec.add_assoc] at hj_p2
  rw [← hp2_eq] at hj_p2; sep_rw [hj_p2]
  rw [proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p2,
      proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1344#64) .full p1]
  simp only [BitVec.add_assoc]
  sym_block
  have hj_c1 := (ptsTo_completed51_fields (rbOrig.sp - 2016#64 + 1632#64) .full c1).symm
  have hj_1792_2 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1792#64) .full p2).symm
  have hj_1344_2 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 2016#64 + 1344#64) .full p2).symm
  simp only [BitVec.add_assoc] at hj_c1 hj_1792_2 hj_1344_2
  sep_rw [hj_1344_2, hj_1792_2]
  refine reaches_forget_head (EdwardsDefs.length_proj51Bytes p2) ?_
  sep_rw [hj_c1]
  refine reaches_forget_head (EdwardsDefs.length_completed51Bytes c1) ?_
  clear hp2_eq
  sym_call (hdbl 0x188 (by decide) (rbOrig.sp - 2016#64 + 1632#64) (rbOrig.sp - 2016#64 + 1344#64) .full p2 P2)
  sym_open_inv as ⟨c2, hc2_raw⟩
  have hc2 : Completed51Valid c2 (edZSmul (4 * z) P) := by
    rw [hP2, edZSmul_double (2 * z) hon, show 2 * (2 * z) = 4 * z by omega] at hc2_raw
    exact hc2_raw
  clear hc2_raw hP2 P2 hp2
  apply reaches_bind_regs; intro rbMid hmid
  have hsimd_mid : SimdCalleeSaved rbOrig rbMid := by
    rw [hmid]; clear hmid
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  have hr := mul_scalar_from_18c_reaches idx outPtr ptPtr scalarPtr dqPt dqScalar
    pt P sBytes ds ns p2 c2 rbOrig rbMid
    hcode hdbl hmul hsel hadd_proj hidx hon hns hds_len hds_bnds hc2 hout_bnd hsp_al hsp_bnd
    (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
    (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) hsimd_mid
    hdone hcont
  refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hr
  sep_perm

set_option maxRecDepth 16384 in
private theorem mul_scalar_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (idx : Nat) (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
    (comp : Completed51Point) (rbOrig rb : MachineRegs)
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
    (hon : VerifiedLibraries.Common.edOnCurve P = true)
    (hns : ProjNielsTable8 ns P)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hds_eval : radix16Eval ds = (leBytesToNat sBytes : Int))
    (hs_lt : leBytesToNat sBytes < 2 ^ 255)
    (hcomp : Completed51Valid comp (edZSmul (radix16Eval (ds.drop (idx + 1))) P))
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
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x0ac#64)
      (mulScalarInv ctx outPtr ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns comp rbOrig rb)
      (mulScalarPost outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes rbOrig) := by
  induction idx generalizing comp rb with
  | zero =>
    refine mul_scalar_step_reaches 0 outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns comp rbOrig rb
      hcode hdbl hmul hsel hadd_proj hidx hon hns hds_len hds_bnds hcomp hout_bnd hsp_al hsp_bnd
      hx19 hx20 hx21 hx22 hx23 hx29 hsp hsimd ?_ (fun h => absurd h (by decide))
    intro _ nextComp rbNext hval hx19' hx21' hsp' hsimd'
    have hval' : Completed51Valid nextComp (edSmul (leBytesToNat sBytes) P) := by
      dsimp only [List.drop] at hval
      rw [hds_eval, edZSmul_eq_edSmul (Nat.lt_trans hs_lt (by decide)) hon] at hval
      exact hval
    exact mul_scalar_from_314_reaches outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns
      nextComp rbOrig rbNext hcode hmul hns hds_len hval' hout_bnd hsp_al hsp_bnd
      hx19' hx21' hsp' hsimd'
  | succ idx' ih =>
    refine mul_scalar_step_reaches (idx' + 1) outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns comp rbOrig rb
      hcode hdbl hmul hsel hadd_proj hidx hon hns hds_len hds_bnds hcomp hout_bnd hsp_al hsp_bnd
      hx19 hx20 hx21 hx22 hx23 hx29 hsp hsimd (fun h => by omega) ?_
    intro _ nextComp rbNext hval hx19' hx20' hx21' hx22' hx23' hx29' hsp' hsimd'
    exact ih nextComp rbNext (by omega) hval hx19' hx20' hx21' hx22' hx23' hx29' hsp' hsimd'

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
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
  have hfrom_site : ∀ dst src dIn p Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          0x2c (.sym "_RNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4from" false))
        ctx (projLookupFromSpec dst src dIn p Q) := by
    intro dst src dIn p Q
    simpa [LinkPlacement.callTarget, hven 0x2c (by decide), LinkPlacement.targetBase, projLookupFromSym] using
      hproj_from dst src dIn p Q
  have hradix_site : ∀ dst src dIn bs,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          0x3c (.atom rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16AtomId 0))
        ctx (scalarAsRadix16Spec dst src dIn bs) := by
    intro dst src dIn bs
    have hid : rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id =
        rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16AtomId := rfl
    have h0 := AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl dst src dIn bs)
    rw [hid] at h0
    simpa [LinkPlacement.callTarget, hven 0x3c (by decide), LinkPlacement.targetBase] using h0
  have hsel_site : ∀ off ∈ mulScalarCallOffsets, ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7AtomId 0))
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d) := by
    intro off hm dst tPtr dTab tab Q d
    have hid :
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id =
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7AtomId := rfl
    have h0 := hproj_sel dst tPtr dTab tab Q d
    rw [hid] at h0
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase] using h0
  have hadd_site : ∀ off ∈ mulScalarCallOffsets, ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3add" false))
        ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R) := by
    intro off hm dst sPtr oPtr dS dO p n Q R
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, edAddProjNielsSym] using
      hadd_proj dst sPtr oPtr dS dO p n Q R
  have hdbl_site : ∀ off ∈ mulScalarCallOffsets, ∀ dst src dIn p Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6double" false))
        ctx (projDoubleSpec dst src dIn p Q) := by
    intro off hm dst src dIn p Q
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, projDoubleSym] using
      hdouble dst src dIn p Q
  have hmul_site : ∀ off ∈ mulScalarCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    intro off hm dst pA pB dA dB a b
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, fe51MulSym] using
      hmul dst pA pB dA dB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp_al
  dsimp only [edwardsMulScalarSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hpt_val, hs_len, hs_lt, hout_bnd, _hpt_bnd, _hscalar_bnd⟩
  have hon : VerifiedLibraries.Common.edOnCurve P = true := hpt_val.2.1
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hx1 hsp_al
  subst x8 x0 x1
  sym_stack_alloc 2016
  dsimp only at hsp_bound ⊢
  rw [ptsToUninit_2016_prologue_split (sp - 2016#64)]
  sym_block
  rw [sp_sub64_sub1952 sp]
  -- Forget `str xzr, [sp]` (`8`B at `sp - 2016#64`) back into `ptsToUninit (sp - 2016#64) 1280`
  apply reaches_bind_regs; intro rb1 hrb1
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb1 ∗ StackBelow (sp - 2016#64) 2480 ∗
          ptsToUninit (sp - 2016#64) 1280 ∗
          ptsToUninit (sp - 2016#64 + 1280#64) 64 ∗
          ptsToUninit (sp - 2016#64 + 1344#64) 120 ∗
          ptsToUninit (sp - 2016#64 + 1464#64) 8 ∗
          ptsToUninit (sp - 2016#64 + 1472#64) 16 ∗ ptsToUninit (sp - 2016#64 + 1488#64) 16 ∗
          ptsToUninit (sp - 2016#64 + 1504#64) 8 ∗ ptsToUninit (sp - 2016#64 + 1512#64) 16 ∗
          ptsToUninit (sp - 2016#64 + 1528#64) 16 ∗ ptsToUninit (sp - 2016#64 + 1544#64) 8 ∗
          ptsToUninit (sp - 2016#64 + 1552#64) 16 ∗ ptsToUninit (sp - 2016#64 + 1568#64) 16 ∗
          ptsToUninit (sp - 2016#64 + 1584#64) 8 ∗ ptsToUninit (sp - 2016#64 + 1592#64) 16 ∗
          ptsToUninit (sp - 2016#64 + 1608#64) 16 ∗ ptsToUninit (sp - 2016#64 + 1624#64) 8 ∗
          ptsToUninit (sp - 2016#64 + 1632#64) 160 ∗ ptsToUninit (sp - 2016#64 + 1792#64) 160 ∗
          ptsTo (sp - 2016#64 + 1952#64) .full (Arm64.leBytes64 x29 ++ Arm64.leBytes64 x30) ∗
          ptsTo (sp - 2016#64 + 1968#64) .full (Arm64.leBytes64 x28 ++ Arm64.leBytes64 x23) ∗
          ptsTo (sp - 2016#64 + 1984#64) .full (Arm64.leBytes64 x22 ++ Arm64.leBytes64 x21) ∗
          ptsTo (sp - 2016#64 + 2000#64) .full (Arm64.leBytes64 x20 ++ Arm64.leBytes64 x19) ∗
          ptsToUninit outPtr 160 ∗
          ptsTo ptPtr dqPt (ed51Bytes pt) ∗
          ptsTo scalarPtr dqScalar sBytes)
    (by
      rw [Carbon.ptsToUninit_add (addr := sp - 2016#64) (m := 8) (n := 1272) (by decide)]
      try dsimp only [ptsToU64]
      sep_frame <;> simp [Arm64.leBytes64])
    ?_
  rw [hrb1]; clear hrb1
  have hb_sp_1280 : (sp - 2016#64).toNat + 1280 ≤ 2 ^ 64 := by
    have hlt := sp.isLt
    have hsub : (sp - 2016#64).toNat = sp.toNat - 2016 :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2016 ≤ sp.toNat; omega)
    rw [hsub]; omega
  have hb_1280_64 : (sp - 2016#64 + 1280#64).toNat + 64 ≤ 2 ^ 64 :=
    stack2016_slot_bound sp 1280 64 hsp_bound (by decide)
  have hb_1472_160 : (sp - 2016#64 + 1472#64).toNat + 160 ≤ 2 ^ 64 :=
    stack2016_slot_bound sp 1472 160 hsp_bound (by decide)
  have hb_1632_160 : (sp - 2016#64 + 1632#64).toNat + 160 ≤ 2 ^ 64 :=
    stack2016_slot_bound sp 1632 160 hsp_bound (by decide)
  have hb_1792_160 : (sp - 2016#64 + 1792#64).toNat + 160 ≤ 2 ^ 64 :=
    stack2016_slot_bound sp 1792 160 hsp_bound (by decide)
  sym_call (hfrom_site (sp - 2016#64) ptPtr dqPt pt P)
  sym_open_inv as ⟨ns, hns⟩
  sym_block
  sym_call (hradix_site (sp - 2016#64 + 1280#64) scalarPtr dqScalar sBytes)
  sym_open_inv
  have hb31 := byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt
  obtain ⟨hds_len, hds_bnds, hds_eval⟩ := scalarAsRadix16_props hs_len hb31
  let ds := scalarAsRadix16 sBytes
  have hds_bnd : (sp - 2016#64 + 1280#64).toNat + ds.length ≤ 2 ^ 64 := by
    rwa [hds_len]
  have hsplit_ds63 := ptsTo_bytes_split_at (sp - 2016#64 + 1280#64) .full ds 63
    (by rw [hds_len]; omega) hds_bnd
  have htmp_eq : (sp - 64#64) - 160#64 = (sp - 2016#64) + 1792#64 := sp2016_x29_sub160 sp
  refine with_roData_ptsTo lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom hro_one rfl (by decide) fun _hal_one _hone_bnd => ?_
  conv =>
    arg 3
    rw [lanon_0Atom_bytes_eq,
        fe51Bytes_ptsToU128_eq (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded fe51One,
        hsplit_ds63]
    simp only [BitVec.add_assoc]
  sym_block; rw [htmp_eq]
  have hjoin_ro1 := (fe51Bytes_ptsToU128_eq (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded fe51One).symm
  sep_rw [hjoin_ro1]
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  have hd63_bnd : -8 ≤ (ds.getD 63 0#8).toInt ∧ (ds.getD 63 0#8).toInt ≤ 8 :=
    hds_bnds 63 (by decide)
  have ⟨hd63_lo, hd63_hi⟩ := hd63_bnd
  sym_call (hsel_site 0x090 (by decide) (sp - 2016#64 + 1792#64) (sp - 2016#64) .full ns P (ds.getD 63 0#8))
  sym_open_inv as ⟨sel63, hsel63⟩
  have hjoin_zero :
      (ptsToU128 (sp - 2016#64 + 1472#64) .full (fe51Zero.l1 ++ fe51Zero.l0) ∗
       ptsToU128 (sp - 2016#64 + 1488#64) .full (fe51Zero.l3 ++ fe51Zero.l2) ∗
       ptsToU64 (sp - 2016#64 + 1504#64) .full fe51Zero.l4 ∗
       ptsToU128 (sp - 2016#64 + 1512#64) .full (fe51One.l1 ++ fe51One.l0) ∗
       ptsToU128 (sp - 2016#64 + 1528#64) .full (fe51One.l3 ++ fe51One.l2) ∗
       ptsToU64 (sp - 2016#64 + 1544#64) .full fe51One.l4 ∗
       ptsToU128 (sp - 2016#64 + 1552#64) .full (fe51One.l1 ++ fe51One.l0) ∗
       ptsToU128 (sp - 2016#64 + 1568#64) .full (fe51One.l3 ++ fe51One.l2) ∗
       ptsToU64 (sp - 2016#64 + 1584#64) .full fe51One.l4 ∗
       ptsToU128 (sp - 2016#64 + 1592#64) .full (fe51Zero.l1 ++ fe51Zero.l0) ∗
       ptsToU128 (sp - 2016#64 + 1608#64) .full (fe51Zero.l3 ++ fe51Zero.l2) ∗
       ptsToU64 (sp - 2016#64 + 1624#64) .full fe51Zero.l4) =
      ptsTo (sp - 2016#64 + 1472#64) .full (ed51Bytes fe51EdZero) := by
    rw [ptsTo_ed51_fields (sp - 2016#64 + 1472#64) .full fe51EdZero]
    dsimp only [fe51EdZero]
    rw [fe51Bytes_ptsToU128_eq (sp - 2016#64 + 1472#64) .full fe51Zero,
        fe51Bytes_ptsToU128_eq (sp - 2016#64 + 1472#64 + 40#64) .full fe51One,
        fe51Bytes_ptsToU128_eq (sp - 2016#64 + 1472#64 + 80#64) .full fe51One,
        fe51Bytes_ptsToU128_eq (sp - 2016#64 + 1472#64 + 120#64) .full fe51Zero]
    simp only [BitVec.add_assoc, Carbon.sepConj_assoc]; rfl
  have hsplit_ds63_norm := hsplit_ds63
  simp only [BitVec.add_assoc] at hsplit_ds63_norm
  sep_rw [hjoin_zero, ← hsplit_ds63_norm]
  sym_block; rw [htmp_eq]
  apply reaches_bind_regs; intro rbCall hrbCall
  sep_rw [pull_proj_call_atoms ctx rbCall (sp - 2016#64) 2480
    (sp - 2016#64 + 1632#64) (sp - 2016#64 + 1472#64) (sp - 2016#64 + 1792#64)
    .full .full fe51EdZero sel63]
  rw [hrbCall]; clear hrbCall rbCall
  refine step_edAddProjNiels
    (sp - 2016#64 + 1632#64) (sp - 2016#64 + 1472#64) (sp - 2016#64 + 1792#64)
    .full .full fe51EdZero sel63 edZero (edSignedSmul (ds.getD 63 0#8).toInt P)
    hcode (by decide) (by decide) (by decide)
    (nextPc := pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id + 0x0a8#64)
    (by rw [BitVec.add_assoc]; exact congrArg _ rfl)
    (sp_sub2016_align16 hsp_al hsp_bound) (by decide)
    (hadd_site 0x0a4 (by decide) _ _ _ _ _ _ _ _ _)
    rfl rfl rfl fe51EdZero_valid hsel63 hb_1632_160 hb_1472_160 hb_1792_160
    (fun rb0a8 hcs0a8 => ?_)
  dsimp only [edAddProjNielsSpec]
  sym_open_inv as ⟨comp63, hcomp63_raw⟩
  have hcomp63 : Completed51Valid comp63 (edZSmul (radix16Eval (ds.drop 63)) P) := by
    rwa [edZSmul_init_63 ds P hds_len hd63_bnd hon] at hcomp63_raw
  sym_block to 0x0ac
  apply reaches_bind_regs; intro rbLoop hloop_eq
  have hsimd0 : SimdCalleeSaved
      { x0 := ptPtr, x1 := scalarPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
        x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
        x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
        x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
        x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
      rbLoop := by
    rw [hloop_eq]; clear hloop_eq
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  have hloop := mul_scalar_loop_reaches 62 outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns
    comp63
    { x0 := ptPtr, x1 := scalarPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
      x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
      x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
      x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
      x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
    rbLoop hcode hdbl_site hmul_site hsel_site hadd_site (by decide) hon hns
    hds_len hds_bnds hds_eval hs_lt hcomp63 hout_bnd hsp_al hsp_bound
    (by rw [hloop_eq]) (by rw [hloop_eq]) (by rw [hloop_eq])
    (by rw [hloop_eq])
    (by rw [hloop_eq]; try rfl)
    (by rw [hloop_eq]) (by rw [hloop_eq]) hsimd0
  unfold mulScalarInv mulScalarPost at hloop
  dsimp only at hloop
  have hloop' := reaches_forget2_after4
    (EdwardsDefs.length_ed51Bytes fe51EdZero)
    (EdwardsDefs.length_projNiels51Bytes sel63) hloop
  refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hloop'
  sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar
