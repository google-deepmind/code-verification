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
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Shared Invariant & Even-Digit Loop for `EdwardsBasepointTable::mul_base` (`EdwardsMulBaseLoop`)

Proves the epilogue, even-digit loop (`i = 0..31` on `ds[2*i]`), and `mul_by_pow_2(..., 4)`
transition (`+0x13c..+0x288`) of `EdwardsBasepointTable::mul_base` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edBasepoint edOnCurve edAdd edSmul leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 fe51Bytes fe51One)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid completed51Bytes AffineNiels51 affineNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edAddAffineNielsSpec affineLookupSelectSpec edwardsMulByPow2Spec
  iterEdDouble edSignedSmul affineNielsTableBytes basepointRadix16TableBytes
  AffineNielsTable8 BasepointRadix16Table32
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (radix16Eval)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edSignedSmul_eq_edZSmul edZSmul_eq_edSmul edZSmul_add edZSmul_mul iterEdDouble_edZSmul
  oddRadix16Sum evenRadix16Sum radix16Eval_odd_even_split
  completed51_as_ed51_valid ptsTo_ed51_fields ptsTo_completed51_fields
  ed51Bytes_ptsToSimd_eq ptsTo_flatMap_split_at ptsTo_bytes_split_at reaches_forget_head
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edBasepoint edOnCurve_edSmul
)
open LibsignalBinary.Generated.Crypto (
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)

/-- Call-site byte offsets in `EdwardsBasepointTable::mul_base`. -/
@[expose] def mulBaseCallOffsets : List Nat :=
  [0x38, 0xb4, 0xc4, 0xd4, 0xe4, 0xf4, 0x104, 0x14c, 0x1bc, 0x1cc, 0x1dc, 0x1ec, 0x1fc, 0x20c]

/-- Low 64-bit preservation of AAPCS64 callee-saved SIMD registers `d8..d15` plus unspilled `x27`. -/
@[expose] def SimdCalleeSaved (a b : MachineRegs) : Prop :=
  b.x27 = a.x27 ∧
  b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
  b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
  b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
  b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
  b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
  b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
  b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
  b.simd.v15.truncate 64 = a.simd.v15.truncate 64

theorem simdCalleeSaved_refl (a : MachineRegs) : SimdCalleeSaved a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rbExp →
      Reaches onExit pc (C ∗ regsOwn rbMid ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rbExp ∗ R) post :=
  h rbExp rfl

theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  have hl : ∀ v : BitVec 128, (Arm64.leBytes128 v).length = 16 := fun _ => by simp [Arm64.leBytes128]
  dsimp only [ptsToU128]
  rw [Carbon.ptsTo_append (by simp [hl]), hl]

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

theorem ptsToUninit_160_split40 (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 40 ∗ ptsToUninit (ptr + 40#64) 40 ∗
       ptsToUninit (ptr + 80#64) 40 ∗ ptsToUninit (ptr + 120#64) 40) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 120) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 40) (n := 40) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem ptsToUninit_160_split32 (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 32 ∗ ptsToUninit (ptr + 32#64) 32 ∗
       ptsToUninit (ptr + 64#64) 32 ∗ ptsToUninit (ptr + 96#64) 32 ∗
       ptsToUninit (ptr + 128#64) 32) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 128) (n := 32) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 96) (n := 32) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 64) (n := 32) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 32) (n := 32) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem sp768_x29_sub120 (sp : BitVec 64) :
    (sp - 96#64) - 120#64 = (sp - 768#64) + 552#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem sp_sub96_sub672 (sp : BitVec 64) :
    (sp - 96#64) - 672#64 = sp - 768#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem ptsToUninit_768_frame (b : BitVec 64) :
    ptsToUninit b 768 =
      (ptsToUninit b 64 ∗ ptsToUninit (b + 64#64) 160 ∗ ptsToUninit (b + 224#64) 8 ∗
       ptsToUninit (b + 232#64) 160 ∗ ptsToUninit (b + 392#64) 160 ∗
       ptsToUninit (b + 552#64) 120 ∗ ptsToUninit (b + 672#64) 16 ∗
       ptsToUninit (b + 688#64) 8 ∗ ptsToUninit (b + 696#64) 8 ∗
       ptsToUninit (b + 704#64) 16 ∗ ptsToUninit (b + 720#64) 16 ∗
       ptsToUninit (b + 736#64) 16 ∗ ptsToUninit (b + 752#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := b) (m := 752) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 736) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 720) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 704) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 696) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 688) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 672) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 552) (n := 120) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 392) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 232) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 224) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 64) (n := 160) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem reaches_forget1_after4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D R : SepProp} {a1 : BitVec 64} {bs1 : List (BitVec 8)} {n1 : Nat}
    {post : BitVec 64 → SepProp}
    (h1 : bs1.length = n1)
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsToUninit a1 n1 ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo a1 .full bs1 ∗ R) post := by
  have hp1 : (A ∗ B ∗ C ∗ D ∗ ptsTo a1 .full bs1 ∗ R) ⊢
      (ptsTo a1 .full bs1 ∗ (A ∗ B ∗ C ∗ D ∗ R)) := by sep_perm
  refine Reaches.mono_pre hp1 (reaches_forget_head h1 ?_)
  exact Reaches.mono_pre (by sep_perm) h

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

private theorem pow256_lt_256 (i : Nat) (hi : i < 32) : 256 ^ i < 2 ^ 256 := by
  have hle : 256 ^ i ≤ 256 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (256 : Nat) ^ 31 < 2 ^ 256 := by decide
  omega

theorem digit_step_eq (d : BitVec 8) (i : Nat) (acc : Int)
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hi : i < 32) :
    edAdd (edZSmul acc edBasepoint)
      (edSignedSmul d.toInt (edSmul (256 ^ i) edBasepoint)) =
    edZSmul (acc + d.toInt * (256 ^ i : Int)) edBasepoint := by
  have hp256 := pow256_lt_256 i hi
  have hd_abs : d.toInt.natAbs < 2 ^ 256 := by omega
  have hon_sub := edOnCurve_edSmul hp256 edOnCurve_edBasepoint
  rw [edSignedSmul_eq_edZSmul hd_abs hon_sub,
      ← edZSmul_eq_edSmul hp256 edOnCurve_edBasepoint,
      ← edZSmul_mul d.toInt (256 ^ i : Nat) edOnCurve_edBasepoint,
      ← edZSmul_add acc _ edOnCurve_edBasepoint]
  rfl

theorem length_affineNielsTableBytes_of_table8 {ns : List AffineNiels51} {Q : EdPoint}
    (h : AffineNielsTable8 ns Q) : (affineNielsTableBytes ns).length = 960 := by
  unfold affineNielsTableBytes
  rw [EdwardsMulMath.length_flatMap_const _ _ 120 (fun _ _ => EdwardsDefs.length_affineNiels51Bytes _), h.1]

theorem with_ctx_entails {onExit : ProcessOutcome → Prop}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hP : ctx ⊢ P)
    (hk : Reaches onExit pc (ctx ∗ P ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine Reaches.mono_pre ?_ hk
  refine Carbon.Entails.trans (Carbon.sepConj_mono_left R (Carbon.Entails.of_eq (Carbon.pers_dup ctx))) ?_
  rw [Carbon.sepConj_assoc]
  exact Carbon.sepConj_mono_right ctx (Carbon.sepConj_mono_left R hP)

theorem drop_discarded_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) {R : SepProp}
    {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ R) post) :
    Reaches onExit pc (A ∗ ptsTo addr .discarded bs ∗ R) post :=
  Reaches.mono_pre (Carbon.sepConj_mono_right A (Carbon.sepConj_elim_right (ptsTo addr .discarded bs) R)) h

/-- Loop spatial invariant for `EdwardsBasepointTable::mul_base`. -/
@[expose] def mulBaseInv (_pl : LinkPlacement) (ctx : SepProp)
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes ds : List (BitVec 8)) (_tabs : List (List AffineNiels51))
    (hPt : Ed51Point) (rbOrig rb : MachineRegs) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 768#64) 928 ∗
  ptsToUninit (rbOrig.sp - 768#64 + 232#64) 160 ∗
  ptsToUninit (rbOrig.sp - 768#64 + 392#64) 160 ∗
  ptsToUninit (rbOrig.sp - 768#64 + 552#64) 120 ∗
  ptsTo (rbOrig.sp - 768#64) .full ds ∗
  ptsTo (rbOrig.sp - 768#64 + 64#64) .full (ed51Bytes hPt) ∗
  ptsToUninit (rbOrig.sp - 768#64 + 224#64) 8 ∗
  ptsTo (rbOrig.sp - 768#64 + 672#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
  ptsToU64 (rbOrig.sp - 768#64 + 688#64) .full rbOrig.x28 ∗
  ptsToUninit (rbOrig.sp - 768#64 + 696#64) 8 ∗
  ptsTo (rbOrig.sp - 768#64 + 704#64) .full (Arm64.leBytes64 rbOrig.x26 ++ Arm64.leBytes64 rbOrig.x25) ∗
  ptsTo (rbOrig.sp - 768#64 + 720#64) .full (Arm64.leBytes64 rbOrig.x24 ++ Arm64.leBytes64 rbOrig.x23) ∗
  ptsTo (rbOrig.sp - 768#64 + 736#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
  ptsTo (rbOrig.sp - 768#64 + 752#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
  ptsToUninit outPtr 160 ∗
  ptsTo scalarPtr dqScalar sBytes

/-- Function postcondition for `EdwardsBasepointTable::mul_base`. -/
@[expose] def mulBasePost (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes : List (BitVec 8)) (rbOrig : MachineRegs) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rbOrig.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rbOrig.sp 1696 ∗
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo scalarPtr dqScalar sBytes

set_option maxHeartbeats 400000 in
theorem mul_base_from_244_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (hPt : Ed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hds_len : ds.length = 64)
    (hhPt : Ed51Valid hPt (edSmul (leBytesToNat sBytes) edBasepoint))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 768 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hsp : rb.sp = rbOrig.sp - 768#64)
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x244#64)
      (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb)
      (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig) := by
  unfold mulBaseInv mulBasePost
  have hrb : rb = { rb with x19 := outPtr, sp := rbOrig.sp - 768#64 } := by
    cases rb; dsimp only at hx19 hsp; subst hx19 hsp; rfl
  rw [hrb]; clear hrb
  obtain ⟨hx27, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd
  have hcode' := hcode
  rw [ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full hPt,
      ptsToUninit_160_split32 outPtr]
  simp only [BitVec.add_assoc]
  sym_block
  apply reaches_bind_regs; intro rbExit hrbExit
  rw [ptsTo_pair128_eq outPtr .full,
      ptsTo_pair128_eq (outPtr + 32#64) .full,
      ptsTo_pair128_eq (outPtr + 64#64) .full,
      ptsTo_pair128_eq (outPtr + 96#64) .full,
      ptsTo_pair128_eq (outPtr + 128#64) .full]
  simp only [BitVec.add_assoc]
  have hjoin_64 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full hPt).symm
  have hjoin_out := (ed51Bytes_ptsToSimd_eq outPtr .full hPt).symm
  simp only [BitVec.add_assoc] at hjoin_64
  sep_rw [hjoin_64, hjoin_out]
  refine Reaches.bupd_left
    (Q := StackBelow (rbOrig.sp - 768#64) 928 ∗
          ptsToUninit (rbOrig.sp - 768#64) 768 ∗
          ctx ∗ regsOwn rbExit ∗
          ptsTo outPtr .full (ed51Bytes hPt) ∗
          ptsTo scalarPtr dqScalar sBytes)
    (by
      rw [ptsToUninit_768_frame (rbOrig.sp - 768#64)]
      dsimp only [ptsToU64]
      sep_frame <;> simp [hds_len, EdwardsDefs.length_ed51Bytes, Arm64.leBytes64])
    (Carbon.Reaches.free_stack_frame_uninit_eq hsp_bnd (by rfl : 928 + 768 = 1696) ?_)
  rw [hrbExit]
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rbOrig.x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rbOrig.sp 1696 ∗
        ptsTo outPtr .full (ed51Bytes hPt) ∗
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
      (Carbon.pure_sepConj_intro_left hhPt Carbon.Entails.rfl)
      (Carbon.sepExists_intro
        (fun y => ⌜Ed51Valid y (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗ ptsTo outPtr .full (ed51Bytes y)) hPt)

theorem even_w32_lsb0_eq (j : Fin 32) :
    (BitVec.ofNat 64 (2 * j.val)).getLsbD 0 = false := by
  decide +revert

theorem odd_w32_lsb0_eq (j : Fin 32) :
    (BitVec.ofNat 64 (2 * j.val) + 1#64).getLsbD 0 = true := by
  decide +revert

set_option maxHeartbeats 400000 in
theorem mul_base_even_step_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (idx : Nat) (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (hPt : Ed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hsel : ∀ off ∈ mulBaseCallOffsets, ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId 0))
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ off ∈ mulBaseCallOffsets, ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3add" false))
        ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ off ∈ mulBaseCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hidx : idx < 32)
    (htabs : BasepointRadix16Table32 tabs)
    (htab_ctx : ctx ⊢ ptsTo
      (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
      .discarded (basepointRadix16TableBytes tabs))
    (htab_bnd : (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id).toNat + 30720 ≤ 2 ^ 48)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hhPt : Ed51Valid hPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds idx) edBasepoint))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 768 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
    (hx21 : rb.x21 = rbOrig.sp - 768#64 + 232#64)
    (hx22 : rb.x22 = rbOrig.sp - 768#64 + 392#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 (2 * idx))
    (hx24 : rb.x24 = rbOrig.sp - 768#64 + 232#64)
    (hx25 : rb.x25 = 960#64)
    (hx26 : rb.x26 = rbOrig.sp - 768#64)
    (hx29 : rb.x29 = rbOrig.sp - 96#64)
    (hsp : rb.sp = rbOrig.sp - 768#64)
    (hsimd : SimdCalleeSaved rbOrig rb)
    (hdone : idx = 31 → ∀ nextPt rbNext,
      Ed51Valid nextPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 32) edBasepoint) →
      rbNext.x19 = outPtr →
      rbNext.sp = rbOrig.sp - 768#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x244#64)
        (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs nextPt rbOrig rbNext)
        (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig))
    (hcont : idx < 31 → ∀ nextPt rbNext,
      Ed51Valid nextPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (idx + 1)) edBasepoint) →
      rbNext.x19 = outPtr →
      rbNext.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id →
      rbNext.x21 = rbOrig.sp - 768#64 + 232#64 →
      rbNext.x22 = rbOrig.sp - 768#64 + 392#64 →
      rbNext.x23 = BitVec.ofNat 64 (2 * (idx + 1)) →
      rbNext.x24 = rbOrig.sp - 768#64 + 232#64 →
      rbNext.x25 = 960#64 →
      rbNext.x26 = rbOrig.sp - 768#64 →
      rbNext.x29 = rbOrig.sp - 96#64 →
      rbNext.sp = rbOrig.sp - 768#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x1a0#64)
        (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs nextPt rbOrig rbNext)
        (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig)) :
    Reaches onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x1a0#64)
      (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb)
      (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig) := by
  unfold mulBaseInv
  let tableAddr := pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id
  have hrb : rb = { rb with
      x19 := outPtr, x20 := tableAddr, x21 := rbOrig.sp - 768#64 + 232#64,
      x22 := rbOrig.sp - 768#64 + 392#64, x23 := BitVec.ofNat 64 (2 * idx),
      x24 := rbOrig.sp - 768#64 + 232#64, x25 := 960#64, x26 := rbOrig.sp - 768#64,
      x29 := rbOrig.sp - 96#64, sp := rbOrig.sp - 768#64 } := by
    cases rb; dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp; rfl
  rw [hrb]; clear hrb
  have hsel_eq : (rbOrig.sp - 96#64) - 120#64 = (rbOrig.sp - 768#64) + 552#64 := sp768_x29_sub120 rbOrig.sp
  have htab_i : AffineNielsTable8 (tabs.getD idx []) (edSmul (256 ^ idx) edBasepoint) :=
    htabs.2 idx hidx
  have hon_sub : edOnCurve (edSmul (256 ^ idx) edBasepoint) = true :=
    edOnCurve_edSmul (pow256_lt_256 idx hidx) edOnCurve_edBasepoint
  have hsz_tabs : ∀ t ∈ tabs, (affineNielsTableBytes t).length = 960 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hgd : tabs.getD j [] = tabs[j]'hj := by simp [List.getD, List.getElem?_eq_getElem hj]
    rw [← hgd]
    exact length_affineNielsTableBytes_of_table8 (htabs.2 j (by rw [htabs.1] at hj; exact hj))
  have hsplit_tab := ptsTo_flatMap_split_at tableAddr .discarded tabs affineNielsTableBytes [] 960 idx
    hsz_tabs (by rw [htabs.1]; omega) (by dsimp only [tableAddr]; rw [htabs.1]; omega)
  have hsp0_bnd : (rbOrig.sp - 768#64).toNat + ds.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 768 ≤ rbOrig.sp.toNat; omega),
        hds_len, BitVec.toNat_ofNat]
    have := rbOrig.sp.isLt; omega
  have hsplit_ds := ptsTo_bytes_split_at (rbOrig.sp - 768#64) .full ds (2 * idx) (by rw [hds_len]; omega) hsp0_bnd
  rw [hsplit_ds]
  sym_branch hbr_odd
  · exfalso
    have h := even_w32_lsb0_eq ⟨idx, hidx⟩
    dsimp only at h
    rw [h] at hbr_odd
    cases hbr_odd
  · sym_block
    sym_branch hbr_hs
    · exfalso
      have hlt64 : ¬ (64#64 ≤ BitVec.ofNat 64 (2 * idx)) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat]; change ¬ (64 ≤ (2 * idx) % 2 ^ 64); omega
      exact hlt64 (of_decide_eq_true hbr_hs)
    · sym_block; rw [hsel_eq]
      have hmadd : tableAddr + (BitVec.ofNat 64 (2 * idx) >>> 1) * 960#64 =
          tableAddr + BitVec.ofNat 64 (idx * 960) :=
        congrArg (tableAddr + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ushiftRight,
            BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          have hdiv : ((2 * idx) % 2 ^ 64) / 2 = idx := by omega
          rw [hdiv])
      rw [hmadd]
      have hd_bnd := hds_bnds (2 * idx) (by omega)
      have hsub_bnd : (tableAddr + BitVec.ofNat 64 (idx * 960)).toNat + 960 ≤ 2 ^ 64 := by
        dsimp only [tableAddr] at htab_bnd ⊢
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hm1 : (idx * 960) % 2 ^ 64 = idx * 960 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, Nat.mod_eq_of_lt (by omega)]
        omega
      have hslice_ctx : ctx ⊢ ptsTo (tableAddr + BitVec.ofNat 64 (idx * 960)) .discarded
          (affineNielsTableBytes (tabs.getD idx [])) :=
        Carbon.Entails.trans htab_ctx (by unfold basepointRadix16TableBytes; rw [hsplit_tab]; sep_cancel)
      refine with_ctx_entails hslice_ctx ?_
      have hctx_elim :
          (ctx ∗ ptsTo (tableAddr + BitVec.ofNat 64 (idx * 960)) .discarded
            (affineNielsTableBytes (tabs.getD idx []))) ⊢ ctx :=
        Carbon.sepConj_elim_left _ _
      have hcode_slice := Carbon.Entails.trans hctx_elim hcode
      sym_call (AbiCallOk.mono_ctx hctx_elim
        (hsel 0x1bc (by decide) (rbOrig.sp - 768#64 + 552#64) (tableAddr + BitVec.ofNat 64 (idx * 960))
          .discarded (tabs.getD idx []) (edSmul (256 ^ idx) edBasepoint) (ds.getD (2 * idx) 0#8)))
      clear hcode_slice hctx_elim
      sym_open_inv as ⟨selPt, hsel_val⟩
      try simp only [Carbon.sepConj_assoc]
      refine drop_discarded_slice (tableAddr + BitVec.ofNat 64 (idx * 960))
        (affineNielsTableBytes (tabs.getD idx [])) ?_
      sep_rw [← hsplit_ds]
      sym_block; rw [hsel_eq]
      sym_call (hadd_aff 0x1cc (by decide) (rbOrig.sp - 768#64 + 392#64) (rbOrig.sp - 768#64 + 64#64)
        (rbOrig.sp - 768#64 + 552#64) .full .full hPt selPt
        (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds idx) edBasepoint)
        (edSignedSmul (ds.getD (2 * idx) 0#8).toInt (edSmul (256 ^ idx) edBasepoint)))
      sym_open_inv as ⟨comp, hcomp_val⟩
      rw [ptsTo_completed51_fields (rbOrig.sp - 768#64 + 392#64) .full comp,
          ptsToUninit_160_split40 (rbOrig.sp - 768#64 + 232#64)]
      simp only [BitVec.add_assoc]
      have ⟨⟨hwX, hwY, hwZ, hwT⟩, _⟩ := hcomp_val
      sym_block
      sym_call (hmul 0x1dc (by decide) (rbOrig.sp - 768#64 + 232#64) (rbOrig.sp - 768#64 + 392#64) (rbOrig.sp - 768#64 + 512#64) .full .full comp.X comp.T)
      sym_open_inv as ⟨X', hX't, hX'fp⟩
      sym_block
      sym_call (hmul 0x1ec (by decide) (rbOrig.sp - 768#64 + 272#64) (rbOrig.sp - 768#64 + 432#64) (rbOrig.sp - 768#64 + 472#64) .full .full comp.Y comp.Z)
      sym_open_inv as ⟨Y', hY't, hY'fp⟩
      sym_block
      sym_call (hmul 0x1fc (by decide) (rbOrig.sp - 768#64 + 312#64) (rbOrig.sp - 768#64 + 472#64) (rbOrig.sp - 768#64 + 512#64) .full .full comp.Z comp.T)
      sym_open_inv as ⟨Z', hZ't, hZ'fp⟩
      sym_block
      sym_call (hmul 0x20c (by decide) (rbOrig.sp - 768#64 + 352#64) (rbOrig.sp - 768#64 + 392#64) (rbOrig.sp - 768#64 + 432#64) .full .full comp.X comp.Y)
      sym_open_inv as ⟨T', hT't, hT'fp⟩
      let nextPt : Ed51Point := ⟨X', Y', Z', T'⟩
      have hnext_val : Ed51Valid nextPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (idx + 1)) edBasepoint) := by
        have h0 := completed51_as_ed51_valid hcomp_val hX't hX'fp hY't hY'fp hZ't hZ'fp hT't hT'fp
        have halg : edAdd (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds idx) edBasepoint)
            (edSignedSmul (ds.getD (2 * idx) 0#8).toInt (edSmul (256 ^ idx) edBasepoint)) =
            edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (idx + 1)) edBasepoint := by
          rw [digit_step_eq (ds.getD (2 * idx) 0#8) idx _ hd_bnd hidx, evenRadix16Sum, Int.add_assoc]
        rwa [halg] at h0
      have hjoin_next := (ptsTo_ed51_fields (rbOrig.sp - 768#64 + 232#64) .full nextPt).symm
      simp only [BitVec.add_assoc] at hjoin_next
      sep_rw [hjoin_next]
      rw [ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 232#64) .full nextPt,
          ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full hPt]
      simp only [BitVec.add_assoc]
      sym_block
      have hjoin_comp := (ptsTo_completed51_fields (rbOrig.sp - 768#64 + 392#64) .full comp).symm
      have hjoin_232 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 232#64) .full nextPt).symm
      have hjoin_64 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full nextPt).symm
      simp only [BitVec.add_assoc] at hjoin_comp hjoin_232 hjoin_64
      sep_rw [hjoin_comp, hjoin_232, hjoin_64]
      sym_branch hbr_ne64
      · sym_branch hbr_odd2
        · sym_block
          sym_branch hbr_eq64
          · have hidx31 : idx = 31 := by
              have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_eq64)
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
            subst hidx31
            apply reaches_bind_regs; intro rbNext hnext
            have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
              rw [hnext]; clear hnext
              simp only [csp_simd_iff, SimdCalleeSaved] at *
              simp only [*, and_self]
            have hr := hdone rfl nextPt rbNext hnext_val (by rw [hnext]) (by rw [hnext]) hsimd_next
            unfold mulBaseInv at hr
            have hr' := reaches_forget3_after3
              (EdwardsDefs.length_ed51Bytes nextPt)
              (EdwardsDefs.length_completed51Bytes comp)
              (EdwardsDefs.length_affineNiels51Bytes selPt) hr
            exact Reaches.conseq (by sep_perm) (fun _ => Carbon.Entails.rfl) hr'
          · have hidx_lt31 : idx < 31 := by
              have hne31 : idx ≠ 31 := fun h31 => by
                subst h31; exact absurd hbr_eq64 (by decide)
              omega
            apply reaches_bind_regs; intro rbNext hnext
            have hx23_next : BitVec.ofNat 64 (2 * idx) + 2#64 = BitVec.ofNat 64 (2 * (idx + 1)) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
              rw [hnext]; clear hnext
              simp only [csp_simd_iff, SimdCalleeSaved] at *
              simp only [*, and_self]
            have hr := hcont hidx_lt31 nextPt rbNext hnext_val
              (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
              (by rw [hnext]; exact hx23_next)
              (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
              hsimd_next
            unfold mulBaseInv at hr
            have hr' := reaches_forget3_after3
              (EdwardsDefs.length_ed51Bytes nextPt)
              (EdwardsDefs.length_completed51Bytes comp)
              (EdwardsDefs.length_affineNiels51Bytes selPt) hr
            exact Reaches.conseq (by sep_perm) (fun _ => Carbon.Entails.rfl) hr'
        · exfalso
          have h := odd_w32_lsb0_eq ⟨idx, hidx⟩
          dsimp only at h
          rw [h] at hbr_odd2
          cases hbr_odd2
      · exfalso
        have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hbr_ne64)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

theorem mul_base_even_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rem : Nat) (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (hPt : Ed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hsel : ∀ off ∈ mulBaseCallOffsets, ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId 0))
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ off ∈ mulBaseCallOffsets, ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3add" false))
        ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ off ∈ mulBaseCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hrem : rem < 32)
    (htabs : BasepointRadix16Table32 tabs)
    (htab_ctx : ctx ⊢ ptsTo
      (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
      .discarded (basepointRadix16TableBytes tabs))
    (htab_bnd : (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id).toNat + 30720 ≤ 2 ^ 48)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hds_eval : radix16Eval ds = (leBytesToNat sBytes : Int))
    (hs_lt : leBytesToNat sBytes < 2 ^ 255)
    (hhPt : Ed51Valid hPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (31 - rem)) edBasepoint))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 768 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
    (hx21 : rb.x21 = rbOrig.sp - 768#64 + 232#64)
    (hx22 : rb.x22 = rbOrig.sp - 768#64 + 392#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 (2 * (31 - rem)))
    (hx24 : rb.x24 = rbOrig.sp - 768#64 + 232#64)
    (hx25 : rb.x25 = 960#64)
    (hx26 : rb.x26 = rbOrig.sp - 768#64)
    (hx29 : rb.x29 = rbOrig.sp - 96#64)
    (hsp : rb.sp = rbOrig.sp - 768#64)
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x1a0#64)
      (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb)
      (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig) := by
  induction rem generalizing hPt rb with
  | zero =>
    refine mul_base_even_step_reaches 31 outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb
      hcode hsel hadd_aff hmul (by decide) htabs htab_ctx htab_bnd hds_len hds_bnds hhPt hout_bnd hsp_al hsp_bnd
      hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp hsimd ?_ (fun h => absurd h (by decide))
    intro _ nextPt rbNext hval hx19' hsp' hsimd'
    have hval' : Ed51Valid nextPt (edSmul (leBytesToNat sBytes) edBasepoint) := by
      rwa [radix16Eval_odd_even_split ds hds_len, hds_eval,
           edZSmul_eq_edSmul (by omega) edOnCurve_edBasepoint] at hval
    exact mul_base_from_244_reaches outPtr scalarPtr dqScalar sBytes ds tabs nextPt rbOrig rbNext
      hcode hds_len hval' hout_bnd hsp_al hsp_bnd hx19' hsp' hsimd'
  | succ rem' ih =>
    refine mul_base_even_step_reaches (31 - (rem' + 1)) outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb
      hcode hsel hadd_aff hmul (by omega) htabs htab_ctx htab_bnd hds_len hds_bnds hhPt hout_bnd hsp_al hsp_bnd
      hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp hsimd (fun h => by omega) ?_
    intro _ nextPt rbNext hval hx19' hx20' hx21' hx22' hx23' hx24' hx25' hx26' hx29' hsp' hsimd'
    have heq_idx : 31 - (rem' + 1) + 1 = 31 - rem' := by omega
    rw [heq_idx] at hval hx23'
    exact ih nextPt rbNext (by omega) hval hx19' hx20' hx21' hx22' hx23' hx24' hx25' hx26' hx29' hsp' hsimd'

set_option maxHeartbeats 400000 in
theorem mul_base_from_13c_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (hPt : Ed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hpow2 : ∀ dst src dIn p P k,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          0x14c (.sym "_RNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2" false))
        ctx (edwardsMulByPow2Spec dst src dIn p P k))
    (hsel : ∀ off ∈ mulBaseCallOffsets, ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId 0))
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ off ∈ mulBaseCallOffsets, ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3add" false))
        ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ off ∈ mulBaseCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (htabs : BasepointRadix16Table32 tabs)
    (htab_ctx : ctx ⊢ ptsTo
      (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
      .discarded (basepointRadix16TableBytes tabs))
    (htab_bnd : (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id).toNat + 30720 ≤ 2 ^ 48)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hds_eval : radix16Eval ds = (leBytesToNat sBytes : Int))
    (hs_lt : leBytesToNat sBytes < 2 ^ 255)
    (hhPt : Ed51Valid hPt (edZSmul (oddRadix16Sum ds 32) edBasepoint))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 768 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
    (hx21 : rb.x21 = rbOrig.sp - 768#64 + 232#64)
    (hx29 : rb.x29 = rbOrig.sp - 96#64)
    (hsp : rb.sp = rbOrig.sp - 768#64)
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x13c#64)
      (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb)
      (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig) := by
  unfold mulBaseInv
  let tableAddr := pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id
  have hrb : rb = { rb with
      x19 := outPtr, x20 := tableAddr, x21 := rbOrig.sp - 768#64 + 232#64,
      x29 := rbOrig.sp - 96#64, sp := rbOrig.sp - 768#64 } := by
    cases rb; dsimp only at hx19 hx20 hx21 hx29 hsp; subst hx19 hx20 hx21 hx29 hsp; rfl
  rw [hrb]; clear hrb
  sym_block
  sym_call (hpow2 (rbOrig.sp - 768#64 + 392#64) (rbOrig.sp - 768#64 + 64#64) .full
    hPt (edZSmul (oddRadix16Sum ds 32) edBasepoint) 4)
  sym_open_inv as ⟨powPt, hpow_val⟩
  have hpow_eq : iterEdDouble 4 (edZSmul (oddRadix16Sum ds 32) edBasepoint) =
      edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 0) edBasepoint := by
    rw [iterEdDouble_edZSmul 4 _ edOnCurve_edBasepoint]; simp [evenRadix16Sum]
  rw [hpow_eq] at hpow_val
  rw [ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 392#64) .full powPt,
      ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full hPt]
  simp only [BitVec.add_assoc]
  sym_block to 0x1a0
  apply reaches_bind_regs; intro rbNext hnext
  have hjoin_392 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 392#64) .full powPt).symm
  have hjoin_64 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full powPt).symm
  simp only [BitVec.add_assoc] at hjoin_392 hjoin_64
  sep_rw [hjoin_392, hjoin_64]
  have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
    rw [hnext]; clear hnext
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  have hloop := mul_base_even_loop_reaches 31 outPtr scalarPtr dqScalar sBytes ds tabs
    powPt rbOrig rbNext hcode hsel hadd_aff hmul (by decide) htabs htab_ctx htab_bnd
    hds_len hds_bnds hds_eval hs_lt hpow_val hout_bnd hsp_al hsp_bnd
    (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
    (by rw [hnext]) (by rw [hnext]) (by rw [hnext]; rfl) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
    hsimd_next
  unfold mulBaseInv at hloop
  have hloop' := reaches_forget1_after4 (EdwardsDefs.length_ed51Bytes powPt) hloop
  exact Reaches.conseq (by sep_perm) (fun _ => Carbon.Entails.rfl) hloop'

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop
