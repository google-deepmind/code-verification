/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.C25519V5EdCtEqDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import ProofLib.Arm64.V5

/-!
# Verification of `<EdwardsPoint as ConstantTimeEq>::ct_eq` (`EdwardsDecompCtEq`)

Proves `0-sorry` `AbiCallOk` contract `edwards_ct_eq_ctx_ok` for
`<EdwardsPoint as ConstantTimeEq>::ct_eq` in `LibsignalBinary` via ProofLib V5
(`MidProg` `wpProgCall` over `GeneratedLean.VDec.C25519V5EdCtEqDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (EdPoint fpMul natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide fe51Bytes fe51ToFp fe51WeakReduce fe51Quot mask51
  subtleBlackBoxU8Sym fe51MulSym subtleBlackBoxU8Spec subtleCtEq32Spec
  fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes packLimbs51ToBytes32
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  hwByte_shift_mask51 hwByte0_mask51 list_len32_expand
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ptsTo_ed51Bytes_eq Ed51Valid edwardsCtEqSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edwardsCtEqCallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (ed51Valid_ct_eq)
open GeneratedLean.VDec.C25519V5EdCtEqDecomp (
  c25519EdCtEq_cc c25519EdCtEq_ccEntries c25519EdCtEq_ccTable c25519EdCtEq_hints
  c25519EdCtEq_l1 c25519EdCtEq_no_tpidr
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5

private abbrev sliceCtEqAtom :=
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev ctEqAtom :=
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom

/-! ## 1. Callee Stack Certificate & V5 Specs -/

private def ctEqHintsStack : Arm64AtomHints :=
  { c25519EdCtEq_hints with
    maxCalleeStack := 224
    callees := c25519EdCtEq_hints.callees.map fun d =>
      { d with stackNeed := if d.sym == 0 then 224 else if d.sym == 1 then 64 else 16 } }

private theorem ctEqHintsStack_atom_ok :
    checkArm64Atom ctEqAtom c25519EdCtEq_ccTable ctEqHintsStack c25519EdCtEq_l1 = true := by
  decide +kernel

private theorem ctEqHintsStack_no_tpidr :
    checkAtomNoTpidr ctEqAtom ctEqHintsStack = true :=
  c25519EdCtEq_no_tpidr

private def fe51MulV4Spec (dst pA pB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun sret xs =>
      ⌜sret = dst ∧ xs = [pA, pB] ∧ Fe51Wide a ∧ Fe51Wide b ∧
        dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b))
    (fun _ _ =>
      (AtomSep.sepExists fun out =>
        ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo dst .full (fe51Bytes out)) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b))

private def subtleCtEq32V4Spec (pA pB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => ⌜xs = [pA, pB] ∧ bsA.length = 32 ∧ bsB.length = 32 ∧
      pA.toNat + 32 ≤ 2 ^ 64 ∧ pB.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo pA dqA bsA ∗ ptsTo pB dqB bsB)
    (fun _ rs => ⌜rs = [if (bsA == bsB) = true then 1#64 else 0#64]⌝ ∗ ptsTo pA dqA bsA ∗ ptsTo pB dqB bsB)

private def subtleBlackBoxU8V4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1 (fun _ => emp)
    (fun xs rs => match xs with | [x] => ⌜rs = [BitVec.zeroExtend 64 (BitVec.truncate 8 x)]⌝ | _ => ⌜False⌝)

private def edwardsCtEqV4Spec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 1
    (fun xs => ⌜xs = [ptrA, ptrB] ∧ Ed51Valid ptA P ∧ Ed51Valid ptB Q ∧
      ptrA.toNat + 160 ≤ 2 ^ 64 ∧ ptrB.toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsTo ptrA dqA (ed51Bytes ptA) ∗ ptsTo ptrB dqB (ed51Bytes ptB))
    (fun _ rs => ⌜rs = [if decide (P = Q) = true then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA (ed51Bytes ptA) ∗ ptsTo ptrB dqB (ed51Bytes ptB))

private def ctEqStackOf (s : SymId) : Nat :=
  if s == 0 then 224 else if s == 1 then 64 else if s == 2 then 16 else 512

private def ctEqExt (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun s =>
      if s == 0 then pl.symAddr fe51MulSym else if s == 1 then pl.atomAddr sliceCtEqAtom.id
      else if s == 2 then pl.symAddr subtleBlackBoxU8Sym else pl.atomAddr ctEqAtom.id
    calls := fun s ccId spec =>
      (s = 0 ∧ ccId = 1 ∧ ∃ dst pA pB dqA dqB a b, spec = fe51MulV4Spec dst pA pB dqA dqB a b) ∨
      (s = 1 ∧ ccId = 2 ∧ ∃ pA pB dqA dqB bsA bsB, spec = subtleCtEq32V4Spec pA pB dqA dqB bsA bsB) ∨
      (s = 2 ∧ ccId = 3 ∧ spec = subtleBlackBoxU8V4Spec)
    callsInd := fun _ _ _ => False
    callConvs := c25519EdCtEq_ccTable }

/-! ## 2. Pure & Separation-Logic Helpers -/

private theorem ed51Bytes_eq_fe51x4 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.X) ∗ ptsTo (p + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; rfl

private theorem fe51Bytes_eq_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 fe.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 fe.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) := by
  rw [Field51Base.ptsTo_fe51Bytes_eq]; rfl

private theorem fe51Bytes_eq_u64x5_off (p o0 o1 o2 o3 o4 : BitVec 64) (dq : Dfrac) (fe : Fe51)
    (h1 : o0 + 8#64 = o1 := by decide) (h2 : o0 + 16#64 = o2 := by decide)
    (h3 : o0 + 24#64 = o3 := by decide) (h4 : o0 + 32#64 = o4 := by decide) :
    ptsTo (p + o0) dq (fe51Bytes fe) =
      (ptsTo (p + o0) dq (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + o1) dq (Arm64.leBytes64 fe.l1) ∗
       ptsTo (p + o2) dq (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + o3) dq (Arm64.leBytes64 fe.l3) ∗
       ptsTo (p + o4) dq (Arm64.leBytes64 fe.l4)) := by
  subst h1 h2 h3 h4; simpa only [BitVec.add_assoc] using fe51Bytes_eq_u64x5 (p + o0) dq fe

private theorem ptr_off_bnd {N : Nat} {ptr : BitVec 64} (hb : ptr.toNat + N ≤ 2 ^ 64)
    {off sz : Nat} (hle : off + sz ≤ N := by omega) (hpos : 0 < sz := by omega) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hoff : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hadd : (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by rw [BitVec.toNat_add, hoff]; exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem pack32_v5_eq_natToLeBytes (fe : Fe51) (hw : Fe51Wide fe)
    (w : Fe51) (hw_eq : w = fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4)
    (q : BitVec 64) (hq_eq : q = fe51Quot w) (u0 u1 u2 u3 u4 : BitVec 64)
    (h0 : u0 = w.l0 + q * 19#64) (h1 : u1 = w.l1 + (u0 >>> 51))
    (h2 : u2 = w.l2 + (u1 >>> 51)) (h3 : u3 = w.l3 + (u2 >>> 51)) (h4 : u4 = w.l4 + (u3 >>> 51)) :
    [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
     (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
     ((bvInsertBits 3 29 ((u0 >>> 48).truncate 32) (u1.truncate 32)).zeroExtend 64).truncate 8,
     (u1 >>> 5).truncate 8, (u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
     (((u1 >>> 45 &&& 63#64).truncate 32 ||| (u2.truncate 32 <<< 6)).zeroExtend 64).truncate 8,
     (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8, (u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
     (((u2 >>> 50 &&& 1#64).truncate 32 ||| (u3.truncate 32 <<< 1)).zeroExtend 64).truncate 8,
     (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8, (u3 >>> 39).truncate 8,
     (((u3 >>> 47 &&& 15#64).truncate 32 ||| (u4.truncate 32 <<< 4)).zeroExtend 64).truncate 8,
     (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8, (u4 >>> 36).truncate 8,
     (u4 >>> 44 &&& 127#64).truncate 8] = natToLeBytes 32 (fe51ToFp fe) := by
  rw [← fe51ToBytesPure_eq_natToLeBytes hw]; subst hw_eq hq_eq
  dsimp only [fe51ToBytesPure, Field51Base.fe51CanonLimbs, Field51Base.fe51CanonFromWeak, packLimbs51ToBytes32]
  rw [← h0, ← h1, ← h2, ← h3, ← h4]; clear hw h0 h1 h2 h3 h4 fe
  simp only [List.cons.injEq, and_true]
  exact ⟨hwByte0_mask51 _,
    hwByte_shift_mask51 _ 8 (by decide), hwByte_shift_mask51 _ 16 (by decide),
    hwByte_shift_mask51 _ 24 (by decide), hwByte_shift_mask51 _ 32 (by decide),
    hwByte_shift_mask51 _ 40 (by decide), by dsimp only [bvInsertBits, mask51]; bv_solve,
    hwByte_shift_mask51 _ 5 (by decide), hwByte_shift_mask51 _ 13 (by decide),
    hwByte_shift_mask51 _ 21 (by decide), hwByte_shift_mask51 _ 29 (by decide),
    hwByte_shift_mask51 _ 37 (by decide), by dsimp only [mask51]; bv_solve,
    hwByte_shift_mask51 _ 2 (by decide), hwByte_shift_mask51 _ 10 (by decide),
    hwByte_shift_mask51 _ 18 (by decide), hwByte_shift_mask51 _ 26 (by decide),
    hwByte_shift_mask51 _ 34 (by decide), hwByte_shift_mask51 _ 42 (by decide), by dsimp only [mask51]; bv_solve,
    hwByte_shift_mask51 _ 7 (by decide), hwByte_shift_mask51 _ 15 (by decide),
    hwByte_shift_mask51 _ 23 (by decide), hwByte_shift_mask51 _ 31 (by decide),
    hwByte_shift_mask51 _ 39 (by decide), by dsimp only [mask51]; bv_solve,
    hwByte_shift_mask51 _ 4 (by decide), hwByte_shift_mask51 _ 12 (by decide),
    hwByte_shift_mask51 _ 20 (by decide), hwByte_shift_mask51 _ 28 (by decide),
    hwByte_shift_mask51 _ 36 (by decide), by dsimp only [mask51]; bv_solve⟩

private theorem zext64_trunc32_ushr51 (x : BitVec 64) :
    ((x >>> 51).truncate 32).zeroExtend 64 = x >>> 51 := by bv_solve

private theorem fe51_pack_exists (fe : Fe51) :
    ∃ (w : Fe51) (q u0 u1 u2 u3 u4 : BitVec 64),
      w = fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4 ∧
      ((fe.l0 &&& 2251799813685247#64) + (fe.l4 >>> 51) * 19#64 = w.l0) ∧
      ((fe.l1 &&& 2251799813685247#64) + (fe.l0 >>> 51) = w.l1) ∧
      ((fe.l2 &&& 2251799813685247#64) + (fe.l1 >>> 51) = w.l2) ∧
      ((fe.l3 &&& 2251799813685247#64) + (fe.l2 >>> 51) = w.l3) ∧
      ((fe.l4 &&& 2251799813685247#64) + (fe.l3 >>> 51) = w.l4) ∧
      q = fe51Quot w ∧
      ((w.l4 + (w.l3 + (w.l2 + (w.l1 + (w.l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = q) ∧
      ((q.truncate 32).zeroExtend 64 = q) ∧
      u0 = w.l0 + q * 19#64 ∧ u1 = w.l1 + (u0 >>> 51) ∧
      u2 = w.l2 + (u1 >>> 51) ∧ u3 = w.l3 + (u2 >>> 51) ∧ u4 = w.l4 + (u3 >>> 51) := by
  let w := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
  let q := fe51Quot w
  exact ⟨w, q, w.l0 + q * 19#64, w.l1 + (w.l0 + q * 19#64) >>> 51,
    w.l2 + (w.l1 + (w.l0 + q * 19#64) >>> 51) >>> 51,
    w.l3 + (w.l2 + (w.l1 + (w.l0 + q * 19#64) >>> 51) >>> 51) >>> 51,
    w.l4 + (w.l3 + (w.l2 + (w.l1 + (w.l0 + q * 19#64) >>> 51) >>> 51) >>> 51) >>> 51,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, zext64_trunc32_ushr51 _, rfl, rfl, rfl, rfl, rfl⟩

private theorem ct_eq_bb_and_combine (cx cy : Bool) :
    ((((if cy then (1#64 : BitVec 64) else 0#64).truncate 32 &&&
       (if cx then (1#64 : BitVec 64) else 0#64).truncate 32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if (cx && cy) then 1#64 else 0#64 := by cases cx <;> cases cy <;> rfl

private theorem uninit_40_eq_32_8 (b : BitVec 64) (off off32 : Nat)
    (hoff : off + 32 = off32 := by decide) :
    ptsToUninit (b + BitVec.ofNat 64 off) 40 =
      (ptsToUninit (b + BitVec.ofNat 64 off) 32 ∗ ptsToUninit (b + BitVec.ofNat 64 off32) 8) := by
  subst hoff
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using @ptsToUninit_add (b + BitVec.ofNat 64 off) 32 8 (by decide)

private theorem bupd_nat32_uninit (p : BitVec 64) (n : Nat) :
    ptsTo p .full (natToLeBytes 32 n) ⊢ |==> ptsToUninit p 32 :=
  AtomSep.IPM.ptsTo_reclaim_len 32 (by simp [natToLeBytes])

private theorem bupd_fe51_u64x5_uninit (p : BitVec 64) (fe : Fe51) :
    (ptsTo p .full (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + 8#64) .full (Arm64.leBytes64 fe.l1) ∗
     ptsTo (p + 16#64) .full (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + 24#64) .full (Arm64.leBytes64 fe.l3) ∗
     ptsTo (p + 32#64) .full (Arm64.leBytes64 fe.l4)) ⊢ |==> ptsToUninit p 40 := by
  rw [← fe51Bytes_eq_u64x5]; exact AtomSep.IPM.ptsTo_reclaim_len 40 (Field51Base.length_fe51Bytes fe)

private theorem bupd_fe51_u64x5_uninit_off (p o0 o1 o2 o3 o4 : BitVec 64) (fe : Fe51)
    (h1 : o0 + 8#64 = o1 := by decide) (h2 : o0 + 16#64 = o2 := by decide)
    (h3 : o0 + 24#64 = o3 := by decide) (h4 : o0 + 32#64 = o4 := by decide) :
    (ptsTo (p + o0) .full (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + o1) .full (Arm64.leBytes64 fe.l1) ∗
     ptsTo (p + o2) .full (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + o3) .full (Arm64.leBytes64 fe.l3) ∗
     ptsTo (p + o4) .full (Arm64.leBytes64 fe.l4)) ⊢ |==> ptsToUninit (p + o0) 40 := by
  rw [← fe51Bytes_eq_u64x5_off p o0 o1 o2 o3 o4 .full fe h1 h2 h3 h4]
  exact AtomSep.IPM.ptsTo_reclaim_len 40 (Field51Base.length_fe51Bytes fe)

private theorem wand_mp {A Q : SepProp} : (A ∗ (A -∗ Q)) ⊢ Q := by
  ipm enter as [hA, hW]; ipm goal apply hyp hW; ipm goal exact hA

private theorem wand_uncurry {A P Q : SepProp} (h : (A ∗ P) ⊢ Q) : P ⊢ (A -∗ Q) := by
  ipm enter as hP; ipm intro hA; ipm goal apply by h; ipm frame!

private theorem drop_pers_l {R P Q : SepProp} (h : P ⊢ Q) : (□ R ∗ P) ⊢ Q := by
  ipm enter as [_, hP]; ipm goal apply by h; ipm goal exact hP

private theorem sep_replace {A B Q : SepProp} (h : A ⊢ B) : (A ∗ (B -∗ Q)) ⊢ Q := by
  ipm enter as [hA, hW]; ipm have hB consuming hA by h; ipm goal apply hyp hW; ipm goal exact hB

private theorem bupd_replace {A B Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : A ⊢ |==> B) : (A ∗ (B -∗ Q)) ⊢ Q := by
  ipm enter as [hA, hW]; ipm update hB consuming hA by h; ipm goal apply hyp hW; ipm goal exact hB

private theorem ptsTo_eq_l {a : BitVec 64} {dq : Dfrac} {bs bs' : List (BitVec 8)} {F Q : SepProp}
    (heq : bs = bs') (h : (ptsTo a dq bs' ∗ F) ⊢ Q) : (ptsTo a dq bs ∗ F) ⊢ Q := heq ▸ h

private theorem wpOps_store_u8_alloca
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {baseN addrN : Nat} {bs : List (BitVec 8)} {b : BitVec 8} {F : SepProp}
    (hLen : bs.length = 32) (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 addrN)
    (hVal : envGet env valVar = .int .w8 b) (hBnd : baseN ≤ addrN ∧ addrN - baseN < 32)
    (hCont : (bs.set (addrN - baseN) b).length = 32 →
      (ptsTo (ab 0 + BitVec.ofNat 64 baseN) .full (bs.set (addrN - baseN) b) ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg ab onExit rest env k) :
    (ptsTo (ab 0 + BitVec.ofNat 64 baseN) .full bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg ab onExit
        (.store .w8 addrVar valVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_slice_u8_erased
    (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    (by rw [hAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hBnd.1])
    (by rw [hVal]; rfl) (hLen ▸ hBnd.2) (hCont (by rw [List.length_set, hLen]))

private theorem wpOps_load_u64_any
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addrN : Nat} {v : BitVec 64} {P : SepProp}
    (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 addrN)
    (hHas : P ⊢ ptsTo (ab 0 + BitVec.ofNat 64 addrN) .full (AsmCore.leBytes64 v) ∗
      (ptsTo (ab 0 + BitVec.ofNat 64 addrN) .full (AsmCore.leBytes64 v) -∗ P))
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg ab onExit
      rest (.int .w64 v :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg ab onExit
      (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans hHas (ProofLib.Core.V5.wpOps_load_slice_erased
    (A := progArch arm64V4Arch .erased prog ext cfg onExit) (off := 0)
    (by rw [hAddr, BitVec.add_zero]) (by simp) ?_)
  have hdec : Val.decodeLE .w64 (((AsmCore.leBytes64 v).drop 0).take 8) = .int .w64 v := by
    rw [List.drop_zero, List.take_of_length_le (by simp)]
    exact ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl
  rw [hdec]; exact Entails.trans wand_mp hCont

private theorem wpProgTerm_tailCall_bb
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {argVars : List VarId} {env : List Val} {v : BitVec 64} {Pre : SepProp}
    (hNone : prog.fns 2 = none) (hExt : arm64V4Arch.hasCall ext 2 3 subtleBlackBoxU8V4Spec)
    (hArg : envGetList env argVars = [.int .w64 v])
    (hCont : ∀ r0 : BitVec 64, (⌜r0 = (v.truncate 8).zeroExtend 64⌝ ∗ Pre) ⊢ tailPost [.int .w64 r0]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext blkId jump
      post tailPost (.tailCall 2 3 argVars) env := by
  refine ProofLib.Core.V5.wpProgTerm_tailCall_ext (A := arm64V4Arch)
    (spec := subtleBlackBoxU8V4Spec) (F := Pre) hNone hExt ?_ ?_
  · rw [hArg]; dsimp only [subtleBlackBoxU8V4Spec, mkV4GprSpec, matchGprList]
    ipm enter as hP; ipm goal split; { ipm goal pure }; ipm goal exact hP
  · intro rets; rw [hArg]; dsimp only [subtleBlackBoxU8V4Spec, mkV4GprSpec, matchGprList]
    refine matchGprList_sep_elim1 fun r0 => ?_
    ipm enter as [pure hr0, hP]; simp only [List.cons.injEq, and_true] at hr0
    ipm goal apply by hCont r0; ipm goal split; { ipm goal pure; exact hr0 }; ipm goal exact hP

private theorem ctEq_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit (pl.atomAddr sliceCtEqAtom.id) ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    Arm64ExtSound onExit ctx (ctEqExt pl) ctEqStackOf .sysv := by
  intro s cId c sig sp hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩ |
    ⟨rfl, rfl, pA, pB, dA, dB, bsA, bsB, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [ctEqExt, c25519EdCtEq_ccTable, c25519EdCtEq_ccEntries, List.find?, Option.map] at hCc
    injection hCc with hCc; subst hCc
  · refine fnSpecAt_of_abiCallOk_seam hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) (hmul_ok dst pA pB dA dB a b)
    · dsimp only [fe51MulV4Spec, mkV4SretSpec, mkV4GprSpec, fe51MulSpec, readCallConvArgs,
        Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, matchGprList, List.map, List.reverse, List.reverseAux]
      ipm enter as [pure hP, hMem]; rcases hP with ⟨h8, h01, hwA, hwB, hb1, hb2, hb3⟩
      simp only [List.cons.injEq, and_true] at h01
      ipm goal split; { ipm goal pure; exact ⟨h8, h01.1, h01.2, hwA, hwB, hb1, hb2, hb3⟩ }; ipm frame!
    · dsimp only [fe51MulV4Spec, mkV4GprSpec, mkV4SretSpec, fe51MulSpec, readCallConvArgs, readCallConvRets,
        Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, matchGprList, List.map, List.reverse, List.reverseAux]
      exact AtomSep.Entails.rfl
  · refine fnSpecAt_of_abiCallOk_seam hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) (hct_eq_ok pA pB dA dB bsA bsB)
    · dsimp only [subtleCtEq32V4Spec, mkV4GprSpec, subtleCtEq32Spec, readCallConvArgs,
        Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, matchGprList, List.map]
      ipm enter as [pure hP, hMem]; rcases hP with ⟨h01, hlA, hlB, hbA, hbB⟩
      simp only [List.cons.injEq, and_true] at h01
      ipm goal split; { ipm goal pure; exact ⟨h01.1, h01.2, hlA, hlB, hbA, hbB⟩ }; ipm frame!
    · dsimp only [subtleCtEq32V4Spec, mkV4GprSpec, subtleCtEq32Spec, readCallConvArgs, readCallConvRets,
        Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, matchGprList, List.map]
      ipm enter as [pure hRet, hMem]; ipm goal split; { ipm goal pure; simp [hRet] }; ipm frame!
  · refine fnSpecAt_of_abiCallOk_seam hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) hbb_ok
    · dsimp only [subtleBlackBoxU8V4Spec, mkV4GprSpec, subtleBlackBoxU8Spec, readCallConvArgs,
        Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, matchGprList, List.map]
      exact AtomSep.Entails.rfl
    · dsimp only [subtleBlackBoxU8V4Spec, mkV4GprSpec, subtleBlackBoxU8Spec, readCallConvArgs, readCallConvRets,
        Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, matchGprList, List.map]
      ipm enter as [pure hRet]; ipm goal pure; simp [hRet]

local macro "pull_bs " p:term:max b:term:max : tactic =>
  `(tactic| (
    ipm enter; v5_ipm_unpack
    ipm goal apply by wand_mp (A := ptsTo $p .full $b)
    ipm frame; ipm exit; refine drop_pers_l (wand_uncurry ?_)))

local macro "step_bs_u8 " h:ident : tactic =>
  `(tactic| (
    try prog_pure_n 64
    repeat (have htmp := $h; clear $h; refine wpOps_store_u8_alloca htmp rfl rfl (by decide) fun $h => ?_; clear htmp; try prog_pure_n 64)))

local macro "load_u64 " v:term : tactic =>
  `(tactic| refine wpOps_load_u64_any (v := $v) rfl (by ipm enter; v5_ipm_unpack; ipm frame; ipm intro hL; ipm frame!) ?_)

local macro "collapse_bs32 " hlen:ident hpf:term : tactic =>
  `(tactic| (
    refine ptsTo_eq_l (Eq.trans ?_ $hpf) ?_
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbs⟩ := list_len32_expand $hlen
      rw [hbs]; simp only [Nat.reduceSub, List.set]))

/-! ## 3. Public `AbiCallOk` Contract (`edwards_ct_eq_ctx_ok`) -/

set_option maxHeartbeats 400000 in
/-- Persistent-context `AbiCallOk` contract for `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
theorem edwards_ct_eq_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom pl)
    (hven_ct_eq :
      ∀ off ∈ edwardsCtEqCallOffsets,
        pl.veneerAt
          rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id
          off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id)
      ctx (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  have hvenL : ctx ⊢ AtomVeneersLoaded ctEqAtom pl := by
    ipm enter as [pers hctx]
    ipm goal apply by atomVeneersLoaded_of_relocs (fun r hr hkind => hven_ct_eq r.offset (by
      have hall : ∀ r ∈ ctEqAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
          r.offset ∈ edwardsCtEqCallOffsets := by decide
      exact hall r hr hkind))
    ipm goal pure
  have hAbi : AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx
      (V4CallSpec.toAbiSpec c25519EdCtEq_cc 512 (edwardsCtEqV4Spec ptrA ptrB dqA dqB ptA ptB P Q)) := by
    refine abiCallOk_of_singleMidFn_noTpidr (ext := ctEqExt pl) (stackOf := ctEqStackOf)
      (sym := 3) (ccId := 0) (cc := c25519EdCtEq_cc) (fn := c25519EdCtEq_l1)
      (spec := edwardsCtEqV4Spec ptrA ptrB dqA dqB ptA ptB P Q)
      (ctEq_extSound hmul_ok hct_eq_ok hbb_ok) rfl rfl ?_ ?_
    · intro envCtx _ _ _ hCalls
      refine arm64AtomBridge_abiLowerSoundTermNoTpidr onExit ctEqAtom pl ctx
        c25519EdCtEq_ccTable c25519EdCtEq_cc ctEqHintsStack c25519EdCtEq_l1 envCtx
        rfl (fun _ h => h) hcode hvenL ctEqHintsStack_atom_ok ctEqHintsStack_no_tpidr ?_
      intro desc calleeCc sig spec hMem hCc hSig hEnvCall
      simp only [ctEqHintsStack, c25519EdCtEq_hints, List.map, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩; have h := hCalls 0 1 calleeCc sig spec hCc hSig hEnvCall
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr fe51MulSym + 0#64) _; rw [BitVec.add_zero]; exact h
      · refine ⟨rfl, ?_⟩; have h := hCalls 1 2 calleeCc sig spec hCc hSig hEnvCall
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr sliceCtEqAtom.id + 0#64 + 0#64) _; rw [BitVec.add_zero, BitVec.add_zero]; exact h
      · refine ⟨rfl, ?_⟩; have h := hCalls 2 3 calleeCc sig spec hCc hSig hEnvCall
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr subtleBlackBoxU8Sym + 0#64) _; rw [BitVec.add_zero]; exact h
    · intro args
      dsimp only [edwardsCtEqV4Spec, mkV4GprSpec]
      ipm enter as hArgs
      ipm have ⟨a0, ⟨a1, [pure hArgsEq, [pure hP, [hA, hB]]]⟩⟩ consuming hArgs by ProofLib.Arm64.V5.matchGprList_2_elim
      subst hArgsEq; rcases hP with ⟨h01, hVA, hVB, hbndA, hbndB⟩
      simp only [List.cons.injEq, and_true] at h01; rcases h01 with ⟨rfl, rfl⟩
      ipm exit; prog_inline; intro ab _; dsimp only [List.map]; prog_enter
      rcases hVA.1 with ⟨hXA_t, hYA_t, hZA_t, _⟩; rcases hVB.1 with ⟨hXB_t, hYB_t, hZB_t, _⟩
      rw [show c25519EdCtEq_l1.allocas = [{ size := 224, align := 16 }] from rfl]
      dsimp only [midAllocaRes, midAllocaResAux, AllocaSlot.size]
      ipm enter as [[_, [hA, hB]], [pure hab224, [hAlloca, _]]]
      ipm have [hAX, [hAY, [hAZ, hAT]]] consuming hA by Entails.of_eq (ed51Bytes_eq_fe51x4 a0 dqA ptA)
      ipm have [hBX, [hBY, [hBZ, hBT]]] consuming hB by Entails.of_eq (ed51Bytes_eq_fe51x4 a1 dqB ptB)
      ipm exit
      prog_alloca_split (ab 0) into [40, 40, 32, 8, 32, 8, 32, 32]
      prog_steps
      -- Materialize the four 32-byte output buffers at `Op.call` (O(1) `ElimUninit`)
      ipm enter as [_, [[[[[[[[[hu0, [hu40, [hu80, [hu112, [hu120, [hu152, [hu160, hu192]]]]]]], hAX], hAY], hAZ], hAT], hBX], hBY], hBZ], hBT]]
      ipm update exists bs1, [pure hbs1_len, hbs1] from hyp hu80
      ipm update exists bs2, [pure hbs2_len, hbs2] from hyp hu120
      ipm update exists bs3, [pure hbs3_len, hbs3] from hyp hu160
      ipm update exists bs4, [pure hbs4_len, hbs4] from hyp hu192
      ipm exit
      -- Calls 1–2: x1z2 = A.X * B.Z (into +0), x2z1 = B.X * A.Z (into +40)
      prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0, a0, a1 + 80#64, dqA, dqB, ptA.X, ptB.Z, rfl⟩ :
          (ctEqExt pl).calls 0 1 (fe51MulV4Spec (ab 0) a0 (a1 + 80#64) dqA dqB ptA.X ptB.Z)) => _
      · exact ⟨rfl, rfl, hXA_t.toWide, hZB_t.toWide, by simpa using ptr_off_bnd hab224 (off := 0) (sz := 40),
          by simpa using ptr_off_bnd hbndA (off := 0) (sz := 40), ptr_off_bnd hbndB (off := 80) (sz := 40)⟩
      ipm enter as [[⟨x1z2, [pure hx1z2_p, hx1z2]⟩, hAB1], hRest1]; ipm exit
      prog_steps
      prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0 + 40#64, a1, a0 + 80#64, dqB, dqA, ptB.X, ptA.Z, rfl⟩ :
          (ctEqExt pl).calls 0 1 (fe51MulV4Spec (ab 0 + 40#64) a1 (a0 + 80#64) dqB dqA ptB.X ptA.Z)) => _
      · exact ⟨rfl, rfl, hXB_t.toWide, hZA_t.toWide, ptr_off_bnd hab224 (off := 40) (sz := 40),
          by simpa using ptr_off_bnd hbndB (off := 0) (sz := 40), ptr_off_bnd hbndA (off := 80) (sz := 40)⟩
      ipm enter as [[⟨x2z1, [pure hx2z1_p, hx2z1]⟩, hAB2], hRest2]; v5_ipm_unpack
      ipm have hx1L by Entails.of_eq (fe51Bytes_eq_u64x5 (ab 0) .full x1z2)
      ipm have hx2L by Entails.of_eq (fe51Bytes_eq_u64x5_off (ab 0) 40#64 48#64 56#64 64#64 72#64 .full x2z1)
      ipm exit
      obtain ⟨w1, q1, u1_0, u1_1, u1_2, u1_3, u1_4, hw1, hw1_0, hw1_1, hw1_2, hw1_3, hw1_4,
        hq1, hq1', hq1_z, hu1_0, hu1_1, hu1_2, hu1_3, hu1_4⟩ := fe51_pack_exists x1z2
      obtain ⟨w2, q2, u2_0, u2_1, u2_2, u2_3, u2_4, hw2, hw2_0, hw2_1, hw2_2, hw2_3, hw2_4,
        hq2, hq2', hq2_z, hu2_0, hu2_1, hu2_2, hu2_3, hu2_4⟩ := fe51_pack_exists x2z1
      -- Blocks 0–3: serialize x1z2 -> +80 (bs1) and x2z1 -> +120 (bs2)
      prog_steps 10
      prog_pure_n 18; simp only [zext64_trunc32_ushr51, hw1_0, hw1_1, hw1_2, hw1_3, hw1_4]
      prog_pure_n 11; simp only [hq1']
      prog_pure_n 11; simp only [hq1_z, ← hu1_0, ← hu1_1]
      pull_bs (ab 0 + 80#64) bs1
      have hlen1 := hbs1_len
      try prog_pure_n 64
      repeat ((first | (refine wpOps_store_u8_alloca hlen1 rfl rfl (by decide) fun _ => ?_; clear hlen1; rename_i hlen1) | prog_load); try prog_pure_n 64)
      prog_term; prog_term; prog_enter; simp only [← hu1_2]
      try prog_pure_n 64
      repeat ((first | (refine wpOps_store_u8_alloca hlen1 rfl rfl (by decide) fun _ => ?_; clear hlen1; rename_i hlen1) | prog_load); try prog_pure_n 64)
      prog_term; prog_term; prog_enter
      simp only [zext64_trunc32_ushr51, ← hu1_3, ← hu1_4, hw2_0, hw2_1, hw2_2, hw2_3, hw2_4, hq2', hq2_z, ← hu2_0] at hlen1 ⊢
      step_bs_u8 hlen1; clear hlen1
      collapse_bs32 hbs1_len (pack32_v5_eq_natToLeBytes x1z2 hx1z2_p.1.toWide w1 hw1 q1 hq1 u1_0 u1_1 u1_2 u1_3 u1_4 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4)
      simp only [← hu2_1]
      pull_bs (ab 0 + 120#64) bs2
      have hlen2 := hbs2_len
      step_bs_u8 hlen2
      prog_term; prog_term; prog_enter; simp only [← hu2_2, ← hu2_3, ← hu2_4] at hlen2 ⊢
      step_bs_u8 hlen2; clear hlen2
      collapse_bs32 hbs2_len (pack32_v5_eq_natToLeBytes x2z1 hx2z1_p.1.toWide w2 hw2 q2 hq2 u2_0 u2_1 u2_2 u2_3 u2_4 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4)
      -- Call 3: rx = subtle_ct_eq_32(+80, +120); reclaim +0..+159 for Y*Z multiplies
      prog_ext_call! (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 80#64, ab 0 + 120#64, .full, .full,
          natToLeBytes 32 (fe51ToFp x1z2), natToLeBytes 32 (fe51ToFp x2z1), rfl⟩) :
          (ctEqExt pl).calls 1 2 (subtleCtEq32V4Spec (ab 0 + 80#64) (ab 0 + 120#64) .full .full
            (natToLeBytes 32 (fe51ToFp x1z2)) (natToLeBytes 32 (fe51ToFp x2z1)))) => rx
      · exact ⟨rfl, by simp [natToLeBytes], by simp [natToLeBytes], ptr_off_bnd hab224 (off := 80) (sz := 32), ptr_off_bnd hab224 (off := 120) (sz := 32)⟩
      ipm enter as [[pure hrx_eq, [hx1b, hx2b]], hRest3]; simp only [List.cons.injEq, and_true] at hrx_eq; ipm exit
      have hrx_fp : rx = if (natToLeBytes 32 (fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z)) ==
          natToLeBytes 32 (fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))) = true then 1#64 else 0#64 := by
        rw [hrx_eq, hx1z2_p.2, hx2z1_p.2]
      prog_pure_n 9
      ipm enter; v5_ipm_unpack
      ipm goal apply by bupd_replace (bupd_fe51_u64x5_uninit (ab 0) x1z2); ipm frame; ipm intro hu0_40
      ipm goal apply by bupd_replace (bupd_fe51_u64x5_uninit_off (ab 0) 40#64 48#64 56#64 64#64 72#64 x2z1); ipm frame; ipm intro hu40_40
      ipm update hu80_32 by bupd_nat32_uninit (ab 0 + 80#64) (fe51ToFp x1z2)
      ipm update hu120_32 by bupd_nat32_uninit (ab 0 + 120#64) (fe51ToFp x2z1)
      ipm goal apply by sep_replace (Entails.of_eq (uninit_40_eq_32_8 (ab 0) 80 112).symm); ipm frame; ipm intro hu80_40
      ipm goal apply by sep_replace (Entails.of_eq (uninit_40_eq_32_8 (ab 0) 120 152).symm); ipm frame; ipm intro hu120_40
      ipm exit
      -- Calls 4–5: y1z2 = A.Y * B.Z (into +80), y2z1 = B.Y * A.Z (into +120)
      prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0 + 80#64, a0 + 40#64, a1 + 80#64, dqA, dqB, ptA.Y, ptB.Z, rfl⟩ :
          (ctEqExt pl).calls 0 1 (fe51MulV4Spec (ab 0 + 80#64) (a0 + 40#64) (a1 + 80#64) dqA dqB ptA.Y ptB.Z)) => _
      · exact ⟨rfl, rfl, hYA_t.toWide, hZB_t.toWide, ptr_off_bnd hab224 (off := 80) (sz := 40),
          ptr_off_bnd hbndA (off := 40) (sz := 40), ptr_off_bnd hbndB (off := 80) (sz := 40)⟩
      ipm enter as [[⟨y1z2, [pure hy1z2_p, hy1z2]⟩, hAB4], hRest4]; ipm exit
      prog_pure_n 6
      prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0 + 120#64, a1 + 40#64, a0 + 80#64, dqB, dqA, ptB.Y, ptA.Z, rfl⟩ :
          (ctEqExt pl).calls 0 1 (fe51MulV4Spec (ab 0 + 120#64) (a1 + 40#64) (a0 + 80#64) dqB dqA ptB.Y ptA.Z)) => _
      · exact ⟨rfl, rfl, hYB_t.toWide, hZA_t.toWide, ptr_off_bnd hab224 (off := 120) (sz := 40),
          ptr_off_bnd hbndB (off := 40) (sz := 40), ptr_off_bnd hbndA (off := 80) (sz := 40)⟩
      ipm enter as [[⟨y2z1, [pure hy2z1_p, hy2z1]⟩, hAB5], hRest5]; v5_ipm_unpack
      ipm have hy1L by Entails.of_eq (fe51Bytes_eq_u64x5_off (ab 0) 80#64 88#64 96#64 104#64 112#64 .full y1z2)
      ipm have hy2L by Entails.of_eq (fe51Bytes_eq_u64x5_off (ab 0) 120#64 128#64 136#64 144#64 152#64 .full y2z1)
      v5_ipm_unpack; ipm exit; refine drop_pers_l ?_
      obtain ⟨w3, q3, u3_0, u3_1, u3_2, u3_3, u3_4, hw3, hw3_0, hw3_1, hw3_2, hw3_3, hw3_4,
        hq3, hq3', hq3_z, hu3_0, hu3_1, hu3_2, hu3_3, hu3_4⟩ := fe51_pack_exists y1z2
      obtain ⟨w4, q4, u4_0, u4_1, u4_2, u4_3, u4_4, hw4, hw4_0, hw4_1, hw4_2, hw4_3, hw4_4,
        hq4, hq4', hq4_z, hu4_0, hu4_1, hu4_2, hu4_3, hu4_4⟩ := fe51_pack_exists y2z1
      -- Blocks 3–6: serialize y1z2 -> +160 (bs3) and y2z1 -> +192 (bs4)
      prog_pure_n 1; load_u64 y1z2.l3; prog_pure_n 2; load_u64 y1z2.l4
      prog_pure_n 3; load_u64 y1z2.l0; prog_pure_n 2; load_u64 y1z2.l1; prog_pure_n 18; load_u64 y1z2.l2
      prog_pure_n 18; simp only [zext64_trunc32_ushr51, hw3_0, hw3_1, hw3_2, hw3_3, hw3_4]
      prog_pure_n 11; simp only [hq3']
      prog_pure_n 11; simp only [hq3_z, ← hu3_0, ← hu3_1]
      pull_bs (ab 0 + 160#64) bs3
      have hlen3 := hbs3_len
      try prog_pure_n 64
      repeat (
        (first
          | (refine wpOps_store_u8_alloca hlen3 rfl rfl (by decide) fun _ => ?_; clear hlen3; rename_i hlen3)
          | load_u64 y2z1.l0 | load_u64 y2z1.l1 | load_u64 y2z1.l4)
        try prog_pure_n 64)
      prog_term; prog_term; prog_enter; simp only [← hu3_2]
      try prog_pure_n 64
      repeat (
        (first
          | (refine wpOps_store_u8_alloca hlen3 rfl rfl (by decide) fun _ => ?_; clear hlen3; rename_i hlen3)
          | load_u64 y2z1.l2 | load_u64 y2z1.l3)
        try prog_pure_n 64)
      prog_term; prog_term; prog_enter
      simp only [zext64_trunc32_ushr51, ← hu3_3, ← hu3_4, hw4_0, hw4_1, hw4_2, hw4_3, hw4_4, hq4'] at hlen3 ⊢
      step_bs_u8 hlen3; clear hlen3
      collapse_bs32 hbs3_len (pack32_v5_eq_natToLeBytes y1z2 hy1z2_p.1.toWide w3 hw3 q3 hq3 u3_0 u3_1 u3_2 u3_3 u3_4 hu3_0 hu3_1 hu3_2 hu3_3 hu3_4)
      simp only [hq4_z, ← hu4_0, ← hu4_1]
      pull_bs (ab 0 + 192#64) bs4
      have hlen4 := hbs4_len
      step_bs_u8 hlen4
      prog_term; prog_term; prog_enter; simp only [← hu4_2, ← hu4_3, ← hu4_4] at hlen4 ⊢
      step_bs_u8 hlen4; clear hlen4
      collapse_bs32 hbs4_len (pack32_v5_eq_natToLeBytes y2z1 hy2z1_p.1.toWide w4 hw4 q4 hq4 u4_0 u4_1 u4_2 u4_3 u4_4 hu4_0 hu4_1 hu4_2 hu4_3 hu4_4)
      -- Call 6: ry = subtle_ct_eq_32(+160, +192), then tail-call black_box(rx & ry)
      prog_ext_call! (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 160#64, ab 0 + 192#64, .full, .full,
          natToLeBytes 32 (fe51ToFp y1z2), natToLeBytes 32 (fe51ToFp y2z1), rfl⟩) :
          (ctEqExt pl).calls 1 2 (subtleCtEq32V4Spec (ab 0 + 160#64) (ab 0 + 192#64) .full .full
            (natToLeBytes 32 (fe51ToFp y1z2)) (natToLeBytes 32 (fe51ToFp y2z1)))) => ry
      · exact ⟨rfl, by simp [natToLeBytes], by simp [natToLeBytes], ptr_off_bnd hab224 (off := 160) (sz := 32), ptr_off_bnd hab224 (off := 192) (sz := 32)⟩
      ipm enter as [[pure hry_eq, [hy1b, hy2b]], hRest6]; simp only [List.cons.injEq, and_true] at hry_eq; ipm exit
      prog_pure_n 4; prog_term
      refine wpProgTerm_tailCall_bb rfl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) rfl fun r0 => ?_
      ipm enter as [pure hr0, hMem]; v5_ipm_unpack
      ipm goal apply by bupd_replace (bupd_fe51_u64x5_uninit_off (ab 0) 80#64 88#64 96#64 104#64 112#64 y1z2); ipm frame; ipm intro hu80_40
      ipm goal apply by bupd_replace (bupd_fe51_u64x5_uninit_off (ab 0) 120#64 128#64 136#64 144#64 152#64 y2z1); ipm frame; ipm intro hu120_40
      ipm have [hu80_32, hu112_8] consuming hu80_40 by Entails.of_eq (uninit_40_eq_32_8 (ab 0) 80 112)
      ipm have [hu120_32, hu152_8] consuming hu120_40 by Entails.of_eq (uninit_40_eq_32_8 (ab 0) 120 152)
      ipm update hu160_32 by bupd_nat32_uninit (ab 0 + 160#64) (fe51ToFp y1z2)
      ipm update hu192_32 by bupd_nat32_uninit (ab 0 + 192#64) (fe51ToFp y2z1)
      ipm update intro
      ipm goal apply by sep_replace (Entails.of_eq (ed51Bytes_eq_fe51x4 a0 dqA ptA).symm); ipm frame; ipm intro hA_all
      ipm goal apply by sep_replace (Entails.of_eq (ed51Bytes_eq_fe51x4 a1 dqB ptB).symm); ipm frame; ipm intro hB_all
      dsimp only [matchGprList]
      ipm goal split right [hA_all, hB_all]
      · ipm goal split; { ipm goal pure; exact hab224 }
        ipm goal split right []; { ipm frame! }; ipm goal pure
      · ipm goal split
        · ipm goal pure; simp only [List.cons.injEq, and_true]
          rw [hr0, hrx_fp, hry_eq, hy1z2_p.2, hy2z1_p.2, ct_eq_bb_and_combine, ed51Valid_ct_eq hVA hVB]
        · ipm frame!
  refine AtomSep.AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec c25519EdCtEq_cc 512
      (edwardsCtEqV4Spec ptrA ptrB dqA dqB ptA ptB P Q)) (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hAbi
  · dsimp only [edwardsCtEqSpec, V4CallSpec.toAbiSpec, edwardsCtEqV4Spec, mkV4GprSpec,
      readCallConvArgs, c25519EdCtEq_cc, Arm64Loc.readMachineRegs, matchGprList, List.map]
    ipm enter as [pure hP, hMem]; rcases hP with ⟨hx0, hx1, hVA, hVB, hbA, hbB⟩
    ipm goal split; { ipm goal pure; exact ⟨by simp [AtomSep.MachineRegs.readGpr, hx0, hx1], hVA, hVB, hbA, hbB⟩ }; ipm frame!
  · dsimp only [edwardsCtEqSpec, V4CallSpec.toAbiSpec, edwardsCtEqV4Spec, mkV4GprSpec, readCallConvArgs,
      readCallConvRets, c25519EdCtEq_cc, Arm64Loc.readMachineRegs, matchGprList, List.map]
    ipm enter as [pure hRet, hMem]; simp only [List.cons.injEq, and_true, AtomSep.MachineRegs.readGpr] at hRet
    ipm goal split; { ipm goal pure; exact hRet }; ipm frame!

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq
