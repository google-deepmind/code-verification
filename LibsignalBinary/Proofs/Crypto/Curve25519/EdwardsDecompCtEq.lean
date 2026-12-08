/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.EdwardsCtEqDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2

/-!
# Verification of `<EdwardsPoint as ConstantTimeEq>::ct_eq` (`EdwardsDecompCtEq`)

Proves `0-sorry` `AbiCallOk` contracts `edwards_ct_eq_ctx_ok`, `edwards_ct_eq_atom_ok`, and
`edwards_ct_eq_sym_ok` for `<EdwardsPoint as ConstantTimeEq>::ct_eq` in `LibsignalBinary`,
via ProofLib V2 verified decompilation (`GeneratedLean.VDec.EdwardsCtEqDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Common (EdPoint fpMul natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq Fe51Wide fe51ToFp
  fe51WeakReduce fe51Quot packLimbs51ToBytes32
  subtleBlackBoxU8Sym fe51MulSym ctEqCallOffsets
  subtleBlackBoxU8Spec subtleCtEq32Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  subtle_black_box_u8_atom_ok subtle_ct_eq_32_atom_ok umaddl_ushr51_19
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid edwardsCtEqSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edwardsCtEqSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (ed51Valid_ct_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  c2_readArgs c_readRets1 atomVeneersLoaded_of_offsets
  subtleBlackBoxU8CallSpec subtleBlackBoxU8_fnSpecAt
  wpOps_call_fe51Mul wpOps_call_subtleCtEq32
  fe51Bytes_eq_u64x5 fe51_split_off fe51_join_off
  lit_mask51 zext64_19 zext64_trunc32_19 trunc8_trunc32 trunc8_zext64 trunc32_zext64
  fe51_pack_eq_natToLeBytes uninit32_split_q4 uninit8_split_bytes_off
  ptsTo_join8_off ptsTo_join_q4 pack32_plain_eq
)

abbrev mulAtom :=
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
abbrev sliceCtEqAtom :=
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
abbrev bbAtom :=
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
abbrev ctEqAtom :=
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom

/-- Call-site byte offsets of `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
@[expose] def edwardsCtEqCallOffsets : List Nat :=
  [0x28, 0x38, 0x32c, 0x340, 0x350, 0x640, 0x65c]

/-! ## 1. V2 Framing, Memory Splitting, & Packing Helpers -/

private def edwardsCtEqCallSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint) : CallSpec :=
  CallSpec.fn2 (stackNeed := 512)
    (pre := fun x0 x1 =>
      ⌜x0 = ptrA ∧ x1 = ptrB ∧ Ed51Valid ptA P ∧ Ed51Valid ptB Q ∧
        ptrA.toNat + 160 ≤ 2 ^ 64 ∧ ptrB.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo ptrA dqA (ed51Bytes ptA) ∗ ptsTo ptrB dqB (ed51Bytes ptB))
    (post := fun _ _ ret =>
      ⌜ret = if decide (P = Q) then 1#64 else 0#64⌝ ∗
      ptsTo ptrA dqA (ed51Bytes ptA) ∗ ptsTo ptrB dqB (ed51Bytes ptB))

private theorem ct_eq_relocs_mem :
    ∀ r ∈ ctEqAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ edwardsCtEqCallOffsets := by
  decide

private theorem ctEq_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqIR
      (CallSig.c 2 1 512 .sysv).argLocs (CallSig.c 2 1 512 .sysv).retLocs = true := by
  decide

private theorem ctEq_chkCall_mul (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).checkCall
      (some 1) 3 0 (CallSig.sret 2 224 .sysv) false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symSimdSig 1).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem ctEq_chkCall_ctEq32 (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).checkCall
      (some 2) 2 1 (CallSig.c 2 1 64 .sysv) false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symSimdSig 2).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem ctEq_chkTail_bb (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).checkTailCall
      0 1 ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symRetCount 0
          ((CallSig.c 1 1 16 .sysv).retLocs.length -
            ((VDec.V2.CallCfg.ofFn pl
              GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
              GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symSimdSig 0).2))
      (CallSig.c 1 1 16 .sysv)
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symSimdSig 0).1
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symSimdSig 0).2 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkTailCall, VDec.V2.CallCfg.symRetCount,
    VDec.V2.CallCfg.symSimdSig, VDec.V2.symSigOfSigs, CallSig.c]; rfl

private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 224 ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ 224 := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have hoff : off < 2 ^ 64 := by omega
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ed51_field_bnd {p : BitVec 64} (hp : p.toNat + 160 ≤ 2 ^ 64)
    {off : Nat} (hle : off + 40 ≤ 160 := by decide) :
    (p + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  have hoff : off < 2 ^ 64 := by omega
  have h1 : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ed51Bytes_eq_fe51x4 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.X) ∗ ptsTo (p + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; rfl

private theorem bupd_fe51_uninit (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 := by
  have hlen : (fe51Bytes fe).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
  exact hlen ▸ ptsTo_uninit_of_full p (fe51Bytes fe)

private theorem bupd_bytes32_uninit (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p 32 :=
  hlen ▸ ptsTo_uninit_of_full p bs

private theorem ctEq_alloca_split (b : BitVec 64) :
    ptsToUninit b 224 ⊢
      ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗
      ptsToUninit (b + 80#64) 32 ∗ ptsToUninit (b + 112#64) 8 ∗
      ptsToUninit (b + 120#64) 32 ∗ ptsToUninit (b + 152#64) 8 ∗
      ptsToUninit (b + 160#64) 32 ∗ ptsToUninit (b + 192#64) 32 := by
  refine Entails.of_eq ?_
  rw [show (224 : Nat) = 40 + (40 + (32 + (8 + (32 + (8 + (32 + 32)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem join_uninit_32_8_off (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 32 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 32)) 8 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 40 := by
  refine Entails.of_eq ?_
  have h := (@ptsToUninit_add (b + BitVec.ofNat 64 off) 32 8 (by decide)).symm
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem ctEq_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 32 ∗ ptsToUninit (b + 192#64) 32 ⊢
    ptsToUninit b 224 := by
  refine Entails.of_eq ?_
  rw [show (224 : Nat) = 40 + (40 + (40 + (40 + (32 + 32)))) from rfl]
  iterate 5 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem uninit32_split_q4_off (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 32 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 8)) 8 ∗
      ptsToUninit (b + BitVec.ofNat 64 (off + 16)) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 24)) 8 := by
  have h := uninit32_split_q4 (b + BitVec.ofNat 64 off)
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem ptsTo_join_q4_off (b : BitVec 64) (off : Nat) (q0 q1 q2 q3 : List (BitVec 8))
    (h0 : q0.length = 8) (h1 : q1.length = 8) (h2 : q2.length = 8) (h3 : q3.length = 8) :
    ptsTo (b + BitVec.ofNat 64 off) .full q0 ∗ ptsTo (b + BitVec.ofNat 64 (off + 8)) .full q1 ∗
      ptsTo (b + BitVec.ofNat 64 (off + 16)) .full q2 ∗ ptsTo (b + BitVec.ofNat 64 (off + 24)) .full q3 ⊢
    ptsTo (b + BitVec.ofNat 64 off) .full (q0 ++ q1 ++ q2 ++ q3) := by
  have h := ptsTo_join_q4 (b + BitVec.ofNat 64 off) q0 q1 q2 q3 h0 h1 h2 h3
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem natToLeBytes_32_len (n : Nat) : (natToLeBytes 32 n).length = 32 := by
  simp [natToLeBytes]

private theorem bv32_zero_or_l (x : BitVec 32) : 0#32 ||| x = x := BitVec.zero_or

private theorem ct_eq_bb_and_combine (cx cy : Bool) :
    (((((if cy then (1#64 : BitVec 64) else 0#64).truncate 32) &&&
       (((if cx then (1#64 : BitVec 64) else 0#64).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if (cx && cy) then 1#64 else 0#64 := by
  cases cx <;> cases cy <;> rfl

/-- Fold a 32-byte `ptsTo (b + off) .full [32 bytes]` into `natToLeBytes 32 (fe51ToFp fe)`. -/
private theorem pack32_fe51_ent (b : BitVec 64) (off : Nat) (fe : Fe51) (hw : Fe51Wide fe) :
    let w := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let q := fe51Quot w
    let u0 := w.l0 + q * 19#64
    let u1 := w.l1 + (u0 >>> 51)
    let u2 := w.l2 + (u1 >>> 51)
    let u3 := w.l3 + (u2 >>> 51)
    let u4 := w.l4 + (u3 >>> 51)
    ptsTo (b + BitVec.ofNat 64 off) .full
      ([u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
        (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
        (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
          ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
        (u1 >>> 5).truncate 8] ++
       [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
        ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
        (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
       [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
        ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
        (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
       [(u3 >>> 39).truncate 8,
        ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
        (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
        (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8]) ⊢
      ptsTo (b + BitVec.ofNat 64 off) .full (natToLeBytes 32 (fe51ToFp fe)) := by
  intro w q u0 u1 u2 u3 u4
  refine Entails.of_eq ?_
  rw [pack32_plain_eq u0 u1 u2 u3 u4, fe51_pack_eq_natToLeBytes fe hw]

/-! ## 2. Public `AbiCallOk` Contracts (`edwards_ct_eq_ctx_ok`, `edwards_ct_eq_atom_ok`, `edwards_ct_eq_sym_ok`) -/

/-- Persistent-context `AbiCallOk` contract for `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
theorem edwards_ct_eq_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (hven_ct_eq :
      ∀ off ∈ edwardsCtEqCallOffsets, pl.veneerAt ctEqAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  have hvenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ctEqAtom pl :=
    atomVeneersLoaded_of_offsets edwardsCtEqCallOffsets ct_eq_relocs_mem hven_ct_eq
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr ctEqAtom.id)
      (edwardsCtEqCallSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      ctEqAtom
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqIR
      (edwardsCtEqCallSpec ptrA ptrB dqA dqB ptA ptB P Q)
      224 hcode hvenL
      GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_decompiled
      ?_
      (hstack := by dsimp only [edwardsCtEqCallSpec, CallSpec.fn2, CallSig.c,
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints])
      (hnonnull := by decide)
      (hchkShape := ctEq_chkShape)
    dsimp only [edwardsCtEqCallSpec]
    v2_start as [#hctx [[%hp [hA hB]] halloca]]
    rcases hp with ⟨rfl, rfl, hVA, hVB, hbndA, hbndB⟩
    rcases hVA.1 with ⟨hXA_t, hYA_t, hZA_t, _⟩
    rcases hVB.1 with ⟨hXB_t, hYB_t, hZB_t, _⟩
    have hab224 : (allocaBase 0).toNat + 224 ≤ Arm64.USER_VA_LIMIT := (hab 0 224 rfl).2
    have hchkM := ctEq_chkCall_mul pl
    have hchkC := ctEq_chkCall_ctEq32 pl
    have hchkT := ctEq_chkTail_bb pl
    have haddrM : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symAddr 1 =
        pl.symAddr fe51MulSym := rfl
    have haddrC : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG
        GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqHints 224 .sysv).symAddr 2 =
        pl.atomAddr sliceCtEqAtom.id := by
      exact BitVec.add_zero _
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a0 dqA ptA)) with [hA] as [hAX [hAY [hAZ hAT]]]
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a1 dqB ptB)) with [hB] as [hBX [hBY [hBZ hBT]]]
    iDestruct (ctEq_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha40 [ha80 [ha112 [ha120 [ha152 [ha160 ha192]]]]]]]
    -- B0: x1z2 = A.X * B.Z, x2z1 = B.X * A.Z
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_0
    v2_steps_flat
    iApply (wpOps_call_fe51Mul dqA dqB haddrM hchkM hmul_ok hXA_t.toWide hZB_t.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨by simpa using ab_slot_bnd hab224 (off := 0) (sz := 40),
      by simpa using ed51_field_bnd hbndA (off := 0), ed51_field_bnd hbndB (off := 80)⟩
    iSplitL []; · iExact hctx
    iFrame [ha0 hAX hBZ]
    iIntros x1z2 %hx1z2_p hx1z2 hAX hBZ
    v2_steps_flat
    iApply (wpOps_call_fe51Mul dqB dqA haddrM hchkM hmul_ok hXB_t.toWide hZA_t.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab224 (off := 40) (sz := 40),
      by simpa using ed51_field_bnd hbndB (off := 0), ed51_field_bnd hbndA (off := 80)⟩
    iSplitL []; · iExact hctx
    iFrame [ha40 hBX hAZ]
    iIntros x2z1 %hx2z1_p hx2z1 hBX hAZ
    -- Split x1z2, x2z1, and byte buffers at +80 and +120 for inlined to_bytes (B0..B6)
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full x1z2)) with [hx1z2] as
      [hx1_0 [hx1_1 [hx1_2 [hx1_3 hx1_4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 40 x2z1) with [hx2z1] as
      [hx2_0 [hx2_1 [hx2_2 [hx2_3 hx2_4]]]]
    iDestruct (uninit32_split_q4_off (allocaBase 0) 80) with [ha80] as [hq80 [hq88 [hq96 hq104]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 80) with [hq80] as
      [hb80 [hb81 [hb82 [hb83 [hb84 [hb85 [hb86 hb87]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 88) with [hq88] as
      [hb88 [hb89 [hb90 [hb91 [hb92 [hb93 [hb94 hb95]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 96) with [hq96] as
      [hb96 [hb97 [hb98 [hb99 [hb100 [hb101 [hb102 hb103]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 104) with [hq104] as
      [hb104 [hb105 [hb106 [hb107 [hb108 [hb109 [hb110 hb111]]]]]]]
    iDestruct (uninit32_split_q4_off (allocaBase 0) 120) with [ha120] as [hq120 [hq128 [hq136 hq144]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 120) with [hq120] as
      [hb120 [hb121 [hb122 [hb123 [hb124 [hb125 [hb126 hb127]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 128) with [hq128] as
      [hb128 [hb129 [hb130 [hb131 [hb132 [hb133 [hb134 hb135]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 136) with [hq136] as
      [hb136 [hb137 [hb138 [hb139 [hb140 [hb141 [hb142 hb143]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 144) with [hq144] as
      [hb144 [hb145 [hb146 [hb147 [hb148 [hb149 [hb150 hb151]]]]]]]
    v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_1; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_2; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_3; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_4; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_5; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_6; v2_steps_flat
    -- Rejoin x1z2 and x2z1 bytes and fold to natToLeBytes 32
    iDestruct (ptsTo_join8_off (allocaBase 0) 80 _ _ _ _ _ _ _ _) with
      [hb80 hb81 hb82 hb83 hb84 hb85 hb86 hb87] as hq80
    iDestruct (ptsTo_join8_off (allocaBase 0) 88 _ _ _ _ _ _ _ _) with
      [hb88 hb89 hb90 hb91 hb92 hb93 hb94 hb95] as hq88
    iDestruct (ptsTo_join8_off (allocaBase 0) 96 _ _ _ _ _ _ _ _) with
      [hb96 hb97 hb98 hb99 hb100 hb101 hb102 hb103] as hq96
    iDestruct (ptsTo_join8_off (allocaBase 0) 104 _ _ _ _ _ _ _ _) with
      [hb104 hb105 hb106 hb107 hb108 hb109 hb110 hb111] as hq104
    iDestruct (ptsTo_join_q4_off (allocaBase 0) 80 _ _ _ _ rfl rfl rfl rfl) with
      [hq80 hq88 hq96 hq104] as hbs_x1
    iDestruct (ptsTo_join8_off (allocaBase 0) 120 _ _ _ _ _ _ _ _) with
      [hb120 hb121 hb122 hb123 hb124 hb125 hb126 hb127] as hq120
    iDestruct (ptsTo_join8_off (allocaBase 0) 128 _ _ _ _ _ _ _ _) with
      [hb128 hb129 hb130 hb131 hb132 hb133 hb134 hb135] as hq128
    iDestruct (ptsTo_join8_off (allocaBase 0) 136 _ _ _ _ _ _ _ _) with
      [hb136 hb137 hb138 hb139 hb140 hb141 hb142 hb143] as hq136
    iDestruct (ptsTo_join8_off (allocaBase 0) 144 _ _ _ _ _ _ _ _) with
      [hb144 hb145 hb146 hb147 hb148 hb149 hb150 hb151] as hq144
    iDestruct (ptsTo_join_q4_off (allocaBase 0) 120 _ _ _ _ rfl rfl rfl rfl) with
      [hq120 hq128 hq136 hq144] as hbs_x2
    -- Rejoin x1z2 and x2z1 fe51 slots early
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full x1z2).symm) with
      [hx1_0 hx1_1 hx1_2 hx1_3 hx1_4] as hx1z2
    iDestruct (fe51_join_off (allocaBase 0) 40 x2z1) with [hx2_0 hx2_1 hx2_2 hx2_3 hx2_4] as hx2z1
    subst_vars
    have hpack_x1 := pack32_fe51_ent (allocaBase 0) 80 x1z2 hx1z2_p.1.toWide
    have hpack_x2 := pack32_fe51_ent (allocaBase 0) 120 x2z1 hx2z1_p.1.toWide
    dsimp only [fe51WeakReduce, fe51Quot] at hpack_x1 hpack_x2
    simp only [lit_mask51, zext64_19, zext64_trunc32_19, umaddl_ushr51_19, trunc8_trunc32, trunc32_zext64]
    iDestruct (hpack_x1) with [hbs_x1] as hbs_x1
    iDestruct (hpack_x2) with [hbs_x2] as hbs_x2
    -- First subtle::ct_eq(to_bytes(x1z2), to_bytes(x2z1))
    iApply (wpOps_call_subtleCtEq32 .full .full haddrC hchkC hct_eq_ok
      (natToLeBytes_32_len (fe51ToFp x1z2)) (natToLeBytes_32_len (fe51ToFp x2z1)))
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab224 (off := 80) (sz := 32),
      ab_slot_bnd hab224 (off := 120) (sz := 32)⟩
    iSplitL []; · iExact hctx
    iFrame [hbs_x1 hbs_x2]
    iIntros hbs_x1 hbs_x2
    -- Reclaim +80..+120 and +120..+160 as 40-byte outputs for y1z2 and y2z1
    iMod (bupd_bytes32_uninit (allocaBase 0 + 80#64) _ (natToLeBytes_32_len _)) with [hbs_x1] as hu80
    iMod (bupd_bytes32_uninit (allocaBase 0 + 120#64) _ (natToLeBytes_32_len _)) with [hbs_x2] as hu120
    iDestruct (join_uninit_32_8_off (allocaBase 0) 80) with [hu80 ha112] as ha80_40
    iDestruct (join_uninit_32_8_off (allocaBase 0) 120) with [hu120 ha152] as ha120_40
    v2_steps_flat
    -- y1z2 = A.Y * B.Z
    iApply (wpOps_call_fe51Mul dqA dqB haddrM hchkM hmul_ok hYA_t.toWide hZB_t.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab224 (off := 80) (sz := 40),
      ed51_field_bnd hbndA (off := 40), ed51_field_bnd hbndB (off := 80)⟩
    iSplitL []; · iExact hctx
    iFrame [ha80_40 hAY hBZ]
    iIntros y1z2 %hy1z2_p hy1z2 hAY hBZ
    v2_steps_flat
    -- y2z1 = B.Y * A.Z
    iApply (wpOps_call_fe51Mul dqB dqA haddrM hchkM hmul_ok hYB_t.toWide hZA_t.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab224 (off := 120) (sz := 40),
      ed51_field_bnd hbndB (off := 40), ed51_field_bnd hbndA (off := 80)⟩
    iSplitL []; · iExact hctx
    iFrame [ha120_40 hBY hAZ]
    iIntros y2z1 %hy2z1_p hy2z1 hBY hAZ
    -- Rejoin A and B early; split y1z2, y2z1 and byte buffers +160, +192
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a0 dqA ptA).symm) with [hAX hAY hAZ hAT] as hA
    iDestruct (Entails.of_eq (ed51Bytes_eq_fe51x4 a1 dqB ptB).symm) with [hBX hBY hBZ hBT] as hB
    iDestruct (fe51_split_off (allocaBase 0) 80 y1z2) with [hy1z2] as [hy1_0 [hy1_1 [hy1_2 [hy1_3 hy1_4]]]]
    iDestruct (fe51_split_off (allocaBase 0) 120 y2z1) with [hy2z1] as [hy2_0 [hy2_1 [hy2_2 [hy2_3 hy2_4]]]]
    iDestruct (uninit32_split_q4_off (allocaBase 0) 160) with [ha160] as [hq160 [hq168 [hq176 hq184]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 160) with [hq160] as
      [hb160 [hb161 [hb162 [hb163 [hb164 [hb165 [hb166 hb167]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 168) with [hq168] as
      [hb168 [hb169 [hb170 [hb171 [hb172 [hb173 [hb174 hb175]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 176) with [hq176] as
      [hb176 [hb177 [hb178 [hb179 [hb180 [hb181 [hb182 hb183]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 184) with [hq184] as
      [hb184 [hb185 [hb186 [hb187 [hb188 [hb189 [hb190 hb191]]]]]]]
    iDestruct (uninit32_split_q4_off (allocaBase 0) 192) with [ha192] as [hq192 [hq200 [hq208 hq216]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 192) with [hq192] as
      [hb192 [hb193 [hb194 [hb195 [hb196 [hb197 [hb198 hb199]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 200) with [hq200] as
      [hb200 [hb201 [hb202 [hb203 [hb204 [hb205 [hb206 hb207]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 208) with [hq208] as
      [hb208 [hb209 [hb210 [hb211 [hb212 [hb213 [hb214 hb215]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 216) with [hq216] as
      [hb216 [hb217 [hb218 [hb219 [hb220 [hb221 [hb222 hb223]]]]]]]
    v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_7; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_8; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_9; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_10; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_11; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_12; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEq_ir_13; v2_steps_flat
    -- Rejoin y1z2 and y2z1 bytes and fold to natToLeBytes 32
    iDestruct (ptsTo_join8_off (allocaBase 0) 160 _ _ _ _ _ _ _ _) with
      [hb160 hb161 hb162 hb163 hb164 hb165 hb166 hb167] as hq160
    iDestruct (ptsTo_join8_off (allocaBase 0) 168 _ _ _ _ _ _ _ _) with
      [hb168 hb169 hb170 hb171 hb172 hb173 hb174 hb175] as hq168
    iDestruct (ptsTo_join8_off (allocaBase 0) 176 _ _ _ _ _ _ _ _) with
      [hb176 hb177 hb178 hb179 hb180 hb181 hb182 hb183] as hq176
    iDestruct (ptsTo_join8_off (allocaBase 0) 184 _ _ _ _ _ _ _ _) with
      [hb184 hb185 hb186 hb187 hb188 hb189 hb190 hb191] as hq184
    iDestruct (ptsTo_join_q4_off (allocaBase 0) 160 _ _ _ _ rfl rfl rfl rfl) with
      [hq160 hq168 hq176 hq184] as hbs_y1
    iDestruct (ptsTo_join8_off (allocaBase 0) 192 _ _ _ _ _ _ _ _) with
      [hb192 hb193 hb194 hb195 hb196 hb197 hb198 hb199] as hq192
    iDestruct (ptsTo_join8_off (allocaBase 0) 200 _ _ _ _ _ _ _ _) with
      [hb200 hb201 hb202 hb203 hb204 hb205 hb206 hb207] as hq200
    iDestruct (ptsTo_join8_off (allocaBase 0) 208 _ _ _ _ _ _ _ _) with
      [hb208 hb209 hb210 hb211 hb212 hb213 hb214 hb215] as hq208
    iDestruct (ptsTo_join8_off (allocaBase 0) 216 _ _ _ _ _ _ _ _) with
      [hb216 hb217 hb218 hb219 hb220 hb221 hb222 hb223] as hq216
    iDestruct (ptsTo_join_q4_off (allocaBase 0) 192 _ _ _ _ rfl rfl rfl rfl) with
      [hq192 hq200 hq208 hq216] as hbs_y2
    iDestruct (fe51_join_off (allocaBase 0) 80 y1z2) with [hy1_0 hy1_1 hy1_2 hy1_3 hy1_4] as hy1z2
    iDestruct (fe51_join_off (allocaBase 0) 120 y2z1) with [hy2_0 hy2_1 hy2_2 hy2_3 hy2_4] as hy2z1
    subst_vars
    have hpack_y1 := pack32_fe51_ent (allocaBase 0) 160 y1z2 hy1z2_p.1.toWide
    have hpack_y2 := pack32_fe51_ent (allocaBase 0) 192 y2z1 hy2z1_p.1.toWide
    dsimp only [fe51WeakReduce, fe51Quot] at hpack_y1 hpack_y2
    simp only [lit_mask51, zext64_trunc32_19, umaddl_ushr51_19, trunc8_zext64, trunc8_trunc32]
    iDestruct (hpack_y1) with [hbs_y1] as hbs_y1
    iDestruct (hpack_y2) with [hbs_y2] as hbs_y2
    -- Second subtle::ct_eq(to_bytes(y1z2), to_bytes(y2z1))
    iApply (wpOps_call_subtleCtEq32 .full .full haddrC hchkC hct_eq_ok
      (natToLeBytes_32_len (fe51ToFp y1z2)) (natToLeBytes_32_len (fe51ToFp y2z1)))
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab224 (off := 160) (sz := 32),
      ab_slot_bnd hab224 (off := 192) (sz := 32)⟩
    iSplitL []; · iExact hctx
    iFrame [hbs_y1 hbs_y2]
    iIntros hbs_y1 hbs_y2
    -- Reclaim all 224 bytes of alloca, step final bitwise AND, and close tail-call to black_box
    iMod (bupd_fe51_uninit (allocaBase 0) x1z2) with [hx1z2] as hu0
    iMod (bupd_fe51_uninit (allocaBase 0 + 40#64) x2z1) with [hx2z1] as hu40
    iMod (bupd_fe51_uninit (allocaBase 0 + 80#64) y1z2) with [hy1z2] as hu80
    iMod (bupd_fe51_uninit (allocaBase 0 + 120#64) y2z1) with [hy2z1] as hu120
    iMod (bupd_bytes32_uninit (allocaBase 0 + 160#64) _ (natToLeBytes_32_len _)) with [hbs_y1] as hu160
    iMod (bupd_bytes32_uninit (allocaBase 0 + 192#64) _ (natToLeBytes_32_len _)) with [hbs_y2] as hu192
    iDestruct (ctEq_alloca_rejoin (allocaBase 0)) with [hu0 hu40 hu80 hu120 hu160 hu192] as hAlloca
    v2_steps_flat
    iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
    iApply (VDec.V2.wpTerm_tailCall subtleBlackBoxU8CallSpec hchkT)
    iDestruct (subtleBlackBoxU8_fnSpecAt hbb_ok) with [#hctx] as #hbbFn
    iSplitL []
    · dsimp only [VDec.V2.symAddrOfSigs, GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqMachCFG,
        List.getD, List.getElem?_cons_zero, Option.getD, AtomSep.ObjLink.LinkPlacement.targetBase]
      rw [show "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
        subtleBlackBoxU8Sym from rfl]
      iExact hbbFn
    iSplitL []
    · dsimp only [subtleBlackBoxU8CallSpec, CallSpec.fn1]
      iPureIntro
    iSplitL [hAlloca]
    · dsimp only [GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqIR, VDec.IR.allocasUninit]
      iSplitL [hAlloca]; · iExact hAlloca
      iPureIntro
    · dsimp only [GeneratedLean.VDec.EdwardsCtEqDecomp.edwardsCtEqIR,
        VDec.V2.abiValsOfVals, VDec.IR.envGetList, VDec.IR.envGet, List.map,
        subtleBlackBoxU8CallSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD,
        VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
      iIntros retVals %hr
      iModIntro
      iSplitL []
      · iPureIntro
        simp only [bv32_zero_or_l, hx1z2_p.2, hx2z1_p.2, hy1z2_p.2, hy2z1_p.2] at hr
        rw [hr, ct_eq_bb_and_combine, ed51Valid_ct_eq hVA hVB]
      · iFrame [hA hB]
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => ?_) hv2
  · dsimp only [edwardsCtEqSpec, edwardsCtEqCallSpec, CallSpec.fn2]
    rw [c2_readArgs]; exact Entails.rfl
  · dsimp only [edwardsCtEqSpec, edwardsCtEqCallSpec, CallSpec.fn2]
    rw [c_readRets1]; exact Entails.rfl

/-- Standalone concrete `CodeAtomLoaded` `AbiCallOk` contract for `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
theorem edwards_ct_eq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hven_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets, pl.veneerAt ctEqAtom.id off = none)
    (hven_slice_ct_eq : ∀ off ∈ ctEqCallOffsets, pl.veneerAt sliceCtEqAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hmul_ok : ∀ outPtr pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl)
        (fe51MulSpec outPtr pA pB dA dB a b)) :
    AbiCallOk onExit (pl.atomAddr ctEqAtom.id)
      (CodeAtomLoaded ctEqAtom pl ∗ CodeAtomLoaded mulAtom pl ∗
        CodeAtomLoaded sliceCtEqAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  refine edwards_ct_eq_ctx_ok ptrA ptrB dqA dqB ptA ptB P Q
    (by sep_frame) hven_ct_eq
    (fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (by sep_frame) (hmul_ok dst pA pB dA dB a b))
    (fun pA pB dA dB bsA bsB =>
      AbiCallOk.mono_ctx (by sep_frame)
        (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hven_slice_ct_eq hsym_bb))
    (by rw [hsym_bb]; exact AbiCallOk.mono_ctx (by sep_frame) (subtle_black_box_u8_atom_ok onExit pl))

theorem edwards_ct_eq_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hsym_ct_eq : pl.symAddr edwardsCtEqSym = pl.atomAddr ctEqAtom.id)
    (hven_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets, pl.veneerAt ctEqAtom.id off = none)
    (hven_slice_ct_eq : ∀ off ∈ ctEqCallOffsets, pl.veneerAt sliceCtEqAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hmul_ok : ∀ outPtr pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl)
        (fe51MulSpec outPtr pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsCtEqSym)
      (CodeAtomLoaded ctEqAtom pl ∗ CodeAtomLoaded mulAtom pl ∗
        CodeAtomLoaded sliceCtEqAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  rw [hsym_ct_eq]
  exact edwards_ct_eq_atom_ok onExit pl ptrA ptrB dqA dqB ptA ptB P Q
    hven_ct_eq hven_slice_ct_eq hsym_bb hmul_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq
