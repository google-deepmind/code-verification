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
public import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffine -- proof-setup: allow-public-import
import GeneratedLean.VDec.ProjNielsSelectDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `LookupTable<ProjectiveNielsPoint>::select` (`EdwardsTablesSelect`)

Proves `proj_lookup_select_atom_ok` (`0-sorry`) via `VDec` (`ProjNielsSelectDecomp`) for
constant-time signed radix-16 lookup over 8 `ProjNiels51` table entries and re-exports
`affine_lookup_select_atom_ok` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edSmul)
open VDec.IR (CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpec
  calleeAbiEnv_3 calleeEntryOk_abi calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack irFnOk_abi3
)
open LibsignalBinary.Generated.Crypto (
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  cst16_off1d0Atom cst16_off1e0Atom
)
open GeneratedLean.VDec.ProjNielsSelectDecomp (
  projNielsSelectMachCFG projNielsSelectHints projNielsSelectIR
  projNielsSelect_decompiled projNielsSelect_all64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51Zero fe51One fe51Sub fe51WeakReduce
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok umaddl_ushr51_19)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edSignedSmul projNielsTableBytes fe51ProjNielsZero ProjNielsTable8 projLookupSelectSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (
  projNielsNeg selectStep select8 selectProj8_valid selectOutProj selectOutProj_valid
  w22OfByte w23OfByte w24OfByte evalBitfield_sxtb_byte evalBitfield_sbfx7_byte
  cst16_off1d0_eq cst16_off1e0_eq leBytes128_append64
  bv128_lo64 bv128_zext64 bv128_and_pair bv128_xor_pair
  zipSimdLanes_sub_2d zipSimdLanes_usra51_2d dup_2d_const
  ptsTo_projNiels51Bytes_4 ptsTo_projNiels51Bytes_select ptsToUninit_160_select
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectAffine (
  affineSelectCallOffsets affine_lookup_select_atom_ok_of_bb affine_lookup_select_atom_ok
)

@[expose] def projSelectCallOffsets : List Nat := [0x80, 0x16c]

/-! ## 1. Callee Environment, Rodata, SIMD, & Memory Helpers -/

private abbrev projSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom

private def projSelCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl projNielsSelectMachCFG.symSigs
    [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec, fun _ => False, fun _ => False]

private theorem projSel_relocs_mem :
    ∀ r ∈ projSelAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ projSelectCallOffsets := by decide

private theorem ro_symAddr_1 (pl : LinkPlacement) :
    (projSelCallees pl).symAddr 1 = pl.atomAddr cst16_off1d0Atom.id := by
  simp [projSelCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, projNielsSelectMachCFG,
    LinkPlacement.targetBase]; rfl

private theorem ro_symAddr_2 (pl : LinkPlacement) :
    (projSelCallees pl).symAddr 2 = pl.atomAddr cst16_off1e0Atom.id := by
  simp [projSelCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, projNielsSelectMachCFG,
    LinkPlacement.targetBase]; rfl

private theorem roData_cst16_ent (atom : ObjDataAtom) (pl : LinkPlacement)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (v : BitVec 128) (hbytes : atom.bytes = Arm64.leBytes128 v) :
    RODataAtomLoaded atom pl ⊢ ptsToU128 (pl.atomAddr atom.id) .discarded v := by
  have h1 := AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) (hnorel := hrel) (hlen := hlen)
  rwa [hbytes] at h1

private theorem sbfm32_0_7_tr (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    (Arm64.evalBitfield .W32 .SBFM 0#64 ((x.truncate 32).zeroExtend 64) 0 7).truncate 32 =
      (w22OfByte d).truncate 32 := by
  have htr : ((x.truncate 32).zeroExtend 64).truncate 8 = d := by
    rw [← hx]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [evalBitfield_sxtb_byte 0#64 _ d htr]

private theorem sbfm32_7_7_tr (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    (Arm64.evalBitfield .W32 .SBFM 0#64 ((x.truncate 32).zeroExtend 64) 7 7).truncate 32 =
      (w23OfByte d).truncate 32 := by
  have htr : ((x.truncate 32).zeroExtend 64).truncate 8 = d := by
    rw [← hx]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [evalBitfield_sbfx7_byte 0#64 _ d htr]

private theorem zext64_trunc32_w22 (d : BitVec 8) : ((w22OfByte d).truncate 32).zeroExtend 64 = w22OfByte d := by
  revert d; decide
private theorem zext64_trunc32_w23 (d : BitVec 8) : ((w23OfByte d).truncate 32).zeroExtend 64 = w23OfByte d := by
  revert d; decide
private theorem w24_ir_eq (d : BitVec 8) :
    ((w23OfByte d).truncate 32 + (w22OfByte d).truncate 32).zeroExtend 64 = w24OfByte d := by
  revert d; decide

private theorem condHolds_NE_subPState32 (a b : BitVec 32) :
    Arm64.ConditionHolds .NE (AtomSep.subPState a b) = (a != b) := by
  dsimp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]
  have htr : BitVec.truncate 32
      ((1#(32 + 1) : BitVec 33) + (BitVec.zeroExtend (32 + 1) (~~~b) + BitVec.zeroExtend (32 + 1) a)) = a - b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have ha := a.isLt; have hb := b.isLt; omega
  simp only [↓reduceIte, htr]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#32 := fun hz => h (by
      have := congrArg (· + b) hz; rw [BitVec.sub_add_cancel, BitVec.zero_add] at this; exact this)
    simp [bne, beq_false_of_ne hne, beq_false_of_ne h]

private theorem loop_csinc_eq (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) :
    (((if Arm64.ConditionHolds .NE
          (AtomSep.subPState (((w24OfByte d).truncate 32 ^^^ (BitVec.ofNat 64 k.val).truncate 32) &&& 0xffff#32)
            ((((w23OfByte d).truncate 32).truncate 16).zeroExtend 32))
        then 0#32 else 0#32 + 1#32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if (d.toInt.natAbs == k.val) then 1#64 else 0#64 := by
  rw [condHolds_NE_subPState32]
  revert d k hk; decide

private theorem sign_lsr_eq (d : BitVec 8) :
    (((((w22OfByte d).truncate 32 >>> 7) &&& 1#32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if d.toInt < 0 then 1#64 else 0#64 := by
  revert d; decide

private theorem loop_cond_eq (k : Fin 9) (hk : 1 ≤ k.val) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (k.val + 1)) 9#64) = decide (k.val < 8) := by
  revert k hk; decide

private theorem simd_dup_cond_f : ((!false && (1#4 == 7#4 || 1#4 == 5#4)) = false) := rfl
private theorem simd_dup_cond_t : ((!false && (1#4 == 1#4 || 1#4 == 3#4)) = true) := rfl
private theorem simd_umov_cond_t : ((!false && (7#4 == 7#4 || 7#4 == 5#4)) = true) := rfl

private theorem vdec_dup2d (x : BitVec 64) :
    VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 = x ++ x := by
  unfold VDec.IR.evalSimdInsDupVecVal VDec.IR.simdInsDupEsize
  change Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& 0xffffffffffffffff#128) = x ++ x
  exact dup_2d_const x

private theorem vdec_umov_d1 (hi lo : BitVec 64) :
    VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) = hi := by
  have hev : VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) =
      (((hi ++ lo : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128).truncate 64 := by
    simp [VDec.IR.evalSimdInsDupGprVal, VDec.IR.simdInsDupEsize, VDec.IR.simdInsDupDstIdx, Arm64.getSimdLane]
  have hm_all : ∀ j : Fin 64, (0xffffffffffffffff#128 : BitVec 128).getLsbD j.val = true := by decide
  rw [hev]; apply BitVec.eq_of_getLsbD_eq; intro i hi64
  have hm : (0xffffffffffffffff#128 : BitVec 128).getLsbD i = true := hm_all ⟨i, hi64⟩
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi64, decide_true, Bool.true_and,
    show ¬(64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega, hm, Bool.and_true]

private theorem vdec_bit_zero (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 2#2 3#5 vn 0#128 vd = vd := by
  change vd ^^^ ((vd ^^^ vn) &&& 0#128) = vd; simp
private theorem vdec_bit_ones (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 2#2 3#5 vn (BitVec.allOnes 64 ++ BitVec.allOnes 64) vd = vn := by
  change vd ^^^ ((vd ^^^ vn) &&& (BitVec.allOnes 64 ++ BitVec.allOnes 64)) = vn
  rw [show (BitVec.allOnes 64 ++ BitVec.allOnes 64 : BitVec 128) = ~~~0#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
private theorem vdec_bsl_zero (vn vm : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm 0#128 = vm := by
  change ((vn ^^^ vm) &&& 0#128) ^^^ vm = vm; simp
private theorem vdec_bsl_ones (vn vm : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm (BitVec.allOnes 64 ++ BitVec.allOnes 64) = vn := by
  change ((vn ^^^ vm) &&& (BitVec.allOnes 64 ++ BitVec.allOnes 64)) ^^^ vm = vn
  rw [show (BitVec.allOnes 64 ++ BitVec.allOnes 64 : BitVec 128) = ~~~0#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
private theorem vdec_eor (a b c : BitVec 128) : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 a b c = a ^^^ b := rfl
private theorem vdec_and (a b c : BitVec 128) : VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 a b c = a &&& b := rfl
private theorem vdec_orr (a b c : BitVec 128) : VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 a b c = a ||| b := rfl
private theorem vdec_sub2d (x1 x0 y1 y0 : BitVec 64) (c : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (x1 ++ x0) (y1 ++ y0) c = (x1 - y1) ++ (x0 - y0) := by
  change Arm64.zipSimdLanes true 64 (x1 ++ x0) (y1 ++ y0) (fun a b => a - b) = (x1 - y1) ++ (x0 - y0)
  exact zipSimdLanes_sub_2d x1 x0 y1 y0
private theorem vdec_ext8 (b1 b0 a1 a0 : BitVec 64) :
    VDec.IR.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) = b0 ++ a1 := by
  simp only [VDec.IR.evalSimdExtVal, ↓reduceIte, show (8#4 : BitVec 4).toNat * 8 = 64 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h64 : i < 64
  · simp [h64, show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  · simp [h64, show ¬(64 + i < 128) by omega,
      show i - 64 < 64 by omega, show 64 + i - 128 = i - 64 by omega]
private theorem vdec_ext8_zero : VDec.IR.evalSimdExtVal true 8#4 0#128 0#128 = 0#128 := by
  simpa [show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl] using vdec_ext8 0#64 0#64 0#64 0#64
private theorem hbias_lo_eq : ((0xfffffffffffffed0#64 &&& 0xffffffffffff#64) ||| 0x7000000000000#64) = 2251799813684944#64 := by decide
private theorem sub_bias0_m51 (x : BitVec 64) : (2251799813684944#64 - x) &&& mask51 = (bias16_0 - x) &&& mask51 := by
  have hb : bias16_0 - x = (2251799813684944#64 - x) + 33776997205278720#64 := by
    rw [show bias16_0 = 2251799813684944#64 + 33776997205278720#64 from rfl,
        BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.add_comm 33776997205278720#64 (-x), ← BitVec.add_assoc]
  have h51 : (2251799813684944#64 - x).toNat % 2 ^ 51 = (bias16_0 - x).toNat % 2 ^ 51 := by
    rw [hb, BitVec.toNat_add, show (33776997205278720#64 : BitVec 64).toNat = 2 ^ 51 * 15 from rfl,
        show (2 : Nat) ^ 64 = 2 ^ 51 * 2 ^ 13 from rfl,
        Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and, show mask51.toNat = 2 ^ 51 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, h51]
private theorem xor_cancel_l (a b : BitVec 64) : (a ^^^ b) ^^^ a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
private theorem xor_cancel_r (a b : BitVec 64) : (a ^^^ b) ^^^ b = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

private theorem vdec_usra51 (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (a1 ++ a0) (b1 ++ b0) =
      (b1 + (a1 >>> 51)) ++ (b0 + (a0 >>> 51)) := by
  have hev : VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (a1 ++ a0) (b1 ++ b0) =
      Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0)
        (fun lane acc => acc + Arm64.intToSimdLane 64 (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) 51 false)) := by
    unfold VDec.IR.evalSimdImmShiftVal
    simp only [show (9#4 ++ 5#3 : BitVec 7).toNat = 77 from rfl,
      show (77 ≥ 64) ↔ True from by decide, show 2 * 64 - 77 = 51 from rfl,
      show (!true) = false from rfl, show (!false) = true from rfl,
      show (9#4 : BitVec 4).getLsbD 3 = true from rfl,
      show (2#5 == 2#5) = true from rfl, show (2#5 == 0#5) = false from rfl,
      show (2#5 == 8#5) = false from rfl, show (2#5 == 20#5) = false from rfl,
      show (2#5 == 10#5) = false from rfl, show (2#5 == 4#5) = false from rfl,
      show (2#5 == 6#5) = false from rfl,
      Bool.false_and, Bool.and_false, Bool.true_and,
      Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  rw [hev]; exact zipSimdLanes_usra51_2d a1 a0 b1 b0

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  have hl : ∀ v : BitVec 128, (Arm64.leBytes128 v).length = 16 := AtomSep.length_leBytes128
  dsimp only [ptsToU128]; rw [AtomSep.ptsTo_append (by simp [hl]), hl]

private theorem ptsTo_pair64_eq (ptr : BitVec 64) (dq : Dfrac) (w0 w1 : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) =
      (ptsToU64 ptr dq w0 ∗ ptsToU64 (ptr + 8#64) dq w1) := by
  have hl : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := AtomSep.length_leBytes64
  dsimp only [ptsToU64]; rw [AtomSep.ptsTo_append (by simp [hl]), hl]

private theorem take16_le128 (a b : BitVec 128) : (Arm64.leBytes128 a ++ Arm64.leBytes128 b).take 16 = Arm64.leBytes128 a :=
  List.take_left' (by simp [Arm64.leBytes128, Arm64.leBytes64])
private theorem drop16_le128 (a b : BitVec 128) : (Arm64.leBytes128 a ++ Arm64.leBytes128 b).drop 16 = Arm64.leBytes128 b :=
  List.drop_left' (by simp [Arm64.leBytes128, Arm64.leBytes64])

private theorem fe51_split_01_23_4 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU128 p dq (fe.l1 ++ fe.l0) ∗ ptsToU128 (p + 16#64) dq (fe.l3 ++ fe.l2) ∗ ptsToU64 (p + 32#64) dq fe.l4) := by
  have h : fe51Bytes fe = Arm64.leBytes128 (fe.l1 ++ fe.l0) ++ Arm64.leBytes128 (fe.l3 ++ fe.l2) ++ Arm64.leBytes64 fe.l4 := by
    simp [fe51Bytes, leBytes128_append64, List.append_assoc]
  rw [h, List.append_assoc, AtomSep.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64]),
      AtomSep.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64])]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc]; rfl

private theorem fe51_split_pair_4 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0) ++ Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗ ptsToU64 (p + 32#64) dq fe.l4) := by
  rw [fe51_split_01_23_4, ← AtomSep.sepConj_assoc, ← ptsTo_pair128_eq]

private theorem fe51_split_0_pair (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗ ptsTo (p + 8#64) dq (Arm64.leBytes128 (fe.l2 ++ fe.l1) ++ Arm64.leBytes128 (fe.l4 ++ fe.l3))) := by
  have h : fe51Bytes fe = Arm64.leBytes64 fe.l0 ++
      (Arm64.leBytes128 (fe.l2 ++ fe.l1) ++ Arm64.leBytes128 (fe.l4 ++ fe.l3)) := by
    simp [fe51Bytes, leBytes128_append64, List.append_assoc]
  rw [h, AtomSep.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64]), AtomSep.length_leBytes64]; rfl

private theorem ptsTo_projTable8_eq (ptr : BitVec 64) (dq : Dfrac)
    (n0 n1 n2 n3 n4 n5 n6 n7 : ProjNiels51) :
    ptsTo ptr dq (projNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7]) =
      (ptsTo ptr dq (projNiels51Bytes n0) ∗ ptsTo (ptr + 160#64) dq (projNiels51Bytes n1) ∗
       ptsTo (ptr + 320#64) dq (projNiels51Bytes n2) ∗ ptsTo (ptr + 480#64) dq (projNiels51Bytes n3) ∗
       ptsTo (ptr + 640#64) dq (projNiels51Bytes n4) ∗ ptsTo (ptr + 800#64) dq (projNiels51Bytes n5) ∗
       ptsTo (ptr + 960#64) dq (projNiels51Bytes n6) ∗ ptsTo (ptr + 1120#64) dq (projNiels51Bytes n7)) := by
  have hcons (p : BitVec 64) (x : ProjNiels51) (xs : List ProjNiels51) (h : xs.length ≤ 7) :
      ptsTo p dq ((x :: xs).flatMap projNiels51Bytes) =
        (ptsTo p dq (projNiels51Bytes x) ∗ ptsTo (p + 160#64) dq (xs.flatMap projNiels51Bytes)) := by
    have hlen : (xs.flatMap projNiels51Bytes).length = 160 * xs.length := by
      induction xs with | nil => simp | cons y ys ih => simp [List.flatMap_cons, ih (by simp at h; omega)]; omega
    change ptsTo p dq (projNiels51Bytes x ++ xs.flatMap projNiels51Bytes) = _
    rw [AtomSep.ptsTo_append (by rw [EdwardsDefs.length_projNiels51Bytes, hlen]; omega),
        EdwardsDefs.length_projNiels51Bytes]
  dsimp only [projNielsTableBytes]
  rw [hcons ptr n0 _ (by simp), hcons _ n1 _ (by simp), hcons _ n2 _ (by simp), hcons _ n3 _ (by simp),
      hcons _ n4 _ (by simp), hcons _ n5 _ (by simp), hcons _ n6 _ (by simp)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, BitVec.add_assoc, BitVec.reduceAdd]

private def projAccSlotsCore (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  ptsToU128 base .full (acc.T2d.l3 ++ acc.T2d.l2) ∗
  ptsToU128 (base + 16#64) .full (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) ∗
  ptsToU128 (base + 32#64) .full (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ∗
  ptsToU128 (base + 48#64) .full (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) ∗
  ptsToU128 (base + 64#64) .full (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ∗
  ptsToU128 (base + 80#64) .full (acc.Z.l1 ++ acc.Z.l0) ∗
  ptsToU128 (base + 96#64) .full (acc.T2d.l4 ++ acc.T2d.l3) ∗
  ptsToU128 (base + 112#64) .full (acc.T2d.l2 ++ acc.T2d.l1) ∗
  ptsToU128 (base + 128#64) .full (acc.Z.l3 ++ acc.Z.l2)

private def projAccSlotsPre (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore base acc ∗ ptsToUninit (base + 144#64) 16

private def projAccSlotsExit (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore base acc ∗ ptsToU128 (base + 144#64) .full (acc.T2d.l1 ++ acc.T2d.l0)

private theorem bupd_u128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  (AtomSep.length_leBytes128 v) ▸ ptsTo_uninit_of_full p (Arm64.leBytes128 v)

private theorem wpOps_storeD_uninit {callees ab addrIdx valIdx rest env P R k}
    {addr : BitVec 64} {v : BitVec 128}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hval : (VDec.IR.envGet env valIdx).as128 = v)
    (hent : P ⊢ ptsToUninit addr 8 ∗ R)
    (hk : VDec.IR.wpOps callees ab rest env (ptsTo addr .full (Arm64.leBytes64 (v.truncate 64)) ∗ R) k) :
    VDec.IR.wpOps callees ab (.storeD addrIdx valIdx :: rest) env P k :=
  VDec.IR.wpOps_step (by dsimp only [VDec.IR.wpOpStep]; rw [haddr, hval]; exact ⟨R, Or.inl hent, hk⟩)

/-! ## 2. Loop Step (Block 1) & Epilogue (Block 2) -/

set_option maxHeartbeats 600000 in
private theorem proj_b1_step {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (outPtr entryPtr : BitVec 64) (dqTab : Dfrac)
    (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) (acc nk : ProjNiels51)
    (R : SepProp) (Q Qtail : List VDec.IR.Val → SepProp)
    (hnext :
      let acc' := selectStep d k.val acc nk
      if k.val < 8 then
        IRReaches projNielsSelectIR (projSelCallees pl) ab Q 1
          [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 (k.val + 1)),
           .v128 (acc'.T2d.l1 ++ acc'.T2d.l0), .i64 (w23OfByte d),
           .i64 (entryPtr + 288#64), .i64 acc'.Y_plus_X.l4,
           .i64 acc'.Y_minus_X.l4, .i64 acc'.Z.l4, .i64 (w22OfByte d), .i64 outPtr]
          (projAccSlotsPre (ab 0) acc' ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) Qtail
      else
        IRReaches projNielsSelectIR (projSelCallees pl) ab Q 2
          [.i64 (w22OfByte d), .v128 (acc'.T2d.l1 ++ acc'.T2d.l0),
           .i64 acc'.Y_plus_X.l4, .i64 acc'.Y_minus_X.l4, .i64 outPtr, .i64 acc'.Z.l4]
          (projAccSlotsExit (ab 0) acc' ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) Qtail) :
    IRReaches projNielsSelectIR (projSelCallees pl) ab Q 1
      [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 k.val),
       .v128 (acc.T2d.l1 ++ acc.T2d.l0), .i64 (w23OfByte d),
       .i64 (entryPtr + 128#64), .i64 acc.Y_plus_X.l4,
       .i64 acc.Y_minus_X.l4, .i64 acc.Z.l4, .i64 (w22OfByte d), .i64 outPtr]
      (projAccSlotsPre (ab 0) acc ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) Qtail := by
  dsimp only [projAccSlotsPre, projAccSlotsCore]
  ir_enter; ir_steps
  ir_call subtleBlackBoxU8Spec
  ir_pure_left hr0
  rw [loop_csinc_eq d k hk] at hr0
  have ha32 : (ptsToU128 (ab 0 + 32#64) .full (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ∗
      ptsToU128 (ab 0 + 48#64) .full (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)) =
      ptsTo (ab 0 + 32#64) .full (Arm64.leBytes128 (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ++
        Arm64.leBytes128 (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_pair128_eq (ab 0 + 32#64) .full
      (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)).symm
  ir_sep_rw [ptsTo_projNiels51Bytes_4 entryPtr dqTab nk,
    fe51_split_pair_4 entryPtr dqTab nk.Y_plus_X,
    fe51_split_01_23_4 (entryPtr + 40#64) dqTab nk.Y_minus_X,
    fe51_split_pair_4 (entryPtr + 80#64) dqTab nk.Z,
    fe51_split_01_23_4 (entryPtr + 120#64) dqTab nk.T2d, ha32]
  repeat ir_step_mem
  ir_sep_rw [← fe51_split_01_23_4 (entryPtr + 120#64) dqTab nk.T2d,
    fe51_split_0_pair (entryPtr + 120#64) dqTab nk.T2d]
  ir_step_mem
  ir_sep_rw [← fe51_split_0_pair (entryPtr + 120#64) dqTab nk.T2d,
    fe51_split_01_23_4 (entryPtr + 120#64) dqTab nk.T2d]
  repeat ir_step_mem
  ir_sep_rw [← fe51_split_01_23_4 (entryPtr + 120#64) dqTab nk.T2d,
    ← fe51_split_pair_4 (entryPtr + 80#64) dqTab nk.Z,
    ← fe51_split_01_23_4 (entryPtr + 40#64) dqTab nk.Y_minus_X,
    ← fe51_split_pair_4 entryPtr dqTab nk.Y_plus_X,
    ← ptsTo_projNiels51Bytes_4 entryPtr dqTab nk]
  ir_steps
  have hk_add : BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
    apply BitVec.eq_of_toNat_eq; have := k.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hall64 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  cases hmatch : (d.toInt.natAbs == k.val)
  · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hr0
    subst hr0
    simp +zetaDelta only [simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none,
      vdec_dup2d, vdec_bit_zero, take16_le128, drop16_le128,
      AtomSep.Pure.word128OfBytesLE_leBytes128,
      show (0#64 &&& 0xff#64 : BitVec 64) = 0#64 from rfl,
      show (0#64 - 0#64 : BitVec 64) = 0#64 from rfl,
      show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl,
      show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl,
      hall64, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or,
      hk_add, loop_cond_eq k hk, BitVec.add_assoc, BitVec.reduceAdd]
    have hst : selectStep d k.val acc nk = acc := by simp [selectStep, hmatch]
    rw [hst] at hnext
    by_cases hk8 : k.val < 8
    · simp only [hk8, ↓reduceIte, decide_true] at hnext ⊢
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      ir_sep_apply (bupd_u128_uninit (ab 0 + 144#64) (acc.T2d.l1 ++ acc.T2d.l0))
      exact IRReaches.conseq (by dsimp only [projAccSlotsPre, projAccSlotsCore]; sep_cancel) hnext
    · simp only [hk8, ↓reduceIte, decide_false] at hnext ⊢
      exact ⟨fun h => by simp at h, fun _ => IRReaches.conseq (by dsimp only [projAccSlotsExit, projAccSlotsCore]; sep_cancel) hnext⟩
  · simp only [hmatch, ↓reduceIte] at hr0
    subst hr0
    simp +zetaDelta only [simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none,
      vdec_dup2d, take16_le128, drop16_le128,
      AtomSep.Pure.word128OfBytesLE_leBytes128,
      show (1#64 &&& 0xff#64 : BitVec 64) = 1#64 from rfl,
      show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl,
      show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl,
      hall64, vdec_bit_ones, BitVec.and_zero, BitVec.and_allOnes, BitVec.or_zero,
      hk_add, loop_cond_eq k hk, BitVec.add_assoc, BitVec.reduceAdd]
    have hst : selectStep d k.val acc nk = nk := by simp [selectStep, hmatch]
    rw [hst] at hnext
    by_cases hk8 : k.val < 8
    · simp only [hk8, ↓reduceIte, decide_true] at hnext ⊢
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      ir_sep_apply (bupd_u128_uninit (ab 0 + 144#64) (nk.T2d.l1 ++ nk.T2d.l0))
      exact IRReaches.conseq (by dsimp only [projAccSlotsPre, projAccSlotsCore]; sep_cancel) hnext
    · simp only [hk8, ↓reduceIte, decide_false] at hnext ⊢
      exact ⟨fun h => by simp at h, fun _ => IRReaches.conseq (by dsimp only [projAccSlotsExit, projAccSlotsCore]; sep_cancel) hnext⟩

private theorem proj_b2_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (outPtr : BitVec 64) (d : BitVec 8)
    (P : EdPoint) (acc : ProjNiels51)
    (hacc_val : ProjNiels51Valid acc (edSmul d.toInt.natAbs P))
    (tabProps : SepProp) (Q Qtail : List VDec.IR.Val → SepProp)
    (hQ : Q [] = ((AtomSep.sepExists fun out : ProjNiels51 =>
        ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗ ptsTo outPtr .full (projNiels51Bytes out)) ∗
      tabProps) ∗ ptsToUninit (ab 0) 160 ∗ emp) :
    IRReaches projNielsSelectIR (projSelCallees pl) ab Q 2
      [.i64 (w22OfByte d), .v128 (acc.T2d.l1 ++ acc.T2d.l0),
       .i64 acc.Y_plus_X.l4, .i64 acc.Y_minus_X.l4, .i64 outPtr, .i64 acc.Z.l4]
      (projAccSlotsExit (ab 0) acc ∗
       ptsToU128 (pl.atomAddr cst16_off1e0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
       ptsToUninit outPtr 160 ∗ tabProps) Qtail := by
  dsimp only [projAccSlotsExit, projAccSlotsCore]
  ir_enter; ir_steps
  ir_call subtleBlackBoxU8Spec
  ir_pure_left hr0
  rw [sign_lsr_eq d] at hr0
  have hp16 : (ptsToU128 (ab 0 + 16#64) .full (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) ∗
      ptsToU128 (ab 0 + 32#64) .full (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)) =
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes128 (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) ++
        Arm64.leBytes128 (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_pair128_eq (ab 0 + 16#64) .full
      (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)).symm
  have hp48 : (ptsToU128 (ab 0 + 48#64) .full (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) ∗
      ptsToU128 (ab 0 + 64#64) .full (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)) =
      ptsTo (ab 0 + 48#64) .full (Arm64.leBytes128 (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) ++
        Arm64.leBytes128 (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_pair128_eq (ab 0 + 48#64) .full
      (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)).symm
  have hp96 : (ptsToU128 (ab 0 + 96#64) .full (acc.T2d.l4 ++ acc.T2d.l3) ∗
      ptsToU128 (ab 0 + 112#64) .full (acc.T2d.l2 ++ acc.T2d.l1)) =
      ptsTo (ab 0 + 96#64) .full (Arm64.leBytes128 (acc.T2d.l4 ++ acc.T2d.l3) ++
        Arm64.leBytes128 (acc.T2d.l2 ++ acc.T2d.l1)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_pair128_eq (ab 0 + 96#64) .full
      (acc.T2d.l4 ++ acc.T2d.l3) (acc.T2d.l2 ++ acc.T2d.l1)).symm
  ir_sep_rw [hp16, hp48, hp96, ptsToUninit_160_select outPtr]
  repeat ir_step_mem
  rw [ro_symAddr_2 pl]
  repeat ir_step_mem
  ir_sep_rw [← hp16, ← hp48, ← hp96]
  ir_sep_apply (bupd_u128_uninit (ab 0) (acc.T2d.l3 ++ acc.T2d.l2))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 16#64) (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 32#64) (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 48#64) (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 64#64) (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 80#64) (acc.Z.l1 ++ acc.Z.l0))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 96#64) (acc.T2d.l4 ++ acc.T2d.l3))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 112#64) (acc.T2d.l2 ++ acc.T2d.l1))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 128#64) (acc.Z.l3 ++ acc.Z.l2))
  ir_sep_apply (bupd_u128_uninit (ab 0 + 144#64) (acc.T2d.l1 ++ acc.T2d.l0))
  ir_alloca_reclaim (ab 0)
  ir_steps
  have hval := selectOutProj_valid hacc_val
  rw [hQ]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (sepExists_intro _ (selectOutProj d acc))))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (pure_sepConj_intro_left hval (Entails.refl _))))
  simp +zetaDelta only [simd_dup_cond_f, simd_dup_cond_t, simd_umov_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none,
    take16_le128, drop16_le128,
    AtomSep.Pure.word128OfBytesLE_leBytes128, vdec_dup2d, vdec_umov_d1, vdec_sub2d,
    vdec_ext8, vdec_eor, vdec_and, vdec_orr, BitVec.or_self, bv128_lo64]
  simp only [bv128_zext64, vdec_ext8]
  have hm51 : (0x7ffffffffffff#64 : BitVec 64) = mask51 := rfl
  have h19 : (19#32 : BitVec 32).zeroExtend 64 = 19#64 := rfl
  have hall64 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  simp only [BitVec.ofNat_eq_ofNat]
  by_cases hneg : d.toInt < 0
  · simp only [hneg, ↓reduceIte] at hr0
    subst hr0
    simp only [selectOutProj, hneg, ↓reduceIte, projNielsNeg, ptsTo_projNiels51Bytes_select,
      ptsTo_pair128_eq, ptsTo_pair64_eq, ptsToU128, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd,
      fe51Sub, fe51Zero, fe51WeakReduce, vdec_usra51, vdec_ext8,
      vdec_bsl_ones, bv128_lo64, hbias_lo_eq, hm51, sub_bias0_m51, h19, umaddl_ushr51_19, Nat.reduceMod,
      show (1#64 &&& 0xff#64 : BitVec 64) = 1#64 from rfl,
      show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl,
      show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl,
      bv128_and_pair, bv128_xor_pair, hall64, BitVec.and_zero, BitVec.and_allOnes, BitVec.or_zero,
      BitVec.zero_add, xor_cancel_l, xor_cancel_r]
    sep_cancel
  · simp only [hneg, ↓reduceIte] at hr0
    subst hr0
    simp only [selectOutProj, hneg, ↓reduceIte, ptsTo_projNiels51Bytes_select,
      ptsTo_pair128_eq, ptsTo_pair64_eq, ptsToU128, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd,
      vdec_usra51, vdec_bsl_zero, bv128_lo64,
      show (0#64 &&& 0xff#64 : BitVec 64) = 0#64 from rfl,
      show (0#64 - 0#64 : BitVec 64) = 0#64 from rfl,
      show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl,
      show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl,
      show (0#(64 + 64) : BitVec 128) = 0#128 from rfl, vdec_ext8_zero,
      bv128_and_pair, bv128_xor_pair, hall64, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or,
      BitVec.zero_xor]
    sep_cancel

/-! ## 3. Top-Level `AbiCallOk` Contracts -/

theorem proj_lookup_select_atom_ok_of_bb (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗ ctxBB))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  have hctx_mono : (CodeAtomLoaded projSelAtom pl ∗ (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗ ctxBB)) ⊢
      ((CodeAtomLoaded projSelAtom pl ∗ ctxBB) ∗ (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl)) := by
    sep_cancel
  refine AbiCallOk.mono_ctx hctx_mono (AbiCallOk.absorb_pers_ctx ?_)
  have hcode : (CodeAtomLoaded projSelAtom pl ∗ ctxBB) ⊢ CodeAtomLoaded projSelAtom pl := AtomSep.sepConj_elim_left _ _
  have hBB' : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) (CodeAtomLoaded projSelAtom pl ∗ ctxBB) subtleBlackBoxU8Spec :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) hBB
  have hcallees : CalleeAbiEnv onExit projSelAtom pl (CodeAtomLoaded projSelAtom pl ∗ ctxBB) 16
      projNielsSelectMachCFG.symSigs (projSelCallees pl) projNielsSelectMachCFG.sretSyms :=
    calleeAbiEnv_3
      (calleeEntryOk_abi rfl (fun r hr hk _ => hven r.offset (projSel_relocs_mem r hr hk))
        (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp [subtleBlackBoxU8Spec]; decide, hBB'⟩))
      calleeEntryOk_data calleeEntryOk_data
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    projSelAtom projNielsSelectMachCFG projNielsSelectHints projNielsSelectIR (projSelCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl)
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d))
    3 0 16 hcode projNielsSelect_decompiled projNielsSelect_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, projLookupSelectSpec]; decide) {} hcallees ?_
  apply irFnOk_abi3; intro ab a0 a1 a2
  have halloc : allocasUninit ab projNielsSelectIR.allocas 0 = ptsToUninit (ab 0) 160 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, projLookupSelectSpec]; rw [halloc]
  ir_sep_apply (sepConj_mono (roData_cst16_ent cst16_off1d0Atom pl rfl (by decide) (0#64 ++ 1#64) cst16_off1d0_eq)
    (roData_cst16_ent cst16_off1e0Atom pl rfl (by decide) (bias16_k ++ bias16_0) cst16_off1e0_eq))
  ir_pure_left ⟨rfl, rfl, hx2, hd_lo, hd_hi, hP, htab, hout_bnd, htab_bnd⟩
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (have := htab.1; simp at this)
  have hacc8_val := selectProj8_valid hd_lo hd_hi hP htab
  obtain ⟨s1, hs1⟩ : ∃ v, selectStep d 1 fe51ProjNielsZero n0 = v := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ v, selectStep d 2 s1 n1 = v := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ v, selectStep d 3 s2 n2 = v := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ v, selectStep d 4 s3 n3 = v := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ v, selectStep d 5 s4 n4 = v := ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ v, selectStep d 6 s5 n5 = v := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ v, selectStep d 7 s6 n6 = v := ⟨_, rfl⟩
  obtain ⟨s8, hs8⟩ : ∃ v, selectStep d 8 s7 n7 = v := ⟨_, rfl⟩
  have hs8_eq : select8 d fe51ProjNielsZero n0 n1 n2 n3 n4 n5 n6 n7 = s8 := by
    dsimp only [select8]; rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  rw [hs8_eq] at hacc8_val
  ir_alloca_split (ab 0) [16, 32, 32, 16, 32, 16, 16]
  ir_enter; ir_steps
  rw [ro_symAddr_1 pl]; ir_steps
  simp only [sbfm32_0_7_tr a2 d hx2, sbfm32_7_7_tr a2 d hx2, zext64_trunc32_w22, zext64_trunc32_w23,
    w24_ir_eq, BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [ptsTo_projTable8_eq a1 dqTab n0 n1 n2 n3 n4 n5 n6 n7]
  have hst := @proj_b1_step pl ab a0
  let tailR := ptsToU128 (pl.atomAddr cst16_off1e0Atom.id) .discarded (bias16_k ++ bias16_0) ∗ ptsToUninit a0 160
  let p0 := ptsTo a1 dqTab (projNiels51Bytes n0)
  let p1 := ptsTo (a1 + 160#64) dqTab (projNiels51Bytes n1)
  let p2 := ptsTo (a1 + 320#64) dqTab (projNiels51Bytes n2)
  let p3 := ptsTo (a1 + 480#64) dqTab (projNiels51Bytes n3)
  let p4 := ptsTo (a1 + 640#64) dqTab (projNiels51Bytes n4)
  let p5 := ptsTo (a1 + 800#64) dqTab (projNiels51Bytes n5)
  let p6 := ptsTo (a1 + 960#64) dqTab (projNiels51Bytes n6)
  let p7 := ptsTo (a1 + 1120#64) dqTab (projNiels51Bytes n7)
  refine IRReaches.conseq (by dsimp only [projAccSlotsPre, projAccSlotsCore, fe51ProjNielsZero, fe51One, fe51Zero, tailR, p0, p1, p2, p3, p4, p5, p6, p7]; sep_cancel)
    (hst a1 dqTab d ⟨1, by decide⟩ (by decide) fe51ProjNielsZero n0 (p1 ∗ p2 ∗ p3 ∗ p4 ∗ p5 ∗ p6 ∗ p7 ∗ tailR) _ _ ?_)
  dsimp only [Nat.reduceLT, ↓reduceIte]; rw [hs1, show a1 + 288#64 = a1 + 160#64 + 128#64 by simp [BitVec.add_assoc]]
  refine IRReaches.conseq (by dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]; sep_cancel)
    (hst (a1 + 160#64) dqTab d ⟨2, by decide⟩ (by decide) s1 n1 (p0 ∗ p2 ∗ p3 ∗ p4 ∗ p5 ∗ p6 ∗ p7 ∗ tailR) _ _ ?_)
  dsimp only [Nat.reduceLT, ↓reduceIte]; rw [hs2, show a1 + 160#64 + 288#64 = a1 + 320#64 + 128#64 by simp [BitVec.add_assoc]]
  refine IRReaches.conseq (by dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]; sep_cancel)
    (hst (a1 + 320#64) dqTab d ⟨3, by decide⟩ (by decide) s2 n2 (p0 ∗ p1 ∗ p3 ∗ p4 ∗ p5 ∗ p6 ∗ p7 ∗ tailR) _ _ ?_)
  dsimp only [Nat.reduceLT, ↓reduceIte]; rw [hs3, show a1 + 320#64 + 288#64 = a1 + 480#64 + 128#64 by simp [BitVec.add_assoc]]
  refine IRReaches.conseq (by dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]; sep_cancel)
    (hst (a1 + 480#64) dqTab d ⟨4, by decide⟩ (by decide) s3 n3 (p0 ∗ p1 ∗ p2 ∗ p4 ∗ p5 ∗ p6 ∗ p7 ∗ tailR) _ _ ?_)
  dsimp only [Nat.reduceLT, ↓reduceIte]; rw [hs4, show a1 + 480#64 + 288#64 = a1 + 640#64 + 128#64 by simp [BitVec.add_assoc]]
  refine IRReaches.conseq (by dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]; sep_cancel)
    (hst (a1 + 640#64) dqTab d ⟨5, by decide⟩ (by decide) s4 n4 (p0 ∗ p1 ∗ p2 ∗ p3 ∗ p5 ∗ p6 ∗ p7 ∗ tailR) _ _ ?_)
  dsimp only [Nat.reduceLT, ↓reduceIte]; rw [hs5, show a1 + 640#64 + 288#64 = a1 + 800#64 + 128#64 by simp [BitVec.add_assoc]]
  refine IRReaches.conseq (by dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]; sep_cancel)
    (hst (a1 + 800#64) dqTab d ⟨6, by decide⟩ (by decide) s5 n5 (p0 ∗ p1 ∗ p2 ∗ p3 ∗ p4 ∗ p6 ∗ p7 ∗ tailR) _ _ ?_)
  dsimp only [Nat.reduceLT, ↓reduceIte]; rw [hs6, show a1 + 800#64 + 288#64 = a1 + 960#64 + 128#64 by simp [BitVec.add_assoc]]
  refine IRReaches.conseq (by dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]; sep_cancel)
    (hst (a1 + 960#64) dqTab d ⟨7, by decide⟩ (by decide) s6 n6 (p0 ∗ p1 ∗ p2 ∗ p3 ∗ p4 ∗ p5 ∗ p7 ∗ tailR) _ _ ?_)
  dsimp only [Nat.reduceLT, ↓reduceIte]; rw [hs7, show a1 + 960#64 + 288#64 = a1 + 1120#64 + 128#64 by simp [BitVec.add_assoc]]
  refine IRReaches.conseq (by dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]; sep_cancel)
    (hst (a1 + 1120#64) dqTab d ⟨8, by decide⟩ (by decide) s7 n7 (p0 ∗ p1 ∗ p2 ∗ p3 ∗ p4 ∗ p5 ∗ p6 ∗ tailR) _ _ ?_)
  simp only [Nat.lt_irrefl, ↓reduceIte]; rw [hs8]
  refine IRReaches.conseq ?_ (proj_b2_ok ab a0 d P s8 hacc8_val
    (ptsTo a1 dqTab (projNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7])) _ _
    (by dsimp only [VDec.Lift.abiCallPost, AbiSpec.withPersCtx, projLookupSelectSpec]; rfl))
  dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, tailR]
  rw [ptsTo_projTable8_eq a1 dqTab n0 n1 n2 n3 n4 n5 n6 n7]; sep_cancel

theorem proj_lookup_select_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗
          CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
  proj_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
    (by rw [hsym_bb]; exact subtle_black_box_u8_atom_ok onExit pl) hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect
