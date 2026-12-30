/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.C25519V5SubtleBlackBoxDecomp
import GeneratedLean.VDec.C25519V5Field51ToBytesDecomp
import GeneratedLean.VDec.C25519V5SubtleCtEqDecomp

/-!
# Verification of `subtle::{black_box::<u8>, ct_eq}` & `FieldElement51::to_bytes` (`SubtleCtEq`)

ProofLib V5 (`ProofLib.Arm64.V5`) `0-sorry` `AbiCallOk` contracts for `subtle::black_box::<u8>`,
`FieldElement51::to_bytes`, and `<[u8] as ConstantTimeEq>::ct_eq` (32-byte slices).
-/

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk Entails emp ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noRelocs atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (natToLeBytes)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Wide
  fe51WeakReduce fe51Quot fe51CanonFromWeak fe51CanonLimbs
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  subtleBlackBoxU8Sym ctEqCallOffsets subtleBlackBoxU8Spec subtleCtEq32Spec fe51ToBytesSpec
)
open GeneratedLean.VDec.C25519V5SubtleBlackBoxDecomp (
  c25519SubtleBlackBox_ccTable c25519SubtleBlackBox_l2 c25519SubtleBlackBox_lowerSound
)
open GeneratedLean.VDec.C25519V5Field51ToBytesDecomp (
  c25519Field51ToBytes_cc c25519Field51ToBytes_ccTable c25519Field51ToBytes_l2
  c25519Field51ToBytes_lowerSound
)
open GeneratedLean.VDec.C25519V5SubtleCtEqDecomp (
  c25519SubtleCtEq_ccTable c25519SubtleCtEq_hints c25519SubtleCtEq_l2
  c25519SubtleCtEq_lowerSoundWith
)

/-! ## 1. `subtle::black_box::<u8>` -/

private def bbPlan : Mem2RegPlan :=
  { fields := [⟨0, 12, .w8⟩], kept := [], retArities := [],
    entryAbs := inferEntryAbs c25519SubtleBlackBox_l2 [] }

theorem subtle_black_box_u8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
      (CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      subtleBlackBoxU8Spec := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (nArgs := 1) (nRets := 1) (plan := bbPlan)
    (by decide) rfl (by decide)
    (c25519SubtleBlackBox_lowerSound onExit pl _
      (Arm64EnvCtx.empty (fun _ => 0#64) c25519SubtleBlackBox_ccTable)
      (Entails.refl _) (Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun _ => emp)
    (fun xs rs => match xs, rs with | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hlen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  dsimp only [List.map]
  refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp)
    (rets := [.int .w64 ((x0.truncate 8).zeroExtend 64)]) (by v5_vcgen)
    (by simp only [interpBufMem_arm64_nil]; sep_perm)
    (by simp only [interpBufMem_arm64_nil, matchGprList]; exact AtomSep.pure_intro trivial)

#derive_fn_specs sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek"
  from subtle_black_box_u8_atom_ok as subtle_black_box_u8_sym_ok

/-! ## 2. 32-Byte Per-Byte `ptsTo` Decomposition & Shared Bit-Packing Lemmas -/

private def ptsToEachByte (ptr : BitVec 64) (dq : Dfrac) (off : Nat) : List (BitVec 8) → SepProp
  | [] => emp
  | [b] => ptsTo (ptr + BitVec.ofNat 64 off) dq [b]
  | b :: c :: rest =>
    ptsTo (ptr + BitVec.ofNat 64 off) dq [b] ∗ ptsToEachByte ptr dq (off + 1) (c :: rest)

private theorem ptsTo_eq_ptsToEachByte (ptr : BitVec 64) (dq : Dfrac) (off : Nat)
    (bs : List (BitVec 8)) (hne : bs ≠ []) (h : bs.length ≤ 2 ^ 64) :
    ptsTo (ptr + BitVec.ofNat 64 off) dq bs = ptsToEachByte ptr dq off bs := by
  induction bs generalizing off with
  | nil => contradiction
  | cons b rest ih =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [ptsToEachByte]
      rw [show b :: c :: cs = [b] ++ (c :: cs) from rfl,
        AtomSep.ptsTo_append (by simp only [List.length_cons, List.length_nil] at h ⊢; omega)]
      have ha : ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 [b].length = ptr + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]
      rw [ha, ih (off + 1) (by simp) (by simp only [List.length_cons] at h ⊢; omega)]

/-- Unfold a 32-byte `ptsTo` into 32 individual 1-byte `ptsTo` assertions at `ptr + 0#64 .. ptr + 31#64`. -/
@[expose] def ptsToBytes32 (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) : SepProp :=
  ptsTo ptr dq [b0] ∗ ptsTo (ptr + 1#64) dq [b1] ∗ ptsTo (ptr + 2#64) dq [b2] ∗ ptsTo (ptr + 3#64) dq [b3] ∗
  ptsTo (ptr + 4#64) dq [b4] ∗ ptsTo (ptr + 5#64) dq [b5] ∗ ptsTo (ptr + 6#64) dq [b6] ∗ ptsTo (ptr + 7#64) dq [b7] ∗
  ptsTo (ptr + 8#64) dq [b8] ∗ ptsTo (ptr + 9#64) dq [b9] ∗ ptsTo (ptr + 10#64) dq [b10] ∗ ptsTo (ptr + 11#64) dq [b11] ∗
  ptsTo (ptr + 12#64) dq [b12] ∗ ptsTo (ptr + 13#64) dq [b13] ∗ ptsTo (ptr + 14#64) dq [b14] ∗ ptsTo (ptr + 15#64) dq [b15] ∗
  ptsTo (ptr + 16#64) dq [b16] ∗ ptsTo (ptr + 17#64) dq [b17] ∗ ptsTo (ptr + 18#64) dq [b18] ∗ ptsTo (ptr + 19#64) dq [b19] ∗
  ptsTo (ptr + 20#64) dq [b20] ∗ ptsTo (ptr + 21#64) dq [b21] ∗ ptsTo (ptr + 22#64) dq [b22] ∗ ptsTo (ptr + 23#64) dq [b23] ∗
  ptsTo (ptr + 24#64) dq [b24] ∗ ptsTo (ptr + 25#64) dq [b25] ∗ ptsTo (ptr + 26#64) dq [b26] ∗ ptsTo (ptr + 27#64) dq [b27] ∗
  ptsTo (ptr + 28#64) dq [b28] ∗ ptsTo (ptr + 29#64) dq [b29] ∗ ptsTo (ptr + 30#64) dq [b30] ∗ ptsTo (ptr + 31#64) dq [b31]

theorem ptsTo_bytes32_eq (ptr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo ptr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToBytes32 ptr dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
  simpa [ptsToBytes32, ptsToEachByte] using ptsTo_eq_ptsToEachByte ptr dq 0
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
    (by simp) (by simp)

theorem umaddl_ushr51_19 (acc x : BitVec 64) :
    acc + ((x >>> 51).truncate 32).zeroExtend 64 * 19#64 = acc + (x >>> 51) * 19#64 := by bv_solve

theorem hwByte_shift_mask51 (u : BitVec 64) (s : Nat) (hs : s + 8 ≤ 51) :
    (u >>> s).truncate 8 = ((u &&& mask51) >>> s).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    mask51, hi, decide_true, Bool.true_and]
  have hm : (0x7ffffffffffff#64).getLsbD (s + i) = true := by
    have : (0x7ffffffffffff#64).toNat = 2 ^ 51 - 1 := by decide
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]; simp; omega
  simp [hm]

theorem hwByte0_mask51 (u0 : BitVec 64) : u0.truncate 8 = (u0 &&& mask51).truncate 8 := by
  unfold mask51; bv_solve

theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by bv_solve

theorem zext64_trunc32_19 : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := rfl

theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
           b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

/-! ## 3. `FieldElement51::to_bytes` -/

private theorem bufCell_read_le64 {base addr : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (h : addr = base) :
    (BufCell.init base dq (Arm64.leBytes64 v)).read addr .w64 = some (.int .w64 v) := by
  subst h
  rw [BufCell.read_init_zero _ _ _ .w64 (by simp [Arm64.leBytes64]) (by simp [Arm64.leBytes64]),
    List.take_of_length_le (by simp [MemW.bytes, Arm64.leBytes64]), ProofLib.V4.Tactics.val_decodeLE_w64]

private theorem encodeLE_w16_insert8 (x y : BitVec 8) :
    Val.encodeLE .w16 (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 x) (BitVec.zeroExtend 16 y))) =
      [x, y] := by
  rw [ProofLib.V4.L2.bvInsertBits_pair_append]
  simp only [Val.encodeLE, Val.asInt, AsmCore.leBytes16, List.cons.injEq, and_true]
  exact ⟨by bv_solve, by bv_solve⟩

private theorem encodeLE_w32_insert8 (a b c d : BitVec 8) :
    Val.encodeLE .w32 (.int .w32 (bvInsertBits 16 16
      (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b)))
      (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 c) (BitVec.zeroExtend 16 d))))) =
      [a, b, c, d] := by
  rw [ProofLib.V4.L2.bvInsertBits_pair_append, ProofLib.V4.L2.bvInsertBits_pair_append,
    ProofLib.V4.L2.bvInsertBits_pair_append]
  simp only [Val.encodeLE, Val.asInt, AsmCore.leBytes32, List.cons.injEq, and_true]
  exact ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem updateBytes_cons (bs : List (BitVec 8)) (off : Nat) (b : BitVec 8)
    (rest : List (BitVec 8)) (h : off + (b :: rest).length ≤ bs.length) :
    updateBytes bs off (b :: rest) = updateBytes (bs.set off b) (off + 1) rest := by
  induction bs generalizing off with
  | nil => simp at h
  | cons a xs ih =>
    cases off with
    | zero =>
      simp only [updateBytes, List.length_cons, List.take_zero, List.nil_append,
        List.set_cons_zero, List.take_succ_cons, List.cons_append]
      rw [show 0 + (rest.length + 1) = rest.length + 1 by omega,
        show 1 + rest.length = rest.length + 1 by omega, List.drop_succ_cons, List.drop_succ_cons]
    | succ k =>
      have hsub := ih k (by simp only [List.length_cons] at h ⊢; omega)
      simp only [updateBytes, List.length_cons] at hsub ⊢
      rw [show k + 1 + (rest.length + 1) = (k + (rest.length + 1)) + 1 by omega,
        show k + 1 + 1 + rest.length = (k + 1 + rest.length) + 1 by omega,
        List.set_cons_succ, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.cons_append, List.cons_append, List.cons_append, List.cons_append]
      exact congrArg (a :: ·) hsub

private theorem bufCell_write_w8_at_32 (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat) (b : BitVec 8)
    (hlen : bs.length = 32) (hlt : off < 32) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w8 (.int .w8 b) =
    some [.init base .full (bs.set off b)] :=
  BufCell.write_init_w8 base bs off b (by omega) (by omega)

private theorem bufCell_write_w16_at_32 (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat) (x y : BitVec 8)
    (hlen : bs.length = 32) (hlt : off + 2 ≤ 32) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w16
      (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 x) (BitVec.zeroExtend 16 y))) =
    some [.init base .full ((bs.set off x).set (off + 1) y)] := by
  rw [BufCell.write_init_at base bs off .w16 _ (by omega) (by simp [MemW.bytes]; omega),
    encodeLE_w16_insert8, updateBytes_cons _ _ _ _ (by simp; omega),
    updateBytes_cons _ _ _ _ (by simp; omega)]
  simp [updateBytes]

private theorem bufCell_write_w16_zero_32 (base : BitVec 64) (bs : List (BitVec 8)) (x y : BitVec 8)
    (hlen : bs.length = 32) :
    (BufCell.init base .full bs).write base .w16
      (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 x) (BitVec.zeroExtend 16 y))) =
    some [.init base .full ((bs.set 0 x).set 1 y)] := by
  simpa only [BitVec.add_zero] using bufCell_write_w16_at_32 base bs 0 x y hlen (by decide)

private theorem bufCell_write_w32_at_32 (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (a b c d : BitVec 8) (hlen : bs.length = 32) (hlt : off + 4 ≤ 32) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w32
      (.int .w32 (bvInsertBits 16 16
        (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b)))
        (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 c) (BitVec.zeroExtend 16 d))))) =
    some [.init base .full ((((bs.set off a).set (off + 1) b).set (off + 2) c).set (off + 3) d)] := by
  rw [BufCell.write_init_at base bs off .w32 _ (by omega) (by simp [MemW.bytes]; omega),
    encodeLE_w32_insert8, updateBytes_cons _ _ _ _ (by simp; omega),
    updateBytes_cons _ _ _ _ (by simp; omega), updateBytes_cons _ _ _ _ (by simp; omega),
    updateBytes_cons _ _ _ _ (by simp; omega)]
  simp [updateBytes]

local macro "fe_step " hbs:ident : tactic => `(tactic| (
  first
    | buf_pure 30
    | (buf_store 5
       focus
         first
           | ((with_reducible apply bufCell_write_w32_at_32) <;>
                first | decide | ((try simp only [List.length_set]); exact $hbs))
           | ((with_reducible apply bufCell_write_w16_zero_32)
              (try simp only [List.length_set]); exact $hbs)
           | ((with_reducible apply bufCell_write_w16_at_32) <;>
                first | decide | ((try simp only [List.length_set]); exact $hbs))
           | ((with_reducible apply bufCell_write_w8_at_32) <;>
                first | decide | ((try simp only [List.length_set]); exact $hbs)))
    | (buf_br; buf_enter)
))

theorem fe51_to_bytes_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom.id)
      (CodeAtomLoaded
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
        pl)
      (fe51ToBytesSpec outPtr inPtr dqIn fe) := by
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty
    (fun _ => pl.atomAddr
      rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom.id)
    c25519Field51ToBytes_ccTable
  let spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [.int .w64 outPtr, .int .w64 inPtr] ∧ Fe51Wide fe ∧
          outPtr.toNat + 32 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsToUninit outPtr 32 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
      post := fun _ _ =>
        ptsTo outPtr .full (natToLeBytes 32 (fe51ToFp fe)) ∗ ptsTo inPtr dqIn (fe51Bytes fe) }
  refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_
    (abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0)
      (cc := c25519Field51ToBytes_cc) (fn := c25519Field51ToBytes_l2) (spec := spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl ?_ ?_)
  · intro rb
    dsimp only [fe51ToBytesSpec, spec, V4CallSpec.toAbiSpec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx8, hx0, hw, hout, hin⟩ =>
      Entails.trans (by sep_perm : (ptsToUninit outPtr 32 ∗ ptsTo inPtr dqIn (fe51Bytes fe)) ⊢
          (emp ∗ ptsToUninit outPtr 32 ∗ ptsTo inPtr dqIn (fe51Bytes fe)))
        (AtomSep.sepConj_mono (AtomSep.pure_intro ⟨by
          change [Val.int .w64 rb.x8, Val.int .w64 rb.x0] = [.int .w64 outPtr, .int .w64 inPtr]
          rw [hx8, hx0], hw, hout, hin⟩) (Entails.refl _))
  · intro _ _; exact Entails.refl _
  · intro envCtx _ _ _ _
    exact c25519Field51ToBytes_lowerSound onExit pl _ envCtx (Entails.refl _)
      (Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  · intro args
    refine AtomSep.pure_sepConj_elim_left ?_
    rintro ⟨rfl, hw, hout, hin⟩
    refine wpProgCall_materialize_uninit arm64V4Arch .erased _ ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 0 0 _ _ outPtr 32 _ fun bs hbs => ?_
    rw [ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo]
    let cells (out : List (BitVec 8)) : BufMem :=
      [.init inPtr dqIn (Arm64.leBytes64 fe.l0), .init (inPtr + 8#64) dqIn (Arm64.leBytes64 fe.l1),
       .init (inPtr + 16#64) dqIn (Arm64.leBytes64 fe.l2), .init (inPtr + 24#64) dqIn (Arm64.leBytes64 fe.l3),
       .init (inPtr + 32#64) dqIn (Arm64.leBytes64 fe.l4), .init outPtr .full out]
    refine Entails.trans ?_ (wpProgCall_of_bufReaches_noKept (A := arm64V4Arch)
      (P := MidProg.add MidProg.empty 0 { fn := c25519Field51ToBytes_l2, cc := 0 })
      (ext := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
      (sym := 0) (cc := 0) (args := [.int .w64 outPtr, .int .w64 inPtr]) (rets := [])
      (m₀ := cells bs) (m₁ := cells (fe51ToBytesPure fe))
      (F := emp) (raw := BufRawSem.empty) Mem2RegPlan.empty rfl rfl (checkMem2Reg_empty _) rfl ?_ ?_)
    · simp only [cells, interpBufMem_arm64_init, interpBufMem_arm64_nil]
      change (ptsTo outPtr .full _ ∗ _) ⊢ ((_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ emp) ∗ emp)
      dsimp only [AtomSep.ptsToU64]; sep_perm
    · intro ab _
      dsimp only [cells]
      buf_enter; buf_pure 2
      buf_load 4; · exact bufCell_read_le64 rfl
      buf_load 0; · exact bufCell_read_le64 rfl
      buf_pure 2; buf_load 1; · exact bufCell_read_le64 rfl
      buf_pure 18; buf_load 2; · exact bufCell_read_le64 rfl
      buf_pure 2; buf_load 3; · exact bufCell_read_le64 (by bv_solve)
      buf_pure 34
      have hmask : (2251799813685247#64 : BitVec 64) = mask51 := rfl
      simp only [hmask, umaddl_ushr51_19]
      dsimp only [fe51ToBytesPure, fe51CanonLimbs, fe51CanonFromWeak, fe51Quot, fe51WeakReduce]
      generalize ((fe.l0 &&& mask51) + (fe.l4 >>> 51) * 19#64 +
        (((fe.l4 &&& mask51) + (fe.l3 >>> 51) +
          (((fe.l3 &&& mask51) + (fe.l2 >>> 51) +
            (((fe.l2 &&& mask51) + (fe.l1 >>> 51) +
              (((fe.l1 &&& mask51) + (fe.l0 >>> 51) +
                (((fe.l0 &&& mask51) + (fe.l4 >>> 51) * 19#64 + 19#64) >>> 51)) >>> 51)) >>> 51)) >>> 51)) >>> 51) * 19#64) = v0
      generalize (fe.l1 &&& mask51) + (fe.l0 >>> 51) = w1
      generalize (fe.l2 &&& mask51) + (fe.l1 >>> 51) = w2
      generalize (fe.l3 &&& mask51) + (fe.l2 >>> 51) = w3
      generalize (fe.l4 &&& mask51) + (fe.l3 >>> 51) = w4
      repeat buf_pure 30
      generalize w1 + (v0 >>> 51) = v1; generalize w2 + (v1 >>> 51) = v2
      generalize w3 + (v2 >>> 51) = v3; generalize w4 + (v3 >>> 51) = v4
      repeat fe_step hbs
      buf_ret
      refine ⟨⟨[], rfl⟩, ?_⟩
      rcases list_len32_expand hbs with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
      simp only [Nat.reduceAdd, List.set, packLimbs51ToBytes32, List.cons.injEq, BufCell.init.injEq,
        true_and, and_true]
      repeat' constructor
      all_goals first
        | exact hwByte0_mask51 _
        | exact hwByte_shift_mask51 _ _ (by decide)
        | (dsimp only [bvInsertBits, mask51]; bv_solve)
    · simp only [cells, interpBufMem_arm64_init, interpBufMem_arm64_nil, fe51ToBytesPure_eq_natToLeBytes hw]
      change ((_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ emp) ∗ emp) ⊢
        (ptsTo outPtr .full (natToLeBytes 32 (fe51ToFp fe)) ∗ ptsTo inPtr dqIn (fe51Bytes fe))
      rw [ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo, AtomSep.ptsToU64]; sep_perm

#derive_fn_specs sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes"
  from fe51_to_bytes_atom_ok as fe51_to_bytes_sym_ok

/-! ## 4. `<[u8] as ConstantTimeEq>::ct_eq` (32-Byte Slices) -/

private theorem ct_bb_byte_eq (x y : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      (if (BitVec.zeroExtend 32 x != BitVec.zeroExtend 32 y) = true then 0#32 else 1#32))) =
    if x == y then 1#64 else 0#64 := by cases h : (x == y) <;> bv_solve

private theorem trunc32_choice (p : Bool) :
    BitVec.truncate 32 (if p then 1#64 else 0#64) = if p then 1#32 else 0#32 := by cases p <;> rfl

private theorem and32_choice (p q : Bool) :
    (if p then 1#32 else 0#32) &&& (if q then 1#32 else 0#32) = if (p && q) then 1#32 else 0#32 := by
  cases p <;> cases q <;> decide

private theorem and32_one_choice (p : Bool) :
    (if p then 1#32 else 0#32) &&& 1#32 = if p then 1#32 else 0#32 := by cases p <;> decide

private theorem zext64_choice (p : Bool) :
    BitVec.zeroExtend 64 (if p then 1#32 else 0#32) = if p then 1#64 else 0#64 := by cases p <;> rfl

private theorem ct_bb_choice (p : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (if p then 1#64 else 0#64)) =
    if p then 1#64 else 0#64 := by cases p <;> decide

private theorem trunc32_zext64_w8 (x : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = BitVec.zeroExtend 32 x := by bv_solve

private theorem decodeLE_w8_take1_drop_32 {bs : List (BitVec 8)} (h : bs.length = 32)
    (k : Nat) (hk : k < 32) :
    Val.decodeLE .w8 ((bs.drop k).take 1) = .int .w8 (bs[k]'(by omega)) := by
  rw [show (bs.drop k).take 1 = [bs[k]'(by omega)] from by rw [List.drop_eq_getElem_cons (by omega)]; rfl]; rfl

local macro "ct_step " hA:ident hB:ident : tactic => `(tactic| (
  prog_steps
  repeat (
    (first
      | (rw [decodeLE_w8_take1_drop_32 $hA] <;> try decide)
      | (rw [decodeLE_w8_take1_drop_32 $hB] <;> try decide))
    repeat (first
      | rw [ProofLib.Core.V5.evalCorePureOp_zext]
      | rw [ProofLib.Core.V5.evalCorePureOp_trunc]
      | rw [ProofLib.Core.V5.evalCorePureOp_cmp_ne]
      | rw [ProofLib.Core.V5.evalCorePureOp_select_int]))
  prog_ext_call! => r
  refine AtomSep.pure_sepConj_elim_left fun hr => ?_
  (try rw [trunc32_zext64_w8] at hr)
  (try rw [trunc32_zext64_w8] at hr)
  rw [ct_bb_byte_eq] at hr
))

/-- Context-generic `AbiCallOk` contract for `<[u8] as subtle::ConstantTimeEq>::ct_eq` on
    32-byte slices (`crypto25519_dalek` atom), shared by `SubtleCtEq` and `Protocol.CoreCurve`. -/
theorem subtle_ct_eq_32_atom_ok_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl)
    (hven : ∀ off ∈ ctEqCallOffsets,
      pl.veneerAt
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id
        off = none)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
      ctx
      (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB) := by
  have hcov : ∀ r ∈
      rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ ctEqCallOffsets := by decide
  have hVenAll : ctx ⊢ AtomVeneersLoaded
      rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl :=
    Entails.trans (AtomSep.affine_elim _)
      (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (hcov r hr hk))
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr subtleBlackBoxU8Sym
    else pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id
  let stackOf : SymId → Nat := fun s => if s == 0 then 16 else 64
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr c25519SubtleCtEq_ccTable).withCall 0 1
    (mkV4GprSpec 1 1 1 (fun _ => emp) fun xs rs =>
      match xs, rs with | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝ | _, _ => ⌜False⌝)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 1) (sym := 0) (ccId := 1)
      (arm64ExtSound_empty symAddr c25519SubtleCtEq_ccTable stackOf)
      rfl (by decide) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hbb
  let P : MidProg := MidProg.add MidProg.empty 1
    { fn := c25519SubtleCtEq_l2, cc := 0,
      abPred := FrameChunksAbLayout c25519SubtleCtEq_hints.frameSize c25519SubtleCtEq_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hCalls => by
      refine c25519SubtleCtEq_lowerSoundWith onExit pl ctx envCtx 16 (fun _ => 16)
        hcode hVenAll (by decide) ?_
      intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [c25519SubtleCtEq_hints, List.mem_singleton] at hMem; subst hMem
      refine ⟨rfl, ?_⟩
      have hAddr : ext.symAddr 0 =
          pl.resolveTarget (AtomSep.ObjLink.TargetRef.sym subtleBlackBoxU8Sym false) 0 := by
        change pl.symAddr subtleBlackBoxU8Sym = pl.symAddr subtleBlackBoxU8Sym + 0#64
        exact (BitVec.add_zero _).symm
      dsimp only [subtleBlackBoxU8Sym] at hAddr ⊢
      rw [← hAddr]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 2) (nRets := 1) (tp := 0#64) (sym := 1) (ccId := 0)
    hLinked rfl (Nat.le_refl 64)
    (fun xs => match xs with
      | [a, b] =>
        ⌜a = ptrA ∧ b = ptrB ∧ bsA.length = 32 ∧ bsB.length = 32 ∧
          ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = if bsA == bsB then 1#64 else 0#64⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
  dsimp only [List.map]
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.affine_elim _) (Entails.refl _)) ?_
  rw [AtomSep.emp_sepConj]
  refine AtomSep.pure_sepConj_elim_left ?_
  rintro ⟨rfl, rfl, hlenA, hlenB, hboundA, hboundB⟩
  prog_inline; intro ab _; prog_enter
  repeat ct_step hlenA hlenB
  prog_steps; prog_ext_call! => rFinal
  refine AtomSep.pure_sepConj_elim_left fun hrFinal => ?_
  simp only [matchGprList]
  have hEq : rFinal = if (bsA == bsB) = true then 1#64 else 0#64 := by
    rw [hrFinal]
    simp only [*, trunc32_choice, and32_choice, and32_one_choice, zext64_choice, ct_bb_choice]
    rcases list_len32_expand hlenA with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, rfl⟩
    rcases list_len32_expand hlenB with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
    apply (fun {p q : Bool} (h : p = q) => h ▸ rfl : ∀ {p q : Bool}, p = q →
      (if p = true then 1#64 else 0#64) = (if q = true then 1#64 else 0#64))
    rw [Bool.eq_iff_iff]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Bool.and_eq_true, beq_iff_eq,
      List.cons.injEq, and_true]
    grind
  exact Entails.trans (by sep_perm : (ptsTo a dqA bsA ∗ ptsTo b dqB bsB) ⊢
      (emp ∗ ptsTo a dqA bsA ∗ ptsTo b dqB bsB))
    (AtomSep.sepConj_mono (AtomSep.pure_intro hEq) (Entails.refl _))

theorem subtle_ct_eq_32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8))
    (hven : ∀ off ∈ ctEqCallOffsets,
      pl.veneerAt
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id
        off = none)
    (hsym : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
      (CodeAtomLoaded
          rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
        CodeAtomLoaded
          rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB) :=
  subtle_ct_eq_32_atom_ok_ctx ptrA ptrB dqA dqB bsA bsB (by sep_frame) hven
    (by rw [hsym]; exact (subtle_black_box_u8_atom_ok onExit pl).mono_ctx (by sep_frame))

end LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
