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
import GeneratedLean.VDec.EdwardsMulByPow2Decomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `EdwardsPoint::mul_by_pow_2` (`EdwardsMulPow2`)

Proves `0-sorry` `AbiCallOk` contract `edwards_mul_by_pow_2_atom_ok` (`LibsignalBinary`)
via verified decompilation (`GeneratedLean.VDec.EdwardsMulByPow2Decomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 fe51Bytes fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edwardsMulByPow2Spec iterEdDouble projDoubleSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  ed51Valid_to_proj51Valid completed51_as_proj51_valid completed51_as_ed51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsToU128_eq proj51Bytes_ptsToSimd_eq
)
open LibsignalBinary.Generated.Crypto (
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
)
open GeneratedLean.VDec.EdwardsMulByPow2Decomp (
  edwardsMulByPow2MachCFG edwardsMulByPow2Hints edwardsMulByPow2IR
  edwardsMulByPow2_decompiled edwardsMulByPow2_all64
)
open VDec.IR (CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpecSret
  calleeAbiEnv_2 calleeEntryOk_abi_sret
  liftFnAtom_abi_sret_sound_withMaxCalleeStack irFnOk_abiSret2
)

private abbrev mulPow2Atom :=
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom

/-- Call-site byte offsets in `EdwardsPoint::mul_by_pow_2`. -/
@[expose] def mulByPow2CallOffsets : List Nat :=
  [0x70, 0x80, 0x90, 0xa0, 0xe0, 0xf0, 0x100, 0x110, 0x120]

private def mulPow2Callees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl edwardsMulByPow2MachCFG.symSigs
    [fun s => ∃ dst src dIn p Q, s = abiCallSpecSret 1 0 (projDoubleSpec dst src dIn p Q),
     fun s => ∃ dst pA pB dA dB a b, s = abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b)]

private theorem mulPow2_relocs_mem :
    ∀ r ∈ mulPow2Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ mulByPow2CallOffsets := by
  decide

private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 448 ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ 448 := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have hoff : off < 2 ^ 64 := by omega
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem out_slot_bnd {outPtr : BitVec 64} (hout : outPtr.toNat + 160 ≤ 2 ^ 64)
    {off : Nat} (hle : off + 40 ≤ 160 := by decide) :
    (outPtr + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  have hlt : outPtr.toNat < 2 ^ 64 := outPtr.isLt
  have h1 : (outPtr + BitVec.ofNat 64 off).toNat = outPtr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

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

private theorem bupd_proj51_uninit (p : BitVec 64) (pt : Proj51Point) :
    ptsTo p .full (proj51Bytes pt) ⊢ |==> ptsToUninit p 120 := by
  have h := ptsTo_uninit_of_full p (proj51Bytes pt)
  have hlen : (proj51Bytes pt).length = 120 := by simp [proj51Bytes]
  rwa [hlen] at h

private theorem bupd_completed51_uninit (p : BitVec 64) (c : Completed51Point) :
    ptsTo p .full (completed51Bytes c) ⊢ |==> ptsToUninit p 160 := by
  have h := ptsTo_uninit_of_full p (completed51Bytes c)
  have hlen : (completed51Bytes c).length = 160 := by simp [completed51Bytes]
  rwa [hlen] at h

private theorem subFlags32_eq_iff (n : Nat) (_hpos : 0 < n) (hlt : n < 2 ^ 32) :
    Arm64.ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 32 n) 1#32) = decide (n = 1) := by
  have h1 : (BitVec.ofNat 32 n == 1#32) = decide (n = 1) := by
    by_cases h : n = 1
    · subst h; rfl
    · have hne : BitVec.ofNat 32 n ≠ 1#32 := by
        intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  simpa using h1

private theorem subFlags32_ne_iff (n : Nat) (_hpos : 0 < n) (hlt : n < 2 ^ 32) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 32 n) 1#32) = decide (n ≠ 1) := by
  have h1 : (BitVec.ofNat 32 n != 1#32) = decide (n ≠ 1) := by
    by_cases h : n = 1
    · subst h; rfl
    · have hne : BitVec.ofNat 32 n ≠ 1#32 := by
        intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  simpa using h1

private theorem zext64_ofNat32_sub1 (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n - 1#32) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem trunc32_ofNat64 (n : Nat) (hlt : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem mulPow2_b3_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret selfPtr : BitVec 64)
    (dqSelf : Dfrac) (pt : Ed51Point) (acc : Proj51Point) (Q : EdPoint)
    (hab : (ab 0).toNat + 448 ≤ Arm64.USER_VA_LIMIT)
    (hout_bnd : sret.toNat + 160 ≤ 2 ^ 64)
    (hacc : Proj51Valid acc Q)
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hQ : Qpost [] =
      ((AtomSep.sepExists fun out : Ed51Point =>
          ⌜Ed51Valid out (edAdd Q Q)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt)) ∗ ptsToUninit (ab 0) 448 ∗ emp) :
    IRReaches edwardsMulByPow2IR (mulPow2Callees pl) ab Qpost 3
      [VDec.IR.Val.i64 sret]
      (ptsToUninit (ab 0) 160 ∗
       ptsTo (ab 0 + 160#64) .full (proj51Bytes acc) ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 288#64) 160 ∗
       ptsToUninit sret 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt)) Qtail := by
  ir_enter; ir_steps
  ir_call (projDoubleSpec (ab 0 + 288#64) (ab 0 + 160#64) .full acc Q)
  rotate_left 1; exact ⟨rfl, rfl, hacc, ab_slot_bnd hab (off := 288) (sz := 160), ab_slot_bnd hab (off := 160) (sz := 120)⟩
  ir_exists c; ir_pure_left hc
  ir_alloca_split sret [40, 40, 40, 40]
  ir_sep_rw [ptsTo_completed51_fields (ab 0 + 288#64) .full c]
  simp only [BitVec.add_assoc]
  ir_steps
  ir_call (fe51MulSpec sret (ab 0 + 288#64) (ab 0 + 408#64) .full .full c.X c.T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hc.1.1, hc.1.2.2.2,
    by simpa using out_slot_bnd hout_bnd (off := 0), ab_slot_bnd hab (off := 288) (sz := 40), ab_slot_bnd hab (off := 408) (sz := 40)⟩
  ir_exists xOut; ir_pure_left ⟨hxOut_t, hxOut_fp⟩
  ir_steps
  ir_call (fe51MulSpec (sret + 40#64) (ab 0 + 328#64) (ab 0 + 368#64) .full .full c.Y c.Z)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hc.1.2.1, hc.1.2.2.1,
    out_slot_bnd hout_bnd (off := 40), ab_slot_bnd hab (off := 328) (sz := 40), ab_slot_bnd hab (off := 368) (sz := 40)⟩
  ir_exists yOut; ir_pure_left ⟨hyOut_t, hyOut_fp⟩
  ir_steps
  ir_call (fe51MulSpec (sret + 80#64) (ab 0 + 368#64) (ab 0 + 408#64) .full .full c.Z c.T)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hc.1.2.2.1, hc.1.2.2.2,
    out_slot_bnd hout_bnd (off := 80), ab_slot_bnd hab (off := 368) (sz := 40), ab_slot_bnd hab (off := 408) (sz := 40)⟩
  ir_exists zOut; ir_pure_left ⟨hzOut_t, hzOut_fp⟩
  ir_steps
  ir_call (fe51MulSpec (sret + 120#64) (ab 0 + 288#64) (ab 0 + 328#64) .full .full c.X c.Y)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hc.1.1, hc.1.2.1,
    out_slot_bnd hout_bnd (off := 120), ab_slot_bnd hab (off := 288) (sz := 40), ab_slot_bnd hab (off := 328) (sz := 40)⟩
  ir_exists tOut; ir_pure_left ⟨htOut_t, htOut_fp⟩
  have hc_fold :
      (ptsTo (ab 0 + 288#64) .full (fe51Bytes c.X) ∗
       ptsTo (ab 0 + 328#64) .full (fe51Bytes c.Y) ∗
       ptsTo (ab 0 + 368#64) .full (fe51Bytes c.Z) ∗
       ptsTo (ab 0 + 408#64) .full (fe51Bytes c.T)) =
      ptsTo (ab 0 + 288#64) .full (completed51Bytes c) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_completed51_fields (ab 0 + 288#64) .full c).symm
  ir_sep_rw [hc_fold]
  ir_sep_apply (bupd_proj51_uninit (ab 0 + 160#64) acc)
  ir_sep_apply (bupd_completed51_uninit (ab 0 + 288#64) c)
  ir_alloca_reclaim (ab 0)
  ir_steps
  have hout_val : Ed51Valid ⟨xOut, yOut, zOut, tOut⟩ (edAdd Q Q) :=
    completed51_as_ed51_valid hc hxOut_t hxOut_fp hyOut_t hyOut_fp hzOut_t hzOut_fp htOut_t htOut_fp
  have hout_join := (ptsTo_ed51_fields sret .full ⟨xOut, yOut, zOut, tOut⟩).symm
  rw [hQ]
  refine Entails.trans ?_
    (sepConj_mono (sepConj_mono_left _ (AtomSep.sepExists_intro _ ⟨xOut, yOut, zOut, tOut⟩)) (Entails.refl _))
  refine Entails.trans ?_
    (sepConj_mono (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hout_val (Entails.refl _))) (Entails.refl _))
  rw [← hout_join]
  sep_cancel

private theorem mulPow2_b2_loop_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret selfPtr : BitVec 64)
    (dqSelf : Dfrac) (pt : Ed51Point)
    (hab : (ab 0).toNat + 448 ≤ Arm64.USER_VA_LIMIT)
    (hout_bnd : sret.toNat + 160 ≤ 2 ^ 64)
    (Qpost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (m : Nat) (acc : Proj51Point) (Q : EdPoint),
      0 < m → m < 2 ^ 32 → Proj51Valid acc Q →
      (Qpost [] =
        ((AtomSep.sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (iterEdDouble (m + 1) Q)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) ∗ ptsToUninit (ab 0) 448 ∗ emp) →
      IRReaches edwardsMulByPow2IR (mulPow2Callees pl) ab Qpost 2
        [VDec.IR.Val.i64 (BitVec.ofNat 64 m), VDec.IR.Val.i64 sret]
        (ptsToUninit (ab 0) 160 ∗
         ptsTo (ab 0 + 160#64) .full (proj51Bytes acc) ∗
         ptsToUninit (ab 0 + 280#64) 8 ∗
         ptsToUninit (ab 0 + 288#64) 160 ∗
         ptsToUninit sret 160 ∗
         ptsTo selfPtr dqSelf (ed51Bytes pt)) Qtail := by
  intro m
  induction m with
  | zero => intro _ _ hm; omega
  | succ m' ih =>
    intro acc Q hm_pos hm_lt hacc hQ
    ir_enter; ir_steps
    ir_call (projDoubleSpec (ab 0) (ab 0 + 160#64) .full acc Q)
    rotate_left 1; exact ⟨rfl, rfl, hacc,
      by simpa using ab_slot_bnd hab (off := 0) (sz := 160), ab_slot_bnd hab (off := 160) (sz := 120)⟩
    ir_exists c; ir_pure_left hc
    ir_alloca_split (ab 0 + 288#64) [40, 40, 40, 40]
    ir_sep_rw [ptsTo_completed51_fields (ab 0) .full c]
    ir_steps
    ir_call (fe51MulSpec (ab 0 + 288#64) (ab 0) (ab 0 + 120#64) .full .full c.X c.T)
    rotate_left 1; exact ⟨rfl, rfl, rfl, hc.1.1, hc.1.2.2.2,
      ab_slot_bnd hab (off := 288) (sz := 40),
      by simpa using ab_slot_bnd hab (off := 0) (sz := 40), ab_slot_bnd hab (off := 120) (sz := 40)⟩
    ir_exists x1; ir_pure_left ⟨hx1_t, hx1_fp⟩
    ir_steps
    ir_call (fe51MulSpec (ab 0 + 328#64) (ab 0 + 40#64) (ab 0 + 80#64) .full .full c.Y c.Z)
    rotate_left 1; exact ⟨rfl, rfl, rfl, hc.1.2.1, hc.1.2.2.1,
      ab_slot_bnd hab (off := 328) (sz := 40), ab_slot_bnd hab (off := 40) (sz := 40), ab_slot_bnd hab (off := 80) (sz := 40)⟩
    ir_exists y1; ir_pure_left ⟨hy1_t, hy1_fp⟩
    ir_steps
    ir_call (fe51MulSpec (ab 0 + 368#64) (ab 0 + 80#64) (ab 0 + 120#64) .full .full c.Z c.T)
    rotate_left 1; exact ⟨rfl, rfl, rfl, hc.1.2.2.1, hc.1.2.2.2,
      ab_slot_bnd hab (off := 368) (sz := 40), ab_slot_bnd hab (off := 80) (sz := 40), ab_slot_bnd hab (off := 120) (sz := 40)⟩
    ir_exists z1; ir_pure_left ⟨hz1_t, hz1_fp⟩
    let nextAcc : Proj51Point := ⟨x1, y1, z1⟩
    have hnext_val : Proj51Valid nextAcc (edAdd Q Q) :=
      completed51_as_proj51_valid hc hx1_t hx1_fp hy1_t hy1_fp hz1_t hz1_fp
    have hnext_join :
        (ptsTo (ab 0 + 288#64) .full (fe51Bytes x1) ∗
         ptsTo (ab 0 + 328#64) .full (fe51Bytes y1) ∗
         ptsTo (ab 0 + 368#64) .full (fe51Bytes z1)) =
        ptsTo (ab 0 + 288#64) .full (proj51Bytes nextAcc) := by
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_proj51_fields (ab 0 + 288#64) .full nextAcc).symm
    ir_sep_rw [hnext_join, proj51Bytes_ptsTo16_eq (ab 0 + 288#64) .full nextAcc,
               proj51Bytes_ptsTo16_eq (ab 0 + 160#64) .full acc]
    simp only [BitVec.add_assoc]
    ir_steps
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    have h160_join :
        (ptsTo (ab 0 + 160#64) .full (Arm64.leBytes128 (nextAcc.X.l1 ++ nextAcc.X.l0)) ∗
         ptsTo (ab 0 + 176#64) .full (Arm64.leBytes128 (nextAcc.X.l3 ++ nextAcc.X.l2)) ∗
         ptsTo (ab 0 + 192#64) .full (Arm64.leBytes128 (nextAcc.Y.l0 ++ nextAcc.X.l4)) ∗
         ptsTo (ab 0 + 208#64) .full (Arm64.leBytes128 (nextAcc.Y.l2 ++ nextAcc.Y.l1)) ∗
         ptsTo (ab 0 + 224#64) .full (Arm64.leBytes128 (nextAcc.Y.l4 ++ nextAcc.Y.l3)) ∗
         ptsTo (ab 0 + 240#64) .full (Arm64.leBytes128 (nextAcc.Z.l1 ++ nextAcc.Z.l0)) ∗
         ptsTo (ab 0 + 256#64) .full (Arm64.leBytes128 (nextAcc.Z.l3 ++ nextAcc.Z.l2)) ∗
         ptsToU64 (ab 0 + 272#64) .full nextAcc.Z.l4) =
        ptsTo (ab 0 + 160#64) .full (proj51Bytes nextAcc) := by
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using (proj51Bytes_ptsTo16_eq (ab 0 + 160#64) .full nextAcc).symm
    have h288_join :
        (ptsTo (ab 0 + 288#64) .full (Arm64.leBytes128 (nextAcc.X.l1 ++ nextAcc.X.l0)) ∗
         ptsTo (ab 0 + 304#64) .full (Arm64.leBytes128 (nextAcc.X.l3 ++ nextAcc.X.l2)) ∗
         ptsTo (ab 0 + 320#64) .full (Arm64.leBytes128 (nextAcc.Y.l0 ++ nextAcc.X.l4)) ∗
         ptsTo (ab 0 + 336#64) .full (Arm64.leBytes128 (nextAcc.Y.l2 ++ nextAcc.Y.l1)) ∗
         ptsTo (ab 0 + 352#64) .full (Arm64.leBytes128 (nextAcc.Y.l4 ++ nextAcc.Y.l3)) ∗
         ptsTo (ab 0 + 368#64) .full (Arm64.leBytes128 (nextAcc.Z.l1 ++ nextAcc.Z.l0)) ∗
         ptsTo (ab 0 + 384#64) .full (Arm64.leBytes128 (nextAcc.Z.l3 ++ nextAcc.Z.l2)) ∗
         ptsToU64 (ab 0 + 400#64) .full nextAcc.Z.l4) =
        ptsTo (ab 0 + 288#64) .full (proj51Bytes nextAcc) := by
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using (proj51Bytes_ptsTo16_eq (ab 0 + 288#64) .full nextAcc).symm
    have h288_uninit :
        (ptsToUninit (ab 0 + 288#64) 120 ∗ ptsToUninit (ab 0 + 408#64) 40) =
        ptsToUninit (ab 0 + 288#64) 160 := by
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using (@AtomSep.ptsToUninit_add (ab 0 + 288#64) 120 40 (by decide)).symm
    rw [trunc32_ofNat64 (m' + 1) hm_lt, subFlags32_ne_iff (m' + 1) hm_pos hm_lt,
        zext64_ofNat32_sub1 (m' + 1) hm_pos hm_lt]
    cases m' with
    | zero =>
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      ir_sep_rw [← ptsTo_completed51_fields (ab 0) .full c, h160_join, h288_join]
      ir_sep_apply (bupd_completed51_uninit (ab 0) c)
      ir_sep_apply (bupd_proj51_uninit (ab 0 + 288#64) nextAcc)
      ir_sep_rw [h288_uninit]
      refine IRReaches.conseq ?_
        (mulPow2_b3_ok ab sret selfPtr dqSelf pt nextAcc (edAdd Q Q) hab hout_bnd hnext_val Qpost Qtail hQ)
      sep_cancel
    | succ m'' =>
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      ir_sep_rw [← ptsTo_completed51_fields (ab 0) .full c, h160_join, h288_join]
      ir_sep_apply (bupd_completed51_uninit (ab 0) c)
      ir_sep_apply (bupd_proj51_uninit (ab 0 + 288#64) nextAcc)
      ir_sep_rw [h288_uninit]
      refine IRReaches.conseq ?_
        (ih nextAcc (edAdd Q Q) (by omega) (by omega) hnext_val hQ)
      sep_cancel

/-- `AbiCallOk` contract for `EdwardsPoint::mul_by_pow_2`. -/
theorem edwards_mul_by_pow_2_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) (k : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hven : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id)
      ctx
      (edwardsMulByPow2Spec outPtr selfPtr dqSelf pt P k) := by
  have hcallees : CalleeAbiEnv onExit mulPow2Atom pl ctx 416
      edwardsMulByPow2MachCFG.symSigs (mulPow2Callees pl) edwardsMulByPow2MachCFG.sretSyms :=
    calleeAbiEnv_2
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (mulPow2_relocs_mem r hr hk))
        (by rintro _ ⟨dst, src, dIn, p, Q, rfl⟩
            exact ⟨_, rfl, {}, by dsimp [projDoubleSpec]; decide, hdouble dst src dIn p Q⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (mulPow2_relocs_mem r hr hk))
        (by rintro _ ⟨dst, pA, pB, dA, dB, a, b, rfl⟩
            exact ⟨_, rfl, {}, by dsimp [fe51MulSpec]; decide, hmul dst pA pB dA dB a b⟩))
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack
    mulPow2Atom edwardsMulByPow2MachCFG edwardsMulByPow2Hints edwardsMulByPow2IR (mulPow2Callees pl)
    (edwardsMulByPow2Spec outPtr selfPtr dqSelf pt P k)
    2 0 416 hcode edwardsMulByPow2_decompiled edwardsMulByPow2_all64 rfl rfl rfl
    (by dsimp [edwardsMulByPow2Spec]; decide) {} hcallees ?_
  apply irFnOk_abiSret2; intro ab sret a0 a1
  have halloc : allocasUninit ab edwardsMulByPow2IR.allocas 0 = ptsToUninit (ab 0) 448 ∗ emp := rfl
  dsimp only [edwardsMulByPow2Spec]; rw [halloc]
  ir_pure_left ⟨rfl, rfl, ha1, hk_pos, hk_lt, hpt_val, hout_bnd, _hself_bnd⟩
  refine IRReaches.conseq
    (P' := ptsToUninit (ab 0) 448 ∗ ptsToUninit sret 160 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (by sep_cancel)
    (IRReaches.ptsToUninit_va_bound (len := 448) (by decide) fun hab => ?_)
  ir_alloca_split (ab 0) [160, 32, 8, 16, 16, 8, 32, 8, 8, 160]
  ir_sep_rw [ptsTo_ed51_fields a0 dqSelf pt,
             fe51Bytes_ptsTo16_eq a0 dqSelf pt.X,
             fe51Bytes_ptsTo16_eq (a0 + 40#64) dqSelf pt.Y,
             fe51Bytes_ptsTo16_eq (a0 + 80#64) dqSelf pt.Z]
  simp only [BitVec.add_assoc]
  ir_enter; ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, ha1,
    subFlags32_eq_iff k hk_pos hk_lt, zext64_ofNat32_sub1 k hk_pos hk_lt]
  let acc0 : Proj51Point := ⟨pt.X, pt.Y, pt.Z⟩
  have hacc0 : Proj51Valid acc0 P := ed51Valid_to_proj51Valid hpt_val
  have ha0_restore :
      (ptsTo a0 dqSelf (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (a0 + 16#64) dqSelf (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsToU64 (a0 + 32#64) dqSelf pt.X.l4 ∗
       ptsTo (a0 + 40#64) dqSelf (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
       ptsTo (a0 + 56#64) dqSelf (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
       ptsToU64 (a0 + 72#64) dqSelf pt.Y.l4 ∗
       ptsTo (a0 + 80#64) dqSelf (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (a0 + 96#64) dqSelf (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsToU64 (a0 + 112#64) dqSelf pt.Z.l4 ∗
       ptsTo (a0 + 120#64) dqSelf (fe51Bytes pt.T)) =
      ptsTo a0 dqSelf (ed51Bytes pt) := by
    rw [ptsTo_ed51_fields a0 dqSelf pt,
        fe51Bytes_ptsTo16_eq a0 dqSelf pt.X,
        fe51Bytes_ptsTo16_eq (a0 + 40#64) dqSelf pt.Y,
        fe51Bytes_ptsTo16_eq (a0 + 80#64) dqSelf pt.Z]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hacc0_join :
      (ptsTo (ab 0 + 160#64) .full (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (ab 0 + 176#64) .full (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsToU64 (ab 0 + 192#64) .full pt.X.l4 ∗
       ptsTo (ab 0 + 200#64) .full (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
       ptsTo (ab 0 + 216#64) .full (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
       ptsToU64 (ab 0 + 232#64) .full pt.Y.l4 ∗
       ptsTo (ab 0 + 240#64) .full (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (ab 0 + 256#64) .full (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsToU64 (ab 0 + 272#64) .full pt.Z.l4) =
      ptsTo (ab 0 + 160#64) .full (proj51Bytes acc0) := by
    rw [ptsTo_proj51_fields (ab 0 + 160#64) .full acc0,
        fe51Bytes_ptsTo16_eq (ab 0 + 160#64) .full pt.X,
        fe51Bytes_ptsTo16_eq (ab 0 + 160#64 + 40#64) .full pt.Y,
        fe51Bytes_ptsTo16_eq (ab 0 + 160#64 + 80#64) .full pt.Z]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  rcases k with _ | k'
  · omega
  · cases k' with
    | zero =>
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      ir_sep_rw [ha0_restore, hacc0_join]
      refine IRReaches.conseq ?_
        (mulPow2_b3_ok ab sret a0 dqSelf pt acc0 P hab hout_bnd hacc0 _ _ rfl)
      sep_cancel
    | succ k'' =>
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      ir_enter; ir_steps
      ir_sep_rw [ha0_restore, hacc0_join]
      refine IRReaches.conseq ?_
        (mulPow2_b2_loop_ok ab sret a0 dqSelf pt hab hout_bnd _ _ (k'' + 1) acc0 P (by omega) (by omega) hacc0 rfl)
      sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2
