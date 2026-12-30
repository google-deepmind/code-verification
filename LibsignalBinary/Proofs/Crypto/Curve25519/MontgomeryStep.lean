/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.C25519V5MontAsAffineDecomp
import GeneratedLean.VDec.C25519V5MontDiffAddDoubleDecomp

/-!
# Verification of `ProjectivePoint::as_affine` & `differential_add_and_double` (`MontgomeryStep`)

Clean-room ProofLib V5 (Tier 0 `MidProg`) verification of:
1. `montgomery::ProjectivePoint::as_affine` (`mont_projective_as_affine_atom_ok`), and
2. `montgomery::differential_add_and_double` (`mont_diff_add_and_double_atom_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 sepConj sepExists pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepConj_mono sepConj_mono_left sepConj_mono_right bupd_mono)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs FnSpecAt)
open ProofLib.V4 (Val MemW CallConv CallConvId SymId AllocaId V4CallSpec)
open ProofLib.V4.Tactics (val_decodeLE_w64 val_decodeLE_w128
  val_encodeLE_w8 val_encodeLE_w16 val_encodeLE_w32 val_encodeLE_w64 val_encodeLE_w128)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch FrameChunksAbLayout
  readCallConvArgs readCallConvRets callConvToCallSig? V4CallSpec.toCallSpec)
open ProofLib.Core.V5 (MidProg wpProgCall midAllocaRes bv64_add_ofNat leBytes64_len leBytes128_append64)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_noTpidr abiCallOk_of_wpProgCall_ctx abiCallOk_seam_fnSpecAt)
open VerifiedLibraries.Common (fpAdd fpSub fpMul fpSq fpPow fpInv natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom)
open GeneratedLean.VDec.C25519V5MontAsAffineDecomp (c25519MontAsAffine_cc c25519MontAsAffine_ccTable
  c25519MontAsAffine_hints c25519MontAsAffine_l2 c25519MontAsAffine_lowerSoundWith)
open GeneratedLean.VDec.C25519V5MontDiffAddDoubleDecomp (c25519MontDiffAddDouble_cc
  c25519MontDiffAddDouble_ccTable c25519MontDiffAddDouble_hints
  c25519MontDiffAddDouble_l2 c25519MontDiffAddDouble_lowerSoundWith)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 mask51 bias16_0 bias16_k
  fe51Bytes length_fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide
  fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props fe51Quot
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes fe51MulSym fe51Pow2kSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (iterFpSq fpInv_of_pow22501
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec a24 montDiffAddAndDoublePure MontProj51
  montProj51Bytes MontProj51Wide MontProj51Valid ptsTo_montProj51Bytes_split
  fe51A24Plus1 fe51A24Plus1_tight fe51ToFp_a24Plus1 roData_fe51A24Plus1
  asAffineCallOffsets diffAddAndDoubleCallOffsets montProjectiveAsAffineSpec montDiffAddAndDoubleSpec)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  fpAdd_mod_left fpAdd_mod_right fpAdd_comm fpAdd_assoc fpSub_fpAdd_cancel
  fpMul_comm one_fpMul fpAdd_fpMul)

/-! ## 1. Public & Shared Memory, Arithmetic, and External-Call Helpers -/

private abbrev t8 {w : Nat} (x : BitVec w) : BitVec 8 := BitVec.truncate 8 x
private abbrev ins {n : Nat} (lsb width : Nat) (dst src : BitVec n) : BitVec n := ProofLib.V4.bvInsertBits lsb width dst src

private theorem fe51_u128_eq_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4)) := by
  have hb : fe51Bytes fe = Arm64.leBytes128 (fe.l1 ++ fe.l0) ++ (Arm64.leBytes128 (fe.l3 ++ fe.l2) ++ Arm64.leBytes64 fe.l4) := by
    simp only [fe51Bytes, leBytes128_append64, List.append_assoc]
  have h8 := leBytes64_len fe.l4
  rw [hb, AtomSep.ptsTo_append (by simp [h8]), show (Arm64.leBytes128 (fe.l1 ++ fe.l0)).length = 16 by simp, bv64_add_ofNat,
      AtomSep.ptsTo_append (by simp [h8]), show (Arm64.leBytes128 (fe.l3 ++ fe.l2)).length = 16 by simp, bv64_add_ofNat]

private theorem fe51_u128_eq (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗ ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) := by simpa only [BitVec.add_zero] using fe51_u128_eq_off p 0 dq fe

theorem fe51_u128_split_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) := Entails.of_eq (fe51_u128_eq_off p off dq fe)

theorem fe51_u128_join_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := Entails.of_eq (fe51_u128_eq_off p off dq fe).symm

theorem fe51_u128_reclaim_off (p : BitVec 64) (off : Nat) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) .full (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) .full (Arm64.leBytes64 fe.l4) ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 off) 40 :=
  Entails.trans (fe51_u128_join_off p off .full fe) (AtomSep.stackFrame_ptsTo_to_uninit_len (length_fe51Bytes fe))

private theorem fe51_u64_eq_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (Arm64.leBytes64 fe.l1) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (Arm64.leBytes64 fe.l3) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4)) := by
  rw [ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo, ptsToU64]; simp only [bv64_add_ofNat]

theorem fe51_u64_reclaim_off (p : BitVec 64) (off : Nat) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) .full (Arm64.leBytes64 fe.l0) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 8)) .full (Arm64.leBytes64 fe.l1) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (Arm64.leBytes64 fe.l2) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 24)) .full (Arm64.leBytes64 fe.l3) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) .full (Arm64.leBytes64 fe.l4) ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 off) 40 :=
  Entails.trans (Entails.of_eq (fe51_u64_eq_off p off .full fe).symm)
    (AtomSep.stackFrame_ptsTo_to_uninit_len (length_fe51Bytes fe))

private theorem fe51_u64_join_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (Arm64.leBytes64 fe.l1) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (Arm64.leBytes64 fe.l3) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢ ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) :=
  Entails.of_eq (fe51_u64_eq_off p off dq fe).symm

private theorem umaddl_ushr51_19 (x : BitVec 64) : ((x >>> 51).truncate 32).zeroExtend 64 * 19#64 = (x >>> 51) * 19#64 := by bv_solve
private theorem sub_add_eq_add_sub (a b c : BitVec 64) : a - b + c = (a + c) - b := by bv_solve
private theorem leBytes16_insert8 (b0 b1 : BitVec 8) :
    AsmCore.leBytes16 (ins 8 8 (BitVec.zeroExtend 16 b0) (BitVec.zeroExtend 16 b1)) = [b0, b1] := by
  simp only [AsmCore.leBytes16, ins, ProofLib.V4.bvInsertBits, List.cons.injEq, and_true]; exact ⟨by bv_solve, by bv_solve⟩
private theorem leBytes32_insert16 (b0 b1 b2 b3 : BitVec 8) :
    AsmCore.leBytes32 (ins 16 16 (BitVec.zeroExtend 32 (ins 8 8 (BitVec.zeroExtend 16 b0) (BitVec.zeroExtend 16 b1)))
      (BitVec.zeroExtend 32 (ins 8 8 (BitVec.zeroExtend 16 b2) (BitVec.zeroExtend 16 b3)))) = [b0, b1, b2, b3] := by
  simp only [AsmCore.leBytes32, ins, ProofLib.V4.bvInsertBits, List.cons.injEq, and_true]; exact ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
private theorem trunc8_mask51_zero (u : BitVec 64) : t8 (u &&& mask51) = t8 u := by unfold t8 mask51; bv_solve
private theorem trunc8_mask51_shr (u : BitVec 64) (k : Nat) (hk : k ≤ 43) : t8 ((u &&& mask51) >>> k) = t8 (u >>> k) := by
  have h51 : ∀ n < 51, mask51.getLsbD n = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [t8, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, h51 (k + i) (by omega), Bool.and_true]

private theorem pack32_unmasked_eq (u0 u1 u2 u3 u4 : BitVec 64) :
    [ t8 u0, t8 (u0 >>> 8), t8 (u0 >>> 16), t8 (u0 >>> 24), t8 (u0 >>> 32), t8 (u0 >>> 40),
      t8 (ins 3 29 (BitVec.truncate 32 (u0 >>> 48)) (BitVec.truncate 32 u1)),
      t8 (u1 >>> 5), t8 (u1 >>> 13), t8 (u1 >>> 21), t8 (u1 >>> 29), t8 (u1 >>> 37),
      t8 (BitVec.truncate 32 (u1 >>> 45 &&& 63#64) ||| BitVec.truncate 32 u2 <<< 6),
      t8 (u2 >>> 2), t8 (u2 >>> 10), t8 (u2 >>> 18), t8 (u2 >>> 26), t8 (u2 >>> 34), t8 (u2 >>> 42),
      t8 (BitVec.truncate 32 (u2 >>> 50 &&& 1#64) ||| BitVec.truncate 32 u3 <<< 1),
      t8 (u3 >>> 7), t8 (u3 >>> 15), t8 (u3 >>> 23), t8 (u3 >>> 31), t8 (u3 >>> 39),
      t8 (BitVec.truncate 32 (u3 >>> 47 &&& 15#64) ||| BitVec.truncate 32 u4 <<< 4),
      t8 (u4 >>> 4), t8 (u4 >>> 12), t8 (u4 >>> 20), t8 (u4 >>> 28), t8 (u4 >>> 36), t8 (u4 >>> 44 &&& 127#64) ] =
      packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ := by
  have hb6 : t8 (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)) = t8 (ins 3 29 (BitVec.truncate 32 (u0 >>> 48)) (BitVec.truncate 32 u1)) := by unfold t8 mask51 ins ProofLib.V4.bvInsertBits; bv_solve
  have hb12 : t8 (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)) = t8 (BitVec.truncate 32 (u1 >>> 45 &&& 63#64) ||| BitVec.truncate 32 u2 <<< 6) := by unfold t8 mask51; bv_solve
  have hb19 : t8 (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)) = t8 (BitVec.truncate 32 (u2 >>> 50 &&& 1#64) ||| BitVec.truncate 32 u3 <<< 1) := by unfold t8 mask51; bv_solve
  have hb25 : t8 (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)) = t8 (BitVec.truncate 32 (u3 >>> 47 &&& 15#64) ||| BitVec.truncate 32 u4 <<< 4) := by unfold t8 mask51; bv_solve
  have hb31 : t8 ((u4 &&& mask51) >>> 44) = t8 (u4 >>> 44 &&& 127#64) := by unfold t8 mask51; bv_solve
  dsimp only [packLimbs51ToBytes32]; simp (discharger := omega) only [t8, trunc8_mask51_zero, trunc8_mask51_shr, hb6, hb12, hb19, hb25, hb31]

private def ptsToChunks (p : BitVec 64) : Nat → List (List (BitVec 8)) → SepProp
  | _, [] => emp | off, [xs] => ptsTo (p + BitVec.ofNat 64 off) .full xs
  | off, xs :: y :: rest => ptsTo (p + BitVec.ofNat 64 off) .full xs ∗ ptsToChunks p (off + xs.length) (y :: rest)

private theorem ptsToChunks_eq (p : BitVec 64) : ∀ (off : Nat) (cs : List (List (BitVec 8))),
    cs ≠ [] → cs.flatten.length ≤ 2 ^ 64 → ptsToChunks p off cs = ptsTo (p + BitVec.ofNat 64 off) .full cs.flatten
  | _, [], h, _ => absurd rfl h
  | off, [xs], _, _ => by simp [ptsToChunks]
  | off, xs :: y :: rest, _, hlen => by
      dsimp only [ptsToChunks]; rw [List.flatten_cons]
      have h1 : (y :: rest).flatten.length ≤ 2 ^ 64 := by simp only [List.flatten_cons, List.length_append] at hlen ⊢; omega
      rw [ptsToChunks_eq p (off + xs.length) (y :: rest) (by simp) h1,
          AtomSep.ptsTo_append (by simp only [List.flatten_cons, List.length_append] at hlen ⊢; omega), bv64_add_ofNat]

private theorem join_out32_chunks (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3] ∗ ptsTo (p + 4#64) .full [b4, b5] ∗ ptsTo (p + 6#64) .full [b6] ∗
    ptsTo (p + 7#64) .full [b7, b8] ∗ ptsTo (p + 9#64) .full [b9] ∗ ptsTo (p + 10#64) .full [b10] ∗
    ptsTo (p + 11#64) .full [b11, b12, b13, b14] ∗ ptsTo (p + 15#64) .full [b15] ∗ ptsTo (p + 16#64) .full [b16] ∗
    ptsTo (p + 17#64) .full [b17, b18] ∗ ptsTo (p + 19#64) .full [b19] ∗ ptsTo (p + 20#64) .full [b20] ∗
    ptsTo (p + 21#64) .full [b21] ∗ ptsTo (p + 22#64) .full [b22] ∗ ptsTo (p + 23#64) .full [b23] ∗
    ptsTo (p + 24#64) .full [b24] ∗ ptsTo (p + 25#64) .full [b25, b26, b27, b28] ∗ ptsTo (p + 29#64) .full [b29, b30] ∗
    ptsTo (p + 31#64) .full [b31] ⊢
      ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  have h := ptsToChunks_eq p 0 [[b0, b1, b2, b3], [b4, b5], [b6], [b7, b8], [b9], [b10], [b11, b12, b13, b14], [b15], [b16],
    [b17, b18], [b19], [b20], [b21], [b22], [b23], [b24], [b25, b26, b27, b28], [b29, b30], [b31]] (by intro hc; cases hc)
    (by simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons, List.length_nil]; omega)
  dsimp only [ptsToChunks, List.flatten_cons, List.flatten_nil, List.append_assoc, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
  rw [BitVec.add_zero] at h; exact Entails.of_eq h

private inductive StackSlot | fe (f : Fe51) | u64 (v : BitVec 64) | pad (n : Nat)
private def StackSlot.len : StackSlot → Nat | .fe _ => 40 | .u64 _ => 8 | .pad n => n
private def StackSlot.sep (a : BitVec 64) : StackSlot → SepProp
  | .fe f => ptsTo a .full (fe51Bytes f) | .u64 v => ptsTo a .full (AsmCore.leBytes64 v) | .pad n => ptsToUninit a n
private def slotsLen : List StackSlot → Nat | [] => 0 | s :: rest => s.len + slotsLen rest
private def slotsSep (b : BitVec 64) (off : Nat) : List StackSlot → SepProp
  | [] => emp | [s] => s.sep (b + BitVec.ofNat 64 off) | s :: rest => s.sep (b + BitVec.ofNat 64 off) ∗ slotsSep b (off + s.len) rest

private theorem bupd_reclaim_slot (a : BitVec 64) : ∀ s : StackSlot, s.sep a ⊢ |==> ptsToUninit a s.len
  | .fe f => by dsimp only [StackSlot.sep, StackSlot.len]; exact AtomSep.stackFrame_ptsTo_to_uninit_len (length_fe51Bytes f)
  | .u64 v => by dsimp only [StackSlot.sep, StackSlot.len]; exact AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [AsmCore.leBytes64])
  | .pad _ => AtomSep.bupd_intro _

private theorem bupd_reclaim_slots (b : BitVec 64) : ∀ (ss : List StackSlot) (off : Nat), slotsLen ss ≤ 2 ^ 64 →
    slotsSep b off ss ⊢ |==> ptsToUninit (b + BitVec.ofNat 64 off) (slotsLen ss)
  | [], _, _ => by simp only [slotsSep, slotsLen, AtomSep.ptsToUninit_zero]; exact AtomSep.bupd_intro _
  | [s], _, _ => by simp only [slotsSep, slotsLen, Nat.add_zero]; exact bupd_reclaim_slot _ s
  | s :: s2 :: rest, off, hLen => by
    have hEq : slotsLen (s :: s2 :: rest) = s.len + slotsLen (s2 :: rest) := rfl
    have hLen' : s.len + slotsLen (s2 :: rest) ≤ 2 ^ 64 := hEq ▸ hLen
    dsimp only [slotsSep]; rw [hEq]
    refine Entails.trans (AtomSep.bupd_sep_pair (bupd_reclaim_slot _ s) (bupd_reclaim_slots b (s2 :: rest) (off + s.len) (by omega))) (bupd_mono ?_)
    rw [AtomSep.ptsToUninit_split (b + BitVec.ofNat 64 off) s.len (slotsLen (s2 :: rest)) hLen', bv64_add_ofNat]; exact Entails.refl _

private theorem finish_reclaim_slots {P Q R T : SepProp} {ab : AllocaId → BitVec 64}
    (ss : List StackSlot) (hLen : slotsLen ss ≤ 2 ^ 64)
    (hPerm : P ⊢ slotsSep (ab 0) 0 ss ∗ Q) (hQ : Q ⊢ R)
    (hEnd : ptsToUninit (ab 0) (slotsLen ss) ∗ R ⊢ |==> T) : P ⊢ |==> T :=
  Entails.trans hPerm (Entails.trans (sepConj_mono (by simpa only [BitVec.add_zero] using bupd_reclaim_slots (ab 0) ss 0 hLen) hQ)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_bind hEnd)))

private theorem w2_inner_eq (AA BB : Nat) : fpAdd (fpMul 121666 (fpSub AA BB)) BB = fpAdd AA (fpMul a24 (fpSub AA BB)) := by
  have h121666 : (121666 : Nat) = fpAdd 1 a24 := by unfold fpAdd a24 VerifiedLibraries.Common.p25519; decide
  rw [h121666, fpAdd_fpMul, one_fpMul, fpAdd_comm (fpSub AA BB % _), fpAdd_assoc,
      fpAdd_comm (fpSub AA BB % _), fpAdd_mod_right, fpAdd_comm BB, fpSub_fpAdd_cancel, fpAdd_comm, fpAdd_mod_left]
private theorem iterFpSq_one (x : Nat) : iterFpSq 1 x = fpSq x := by simp [iterFpSq, fpSq, fpMul]
private theorem length_montProj51Bytes (pt : MontProj51) : (montProj51Bytes pt).length = 80 := by simp [montProj51Bytes, length_fe51Bytes]

private theorem montProj51_take_drop_8 (pt : MontProj51) :
    List.take 8 (List.drop 0 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.u.l0 ∧ List.take 8 (List.drop 8 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.u.l1 ∧
    List.take 8 (List.drop 16 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.u.l2 ∧ List.take 8 (List.drop 24 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.u.l3 ∧
    List.take 8 (List.drop 32 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.u.l4 ∧ List.take 8 (List.drop 40 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.w.l0 ∧
    List.take 8 (List.drop 48 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.w.l1 ∧ List.take 8 (List.drop 56 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.w.l2 ∧
    List.take 8 (List.drop 64 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.w.l3 ∧ List.take 8 (List.drop 72 (montProj51Bytes pt)) = AsmCore.leBytes64 pt.w.l4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [montProj51Bytes, fe51Bytes, Arm64.leBytes64, AsmCore.leBytes64]

private theorem decodeLE_take8_u64 (x : BitVec 64) : Val.decodeLE .w64 (List.take 8 (AsmCore.leBytes64 x)) = .int .w64 x := by
  simp only [List.take_of_length_le (show (AsmCore.leBytes64 x).length ≤ 8 by simp [AsmCore.leBytes64]), val_decodeLE_w64]
private theorem decodeLE_take16_u128 (x : BitVec 128) : Val.decodeLE .w128 (List.take 16 (AsmCore.leBytes128 x)) = .v128 x := by
  simp only [List.take_of_length_le (show (AsmCore.leBytes128 x).length ≤ 16 by simp [AsmCore.leBytes128]), val_decodeLE_w128]
private theorem with_fe51_lens (fe : Fe51) {P : Prop} (k : (AsmCore.leBytes64 fe.l0).length = 8 → (AsmCore.leBytes64 fe.l1).length = 8 →
    (AsmCore.leBytes64 fe.l2).length = 8 → (AsmCore.leBytes64 fe.l3).length = 8 → (AsmCore.leBytes64 fe.l4).length = 8 → P) : P :=
  k (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64])
private theorem with_fe51_u128_lens (fe : Fe51) {P : Prop} (k : (AsmCore.leBytes128 (fe.l1 ++ fe.l0)).length = 16 →
    (AsmCore.leBytes128 (fe.l3 ++ fe.l2)).length = 16 → (AsmCore.leBytes64 fe.l4).length = 8 → P) : P :=
  k (by simp [AsmCore.leBytes128]) (by simp [AsmCore.leBytes128]) (by simp [AsmCore.leBytes64])
private theorem with_fe51_add {a b : Fe51} (ha : Fe51Tight a) (hb : Fe51Tight b) {P : Prop}
    (k : ∀ fe, fe = fe51Add a b → Fe51Wide fe → fe51ToFp fe = fpAdd (fe51ToFp a) (fe51ToFp b) → P) : P :=
  let ⟨hW, hFp⟩ := fe51Add_wide_of_tight ha hb; k _ rfl hW hFp
private theorem with_fe51_sub {a b : Fe51} (ha : Fe51Wide a) (hb : Fe51Wide b) {P : Prop}
    (k : ∀ fe, fe = fe51Sub a b → Fe51Tight fe → fe51ToFp fe = fpSub (fe51ToFp a) (fe51ToFp b) → P) : P :=
  let ⟨hT, hFp⟩ := fe51Sub_props ha hb; k _ rfl hT hFp

private theorem atomVeneers_of_offsets {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} {offs : List Nat}
    (hRel : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ offs)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none) : ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (hRel r hr hk))
private theorem ab_slice_bnd {b : BitVec 64} {total off len : Nat}
    (hb : b.toNat + total ≤ 2 ^ 64) (hle : off + len ≤ total) (hlen : 0 < len := by omega) :
    (b + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private theorem bnd40 {b : BitVec 64} {total off : Nat} (hb : b.toNat + total ≤ 2 ^ 64) (hle : off + 40 ≤ total := by omega) :
    (b + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := ab_slice_bnd hb hle

private theorem enter_single_alloca {P Q : SepProp} {ab : AllocaId → BitVec 64} {sz al : Nat}
    (h : (ab 0).toNat + sz ≤ 2 ^ 64 → (P ∗ ptsToUninit (ab 0) sz) ⊢ Q) :
    (P ∗ midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := sz, align := al }] ab) ⊢ Q := by
  dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
  exact Entails.trans (by sep_perm : P ∗ (⌜(ab 0).toNat + sz ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) sz ∗ emp) ⊢
    ⌜(ab 0).toNat + sz ≤ 2 ^ 64⌝ ∗ (P ∗ ptsToUninit (ab 0) sz)) (pure_sepConj_elim_left h)

private theorem elim_call_out {I F Q : SepProp} {φ : Fe51 → Prop} {dst : BitVec 64}
    (h : ∀ out : Fe51, φ out → (ptsTo dst .full (fe51Bytes out) ∗ I ∗ F) ⊢ Q) :
    (((sepExists fun out : Fe51 => ⌜φ out⌝ ∗ ptsTo dst .full (fe51Bytes out)) ∗ I) ∗ F) ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc ..)) (Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left ..))
    (sepExists_elim fun out => Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc ..)) (pure_sepConj_elim_left (h out))))

private theorem elim_call_out2 {I F Q : SepProp} {φ : Fe51 → Fe51 → Prop} {d1 d2 : BitVec 64}
    (h : ∀ a b : Fe51, φ a b → (ptsTo d1 .full (fe51Bytes a) ∗ ptsTo d2 .full (fe51Bytes b) ∗ I ∗ F) ⊢ Q) :
    (((sepExists fun a : Fe51 => sepExists fun b : Fe51 =>
      ⌜φ a b⌝ ∗ ptsTo d1 .full (fe51Bytes a) ∗ ptsTo d2 .full (fe51Bytes b)) ∗ I) ∗ F) ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc ..)) (Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left ..))
    (sepExists_elim fun a => Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left ..))
      (sepExists_elim fun b => Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc ..))
        (pure_sepConj_elim_left fun hφ => Entails.trans (by sep_perm) (h a b hφ)))))

private theorem abiCallOk_mono_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {s1 s2 : AbiSpec}
    (hOk : AbiCallOk onExit entry ctx s1) (hSn : s1.stackNeed = s2.stackNeed)
    (hPre : ∀ rb, s2.pre rb ⊢ s1.pre rb) (hPost : ∀ rb rb', s1.post rb rb' = s2.post rb rb') : AbiCallOk onExit entry ctx s2 := by
  rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap
  simpa only [hPost] using AtomSep.Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb)))) (hOk rb cap hsp (hSn ▸ hcap))

local macro "v5_call1 " ext:term " with " pf:term " => " out:ident hT:ident hFp:ident : tactic =>
  `(tactic| (prog_ext_call! $ext => _; · exact $pf
             refine elim_call_out fun $out ⟨$hT, $hFp⟩ => ?_))

local macro "v5_decode8" : tactic => `(tactic| simp only [ProofLib.V4.MemW.bytes, List.drop_zero, decodeLE_take8_u64])

private abbrev mulV4Spec (ccId : CallConvId) (dqA dqB : Dfrac) (a b : Fe51) : V4CallSpec SepProp where
  cc := ccId
  pre | [.int .w64 pA, .int .w64 pB, .int .w64 dst] =>
        ⌜Fe51Wide a ∧ Fe51Wide b ∧ dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b)
      | _ => ⌜False⌝
  post | [.int .w64 pA, .int .w64 pB, .int .w64 dst], rets =>
         ⌜rets = []⌝ ∗ (sepExists fun out : Fe51 => ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
           ptsTo dst .full (fe51Bytes out)) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b)
       | _, _ => ⌜False⌝

private abbrev pow2kV4Spec (ccId : CallConvId) (dqIn : Dfrac) (fe : Fe51) (k : Nat) : V4CallSpec SepProp where
  cc := ccId
  pre | [.int .w64 src, .int .w64 kVal, .int .w64 dst] =>
        ⌜kVal.truncate 32 = BitVec.ofNat 32 k ∧ 0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧
          dst.toNat + 40 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 40 ∗ ptsTo src dqIn (fe51Bytes fe)
      | _ => ⌜False⌝
  post | [.int .w64 src, .int .w64 _, .int .w64 dst], rets =>
         ⌜rets = []⌝ ∗ (sepExists fun out : Fe51 => ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
           ptsTo dst .full (fe51Bytes out)) ∗ ptsTo src dqIn (fe51Bytes fe)
       | _, _ => ⌜False⌝

private abbrev pow22501V4Spec (ccId : CallConvId) (dqIn : Dfrac) (fe : Fe51) : V4CallSpec SepProp where
  cc := ccId
  pre | [.int .w64 dst, .int .w64 src] =>
        ⌜Fe51Wide fe ∧ dst.toNat + 80 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 80 ∗ ptsTo src dqIn (fe51Bytes fe)
      | _ => ⌜False⌝
  post | [.int .w64 dst, .int .w64 src], rets =>
         ⌜rets = []⌝ ∗ (sepExists fun t19 : Fe51 => sepExists fun t3 : Fe51 =>
           ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧ fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
           ptsTo dst .full (fe51Bytes t19) ∗ ptsTo (dst + 40#64) .full (fe51Bytes t3)) ∗ ptsTo src dqIn (fe51Bytes fe)
       | _, _ => ⌜False⌝

private theorem v4Spec_of_abi {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {sig : AtomSep.ABI.V2.CallSig} {sn need : Nat} {vspec : V4CallSpec SepProp} {f : MachineRegs → AbiSpec}
    (hSig : callConvToCallSig? cc sn .sysv = some sig) (hSn : need ≤ sn) (hNeed : ∀ rb, (f rb).stackNeed = need)
    (hOk : ∀ rb, AbiCallOk onExit entry ctx (f rb)) (hPre : ∀ rb, vspec.pre (readCallConvArgs cc rb) ⊢ (f rb).pre rb)
    (hPost : ∀ rb rb', (f rb).post rb rb' ⊢ vspec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig vspec) :=
  abiCallOk_seam_fnSpecAt hSig hSn hPre hPost <|
    (AbiCallOk.def_iff (spec := { stackNeed := need, pre rb := (f rb).pre rb, post rb rb' := (f rb).post rb rb' }) ..).mpr
      fun rb cap hsp hcap => (AbiCallOk.def_iff ..).mp (hOk rb) rb cap hsp (by rwa [hNeed rb])

private theorem mulV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : AtomSep.ABI.V2.CallSig} {sn : Nat} (dqA dqB : Dfrac) (a b : Fe51)
    (hCc : cc.argLocs = [.x0, .x1, .x8]) (hRet : cc.retLocs = []) (hSig : callConvToCallSig? cc sn .sysv = some sig) (hSn : 224 ≤ sn)
    (hmul : ∀ dst pA pB dA dB x y, AbiCallOk onExit entry ctx (fe51MulSpec dst pA pB dA dB x y)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (mulV4Spec ccId dqA dqB a b)) :=
  v4Spec_of_abi hSig hSn (fun _ => rfl) (fun rb => hmul rb.x8 rb.x0 rb.x1 dqA dqB a b)
    (fun rb => by dsimp only [readCallConvArgs, mulV4Spec, fe51MulSpec]; rw [hCc]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => pure_sepConj_intro_left ⟨rfl, rfl, rfl, h1, h2, h3, h4, h5⟩ (Entails.refl _))
    (fun rb _ => by dsimp only [readCallConvArgs, readCallConvRets, mulV4Spec, fe51MulSpec]; rw [hCc, hRet]; exact pure_sepConj_intro_left rfl (Entails.refl _))

private theorem pow2kV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : AtomSep.ABI.V2.CallSig} {sn : Nat} (dqIn : Dfrac) (fe : Fe51) (k : Nat)
    (hCc : cc.argLocs = [.x0, .x1, .x8]) (hRet : cc.retLocs = []) (hSig : callConvToCallSig? cc sn .sysv = some sig) (hSn : 96 ≤ sn)
    (hpow : ∀ dst src dIn x n, AbiCallOk onExit entry ctx (fe51Pow2kSpec dst src dIn x n)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (pow2kV4Spec ccId dqIn fe k)) :=
  v4Spec_of_abi hSig hSn (fun _ => rfl) (fun rb => hpow rb.x8 rb.x0 dqIn fe k)
    (fun rb => by dsimp only [readCallConvArgs, pow2kV4Spec, fe51Pow2kSpec]; rw [hCc]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => pure_sepConj_intro_left ⟨rfl, rfl, h1, h2, h3, h4, h5, h6⟩ (Entails.refl _))
    (fun rb _ => by dsimp only [readCallConvArgs, readCallConvRets, pow2kV4Spec, fe51Pow2kSpec]; rw [hCc, hRet]; exact pure_sepConj_intro_left rfl (Entails.refl _))

/-! ## 2. `ProjectivePoint::as_affine` -/

private abbrev asAffineAtom := rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
private abbrev pow22501Atom := rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
private def asAffineStackOf : SymId → Nat | 0 => 1040 | 1 => 96 | 2 => 224 | _ => 1312

private def asAffineExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr | 0 => pl.atomAddr pow22501Atom.id | 1 => pl.symAddr fe51Pow2kSym | 2 => pl.symAddr fe51MulSym | _ => pl.atomAddr asAffineAtom.id
  calls s cc spec :=
    (s = 0 ∧ cc = 1 ∧ ∃ dq fe, spec = pow22501V4Spec 1 dq fe) ∨
    (s = 1 ∧ cc = 2 ∧ ∃ dq fe k, spec = pow2kV4Spec 2 dq fe k) ∨
    (s = 2 ∧ cc = 2 ∧ ∃ dqA dqB a b, spec = mulV4Spec 2 dqA dqB a b)
  callsInd _ _ _ := False
  callConvs := c25519MontAsAffine_ccTable

private def asAffineProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := c25519MontAsAffine_l2, cc := 0,
      abPred := FrameChunksAbLayout c25519MontAsAffine_hints.frameSize c25519MontAsAffine_hints.chunks }

private theorem asAffineExt_pow22501 (pl : LinkPlacement) (dq : Dfrac) (fe : Fe51) :
    (asAffineExt pl).calls 0 1 (pow22501V4Spec 1 dq fe) := Or.inl ⟨rfl, rfl, dq, fe, rfl⟩
private theorem asAffineExt_pow2k (pl : LinkPlacement) (dq : Dfrac) (fe : Fe51) (k : Nat) :
    (asAffineExt pl).calls 1 2 (pow2kV4Spec 2 dq fe k) := Or.inr (Or.inl ⟨rfl, rfl, dq, fe, k, rfl⟩)
private theorem asAffineExt_mul (pl : LinkPlacement) (dqA dqB : Dfrac) (a b : Fe51) :
    (asAffineExt pl).calls 2 2 (mulV4Spec 2 dqA dqB a b) := Or.inr (Or.inr ⟨rfl, rfl, dqA, dqB, a, b, rfl⟩)

private theorem asAffineLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded asAffineAtom pl) (hven : ∀ off ∈ asAffineCallOffsets, pl.veneerAt asAffineAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b, AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k, AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id) ctx (fe51Pow22501Spec dst src dIn fe)) :
    Arm64ProgLinked onExit ctx asAffineProg (asAffineExt pl) asAffineStackOf .sysv := by
  have hExt : Arm64ExtSound onExit ctx (asAffineExt pl) asAffineStackOf .sysv := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, dq, fe, rfl⟩ | ⟨rfl, rfl, dq, fe, k, rfl⟩ | ⟨rfl, rfl, dqA, dqB, a, b, rfl⟩
    · dsimp only [asAffineExt, c25519MontAsAffine_ccTable] at hLk; injection hLk with hEq; subst hEq
      exact v4Spec_of_abi hSig (Nat.le_refl _) (fun _ => rfl) (fun rb => hpow22501_ok rb.x0 rb.x1 dq fe)
        (fun rb => by dsimp only [readCallConvArgs, pow22501V4Spec, fe51Pow22501Spec]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => pure_sepConj_intro_left ⟨rfl, rfl, h1, h2, h3⟩ (Entails.refl _))
        (fun rb _ => by dsimp only [readCallConvArgs, readCallConvRets, pow22501V4Spec, fe51Pow22501Spec]; exact pure_sepConj_intro_left rfl (Entails.refl _))
    · dsimp only [asAffineExt, c25519MontAsAffine_ccTable] at hLk; injection hLk with hEq; subst hEq
      exact pow2kV4Spec_fnSpecAt dq fe k rfl rfl hSig (Nat.le_refl _) hpow2k_ok
    · dsimp only [asAffineExt, c25519MontAsAffine_ccTable] at hLk; injection hLk with hEq; subst hEq
      exact mulV4Spec_fnSpecAt dqA dqB a b rfl rfl hSig (Nat.le_refl _) hmul_ok
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hEnv => ?_
  refine c25519MontAsAffine_lowerSoundWith onExit pl ctx envCtx 1040 (fun d => asAffineStackOf d.sym)
    hcode (atomVeneers_of_offsets (by decide) hven) (by decide) ?_
  intro desc calleeCc sig spec hMem hLk hSig hCall
  simp only [c25519MontAsAffine_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl
  · exact ⟨rfl, by simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase, BitVec.add_zero]; exact hEnv 0 1 calleeCc sig spec hLk hSig hCall⟩
  · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget_zero, asAffineExt, fe51Pow2kSym] using hEnv 1 2 calleeCc sig spec hLk hSig hCall⟩
  · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget_zero, asAffineExt, fe51MulSym] using hEnv 2 2 calleeCc sig spec hLk hSig hCall⟩

private def asAffineV4Spec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : MontProj51) : V4CallSpec SepProp where
  cc := 0
  pre args := ⌜args = [.int .w64 outPtr, .int .w64 selfPtr] ∧ MontProj51Wide pt ∧
    outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (montProj51Bytes pt)
  post _ _ := ptsTo outPtr .full (natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)))) ∗ ptsTo selfPtr dqSelf (montProj51Bytes pt)

private theorem asAffine_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : MontProj51) (args : List Val) :
    (asAffineV4Spec outPtr selfPtr dqSelf pt).pre args ⊢
      wpProgCall arm64V4Arch .erased asAffineProg (asAffineExt pl) { tlsBase := 0#64 }
        (fun o _ => onExit o) 3 0 args ((asAffineV4Spec outPtr selfPtr dqSelf pt).post args) := by
  dsimp only [asAffineV4Spec]; apply pure_sepConj_elim_left; rintro ⟨rfl, ⟨huW, hwW⟩, houtBnd, hselfBnd⟩
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; refine enter_single_alloca fun hab224 => ?_
  rw [ptsTo_montProj51Bytes_split]
  prog_alloca_split (ab 0) into [8, 40, 16, 16, 8, 8, 16, 16, 8, 8, 80]
  prog_steps_block
  prog_ext_call! (asAffineExt_pow22501 pl dqSelf pt.w) => _
  · exact ⟨hwW, ab_slice_bnd hab224 (by omega), bnd40 hselfBnd⟩
  refine elim_call_out2 fun t19 t3 ⟨ht19T, ht3T, ht19Fp, ht3Fp⟩ => ?_
  rw [bv64_add_ofNat, fe51_u128_eq_off (ab 0) 144 .full t19, fe51_u128_eq_off (ab 0) 184 .full t3]
  prog_steps_block; simp only [val_encodeLE_w128, val_encodeLE_w64]
  rw [← fe51_u128_eq_off (ab 0) 144 .full t19, ← fe51_u128_eq_off (ab 0) 184 .full t3]
  sep_apply (fe51_u128_join_off (ab 0) 48 .full t19); sep_apply (fe51_u128_join_off (ab 0) 96 .full t3)
  v5_call1 (asAffineExt_pow2k pl .full t19 5) with ⟨rfl, by omega, by omega, ht19T.toWide, bnd40 hab224, bnd40 hab224⟩ => t20 ht20T ht20Fp
  prog_steps_block
  v5_call1 (asAffineExt_mul pl .full .full t20 t3) with ⟨ht20T.toWide, ht3T.toWide, bnd40 hab224, bnd40 hab224, bnd40 hab224⟩ => inv hinvT hinvFp
  prog_steps_block
  v5_call1 (asAffineExt_mul pl dqSelf .full pt.u inv) with ⟨huW, hinvT.toWide, bnd40 hab224, by omega, bnd40 hab224⟩ => res hresT hresFp
  rw [fe51_u64_eq_off (ab 0) 144 .full res]
  prog_alloca_split outPtr into [4, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 1, 1, 1, 1, 4, 2, 1]
  prog_steps_block
  simp only [umaddl_ushr51_19, show (2251799813685247#64 : BitVec 64) = mask51 from rfl]
  let r := fe51WeakReduce res.l0 res.l1 res.l2 res.l3 res.l4
  simp only [show (res.l0 &&& mask51) + (res.l4 >>> 51) * 19#64 = r.l0 from rfl,
    show (res.l1 &&& mask51) + (res.l0 >>> 51) = r.l1 from rfl, show (res.l2 &&& mask51) + (res.l1 >>> 51) = r.l2 from rfl,
    show (res.l3 &&& mask51) + (res.l2 >>> 51) = r.l3 from rfl, show (res.l4 &&& mask51) + (res.l3 >>> 51) = r.l4 from rfl]
  let q4 := fe51Quot r
  simp only [show (r.l4 + (r.l3 + (r.l2 + (r.l1 + (r.l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = q4 from rfl]
  generalize hu0 : r.l0 + q4 * 19#64 = u0; generalize hu1 : r.l1 + (u0 >>> 51) = u1; generalize hu2 : r.l2 + (u1 >>> 51) = u2
  prog_steps_block
  generalize hu3 : r.l3 + (u2 >>> 51) = u3; generalize hu4 : r.l4 + (u3 >>> 51) = u4
  simp only [val_encodeLE_w8, val_encodeLE_w16, val_encodeLE_w32, leBytes16_insert8, leBytes32_insert16]
  rw [← fe51_u64_eq_off (ab 0) 144 .full res]
  sep_apply (join_out32_chunks outPtr); rw [pack32_unmasked_eq u0 u1 u2 u3 u4]
  have hPack : packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ =
      natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w))) := by
    rw [← hu4, ← hu3, ← hu2, ← hu1, ← hu0]; change fe51ToBytesPure res = _
    rw [fe51ToBytesPure_eq_natToLeBytes hresT.toWide, hresFp, hinvFp, ht20Fp, ht19Fp, ht3Fp, fpInv_of_pow22501]
  rw [hPack]
  prog_steps_block
  let ss : List StackSlot := [.pad 8, .fe inv, .fe t19, .pad 8, .fe t3, .pad 8, .fe res, .fe t3]
  refine finish_reclaim_slots (ab := ab) ss (by simp [ss, slotsLen, StackSlot.len])
    (Q := ptsTo outPtr .full (natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)))) ∗
          ptsTo selfPtr dqSelf (fe51Bytes pt.u) ∗ ptsTo (selfPtr + 40#64) dqSelf (fe51Bytes pt.w))
    (by dsimp only [ss, slotsSep, StackSlot.sep, StackSlot.len]; simp only [BitVec.add_zero]; sep_perm)
    (Entails.refl _) (by dsimp only [ss, slotsLen, StackSlot.len]; prog_reclaim)

theorem mont_projective_as_affine_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : MontProj51)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom pl)
    (hven : ∀ off ∈ asAffineCallOffsets,
      pl.veneerAt rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b, AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k, AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe, AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
      ctx (fe51Pow22501Spec dst src dIn fe)) :
    AbiCallOk onExit (pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id)
      ctx (montProjectiveAsAffineSpec outPtr selfPtr dqSelf pt) :=
  abiCallOk_mono_pre
    (abiCallOk_of_wpProgCall_noTpidr (tp := 0#64) (sym := 3) (ccId := 0)
      (asAffineLinked hcode hven hmul_ok hpow2k_ok hpow22501_ok) rfl rfl (asAffine_wp pl outPtr selfPtr dqSelf pt))
    rfl (fun _ => by
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, readCallConvArgs, asAffineV4Spec,
        montProjectiveAsAffineSpec, c25519MontAsAffine_cc, List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
      exact pure_sepConj_elim_left fun ⟨h8, h0, hW, ho, hs⟩ => pure_sepConj_intro_left ⟨by simp [h8, h0], hW, ho, hs⟩ (Entails.refl _))
    (fun _ _ => rfl)

/-! ## 3. `differential_add_and_double` -/

private abbrev dadAtom := rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
private def dadStackOf : SymId → Nat | 0 => 96 | 1 => 224 | _ => 1056

private def dadExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr | 0 => pl.symAddr fe51Pow2kSym | 1 => pl.symAddr fe51MulSym
          | 2 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id | _ => pl.atomAddr dadAtom.id
  calls s cc spec :=
    (s = 0 ∧ cc = 1 ∧ ∃ dq fe k, spec = pow2kV4Spec 1 dq fe k) ∨
    (s = 1 ∧ cc = 1 ∧ ∃ dqA dqB a b, spec = mulV4Spec 1 dqA dqB a b)
  callsInd _ _ _ := False
  callConvs := c25519MontDiffAddDouble_ccTable

private def dadProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := c25519MontDiffAddDouble_l2, cc := 0,
      abPred := FrameChunksAbLayout c25519MontDiffAddDouble_hints.frameSize c25519MontDiffAddDouble_hints.chunks }

private theorem dadExt_pow2k (pl : LinkPlacement) (dq : Dfrac) (fe : Fe51) (k : Nat) :
    (dadExt pl).calls 0 1 (pow2kV4Spec 1 dq fe k) := Or.inl ⟨rfl, rfl, dq, fe, k, rfl⟩
private theorem dadExt_mul (pl : LinkPlacement) (dqA dqB : Dfrac) (a b : Fe51) :
    (dadExt pl).calls 1 1 (mulV4Spec 1 dqA dqB a b) := Or.inr ⟨rfl, rfl, dqA, dqB, a, b, rfl⟩

private theorem dadLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded dadAtom pl) (hven : ∀ off ∈ diffAddAndDoubleCallOffsets, pl.veneerAt dadAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b, AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k, AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k)) :
    Arm64ProgLinked onExit ctx dadProg (dadExt pl) dadStackOf .sysv := by
  have hExt : Arm64ExtSound onExit ctx (dadExt pl) dadStackOf .sysv := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, dq, fe, k, rfl⟩ | ⟨rfl, rfl, dqA, dqB, a, b, rfl⟩
    · dsimp only [dadExt, c25519MontDiffAddDouble_ccTable] at hLk; injection hLk with hEq; subst hEq
      exact pow2kV4Spec_fnSpecAt dq fe k rfl rfl hSig (Nat.le_refl _) hpow2k_ok
    · dsimp only [dadExt, c25519MontDiffAddDouble_ccTable] at hLk; injection hLk with hEq; subst hEq
      exact mulV4Spec_fnSpecAt dqA dqB a b rfl rfl hSig (Nat.le_refl _) hmul_ok
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hEnv => ?_
  refine c25519MontDiffAddDouble_lowerSoundWith onExit pl ctx envCtx 224 (fun d => dadStackOf d.sym)
    hcode (atomVeneers_of_offsets (by decide) hven) (by decide) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [c25519MontDiffAddDouble_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget_zero, dadExt, fe51Pow2kSym] using hEnv 0 1 calleeCc sig spec hLk hSig hCall⟩
    · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget_zero, dadExt, fe51MulSym] using hEnv 1 1 calleeCc sig spec hLk hSig hCall⟩
  · intro desc hMem
    simp only [c25519MontDiffAddDouble_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    subst hMem; simp [hSym, dadExt, LinkPlacement.resolveTarget_zero]; rfl

private def dadV4Spec (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51) : V4CallSpec SepProp where
  cc := 0
  pre args := ⌜args = [.int .w64 pPtr, .int .w64 qPtr, .int .w64 u1Ptr] ∧ MontProj51Valid ptP P ∧ MontProj51Valid ptQ Q ∧
      Fe51Wide u1 ∧ pPtr.toNat + 80 ≤ 2 ^ 64 ∧ qPtr.toNat + 80 ≤ 2 ^ 64 ∧ u1Ptr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsTo pPtr .full (montProj51Bytes ptP) ∗ ptsTo qPtr .full (montProj51Bytes ptQ) ∗ ptsTo u1Ptr dqU1 (fe51Bytes u1)
  post _ _ := let res := montDiffAddAndDoublePure (fe51ToFp u1) P Q
    (sepExists fun ptP' : MontProj51 => sepExists fun ptQ' : MontProj51 =>
      ⌜MontProj51Valid ptP' res.1 ∧ MontProj51Valid ptQ' res.2⌝ ∗
      ptsTo pPtr .full (montProj51Bytes ptP') ∗ ptsTo qPtr .full (montProj51Bytes ptQ')) ∗ ptsTo u1Ptr dqU1 (fe51Bytes u1)

private theorem dad_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl)
    (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac) (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51) (args : List Val) :
    (ctx ∗ (dadV4Spec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1).pre args) ⊢
      wpProgCall arm64V4Arch .erased dadProg (dadExt pl) { tlsBase := 0#64 }
        (fun o _ => onExit o) 3 0 args ((dadV4Spec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1).post args) := by
  dsimp only [dadV4Spec]
  refine Entails.trans (sepConj_mono (Entails.trans hro (roData_fe51A24Plus1 pl)) (Entails.refl _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc ..)) (pure_sepConj_elim_left fun ⟨_, hroBnd⟩ => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm ..)) (Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc ..)) ?_)
  apply pure_sepConj_elim_left; rintro ⟨rfl, hP, hQ, hu1W, hpBnd, hqBnd, hu1Bnd⟩
  have hpLen := length_montProj51Bytes ptP; have hqLen := length_montProj51Bytes ptQ
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; refine enter_single_alloca fun hab736 => ?_
  -- Block 0 + Block 1a: A = P.w + P.u, B = P.u - P.w, C = Q.w + Q.u, D = Q.u - Q.w
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 488]
  prog_steps 20; simp only [ProofLib.V4.MemW.bytes, montProj51_take_drop_8, val_decodeLE_w64]
  prog_steps 41; simp only [ProofLib.V4.MemW.bytes, montProj51_take_drop_8, val_decodeLE_w64]
  prog_steps 64
  simp only [val_encodeLE_w64, umaddl_ushr51_19, sub_add_eq_add_sub,
    show (2251799813685247#64 : BitVec 64) = mask51 from rfl,
    show (36028797018963664#64 : BitVec 64) = bias16_0 from rfl, show (36028797018963952#64 : BitVec 64) = bias16_k from rfl]
  refine with_fe51_add hP.1.2 hP.1.1 fun feA hfeA hAW hAFp => with_fe51_sub hP.1.1.toWide hP.1.2.toWide fun feB hfeB hBT hBFp =>
         with_fe51_add hQ.1.2 hQ.1.1 fun feC hfeC hCW hCFp => with_fe51_sub hQ.1.1.toWide hQ.1.2.toWide fun feD hfeD hDT hDFp => ?_
  sep_apply (fe51_u64_join_off (ab 0) 8 .full (fe51Add ptP.w ptP.u)); rw [← hfeA]
  sep_apply (fe51_u64_join_off (ab 0) 48 .full (fe51Sub ptP.u ptP.w)); rw [← hfeB]
  sep_apply (fe51_u64_join_off (ab 0) 88 .full (fe51Add ptQ.w ptQ.u)); rw [← hfeC]
  sep_apply (fe51_u64_join_off (ab 0) 128 .full (fe51Sub ptQ.u ptQ.w)); rw [← hfeD]
  -- Calls 1..2: AA = A^2, BB = B^2, then E = AA - BB
  v5_call1 (dadExt_pow2k pl .full feA 1) with ⟨rfl, by omega, by omega, hAW, bnd40 hab736, bnd40 hab736⟩ => feAA hAAT hAAFp
  prog_steps 16
  v5_call1 (dadExt_pow2k pl .full feB 1) with ⟨rfl, by omega, by omega, hBT.toWide, bnd40 hab736, bnd40 hab736⟩ => feBB hBBT hBBFp
  refine with_fe51_lens feAA fun _ _ _ _ _ => with_fe51_lens feBB fun _ _ _ _ _ => ?_
  prog_alloca_split (ab 0 + 248#64) into [8, 8, 8, 8, 8, 40, 40, 368]
  rw [ptsTo_fe51Bytes_eq (ab 0 + 168#64), ptsTo_fe51Bytes_eq (ab 0 + 208#64)]; simp only [fe51PtsTo, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps 16; v5_decode8; prog_steps 4; v5_decode8; prog_steps 32
  simp only [val_encodeLE_w64, umaddl_ushr51_19, sub_add_eq_add_sub, show (2251799813685247#64 : BitVec 64) = mask51 from rfl]
  refine with_fe51_sub hAAT.toWide hBBT.toWide fun feE hfeE hET hEFp => ?_
  sep_apply (fe51_u64_join_off (ab 0) 248 .full (fe51Sub feAA feBB)); rw [← hfeE]
  sep_apply (fe51_u64_join_off (ab 0) 168 .full feAA); sep_apply (fe51_u64_join_off (ab 0) 208 .full feBB)
  -- Block 2: Calls 3..4 (DA = A*D, CB = B*C), then S = CB + DA, M = DA - CB
  v5_call1 (dadExt_mul pl .full .full feA feD) with ⟨hAW, hDT.toWide, bnd40 hab736, bnd40 hab736, bnd40 hab736⟩ => feDA hDAT hDAFp
  prog_steps 4
  v5_call1 (dadExt_mul pl .full .full feB feC) with ⟨hBT.toWide, hCW, bnd40 hab736, bnd40 hab736, bnd40 hab736⟩ => feCB hCBT hCBFp
  refine with_fe51_lens feDA fun _ _ _ _ _ => with_fe51_lens feCB fun _ _ _ _ _ => ?_
  prog_alloca_split (ab 0 + 368#64) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 40, 40, 128]
  rw [ptsTo_fe51Bytes_eq (ab 0 + 288#64), ptsTo_fe51Bytes_eq (ab 0 + 328#64)]; simp only [fe51PtsTo, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps 16; v5_decode8; prog_steps 4; v5_decode8; prog_steps 48; simp only [val_encodeLE_w64, umaddl_ushr51_19, sub_add_eq_add_sub]
  refine with_fe51_add hCBT hDAT fun feS hfeS hSW hSFp => with_fe51_sub hDAT.toWide hCBT.toWide fun feM hfeM hMT hMFp => ?_
  sep_apply (fe51_u64_join_off (ab 0) 368 .full (fe51Add feCB feDA)); rw [← hfeS]
  sep_apply (fe51_u64_join_off (ab 0) 408 .full (fe51Sub feDA feCB)); rw [← hfeM]
  sep_apply (fe51_u64_join_off (ab 0) 288 .full feDA); sep_apply (fe51_u64_join_off (ab 0) 328 .full feCB)
  -- Calls 5..8: U3 = S^2, diffSq = M^2, a24E = (a24+1)*E, U2 = AA*BB
  v5_call1 (dadExt_pow2k pl .full feS 1) with ⟨rfl, by omega, by omega, hSW, bnd40 hab736, bnd40 hab736⟩ => feU3 hU3T hU3Fp
  prog_steps 8
  v5_call1 (dadExt_pow2k pl .full feM 1) with ⟨rfl, by omega, by omega, hMT.toWide, bnd40 hab736, bnd40 hab736⟩ => feDiffSq hDiffSqT hDiffSqFp
  prog_steps 8
  have hSym2 : (ProofLib.Core.V5.progArch arm64V4Arch .erased dadProg (dadExt pl) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (dadExt pl) 2 = pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id := rfl
  rw [hSym2]
  v5_call1 (dadExt_mul pl .discarded .full fe51A24Plus1 feE) with ⟨fe51A24Plus1_tight.toWide, hET.toWide, bnd40 hab736, by omega, bnd40 hab736⟩ => feA24E hA24ET hA24EFp
  prog_steps 8
  v5_call1 (dadExt_mul pl .full .full feAA feBB) with ⟨hAAT.toWide, hBBT.toWide, bnd40 hab736, bnd40 hab736, bnd40 hab736⟩ => feU2 hU2T hU2Fp
  -- Block 2 -> Block 3: a24E + BB, Calls 9..10 (W2 = E*(a24E+BB), W3 = u1*diffSq)
  refine with_fe51_lens feA24E fun _ _ _ _ _ => ?_
  prog_alloca_split (ab 0 + 608#64) into [8, 8, 8, 8, 8, 40, 40, 8]
  rw [ptsTo_fe51Bytes_eq (ab 0 + 528#64)]; simp only [fe51PtsTo, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps 8; v5_decode8; prog_steps 9; v5_decode8; prog_steps 16; simp only [val_encodeLE_w64]
  refine with_fe51_add hA24ET hBBT fun feA24E_BB hfeA24E_BB hA24EBBW hA24EBBFp => ?_
  sep_apply (fe51_u64_join_off (ab 0) 608 .full (fe51Add feA24E feBB)); rw [← hfeA24E_BB]
  sep_apply (fe51_u64_join_off (ab 0) 528 .full feA24E)
  v5_call1 (dadExt_mul pl .full .full feE feA24E_BB) with ⟨hET.toWide, hA24EBBW, bnd40 hab736, bnd40 hab736, bnd40 hab736⟩ => feW2 hW2T hW2Fp
  have hu1PtrLen : (AsmCore.leBytes64 u1Ptr).length = 8 := by simp [AsmCore.leBytes64]
  prog_steps 2; v5_decode8; prog_steps 4
  v5_call1 (dadExt_mul pl dqU1 .full u1 feDiffSq) with ⟨hu1W, hDiffSqT.toWide, bnd40 hab736, hu1Bnd, bnd40 hab736⟩ => feW3 hW3T hW3Fp
  -- Final copy: (U2, W2) -> pPtr, (U3, W3) -> qPtr
  refine with_fe51_u128_lens feU2 fun _ _ _ => with_fe51_u128_lens feW2 fun _ _ _ =>
         with_fe51_u128_lens feU3 fun _ _ _ => with_fe51_u128_lens feW3 fun _ _ _ => ?_
  rw [ptsTo_montProj51Bytes_split pPtr, ptsTo_montProj51Bytes_split qPtr, fe51_u128_eq pPtr, fe51_u128_eq (pPtr + 40#64),
      fe51_u128_eq qPtr, fe51_u128_eq (qPtr + 40#64), fe51_u128_eq (ab 0 + 568#64), fe51_u128_eq (ab 0 + 648#64),
      fe51_u128_eq (ab 0 + 448#64), fe51_u128_eq (ab 0 + 688#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps 128
  simp only [ProofLib.V4.MemW.bytes, List.drop_zero, decodeLE_take16_u128, decodeLE_take8_u64, val_encodeLE_w128, val_encodeLE_w64]
  sep_apply (fe51_u128_join_off pPtr 0 .full feU2); sep_apply (fe51_u128_join_off pPtr 40 .full feW2)
  sep_apply (fe51_u128_join_off qPtr 0 .full feU3); sep_apply (fe51_u128_join_off qPtr 40 .full feW3)
  sep_apply (fe51_u128_join_off (ab 0) 568 .full feU2); sep_apply (fe51_u128_join_off (ab 0) 648 .full feW2)
  sep_apply (fe51_u128_join_off (ab 0) 448 .full feU3); sep_apply (fe51_u128_join_off (ab 0) 688 .full feW3)
  simp only [BitVec.add_zero]
  sep_apply (Entails.of_eq (ptsTo_montProj51Bytes_split pPtr .full ⟨feU2, feW2⟩).symm)
  sep_apply (Entails.of_eq (ptsTo_montProj51Bytes_split qPtr .full ⟨feU3, feW3⟩).symm)
  -- Pure Montgomery equivalence + stack reclaim
  have hPure : let res := montDiffAddAndDoublePure (fe51ToFp u1) P Q
      MontProj51Valid ⟨feU2, feW2⟩ res.1 ∧ MontProj51Valid ⟨feU3, feW3⟩ res.2 := by
    simp only [montDiffAddAndDoublePure, MontProj51Valid, MontgomeryDefs.MontProj51Tight, MontgomeryDefs.montProj51ToPure]
    rw [iterFpSq_one] at hAAFp hBBFp hU3Fp hDiffSqFp
    have hP1 : fe51ToFp ptP.u = P.1 := congrArg Prod.fst hP.2; have hP2 : fe51ToFp ptP.w = P.2 := congrArg Prod.snd hP.2
    have hQ1 : fe51ToFp ptQ.u = Q.1 := congrArg Prod.fst hQ.2; have hQ2 : fe51ToFp ptQ.w = Q.2 := congrArg Prod.snd hQ.2
    have hAA' : fe51ToFp feAA = fpSq (fpAdd P.1 P.2) := by rw [hAAFp, hAFp, hP1, hP2, fpAdd_comm]
    have hBB' : fe51ToFp feBB = fpSq (fpSub P.1 P.2) := by rw [hBBFp, hBFp, hP1, hP2]
    have hDA' : fe51ToFp feDA = fpMul (fpSub Q.1 Q.2) (fpAdd P.1 P.2) := by rw [hDAFp, hAFp, hDFp, hP1, hP2, hQ1, hQ2, fpAdd_comm, fpMul_comm]
    have hCB' : fe51ToFp feCB = fpMul (fpAdd Q.1 Q.2) (fpSub P.1 P.2) := by rw [hCBFp, hBFp, hCFp, hP1, hP2, hQ1, hQ2, fpAdd_comm, fpMul_comm]
    exact ⟨⟨⟨hU2T, hW2T⟩, Prod.ext (by rw [hU2Fp, hAA', hBB']) (by rw [hW2Fp, hA24EBBFp, hA24EFp, fe51ToFp_a24Plus1, hEFp, hAA', hBB', w2_inner_eq])⟩,
      ⟨⟨hU3T, hW3T⟩, Prod.ext (by rw [hU3Fp, hSFp, hDA', hCB', fpAdd_comm]) (by rw [hW3Fp, hDiffSqFp, hMFp, hDA', hCB'])⟩⟩
  let ss : List StackSlot :=
    [.u64 u1Ptr, .fe feA, .fe feB, .fe feC, .fe feD, .fe feAA, .fe feBB, .fe feE, .fe feDA, .fe feCB,
     .fe feS, .fe feM, .fe feU3, .fe feDiffSq, .fe feA24E, .fe feU2, .fe feA24E_BB, .fe feW2, .fe feW3, .pad 8]
  refine finish_reclaim_slots (ab := ab) ss (by simp [ss, slotsLen, StackSlot.len])
    (Q := (((ptsTo pPtr .full (montProj51Bytes ⟨feU2, feW2⟩) ∗ ptsTo qPtr .full (montProj51Bytes ⟨feU3, feW3⟩)) ∗
      ptsTo u1Ptr dqU1 (fe51Bytes u1)) ∗ ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id) .discarded (fe51Bytes fe51A24Plus1)))
    (R := (dadV4Spec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1).post [] [])
    (by dsimp only [ss, slotsSep, StackSlot.sep, StackSlot.len]; simp only [BitVec.add_zero]; sep_perm)
    (by
      dsimp only [dadV4Spec]
      refine Entails.trans (AtomSep.sepConj_elim_left _ _) (sepConj_mono ?_ (Entails.refl _))
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (MontProj51.mk feU2 feW2))
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (MontProj51.mk feU3 feW3))
      exact pure_sepConj_intro_left hPure (Entails.refl _))
    (by dsimp only [ss, slotsLen, StackSlot.len, dadV4Spec]; prog_reclaim)

theorem mont_diff_add_and_double_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl)
    (hven : ∀ off ∈ diffAddAndDoubleCallOffsets,
      pl.veneerAt rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b, AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k, AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id)
      ctx (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1) :=
  abiCallOk_mono_pre
    (abiCallOk_of_wpProgCall_ctx (tp := 0#64) (sym := 3) (ccId := 0)
      (dadLinked hcode hven hmul_ok hpow2k_ok) rfl rfl (dad_wp hro pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1))
    rfl (fun _ => by
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, readCallConvArgs, dadV4Spec,
        montDiffAddAndDoubleSpec, c25519MontDiffAddDouble_cc, List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, hP, hQ, hu1, hp, hq, hu⟩ =>
        pure_sepConj_intro_left ⟨by simp [h0, h1, h2], hP, hQ, hu1, hp, hq, hu⟩ (Entails.refl _))
    (fun _ _ => rfl)

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep
