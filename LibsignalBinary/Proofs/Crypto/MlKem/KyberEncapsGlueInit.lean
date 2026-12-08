/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# Composed Initial Hash & Spill Pipeline (`+0x0044 .. +0x02c0`) for `neon::kyber_encapsulate` (`KyberEncapsGlueInit`)

Chains `step_initA`, `step_initB0..B3`, `step_initC`, `step_initD`, and the four calls
(`SHA3-256(rand)`, `SHA3-256(pk)`, `SHA3-512(m || hPk)`, `memset`) into `step_encaps_init`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac MachineRegs Reaches SepProp StackBelow ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX30)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List sha3_512List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom keccak2_72_06Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes
  keccak2_136_06SingleSpec keccak2_136_06SingleSpec_frameX30
  keccak2_72_06SingleSpec keccak2_72_06SingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom shiftPl uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memset_uninit_ok kyberCtx_keccak2_136_06_single_ok kyberCtx_keccak2_72_06_single_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs with_subAtom step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  bv64_add_sub uninit_split_at ptsTo_merge_at keccak_desc_merge
  leBytes128_pair_32 leBytes128_slice16_pair_take32 leBytes128_slice16_pair_drop32
  encMsgSpillBytes encSpillB0 encSpillB1 encSpillB2 encSpillB3
  encU8B0 encU8B1 encU8B2 encU8B3 list32_getD_eq
  segEncInitA segEncInitB0 segEncInitB1 segEncInitB2 segEncInitB3 segEncInitC segEncInitD
  segEncInitC_len segEncInitC_norel segEncInitC_al segEncInitD_len segEncInitD_norel segEncInitD_al
  subslice_initA subslice_initB0 subslice_initB1 subslice_initB2 subslice_initB3
  subslice_initC subslice_initD step_initA step_initB0 step_initB1 step_initB2 step_initB3)

/-! ## 1. Segments `C` & `D` (`+0x0228 .. +0x02bc`) -/

private theorem step_initC {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m hPk old70 : List (BitVec 8)}
    {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m.length = 32) (hhPk : hPk.length = 32) (hold70 : old70.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8120#64 →
      rb1.x0 = spF + 0x70e0#64 → rb1.x1 = spF + 0xa30#64 → rb1.x2 = spF + 0x3250#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = rb.x22 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x26 = spF + 0x3250#64 →
      Reaches onExit (pl.atomAddr segEncInitC.id + 0x0054#64)
        (CodeAtomLoaded segEncInitC pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x9b0#64) .full (m ++ hPk) ∗
          ptsTo (spF + 0x70e0#64) .full (keccakSlicePairBytes (spF + 0x9b0#64) 64 (spF + 0x9b0#64) 64) ∗
          ptsToUninit (spF + 0xa30#64) 64 ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncInitC.id + 0#64)
      (CodeAtomLoaded segEncInitC pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x9b0#64) .full m ∗
        ptsToUninit (spF + 0x9d0#64) 32 ∗
        ptsTo (spF + 0x70e0#64) .full old70 ∗
        ptsToUninit (spF + 0xa30#64) 64 ∗
        ptsTo (spF + 0x80b0#64) .full hPk ∗ R) post := by
  subst hsp
  demote_ptsTo (rb.sp + 0x70e0#64) 32 hold70
  have h70_split : ptsToUninit (rb.sp + 0x70e0#64) 32 = uninitSlots rb.sp 0x70e0 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x70e0 8 4 (by decide)
  have h9d0_split : ptsToUninit (rb.sp + 0x9d0#64) 32 = uninitSlots rb.sp 0x9d0 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x9d0 16 2 (by decide)
  have ha30_split : ptsToUninit (rb.sp + 0xa30#64) 64 = uninitSlots rb.sp 0xa30 16 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0xa30 16 4 (by decide)
  have h80b0_to_x29 : rb.sp + 0x80b0#64 = rb.x29 - 112#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h80b0_from_x29 : (rb.sp + 0x8120#64) - 112#64 = rb.sp + 0x80b0#64 := by
    rw [bv64_add_sub]; rfl
  have h80b0_pre : ptsTo (rb.sp + 0x80b0#64) .full hPk = ptsTo (rb.x29 - 112#64) .full hPk := by
    rw [h80b0_to_x29]
  sep_rw [h70_split]; sep_rw [h9d0_split]; sep_rw [ha30_split]; sep_rw [h80b0_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncInitC segEncInitC_len segEncInitC_norel segEncInitC_al to 0x0054
  apply bind_regs; intro rb1 hrb1
  simp only [hx29, h80b0_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x80b0#64) 32 hhPk
  demote_ptsTo (rb.sp + 0xa30#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0xa40#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0xa50#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0xa60#64) 16 (by simp)
  have hma30 :
      (ptsToUninit (rb.sp + 0xa30#64) 16 ∗ ptsToUninit (rb.sp + 0xa40#64) 16 ∗
       ptsToUninit (rb.sp + 0xa50#64) 16 ∗ ptsToUninit (rb.sp + 0xa60#64) 16) =
      ptsToUninit (rb.sp + 0xa30#64) 64 := by
    rw [uninit_split_at rb.sp 0xa30 16 48, uninit_split_at rb.sp 0xa40 16 32,
        uninit_split_at rb.sp 0xa50 16 16]
  have hdesc := keccak_desc_merge rb.sp 0x70e0 (rb.sp + 0x9b0#64) 64 (rb.sp + 0x9b0#64) 64
  simp only [Nat.reduceAdd] at hdesc
  have hm9d0 :
      (ptsTo (rb.sp + 0x9d0#64) .full (leBytes128 (word128OfBytesLE hPk 0)) ∗
       ptsTo (rb.sp + 0x9e0#64) .full (leBytes128 (word128OfBytesLE hPk 16))) =
      ptsTo (rb.sp + 0x9d0#64) .full hPk := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x9d0) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE hPk 0))
      (bs2 := leBytes128 (word128OfBytesLE hPk 16)) (by simp)
    have hp := leBytes128_pair_32 hhPk
    rw [AtomSep.readSlice_zero_full hhPk] at hp
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, hp] at h
    exact h
  have hm9b0 :
      (ptsTo (rb.sp + 0x9b0#64) .full m ∗ ptsTo (rb.sp + 0x9d0#64) .full hPk) =
      ptsTo (rb.sp + 0x9b0#64) .full (m ++ hPk) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x9b0) (dq := .full)
      (bs1 := m) (bs2 := hPk) (by omega)
    rwa [hm] at h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  sep_rw [hma30]; sep_rw [hdesc]; sep_rw [hm9d0]; sep_rw [hm9b0]; sep_frame

private theorem step_initD {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kr : List (BitVec 8)}
    {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkr : kr.length = 64)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x3250#64 → rb1.x1 = 0#64 → rb1.x2 = 0x2800#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = rb.x22 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr segEncInitD.id + 0x003c#64)
        (CodeAtomLoaded segEncInitD pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x9f0#64) .full (kr.take 32) ∗
          ptsTo (spF + 0xa10#64) .full ((kr.drop 32).take 32) ∗
          ptsToUninit (spF + 0xa30#64) 64 ∗
          ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8) ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncInitD.id + 0#64)
      (CodeAtomLoaded segEncInitD pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x9f0#64) 64 ∗
        ptsTo (spF + 0xa30#64) .full kr ∗
        ptsToUninit (spF + 0x5a50#64) 32 ∗ R) post := by
  subst hsp
  have h9f0_split : ptsToUninit (rb.sp + 0x9f0#64) 64 = uninitSlots rb.sp 0x9f0 16 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x9f0 16 4 (by decide)
  have h5a50_split : ptsToUninit (rb.sp + 0x5a50#64) 32 = uninitSlots rb.sp 0x5a50 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x5a50 16 2 (by decide)
  sep_rw [h9f0_split]; sep_rw [h5a50_split]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncInitD segEncInitD_len segEncInitD_norel segEncInitD_al to 0x003c
  apply bind_regs; intro rb1 hrb1
  demote_ptsTo (rb.sp + 0xa30#64) 64 hkr
  have hm9f0 :
      (ptsTo (rb.sp + 0x9f0#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 0 16) 0)) ∗
       ptsTo (rb.sp + 0xa00#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 16 16) 0))) =
      ptsTo (rb.sp + 0x9f0#64) .full (kr.take 32) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x9f0) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 0 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 16 16) 0)) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_take32 hkr] at h
    exact h
  have hma10 :
      (ptsTo (rb.sp + 0xa10#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 32 16) 0)) ∗
       ptsTo (rb.sp + 0xa20#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 48 16) 0))) =
      ptsTo (rb.sp + 0xa10#64) .full ((kr.drop 32).take 32) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0xa10) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 32 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 48 16) 0)) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_drop32 hkr] at h
    exact h
  have hm5a50 :
      (ptsTo (rb.sp + 0x5a50#64) .full (leBytes128 0#128) ∗
       ptsTo (rb.sp + 0x5a60#64) .full (leBytes128 0#128)) =
      ptsTo (rb.sp + 0x5a50#64) .full (List.replicate 32 0#8) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x5a50) (dq := .full)
      (bs1 := leBytes128 0#128) (bs2 := leBytes128 0#128) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd] at h
    rw [h, show leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 by decide]
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  sep_rw [hm9f0]; sep_rw [hma10]; sep_rw [hm5a50]; sep_frame

/-! ## 2. Fold Lemmas & Composed `step_encaps_init` (`+0x0044 .. +0x02c0`) -/

private theorem encSpill_fold (spF : BitVec 64) (m : List (BitVec 8)) :
    (ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗
     ptsTo (spF + 0x30#64) .full (encSpillB1 m) ∗
     ptsTo (spF + 0x48#64) .full (encSpillB2 m) ∗
     ptsTo (spF + 0x68#64) .full (encSpillB3 m)) =
    ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) := by
  have s3 := ptsTo_merge_at (base := spF) (off := 0x48) (dq := .full)
    (bs1 := encSpillB2 m) (bs2 := encSpillB3 m)
    (by dsimp [encSpillB2, encSpillB3]; simp)
  have s2 := ptsTo_merge_at (base := spF) (off := 0x30) (dq := .full)
    (bs1 := encSpillB1 m) (bs2 := encSpillB2 m ++ encSpillB3 m)
    (by dsimp [encSpillB1, encSpillB2, encSpillB3]; simp)
  have s1 := ptsTo_merge_at (base := spF) (off := 0x10) (dq := .full)
    (bs1 := encSpillB0 m) (bs2 := encSpillB1 m ++ (encSpillB2 m ++ encSpillB3 m))
    (by dsimp [encSpillB0, encSpillB1, encSpillB2, encSpillB3]; simp)
  have l2 : (encSpillB2 m).length = 32 := by dsimp [encSpillB2]; simp
  have l1 : (encSpillB1 m).length = 24 := by dsimp [encSpillB1]; simp
  have l0 : (encSpillB0 m).length = 32 := by dsimp [encSpillB0]; simp
  rw [l2] at s3; rw [l1] at s2; rw [l0] at s1
  simp only [Nat.reduceAdd] at s3 s2 s1
  rw [s3, s2, s1]
  simp only [encSpillB0, encSpillB1, encSpillB2, encSpillB3,
    encMsgSpillBytes, KyberEncapsGlueInit0.encMsgSpillIdx,
    List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem encU8_fold (spF : BitVec 64) {m : List (BitVec 8)} (hm : m.length = 32) :
    (ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗
     ptsTo (spF + 0x9b7#64) .full (encU8B1 m) ∗
     ptsTo (spF + 0x9be#64) .full (encU8B2 m) ∗
     ptsTo (spF + 0x9c6#64) .full (encU8B3 m)) =
    ptsTo (spF + 0x9b0#64) .full m := by
  have u3 := ptsTo_merge_at (base := spF) (off := 0x9be) (dq := .full)
    (bs1 := encU8B2 m) (bs2 := encU8B3 m) (by dsimp [encU8B2, encU8B3]; simp)
  have u2 := ptsTo_merge_at (base := spF) (off := 0x9b7) (dq := .full)
    (bs1 := encU8B1 m) (bs2 := encU8B2 m ++ encU8B3 m) (by dsimp [encU8B1, encU8B2, encU8B3]; simp)
  have u1 := ptsTo_merge_at (base := spF) (off := 0x9b0) (dq := .full)
    (bs1 := encU8B0 m) (bs2 := encU8B1 m ++ (encU8B2 m ++ encU8B3 m))
    (by dsimp [encU8B0, encU8B1, encU8B2, encU8B3]; simp)
  have l2 : (encU8B2 m).length = 8 := rfl
  have l1 : (encU8B1 m).length = 7 := rfl
  have l0 : (encU8B0 m).length = 7 := rfl
  rw [l2] at u3; rw [l1] at u2; rw [l0] at u1
  simp only [Nat.reduceAdd] at u3 u2 u1
  rw [u3, u2, u1]
  rw [← List.append_assoc, ← List.append_assoc, list32_getD_eq hm]

/-- Steps `kyberEncapsNeonAtom` `+0x0044 .. +0x02c0` (`SHA3-256(rand)`, `m` spill,
    `SHA3-256(pk)`, `SHA3-512(m || hPk)`, and `0x2820`-byte sponge/matrix zeroing). -/
theorem step_encaps_init {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    {dqPk dqRand : Dfrac} {pk : List.Vector (BitVec 8) 1568} {rand : List.Vector (BitVec 8) 32}
    {rb : MachineRegs} {spF sretPtr pkPtr randPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8120#64)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = pkPtr) (hx2 : rb.x2 = randPtr)
    (hcont : ∀ rbOut : MachineRegs,
      let m := sha3_256List rand.toList
      let hPk := sha3_256List pk.toList
      let kr := sha3_512List (m ++ hPk)
      rbOut.sp = spF →
      rbOut.x29 = spF + 0x8120#64 →
      rbOut.x19 = pkPtr + 0x180#64 →
      rbOut.x20 = pkPtr →
      rbOut.x21 = pkPtr + 0x180#64 →
      rbOut.x22 = spF + 0x68c0#64 →
      rbOut.x23 = spF + 0xa30#64 →
      rbOut.x24 = spF + 0x69c8#64 →
      rbOut.x26 = spF + 0x3250#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x02c0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo pkPtr dqPk pk.toList ∗
          ptsTo randPtr dqRand rand.toList ∗
          ptsToUninit spF 0x08 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsToUninit (spF + 0x90#64) 0x58 ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsToUninit (spF + 0xf0#64) 0x8c0 ∗
          ptsTo (spF + 0x9b0#64) .full (m ++ hPk) ∗
          ptsTo (spF + 0x9f0#64) .full (kr.take 32) ∗
          ptsTo (spF + 0xa10#64) .full ((kr.drop 32).take 32) ∗
          ptsToUninit (spF + 0xa30#64) 0x2820 ∗
          ptsTo (spF + 0x3250#64) .full (List.replicate 0x2820 0#8) ∗
          ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0044#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo pkPtr dqPk pk.toList ∗
        ptsTo randPtr dqRand rand.toList ∗
        ptsToUninit spF 0x80e0 ∗ R) post := by
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hpk_len : pk.toList.length = 1568 := pk.2
  have hrand_len : rand.toList.length = 32 := rand.2
  refine Reaches.mono_pre
    (P' := ptsTo pkPtr dqPk pk.toList ∗
      (ptsTo randPtr dqRand rand.toList ∗
        (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗ ptsToUninit spF 0x80e0 ∗ R)))
    (by sep_frame) ?_
  refine AtomSep.Reaches_ptsTo_va_bound (by intro h; rw [h] at hpk_len; simp at hpk_len) fun hpk_va => ?_
  refine Reaches.mono_pre
    (P' := ptsTo randPtr dqRand rand.toList ∗
      (ptsTo pkPtr dqPk pk.toList ∗
        (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗ ptsToUninit spF 0x80e0 ∗ R)))
    (by sep_frame) ?_
  refine AtomSep.Reaches_ptsTo_va_bound (by intro h; rw [h] at hrand_len; simp at hrand_len) fun hrand_va => ?_
  have hframe_part :
      ptsToUninit spF 0x80e0 =
        (ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x10#64) 128 ∗
         ptsToUninit (spF + 0x90#64) 0x58 ∗ ptsToUninit (spF + 0xe8#64) 8 ∗
         ptsToUninit (spF + 0xf0#64) 0x8c0 ∗ ptsToUninit (spF + 0x9b0#64) 32 ∗
         ptsToUninit (spF + 0x9d0#64) 32 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
         ptsToUninit (spF + 0xa30#64) 64 ∗ ptsToUninit (spF + 0xa70#64) 0x27e0 ∗
         uninitSlots spF 0x3250 8 4 ∗ ptsToUninit (spF + 0x3270#64) 32 ∗
         ptsToUninit (spF + 0x3290#64) 0x27c0 ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
         ptsToUninit (spF + 0x5a70#64) 0x1670 ∗ uninitSlots spF 0x70e0 16 2 ∗
         ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80b0#64) 32 ∗
         ptsToUninit (spF + 0x80d0#64) 16) := by
    conv_lhs =>
      rw [← BitVec.add_zero spF, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at spF 0 0x08 0x80d8, uninit_split_at spF 0x08 8 0x80d0,
          uninit_split_at spF 0x10 128 0x8050, uninit_split_at spF 0x90 0x58 0x7ff8,
          uninit_split_at spF 0xe8 8 0x7ff0, uninit_split_at spF 0xf0 0x8c0 0x7730,
          uninit_split_at spF 0x9b0 32 0x7710, uninit_split_at spF 0x9d0 32 0x76f0,
          uninit_split_at spF 0x9f0 64 0x76b0, uninit_split_at spF 0xa30 64 0x7670,
          uninit_split_at spF 0xa70 0x27e0 0x4e90, uninit_split_at spF 0x3250 32 0x4e70,
          uninit_split_at spF 0x3270 32 0x4e50, uninit_split_at spF 0x3290 0x27c0 0x2690,
          uninit_split_at spF 0x5a50 32 0x2670, uninit_split_at spF 0x5a70 0x1670 0x1000,
          uninit_split_at spF 0x70e0 32 0xfe0, uninit_split_at spF 0x7100 0xfb0 0x30,
          uninit_split_at spF 0x80b0 32 16]
    rw [ptsToUninit_eq_uninitSlots spF 0x3250 8 4 (by decide),
        ptsToUninit_eq_uninitSlots spF 0x70e0 16 2 (by decide)]
    simp only [Nat.reduceAdd, BitVec.add_zero]
  let bgRest : SepProp :=
    ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x90#64) 0x58 ∗ ptsToUninit (spF + 0xf0#64) 0x8c0 ∗
    ptsToUninit (spF + 0xa70#64) 0x27e0 ∗ ptsToUninit (spF + 0x3270#64) 32 ∗
    ptsToUninit (spF + 0x3290#64) 0x27c0 ∗ ptsToUninit (spF + 0x5a70#64) 0x1670 ∗
    ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80d0#64) 16 ∗ R
  change Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x0044) _ _
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 8 ∗
        uninitSlots spF 0x3250 8 4 ∗ uninitSlots spF 0x70e0 16 2 ∗
        (StackBelow spF 1136 ∗ ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsToUninit (spF + 0x10#64) 128 ∗ ptsToUninit (spF + 0x9b0#64) 32 ∗
          ptsToUninit (spF + 0x9d0#64) 32 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
          ptsToUninit (spF + 0xa30#64) 64 ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗ bgRest)))
    (by dsimp only [bgRest]; sep_rw [hframe_part]; sep_frame) ?_
  refine with_subAtom hcode (subslice_initA pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncInitA (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0044#64)) ∗
      regsOwn rb ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 8 ∗
      uninitSlots spF 0x3250 8 4 ∗ uninitSlots spF 0x70e0 16 2 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsToUninit (spF + 0x10#64) 128 ∗ ptsToUninit (spF + 0x9b0#64) 32 ∗
        ptsToUninit (spF + 0x9d0#64) 32 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
        ptsToUninit (spF + 0xa30#64) 64 ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
        ptsToUninit (spF + 0x80b0#64) 32 ∗ bgRest))
    (by sep_frame) ?_
  refine step_initA hsp hspF_al hx0 hx1 hx2
    fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx2_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0044#64)).atomAddr
      segEncInitA.id + 0x0064#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x00a8 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have ha30_32 : ptsToUninit (spF + 0xa30#64) 64 =
      (ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0xa50#64) 32) :=
    uninit_split_at spF 0xa30 32 32
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
        ptsTo randPtr dqRand rand.toList ∗ ptsToUninit (spF + 0x70e0#64) 32 ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗
        (ptsTo pkPtr dqPk pk.toList ∗ ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsToUninit (spF + 0x10#64) 128 ∗ ptsToUninit (spF + 0x9b0#64) 32 ∗
          ptsToUninit (spF + 0x9d0#64) 32 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
          ptsToUninit (spF + 0xa50#64) 32 ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗ bgRest)))
    (by sep_rw [ha30_32]; sep_cancel) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x00a8, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 })
    (keccak2_136_06SingleSpec_frameX30 .full dqRand randPtr rand.toList)
    hcode (by decide +kernel) (hpl.veneer_encaps 0x00a8) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_06_single_ok hk .full dqRand randPtr rand.toList)
    (hndef := rfl) (hw0 := by decide +kernel) (hsp := by rw [hsp1]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_06SingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_06SingleSpec]
      have hφ : 32 < 2 ^ 32 ∧ randPtr.toNat + 32 ≤ 2 ^ 64 :=
        ⟨by decide, Nat.le_trans (m := Arm64.USER_VA_LIMIT) (by rwa [hrand_len] at hrand_va) (by decide)⟩
      rw [hsp1, hx0_1, hx1_1, hx2_1, hrand_len, eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb2 hcs2 => ?_)
  dsimp only [keccak2_136_06SingleSpec]
  rw [hsp1, hx0_1, hx1_1, hx2_1, hrand_len]
  let m := sha3_256List rand.toList
  have hm_len : m.length = 32 := sha3_256List_length rand.toList
  have hsp2 : rb2.sp = spF := hcs2.sp_eq.trans hsp1
  have hx29_2 : rb2.x29 = spF + 0x8120#64 := hcs2.x29_eq.trans (hx29_1.trans hx29)
  have hx19_2 : rb2.x19 = pkPtr + 0x180#64 := hcs2.x19_eq.trans hx19_1
  have hx20_2 : rb2.x20 = pkPtr := hcs2.x20_eq.trans hx20_1
  have hx21_2 : rb2.x21 = pkPtr + 0x180#64 := hcs2.x21_eq.trans hx21_1
  have hx22_2 : rb2.x22 = spF + 0x68c0#64 := hcs2.x22_eq.trans hx22_1
  have hx23_2 : rb2.x23 = spF + 0xa30#64 := hcs2.x23_eq.trans hx23_1
  have hx24_2 : rb2.x24 = spF + 0x69c8#64 := hcs2.x24_eq.trans hx24_1
  demote_ptsTo (spF + 0xa30#64) 32 hm_len
  have h10_part :
      ptsToUninit (spF + 0x10#64) 128 =
        (ptsToUninit (spF + 0x10#64) 32 ∗ uninitSlots spF 0x30 8 3 ∗
         uninitSlots spF 0x48 8 4 ∗ ptsToUninit (spF + 0x68#64) 40) := by
    rw [uninit_split_at spF 0x10 32 96, uninit_split_at spF 0x30 24 72,
        uninit_split_at spF 0x48 32 40,
        ptsToUninit_eq_uninitSlots spF 0x30 8 3 (by decide),
        ptsToUninit_eq_uninitSlots spF 0x48 8 4 (by decide)]
  have h9b0_part :
      ptsToUninit (spF + 0x9b0#64) 32 =
        (uninitSlots spF 0x9b0 1 7 ∗ uninitSlots spF 0x9b7 1 7 ∗
         uninitSlots spF 0x9be 1 8 ∗ uninitSlots spF 0x9c6 1 10) := by
    rw [uninit_split_at spF 0x9b0 7 25, uninit_split_at spF 0x9b7 7 18,
        uninit_split_at spF 0x9be 8 10]
    simp only [Nat.reduceAdd]
    rw [show (7 : Nat) = 1 * 7 from rfl, show (8 : Nat) = 1 * 8 from rfl,
        show (10 : Nat) = 1 * 10 from rfl,
        ptsToUninit_eq_uninitSlots spF 0x9b0 1 7 (by decide),
        ptsToUninit_eq_uninitSlots spF 0x9b7 1 7 (by decide),
        ptsToUninit_eq_uninitSlots spF 0x9be 1 8 (by decide),
        ptsToUninit_eq_uninitSlots spF 0x9c6 1 10 (by decide)]
  let tailB : SepProp :=
    ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
    ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
    ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
    ptsToUninit (spF + 0x9d0#64) 32 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
    ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0xa50#64) 32 ∗
    ptsToUninit (spF + 0x5a50#64) 32 ∗ bgRest
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb2 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
        ptsToUninit (spF + 0x10#64) 32 ∗ uninitSlots spF 0x9b0 1 7 ∗
        (StackBelow spF 1136 ∗ uninitSlots spF 0x30 8 3 ∗ uninitSlots spF 0x48 8 4 ∗
          ptsToUninit (spF + 0x68#64) 40 ∗ uninitSlots spF 0x9b7 1 7 ∗
          uninitSlots spF 0x9be 1 8 ∗ uninitSlots spF 0x9c6 1 10 ∗
          ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗ tailB)))
    (by dsimp only [m, tailB]; sep_rw [h10_part]; sep_rw [h9b0_part]; sep_frame) ?_
  refine with_subAtom hcode (subslice_initB0 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncInitB0 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x00ac#64)) ∗
      regsOwn rb2 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
      ptsToUninit (spF + 0x10#64) 32 ∗ uninitSlots spF 0x9b0 1 7 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        uninitSlots spF 0x30 8 3 ∗ uninitSlots spF 0x48 8 4 ∗ ptsToUninit (spF + 0x68#64) 40 ∗
        uninitSlots spF 0x9b7 1 7 ∗ uninitSlots spF 0x9be 1 8 ∗ uninitSlots spF 0x9c6 1 10 ∗
        ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
        ptsToUninit (spF + 0x80b0#64) 32 ∗ tailB))
    (by sep_frame) ?_
  refine step_initB0 hm_len hsp2 hspF_al hx22_2 hx29_2
    fun rb3 hsp3 hx29_3 hx0_3 hx1_3 hx2_3 hx8_3 hx9_3 hx10_3 hx11_3 hcs3 hv0_3 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x00ac#64)).atomAddr
      segEncInitB0.id + 0x006c#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x0118 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb3 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
        uninitSlots spF 0x30 8 3 ∗ uninitSlots spF 0x9b7 1 7 ∗
        (StackBelow spF 1136 ∗ uninitSlots spF 0x48 8 4 ∗ ptsToUninit (spF + 0x68#64) 40 ∗
          uninitSlots spF 0x9be 1 8 ∗ uninitSlots spF 0x9c6 1 10 ∗
          ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗
          ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗ ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗ tailB)))
    (by sep_cancel) ?_
  refine with_subAtom hcode (subslice_initB1 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncInitB1 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0118#64)) ∗
      regsOwn rb3 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
      uninitSlots spF 0x30 8 3 ∗ uninitSlots spF 0x9b7 1 7 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        uninitSlots spF 0x48 8 4 ∗ ptsToUninit (spF + 0x68#64) 40 ∗
        uninitSlots spF 0x9be 1 8 ∗ uninitSlots spF 0x9c6 1 10 ∗
        ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
        ptsToUninit (spF + 0x80b0#64) 32 ∗
        ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗ ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗ tailB))
    (by sep_frame) ?_
  refine step_initB1 hm_len hsp3 hspF_al hcs3.2.2.2.1 hx8_3 hx9_3 hx10_3 hx11_3
    fun rb4 hsp4 hx29_4 hx0_4 hx1_4 hx2_4 hx8_4 hx9_4 hx10_4 hx11_4 hcs4 hv0_4 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0118#64)).atomAddr
      segEncInitB1.id + 0x0048#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x0160 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb4 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
        uninitSlots spF 0x48 8 4 ∗ uninitSlots spF 0x9be 1 8 ∗
        (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x68#64) 40 ∗ uninitSlots spF 0x9c6 1 10 ∗
          ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗
          ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗ ptsTo (spF + 0x30#64) .full (encSpillB1 m) ∗
          ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗ ptsTo (spF + 0x9b7#64) .full (encU8B1 m) ∗ tailB)))
    (by sep_cancel) ?_
  refine with_subAtom hcode (subslice_initB2 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncInitB2 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0160#64)) ∗
      regsOwn rb4 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
      uninitSlots spF 0x48 8 4 ∗ uninitSlots spF 0x9be 1 8 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x68#64) 40 ∗ uninitSlots spF 0x9c6 1 10 ∗
        ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
        ptsToUninit (spF + 0x80b0#64) 32 ∗
        ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗ ptsTo (spF + 0x30#64) .full (encSpillB1 m) ∗
        ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗ ptsTo (spF + 0x9b7#64) .full (encU8B1 m) ∗ tailB))
    (by sep_frame) ?_
  refine step_initB2 hm_len hsp4 hspF_al hcs4.2.2.2.1 hx8_4 hx9_4 hx10_4 hx11_4
    fun rb5 hsp5 hx29_5 hx0_5 hx1_5 hx2_5 hx8_5 hx9_5 hx10_5 hx11_5 hcs5 hv0_5 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0160#64)).atomAddr
      segEncInitB2.id + 0x0050#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x01b0 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb5 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
        ptsToUninit (spF + 0x68#64) 40 ∗ uninitSlots spF 0x9c6 1 10 ∗
        ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
        ptsToUninit (spF + 0x80b0#64) 32 ∗
        (StackBelow spF 1136 ∗
          ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗ ptsTo (spF + 0x30#64) .full (encSpillB1 m) ∗
          ptsTo (spF + 0x48#64) .full (encSpillB2 m) ∗
          ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗ ptsTo (spF + 0x9b7#64) .full (encU8B1 m) ∗
          ptsTo (spF + 0x9be#64) .full (encU8B2 m) ∗ tailB)))
    (by sep_cancel) ?_
  refine with_subAtom hcode (subslice_initB3 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncInitB3 (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x01b0#64)) ∗
      regsOwn rb5 ∗ ptsTo (spF + 0x70e0#64) .full m ∗
      ptsToUninit (spF + 0x68#64) 40 ∗ uninitSlots spF 0x9c6 1 10 ∗
      ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes randPtr 32 randPtr 32) ∗
      ptsToUninit (spF + 0x80b0#64) 32 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x10#64) .full (encSpillB0 m) ∗ ptsTo (spF + 0x30#64) .full (encSpillB1 m) ∗
        ptsTo (spF + 0x48#64) .full (encSpillB2 m) ∗
        ptsTo (spF + 0x9b0#64) .full (encU8B0 m) ∗ ptsTo (spF + 0x9b7#64) .full (encU8B1 m) ∗
        ptsTo (spF + 0x9be#64) .full (encU8B2 m) ∗ tailB))
    (by sep_frame) ?_
  have hx20_5 : rb5.x20 = pkPtr := hcs5.2.1.trans (hcs4.2.1.trans (hcs3.2.1.trans hx20_2))
  have hx29_5' : rb5.x29 = spF + 0x8120#64 := hx29_5.trans (hx29_4.trans hx29_3)
  have hv0_5' : rb5.simd.v0 = 0#128 := hv0_5.trans (hv0_4.trans hv0_3)
  refine step_initB3 hm_len (by simp) hsp5 hspF_al hx20_5 hcs5.2.2.2.1 hx29_5'
    hx8_5 hx9_5 hx10_5 hx11_5 hv0_5'
    fun rb6 hsp6 hx29_6 hx0_6 hx1_6 hx2_6 hcs6 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x01b0#64)).atomAddr
      segEncInitB3.id + 0x0074#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x0224 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hm_spill_fold := encSpill_fold spF m
  have hm_u8_fold := encU8_fold spF hm_len
  have hx0_6' : rb6.x0 = spF + 0x3250#64 := hx0_6.trans (hx0_5.trans (hx0_4.trans hx0_3))
  have hx1_6' : rb6.x1 = spF + 0x80b0#64 := hx1_6.trans (hx1_5.trans (hx1_4.trans hx1_3))
  have hx2_6' : rb6.x2 = spF + 0xa30#64 := hx2_6.trans (hx2_5.trans (hx2_4.trans hx2_3))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb6 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x3250#64) .full (keccakSlicePairBytes pkPtr 1568 pkPtr 1568) ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsToUninit (spF + 0x80b0#64) 32 ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗
        (ptsTo randPtr dqRand rand.toList ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsTo (spF + 0x9b0#64) .full m ∗
          ptsToUninit (spF + 0x9d0#64) 32 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
          ptsToUninit (spF + 0xa50#64) 32 ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
          ptsTo (spF + 0x70e0#64) .full m ∗ bgRest)))
    (by dsimp only [tailB]; sep_rw [hm_spill_fold]; sep_rw [hm_u8_fold]; sep_cancel) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x0224, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 })
    (keccak2_136_06SingleSpec_frameX30 .full dqPk pkPtr pk.toList)
    hcode (by decide +kernel) (hpl.veneer_encaps 0x0224) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_06_single_ok hk .full dqPk pkPtr pk.toList)
    (hndef := rfl) (hw0 := by decide +kernel) (hsp := by rw [hsp6]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_06SingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_06SingleSpec]
      have hφ : 1568 < 2 ^ 32 ∧ pkPtr.toNat + 1568 ≤ 2 ^ 64 :=
        ⟨by decide, Nat.le_trans (m := Arm64.USER_VA_LIMIT) (by rwa [hpk_len] at hpk_va) (by decide)⟩
      rw [hsp6, hx0_6', hx1_6', hx2_6', hpk_len, eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb7 hcs7 => ?_)
  dsimp only [keccak2_136_06SingleSpec]
  rw [hsp6, hx0_6', hx1_6', hx2_6', hpk_len]
  let hPk := sha3_256List pk.toList
  have hhPk_len : hPk.length = 32 := sha3_256List_length pk.toList
  have hsp7 : rb7.sp = spF := hcs7.sp_eq.trans hsp6
  have hx29_7 : rb7.x29 = spF + 0x8120#64 := hcs7.x29_eq.trans hx29_6
  have hx19_7 : rb7.x19 = pkPtr + 0x180#64 := hcs7.x19_eq.trans (hcs6.1.trans (hcs5.1.trans (hcs4.1.trans (hcs3.1.trans hx19_2))))
  have hx20_7 : rb7.x20 = pkPtr := hcs7.x20_eq.trans hcs6.2.1
  have hx21_7 : rb7.x21 = pkPtr + 0x180#64 := hcs7.x21_eq.trans (hcs6.2.2.1.trans (hcs5.2.2.1.trans (hcs4.2.2.1.trans (hcs3.2.2.1.trans hx21_2))))
  have hx22_7 : rb7.x22 = spF + 0x68c0#64 := hcs7.x22_eq.trans hcs6.2.2.2.1
  have hx23_7 : rb7.x23 = spF + 0xa30#64 := hcs7.x23_eq.trans (hcs6.2.2.2.2.1.trans (hcs5.2.2.2.2.1.trans (hcs4.2.2.2.2.1.trans (hcs3.2.2.2.2.1.trans hx23_2))))
  have hx24_7 : rb7.x24 = spF + 0x69c8#64 := hcs7.x24_eq.trans (hcs6.2.2.2.2.2.trans (hcs5.2.2.2.2.2.trans (hcs4.2.2.2.2.2.trans (hcs3.2.2.2.2.2.trans hx24_2))))
  demote_ptsTo (spF + 0xa30#64) 32 hhPk_len
  demote_ptsTo (spF + 0x3250#64) 32 (by simp)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb7 ∗ ptsTo (spF + 0x9b0#64) .full m ∗ ptsToUninit (spF + 0x9d0#64) 32 ∗
        ptsTo (spF + 0x70e0#64) .full m ∗ ptsToUninit (spF + 0xa30#64) 64 ∗
        ptsTo (spF + 0x80b0#64) .full hPk ∗
        (StackBelow spF 1136 ∗ ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsToUninit (spF + 0x9f0#64) 64 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
          ptsToUninit (spF + 0x5a50#64) 32 ∗ bgRest)))
    (by dsimp only [hPk]; sep_rw [← ha30_32]; sep_frame) ?_
  refine with_subAtom hcode (subslice_initC pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncInitC (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0228#64)) ∗
      regsOwn rb7 ∗ ptsTo (spF + 0x9b0#64) .full m ∗ ptsToUninit (spF + 0x9d0#64) 32 ∗
      ptsTo (spF + 0x70e0#64) .full m ∗ ptsToUninit (spF + 0xa30#64) 64 ∗
      ptsTo (spF + 0x80b0#64) .full hPk ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
        ptsToUninit (spF + 0x9f0#64) 64 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
        ptsToUninit (spF + 0x5a50#64) 32 ∗ bgRest))
    (by sep_frame) ?_
  refine step_initC hm_len hhPk_len hm_len hsp7 hspF_al hx29_7
    fun rb8 hsp8 hx29_8 hx0_8 hx1_8 hx2_8 hcs8 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0228#64)).atomAddr
      segEncInitC.id + 0x0054#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x027c by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hm3250_64 :
      (ptsToUninit (spF + 0x3250#64) 32 ∗ ptsToUninit (spF + 0x3270#64) 32) =
      ptsToUninit (spF + 0x3250#64) 64 :=
    (uninit_split_at spF 0x3250 32 32).symm
  have h9b0_va : (spF + 0x9b0#64).toNat + (m ++ hPk).length ≤ 2 ^ 64 := by
    rw [List.length_append, hm_len, hhPk_len, BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb8 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x70e0#64) .full (keccakSlicePairBytes (spF + 0x9b0#64) 64 (spF + 0x9b0#64) 64) ∗
        ptsTo (spF + 0x9b0#64) .full (m ++ hPk) ∗
        ptsToUninit (spF + 0xa30#64) 64 ∗ ptsToUninit (spF + 0x3250#64) 64 ∗
        (ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsToUninit (spF + 0x9f0#64) 64 ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗
          ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x90#64) 0x58 ∗
          ptsToUninit (spF + 0xf0#64) 0x8c0 ∗ ptsToUninit (spF + 0xa70#64) 0x27e0 ∗
          ptsToUninit (spF + 0x3290#64) 0x27c0 ∗ ptsToUninit (spF + 0x5a70#64) 0x1670 ∗
          ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80d0#64) 16 ∗ R)))
    (by dsimp only [bgRest]; sep_rw [hm3250_64]; sep_cancel) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x027c, kind := .call26, target := .atom keccak2_72_06Atom.id 0, addend := 0 })
    (keccak2_72_06SingleSpec_frameX30 .full .full (spF + 0x9b0#64) (m ++ hPk))
    hcode (by decide +kernel) (hpl.veneer_encaps 0x027c) (BitVec.add_zero _)
    (kyberCtx_keccak2_72_06_single_ok hk .full .full (spF + 0x9b0#64) (m ++ hPk))
    (hndef := rfl) (hw0 := by decide +kernel) (hsp := by rw [hsp8]; exact hspF_al)
    (hcap := by dsimp [keccak2_72_06SingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_72_06SingleSpec]
      have hφ : 64 < 72 ∧ (spF + 0x9b0#64).toNat + 64 ≤ 2 ^ 64 :=
        ⟨by decide, by rw [List.length_append, hm_len, hhPk_len] at h9b0_va; exact h9b0_va⟩
      rw [hsp8, hx0_8, hx1_8, hx2_8,
          show (m ++ hPk).length = 64 by rw [List.length_append, hm_len, hhPk_len],
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb9 hcs9 => ?_)
  dsimp -zeta only [keccak2_72_06SingleSpec]
  rw [hsp8, hx0_8, hx1_8, hx2_8]
  let kr := sha3_512List (m ++ hPk)
  have hkr_len : kr.length = 64 := sha3_512List_length (m ++ hPk)
  have hsp9 : rb9.sp = spF := hcs9.sp_eq.trans hsp8
  have hx29_9 : rb9.x29 = spF + 0x8120#64 := hcs9.x29_eq.trans hx29_8
  have hx19_9 : rb9.x19 = pkPtr + 0x180#64 := hcs9.x19_eq.trans (hcs8.1.trans hx19_7)
  have hx20_9 : rb9.x20 = pkPtr := hcs9.x20_eq.trans (hcs8.2.1.trans hx20_7)
  have hx21_9 : rb9.x21 = pkPtr + 0x180#64 := hcs9.x21_eq.trans (hcs8.2.2.1.trans hx21_7)
  have hx22_9 : rb9.x22 = spF + 0x68c0#64 := hcs9.x22_eq.trans (hcs8.2.2.2.1.trans hx22_7)
  have hx23_9 : rb9.x23 = spF + 0xa30#64 := hcs9.x23_eq.trans (hcs8.2.2.2.2.1.trans hx23_7)
  have hx24_9 : rb9.x24 = spF + 0x69c8#64 := hcs9.x24_eq.trans (hcs8.2.2.2.2.2.1.trans hx24_7)
  have hx26_9 : rb9.x26 = spF + 0x3250#64 := hcs9.x26_eq.trans hcs8.2.2.2.2.2.2
  demote_ptsTo (spF + 0x70e0#64) 32 (by simp)
  demote_ptsTo (spF + 0x3250#64) 64 hkr_len
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb9 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
        ptsTo (spF + 0xa30#64) .full kr ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
        (StackBelow spF 1136 ∗ ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsTo (spF + 0x9b0#64) .full (m ++ hPk) ∗
          ptsToUninit (spF + 0x3250#64) 64 ∗ ptsToUninit (spF + 0x70e0#64) 32 ∗
          ptsToUninit (spF + 0x80b0#64) 32 ∗
          ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x90#64) 0x58 ∗
          ptsToUninit (spF + 0xf0#64) 0x8c0 ∗ ptsToUninit (spF + 0xa70#64) 0x27e0 ∗
          ptsToUninit (spF + 0x3290#64) 0x27c0 ∗ ptsToUninit (spF + 0x5a70#64) 0x1670 ∗
          ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80d0#64) 16 ∗ R)))
    (by dsimp only [kr]; sep_frame) ?_
  refine with_subAtom hcode (subslice_initD pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncInitD (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0280#64)) ∗
      regsOwn rb9 ∗ ptsToUninit (spF + 0x9f0#64) 64 ∗
      ptsTo (spF + 0xa30#64) .full kr ∗ ptsToUninit (spF + 0x5a50#64) 32 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
        ptsTo (spF + 0x9b0#64) .full (m ++ hPk) ∗
        ptsToUninit (spF + 0x3250#64) 64 ∗ ptsToUninit (spF + 0x70e0#64) 32 ∗
        ptsToUninit (spF + 0x80b0#64) 32 ∗
        ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x90#64) 0x58 ∗
        ptsToUninit (spF + 0xf0#64) 0x8c0 ∗ ptsToUninit (spF + 0xa70#64) 0x27e0 ∗
        ptsToUninit (spF + 0x3290#64) 0x27c0 ∗ ptsToUninit (spF + 0x5a70#64) 0x1670 ∗
        ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80d0#64) 16 ∗ R))
    (by sep_frame) ?_
  refine step_initD hkr_len hsp9 hspF_al fun rb10 hsp10 hx29_10 hx0_10 hx1_10 hx2_10 hcs10 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0280#64)).atomAddr
      segEncInitD.id + 0x003c#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x02bc by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hm3250_2800 :
      (ptsToUninit (spF + 0x3250#64) 64 ∗ ptsToUninit (spF + 0x3290#64) 0x27c0) =
      ptsToUninit (spF + 0x3250#64) 0x2800 :=
    (uninit_split_at spF 0x3250 64 0x27c0).symm
  have h3250_va : (spF + 0x3250#64).toNat + 0x2800 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb10 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x3250#64) 0x2800 ∗
        (ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
          ptsTo (spF + 0x9b0#64) .full (m ++ hPk) ∗
          ptsTo (spF + 0x9f0#64) .full (kr.take 32) ∗
          ptsTo (spF + 0xa10#64) .full ((kr.drop 32).take 32) ∗
          ptsToUninit (spF + 0xa30#64) 64 ∗
          ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8) ∗
          ptsToUninit (spF + 0x70e0#64) 32 ∗ ptsToUninit (spF + 0x80b0#64) 32 ∗
          ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x90#64) 0x58 ∗
          ptsToUninit (spF + 0xf0#64) 0x8c0 ∗ ptsToUninit (spF + 0xa70#64) 0x27e0 ∗
          ptsToUninit (spF + 0x5a70#64) 0x1670 ∗
          ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80d0#64) 16 ∗ R)))
    (by sep_rw [hm3250_2800]; sep_cancel) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x02bc, kind := .call26, target := .sym "memset" false, addend := 0 })
    memsetUninitSpec_frameX30
    hcode (by decide +kernel) (hpl.veneer_encaps 0x02bc) rfl
    (kyberCtx_memset_uninit_ok hpl)
    (hndef := rfl) (hw0 := by decide +kernel) (hsp := by rw [hsp10]; exact hspF_al)
    (hcap := by dsimp [memsetUninitSpec]; decide)
    (hpre := by
      dsimp only [memsetUninitSpec]
      rw [hsp10, hx0_10, show rb10.x2.toNat = 0x2800 by rw [hx2_10]; rfl,
          eq_true h3250_va, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb11 hcs11 => ?_)
  dsimp only [memsetUninitSpec]
  rw [hsp10, hx0_10, hx1_10, show rb10.x2.toNat = 0x2800 by rw [hx2_10]; rfl,
      show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl]
  refine Reaches.mono_pre
    (P' := ⌜rb11.x0 = spF + 0x3250#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb11 ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x3250#64) .full (List.replicate 0x2800 0#8) ∗
        ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8) ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗
        ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗
        ptsTo (spF + 0x9b0#64) .full (m ++ hPk) ∗
        ptsTo (spF + 0x9f0#64) .full (kr.take 32) ∗
        ptsTo (spF + 0xa10#64) .full ((kr.drop 32).take 32) ∗
        ptsToUninit (spF + 0xa30#64) 64 ∗ ptsToUninit (spF + 0xa70#64) 0x27e0 ∗
        ptsToUninit (spF + 0x5a70#64) 0x1670 ∗ ptsToUninit (spF + 0x70e0#64) 32 ∗
        ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80b0#64) 32 ∗
        ptsToUninit (spF + 0x80d0#64) 16 ∗
        ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x90#64) 0x58 ∗
        ptsToUninit (spF + 0xf0#64) 0x8c0 ∗ R))
    (by sep_frame) ?_
  refine Reaches.pure_left fun _ => ?_
  have hm_zero_2820 :
      (ptsTo (spF + 0x3250#64) .full (List.replicate 0x2800 0#8) ∗
       ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8)) =
      ptsTo (spF + 0x3250#64) .full (List.replicate 0x2820 0#8) := by
    have h := ptsTo_merge_at (base := spF) (off := 0x3250) (dq := .full)
      (bs1 := List.replicate 0x2800 0#8) (bs2 := List.replicate 32 0#8)
      (by rw [List.length_replicate, List.length_replicate]; omega)
    simp only [List.length_replicate, Nat.reduceAdd, ← List.replicate_add] at h
    exact h
  have hma30_2820 :
      (ptsToUninit (spF + 0xa30#64) 64 ∗ ptsToUninit (spF + 0xa70#64) 0x27e0) =
      ptsToUninit (spF + 0xa30#64) 0x2820 :=
    (uninit_split_at spF 0xa30 64 0x27e0).symm
  have hm5a70_2670 :
      (ptsToUninit (spF + 0x5a70#64) 0x1670 ∗ ptsToUninit (spF + 0x70e0#64) 32 ∗
       ptsToUninit (spF + 0x7100#64) 0xfb0 ∗ ptsToUninit (spF + 0x80b0#64) 32 ∗
       ptsToUninit (spF + 0x80d0#64) 16) =
      ptsToUninit (spF + 0x5a70#64) 0x2670 := by
    rw [uninit_split_at spF 0x5a70 0x1670 0x1000, uninit_split_at spF 0x70e0 32 0xfe0,
        uninit_split_at spF 0x7100 0xfb0 0x30, uninit_split_at spF 0x80b0 32 16]
  refine Reaches.mono_pre ?_ (hcont rb11 (hcs11.sp_eq.trans hsp10)
    (hcs11.x29_eq.trans (hx29_10.trans hx29_9))
    (hcs11.x19_eq.trans (hcs10.1.trans hx19_9))
    (hcs11.x20_eq.trans (hcs10.2.1.trans hx20_9))
    (hcs11.x21_eq.trans (hcs10.2.2.1.trans hx21_9))
    (hcs11.x22_eq.trans (hcs10.2.2.2.1.trans hx22_9))
    (hcs11.x23_eq.trans (hcs10.2.2.2.2.1.trans hx23_9))
    (hcs11.x24_eq.trans (hcs10.2.2.2.2.2.1.trans hx24_9))
    (hcs11.x26_eq.trans (hcs10.2.2.2.2.2.2.trans hx26_9)))
  sep_rw [hm_zero_2820]; sep_rw [hma30_2820]; sep_rw [hm5a70_2670]
  dsimp only [m, hPk, kr]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit
