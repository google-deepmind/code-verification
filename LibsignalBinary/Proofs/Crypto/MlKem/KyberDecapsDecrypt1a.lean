/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# Kyber-1024 Decaps `m'` Spill & `SHA3-512(m' || hPk)` Prep Segments (`KyberDecapsDecrypt1a`)

Proves the four straight-line segments `B0..B3` (`kyberDecapsNeonAtom` `+0x3990 .. +0x3b40`)
scattering `m'` (`32` B at `spF + 0x6f50`) into `decMsgSpillBytes m'` (`128` B at `spF + 0x00..0x80`)
and `m' ++ hPk` (`64` B at `spF + 0xa00..0xa40`), and writing the `keccakSlicePairBytes` descriptor
at `spF + 0x7770..0x7790` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1a

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at ptsTo_merge_at ptsTo_byte_merge reaches_demote_ptsTo keccak_desc_merge
  readSlice1_elem0 zext64_trunc32_eq zext64_trunc8_eq leBytes128_pair_32
  msgByteWord32 msgByteWord32_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (decMsgSpillIdx decMsgSpillBytes)

/-! ## 1. Block Slices & Fold Lemmas for `decMsgSpillBytes` and `m'` -/

@[expose] def decSpillB0 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 1 ++ msgByteWord32 m 0 ++ msgByteWord32 m 3 ++
  msgByteWord32 m 2 ++ msgByteWord32 m 4 ++ msgByteWord32 m 5 ++
  msgByteWord32 m 7 ++ msgByteWord32 m 6

@[expose] def decSpillB1 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 8 ++ msgByteWord32 m 9 ++ msgByteWord32 m 11 ++
  msgByteWord32 m 10 ++ msgByteWord32 m 12 ++ msgByteWord32 m 13 ++
  msgByteWord32 m 14 ++ msgByteWord32 m 15

@[expose] def decSpillB2 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 17 ++ msgByteWord32 m 16 ++ msgByteWord32 m 18 ++
  msgByteWord32 m 19 ++ msgByteWord32 m 21 ++ msgByteWord32 m 20 ++
  msgByteWord32 m 22 ++ msgByteWord32 m 23 ++ msgByteWord32 m 25 ++
  msgByteWord32 m 24

@[expose] def decSpillB3 (m : List (BitVec 8)) : List (BitVec 8) :=
  msgByteWord32 m 29 ++ msgByteWord32 m 26 ++ msgByteWord32 m 27 ++
  msgByteWord32 m 31 ++ msgByteWord32 m 30 ++ msgByteWord32 m 28

@[expose] def decU8B0 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 0 0#8, m.getD 1 0#8, m.getD 2 0#8, m.getD 3 0#8,
   m.getD 4 0#8, m.getD 5 0#8, m.getD 6 0#8]

@[expose] def decU8B1 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 7 0#8, m.getD 8 0#8, m.getD 9 0#8, m.getD 10 0#8,
   m.getD 11 0#8, m.getD 12 0#8, m.getD 13 0#8, m.getD 14 0#8, m.getD 15 0#8]

@[expose] def decU8B2 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 16 0#8, m.getD 17 0#8, m.getD 18 0#8, m.getD 19 0#8,
   m.getD 20 0#8, m.getD 21 0#8, m.getD 22 0#8, m.getD 23 0#8, m.getD 24 0#8]

@[expose] def decU8B3 (m : List (BitVec 8)) : List (BitVec 8) :=
  [m.getD 25 0#8, m.getD 26 0#8, m.getD 27 0#8, m.getD 28 0#8,
   m.getD 29 0#8, m.getD 30 0#8, m.getD 31 0#8]

theorem dec_list32_getD_eq {m : List (BitVec 8)} (hm : m.length = 32) :
    decU8B0 m ++ decU8B1 m ++ decU8B2 m ++ decU8B3 m = m := by
  apply List.ext_getElem
  · simp [decU8B0, decU8B1, decU8B2, decU8B3, hm]
  · intro i h1 h2
    dsimp only [decU8B0, decU8B1, decU8B2, decU8B3, List.cons_append, List.nil_append]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i32
    all_goals first | omega | simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem decSpill_fold (spF : BitVec 64) (m : List (BitVec 8)) :
    (ptsTo spF .full (decSpillB0 m) ∗
     ptsTo (spF + 0x20#64) .full (decSpillB1 m) ∗
     ptsTo (spF + 0x40#64) .full (decSpillB2 m) ∗
     ptsTo (spF + 0x68#64) .full (decSpillB3 m)) =
    ptsTo spF .full (decMsgSpillBytes m) := by
  have s3 := ptsTo_merge_at (base := spF) (off := 0x40) (dq := .full)
    (bs1 := decSpillB2 m) (bs2 := decSpillB3 m)
    (by dsimp [decSpillB2, decSpillB3]; simp)
  have s2 := ptsTo_merge_at (base := spF) (off := 0x20) (dq := .full)
    (bs1 := decSpillB1 m) (bs2 := decSpillB2 m ++ decSpillB3 m)
    (by dsimp [decSpillB1, decSpillB2, decSpillB3]; simp)
  have s1 := ptsTo_merge_at (base := spF) (off := 0) (dq := .full)
    (bs1 := decSpillB0 m) (bs2 := decSpillB1 m ++ (decSpillB2 m ++ decSpillB3 m))
    (by dsimp [decSpillB0, decSpillB1, decSpillB2, decSpillB3]; simp)
  have l2 : (decSpillB2 m).length = 40 := by dsimp [decSpillB2]; simp
  have l1 : (decSpillB1 m).length = 32 := by dsimp [decSpillB1]; simp
  have l0 : (decSpillB0 m).length = 32 := by dsimp [decSpillB0]; simp
  rw [l2] at s3; rw [l1] at s2; rw [l0] at s1
  simp only [Nat.reduceAdd, BitVec.add_zero] at s3 s2 s1
  rw [s3, s2, s1]
  simp only [decSpillB0, decSpillB1, decSpillB2, decSpillB3,
    decMsgSpillBytes, decMsgSpillIdx,
    List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem decU8_fold (spF : BitVec 64) {m : List (BitVec 8)} (hm : m.length = 32) :
    (ptsTo (spF + 0xa00#64) .full (decU8B0 m) ∗
     ptsTo (spF + 0xa07#64) .full (decU8B1 m) ∗
     ptsTo (spF + 0xa10#64) .full (decU8B2 m) ∗
     ptsTo (spF + 0xa19#64) .full (decU8B3 m)) =
    ptsTo (spF + 0xa00#64) .full m := by
  have u3 := ptsTo_merge_at (base := spF) (off := 0xa10) (dq := .full)
    (bs1 := decU8B2 m) (bs2 := decU8B3 m) (by dsimp [decU8B2, decU8B3]; simp)
  have u2 := ptsTo_merge_at (base := spF) (off := 0xa07) (dq := .full)
    (bs1 := decU8B1 m) (bs2 := decU8B2 m ++ decU8B3 m) (by dsimp [decU8B1, decU8B2, decU8B3]; simp)
  have u1 := ptsTo_merge_at (base := spF) (off := 0xa00) (dq := .full)
    (bs1 := decU8B0 m) (bs2 := decU8B1 m ++ (decU8B2 m ++ decU8B3 m))
    (by dsimp [decU8B0, decU8B1, decU8B2, decU8B3]; simp)
  have l2 : (decU8B2 m).length = 9 := rfl
  have l1 : (decU8B1 m).length = 9 := rfl
  have l0 : (decU8B0 m).length = 7 := rfl
  rw [l2] at u3; rw [l1] at u2; rw [l0] at u1
  simp only [Nat.reduceAdd] at u3 u2 u1
  rw [u3, u2, u1, ← List.append_assoc, ← List.append_assoc, dec_list32_getD_eq hm]

/-! ## 2. Sub-Atoms & Straight-Line Segments `B0..B3` (`+0x3990 .. +0x3b40`) -/

@[expose] def segDecHashB0 : CodeAtom := subAtom 5220 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3990 0x008c)
@[expose] def segDecHashB1 : CodeAtom := subAtom 5221 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3a1c 0x005c)
@[expose] def segDecHashB2 : CodeAtom := subAtom 5222 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3a78 0x005c)
@[expose] def segDecHashB3 : CodeAtom := subAtom 5223 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3ad4 0x006c)

theorem segDecHashB0_len : segDecHashB0.bytes.length = 0x008c := rfl
theorem segDecHashB0_norel : segDecHashB0.relocs = [] := rfl
theorem segDecHashB0_al : Nat.max segDecHashB0.align 4 % 4 = 0 := rfl
theorem segDecHashB1_len : segDecHashB1.bytes.length = 0x005c := rfl
theorem segDecHashB1_norel : segDecHashB1.relocs = [] := rfl
theorem segDecHashB1_al : Nat.max segDecHashB1.align 4 % 4 = 0 := rfl
theorem segDecHashB2_len : segDecHashB2.bytes.length = 0x005c := rfl
theorem segDecHashB2_norel : segDecHashB2.relocs = [] := rfl
theorem segDecHashB2_al : Nat.max segDecHashB2.align 4 % 4 = 0 := rfl
theorem segDecHashB3_len : segDecHashB3.bytes.length = 0x006c := rfl
theorem segDecHashB3_norel : segDecHashB3.relocs = [] := rfl
theorem segDecHashB3_al : Nat.max segDecHashB3.align 4 % 4 = 0 := rfl

theorem subslice_decHashB0 (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashB0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3990#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3990) (len := 0x008c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_decHashB1 (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashB1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3a1c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3a1c) (len := 0x005c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_decHashB2 (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashB2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3a78#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3a78) (len := 0x005c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem subslice_decHashB3 (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashB3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3ad4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3ad4) (len := 0x006c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

theorem step_dec_hashB0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqSk : Dfrac} {m hPk : List (BitVec 8)}
    {rb : MachineRegs} {spF hPkPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m.length = 32) (hhPk : hPk.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x7770#64 → rb1.x1 = spF + 0x10c0#64 → rb1.x2 = spF + 0x38e0#64 →
      rb1.x9 = (m.getD 9 0#8).zeroExtend 64 →
      rb1.x10 = spF + 0x6720#64 →
      rb1.x11 = (m.getD 8 0#8).zeroExtend 64 →
      rb1.x12 = (m.getD 7 0#8).zeroExtend 64 →
      rb1.x19 = spF + 0x10c0#64 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = spF + 0x38e0#64 ∧
      rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = word128OfBytesLE hPk 0 →
      rb1.simd.v1 = word128OfBytesLE hPk 16 →
      Reaches onExit (pl.atomAddr segDecHashB0.id + 0x008c#64)
        (CodeAtomLoaded segDecHashB0 pl ∗ regsOwn rb1 ∗
          ptsTo hPkPtr dqSk hPk ∗
          ptsToUninit (spF + 0x850#64) 8 ∗
          ptsTo (spF + 0x6f50#64) .full m ∗
          ptsTo spF .full (decSpillB0 m) ∗
          ptsTo (spF + 0xa00#64) .full (decU8B0 m) ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashB0.id + 0#64)
      (CodeAtomLoaded segDecHashB0 pl ∗ regsOwn rb ∗
        ptsTo hPkPtr dqSk hPk ∗
        ptsTo (spF + 0x850#64) .full (leBytes64 hPkPtr) ∗
        ptsTo (spF + 0x6f50#64) .full m ∗
        uninitSlots spF 0 8 4 ∗
        uninitSlots spF 0xa00 1 7 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, Nat.reduceAdd, BitVec.add_zero, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashB0 segDecHashB0_len segDecHashB0_norel segDecHashB0_al to 0x008c
  apply bind_regs; intro rb1 hrb1
  refine reaches_demote_ptsTo (addr := rb.sp + 0x850#64) (bs := leBytes64 hPkPtr) (n := 8)
    (AtomSep.Pure.leBytes64_length hPkPtr) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hm_u32 :
      (ptsTo rb.sp .full (msgByteWord32 m 1 ++ msgByteWord32 m 0) ∗
       ptsTo (rb.sp + 0x08#64) .full (msgByteWord32 m 3 ++ msgByteWord32 m 2) ∗
       ptsTo (rb.sp + 0x10#64) .full (msgByteWord32 m 4 ++ msgByteWord32 m 5) ∗
       ptsTo (rb.sp + 0x18#64) .full (msgByteWord32 m 7 ++ msgByteWord32 m 6)) =
      ptsTo rb.sp .full (decSpillB0 m) := by
    dsimp only [decSpillB0]
    have m3 := ptsTo_merge_at (base := rb.sp) (off := 0x10) (dq := .full)
      (bs1 := msgByteWord32 m 4 ++ msgByteWord32 m 5)
      (bs2 := msgByteWord32 m 7 ++ msgByteWord32 m 6) (by simp)
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x08) (dq := .full)
      (bs1 := msgByteWord32 m 3 ++ msgByteWord32 m 2)
      (bs2 := (msgByteWord32 m 4 ++ msgByteWord32 m 5) ++
        (msgByteWord32 m 7 ++ msgByteWord32 m 6)) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0) (dq := .full)
      (bs1 := msgByteWord32 m 1 ++ msgByteWord32 m 0)
      (bs2 := (msgByteWord32 m 3 ++ msgByteWord32 m 2) ++
        ((msgByteWord32 m 4 ++ msgByteWord32 m 5) ++
         (msgByteWord32 m 7 ++ msgByteWord32 m 6))) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd, BitVec.add_zero] at m3 m2 m1
    rw [m3, m2, m1]
    simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0xa00#64) .full [m.getD 0 0#8] ∗
       ptsTo (rb.sp + 0xa01#64) .full [m.getD 1 0#8] ∗
       ptsTo (rb.sp + 0xa02#64) .full [m.getD 2 0#8] ∗
       ptsTo (rb.sp + 0xa03#64) .full [m.getD 3 0#8] ∗
       ptsTo (rb.sp + 0xa04#64) .full [m.getD 4 0#8] ∗
       ptsTo (rb.sp + 0xa05#64) .full [m.getD 5 0#8] ∗
       ptsTo (rb.sp + 0xa06#64) .full [m.getD 6 0#8]) =
      ptsTo (rb.sp + 0xa00#64) .full (decU8B0 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0xa05) (off2 := 0xa06),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa04) (off2 := 0xa05),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa03) (off2 := 0xa04),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa02) (off2 := 0xa03),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa01) (off2 := 0xa02),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa00) (off2 := 0xa01)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  simp +zetaDelta only [readSlice1_elem0, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

theorem step_dec_hashB1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : List (BitVec 8)} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx10 : rb.x10 = spF + 0x6720#64)
    (hx9 : rb.x9 = (m.getD 9 0#8).zeroExtend 64)
    (hx11 : rb.x11 = (m.getD 8 0#8).zeroExtend 64)
    (hx12 : rb.x12 = (m.getD 7 0#8).zeroExtend 64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = rb.x0 → rb1.x1 = rb.x1 → rb1.x2 = rb.x2 →
      rb1.x8 = (m.getD 16 0#8).zeroExtend 64 →
      rb1.x9 = (m.getD 19 0#8).zeroExtend 64 →
      rb1.x10 = spF + 0x6720#64 →
      rb1.x11 = (m.getD 18 0#8).zeroExtend 64 →
      rb1.x12 = (m.getD 17 0#8).zeroExtend 64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = rb.simd.v0 → rb1.simd.v1 = rb.simd.v1 →
      Reaches onExit (pl.atomAddr segDecHashB1.id + 0x005c#64)
        (CodeAtomLoaded segDecHashB1 pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x6f50#64) .full m ∗
          ptsTo (spF + 0x20#64) .full (decSpillB1 m) ∗
          ptsTo (spF + 0xa07#64) .full (decU8B1 m) ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashB1.id + 0#64)
      (CodeAtomLoaded segDecHashB1 pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x6f50#64) .full m ∗
        uninitSlots spF 0x20 8 4 ∗
        uninitSlots spF 0xa07 1 9 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashB1 segDecHashB1_len segDecHashB1_norel segDecHashB1_al to 0x005c
  apply bind_regs; intro rb1 hrb1
  have hm_u32 :
      (ptsTo (rb.sp + 0x20#64) .full (msgByteWord32 m 8 ++ msgByteWord32 m 9) ∗
       ptsTo (rb.sp + 0x28#64) .full (msgByteWord32 m 11 ++ msgByteWord32 m 10) ∗
       ptsTo (rb.sp + 0x30#64) .full (msgByteWord32 m 12 ++ msgByteWord32 m 13) ∗
       ptsTo (rb.sp + 0x38#64) .full (msgByteWord32 m 14 ++ msgByteWord32 m 15)) =
      ptsTo (rb.sp + 0x20#64) .full (decSpillB1 m) := by
    dsimp only [decSpillB1]
    have m3 := ptsTo_merge_at (base := rb.sp) (off := 0x30) (dq := .full)
      (bs1 := msgByteWord32 m 12 ++ msgByteWord32 m 13)
      (bs2 := msgByteWord32 m 14 ++ msgByteWord32 m 15) (by simp)
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x28) (dq := .full)
      (bs1 := msgByteWord32 m 11 ++ msgByteWord32 m 10)
      (bs2 := (msgByteWord32 m 12 ++ msgByteWord32 m 13) ++
        (msgByteWord32 m 14 ++ msgByteWord32 m 15)) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0x20) (dq := .full)
      (bs1 := msgByteWord32 m 8 ++ msgByteWord32 m 9)
      (bs2 := (msgByteWord32 m 11 ++ msgByteWord32 m 10) ++
        ((msgByteWord32 m 12 ++ msgByteWord32 m 13) ++
         (msgByteWord32 m 14 ++ msgByteWord32 m 15))) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd] at m3 m2 m1
    rw [m3, m2, m1]
    simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0xa07#64) .full [m.getD 7 0#8] ∗
       ptsTo (rb.sp + 0xa08#64) .full [m.getD 8 0#8] ∗
       ptsTo (rb.sp + 0xa09#64) .full [m.getD 9 0#8] ∗
       ptsTo (rb.sp + 0xa0a#64) .full [m.getD 10 0#8] ∗
       ptsTo (rb.sp + 0xa0b#64) .full [m.getD 11 0#8] ∗
       ptsTo (rb.sp + 0xa0c#64) .full [m.getD 12 0#8] ∗
       ptsTo (rb.sp + 0xa0d#64) .full [m.getD 13 0#8] ∗
       ptsTo (rb.sp + 0xa0e#64) .full [m.getD 14 0#8] ∗
       ptsTo (rb.sp + 0xa0f#64) .full [m.getD 15 0#8]) =
      ptsTo (rb.sp + 0xa07#64) .full (decU8B1 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0xa0e) (off2 := 0xa0f),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa0d) (off2 := 0xa0e),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa0c) (off2 := 0xa0d),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa0b) (off2 := 0xa0c),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa0a) (off2 := 0xa0b),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa09) (off2 := 0xa0a),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa08) (off2 := 0xa09),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa07) (off2 := 0xa08)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact hx10)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  simp +zetaDelta only [hx9, hx11, hx12,
    readSlice1_elem0, zext64_trunc32_eq, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

theorem step_dec_hashB2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : List (BitVec 8)} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hm : m.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx10 : rb.x10 = spF + 0x6720#64)
    (hx8 : rb.x8 = (m.getD 16 0#8).zeroExtend 64)
    (hx9 : rb.x9 = (m.getD 19 0#8).zeroExtend 64)
    (hx11 : rb.x11 = (m.getD 18 0#8).zeroExtend 64)
    (hx12 : rb.x12 = (m.getD 17 0#8).zeroExtend 64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = rb.x0 → rb1.x1 = rb.x1 → rb1.x2 = rb.x2 →
      rb1.x8 = (m.getD 28 0#8).zeroExtend 64 →
      rb1.x9 = (m.getD 27 0#8).zeroExtend 64 →
      rb1.x10 = spF + 0x6720#64 →
      rb1.x11 = (m.getD 26 0#8).zeroExtend 64 →
      rb1.x12 = (m.getD 25 0#8).zeroExtend 64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = rb.simd.v0 → rb1.simd.v1 = rb.simd.v1 →
      Reaches onExit (pl.atomAddr segDecHashB2.id + 0x005c#64)
        (CodeAtomLoaded segDecHashB2 pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x6f50#64) .full m ∗
          ptsTo (spF + 0x40#64) .full (decSpillB2 m) ∗
          ptsTo (spF + 0xa10#64) .full (decU8B2 m) ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashB2.id + 0#64)
      (CodeAtomLoaded segDecHashB2 pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x6f50#64) .full m ∗
        uninitSlots spF 0x40 8 5 ∗
        uninitSlots spF 0xa10 1 9 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashB2 segDecHashB2_len segDecHashB2_norel segDecHashB2_al to 0x005c
  apply bind_regs; intro rb1 hrb1
  have hm_u32 :
      (ptsTo (rb.sp + 0x40#64) .full (msgByteWord32 m 17 ++ msgByteWord32 m 16) ∗
       ptsTo (rb.sp + 0x48#64) .full (msgByteWord32 m 18 ++ msgByteWord32 m 19) ∗
       ptsTo (rb.sp + 0x50#64) .full (msgByteWord32 m 21 ++ msgByteWord32 m 20) ∗
       ptsTo (rb.sp + 0x58#64) .full (msgByteWord32 m 22 ++ msgByteWord32 m 23) ∗
       ptsTo (rb.sp + 0x60#64) .full (msgByteWord32 m 25 ++ msgByteWord32 m 24)) =
      ptsTo (rb.sp + 0x40#64) .full (decSpillB2 m) := by
    dsimp only [decSpillB2]
    have m4 := ptsTo_merge_at (base := rb.sp) (off := 0x58) (dq := .full)
      (bs1 := msgByteWord32 m 22 ++ msgByteWord32 m 23)
      (bs2 := msgByteWord32 m 25 ++ msgByteWord32 m 24) (by simp)
    have m3 := ptsTo_merge_at (base := rb.sp) (off := 0x50) (dq := .full)
      (bs1 := msgByteWord32 m 21 ++ msgByteWord32 m 20)
      (bs2 := (msgByteWord32 m 22 ++ msgByteWord32 m 23) ++
        (msgByteWord32 m 25 ++ msgByteWord32 m 24)) (by simp)
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x48) (dq := .full)
      (bs1 := msgByteWord32 m 18 ++ msgByteWord32 m 19)
      (bs2 := (msgByteWord32 m 21 ++ msgByteWord32 m 20) ++
        ((msgByteWord32 m 22 ++ msgByteWord32 m 23) ++
         (msgByteWord32 m 25 ++ msgByteWord32 m 24))) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0x40) (dq := .full)
      (bs1 := msgByteWord32 m 17 ++ msgByteWord32 m 16)
      (bs2 := (msgByteWord32 m 18 ++ msgByteWord32 m 19) ++
        ((msgByteWord32 m 21 ++ msgByteWord32 m 20) ++
         ((msgByteWord32 m 22 ++ msgByteWord32 m 23) ++
          (msgByteWord32 m 25 ++ msgByteWord32 m 24)))) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd] at m4 m3 m2 m1
    rw [m4, m3, m2, m1]
    simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0xa10#64) .full [m.getD 16 0#8] ∗
       ptsTo (rb.sp + 0xa11#64) .full [m.getD 17 0#8] ∗
       ptsTo (rb.sp + 0xa12#64) .full [m.getD 18 0#8] ∗
       ptsTo (rb.sp + 0xa13#64) .full [m.getD 19 0#8] ∗
       ptsTo (rb.sp + 0xa14#64) .full [m.getD 20 0#8] ∗
       ptsTo (rb.sp + 0xa15#64) .full [m.getD 21 0#8] ∗
       ptsTo (rb.sp + 0xa16#64) .full [m.getD 22 0#8] ∗
       ptsTo (rb.sp + 0xa17#64) .full [m.getD 23 0#8] ∗
       ptsTo (rb.sp + 0xa18#64) .full [m.getD 24 0#8]) =
      ptsTo (rb.sp + 0xa10#64) .full (decU8B2 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0xa17) (off2 := 0xa18),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa16) (off2 := 0xa17),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa15) (off2 := 0xa16),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa14) (off2 := 0xa15),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa13) (off2 := 0xa14),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa12) (off2 := 0xa13),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa11) (off2 := 0xa12),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa10) (off2 := 0xa11)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact hx10)
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; simp only [readSlice1_elem0, List.getD_eq_getElem?_getD])
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  simp +zetaDelta only [hx8, hx9, hx11, hx12,
    readSlice1_elem0, zext64_trunc32_eq, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

theorem step_dec_hashB3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m hPk : List (BitVec 8)}
    {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m.length = 32) (hhPk : hPk.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx10 : rb.x10 = spF + 0x6720#64)
    (hx8 : rb.x8 = (m.getD 28 0#8).zeroExtend 64)
    (hx9 : rb.x9 = (m.getD 27 0#8).zeroExtend 64)
    (hx11 : rb.x11 = (m.getD 26 0#8).zeroExtend 64)
    (hx12 : rb.x12 = (m.getD 25 0#8).zeroExtend 64)
    (hv0 : rb.simd.v0 = word128OfBytesLE hPk 0)
    (hv1 : rb.simd.v1 = word128OfBytesLE hPk 16)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = rb.x0 → rb1.x1 = rb.x1 → rb1.x2 = rb.x2 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr segDecHashB3.id + 0x006c#64)
        (CodeAtomLoaded segDecHashB3 pl ∗ regsOwn rb1 ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo (spF + 0x68#64) .full (decSpillB3 m) ∗
          ptsTo (spF + 0xa19#64) .full (decU8B3 m) ∗
          ptsTo (spF + 0xa20#64) .full hPk ∗
          ptsTo (spF + 0x7770#64) .full (keccakSlicePairBytes (spF + 0xa00#64) 64 (spF + 0xa00#64) 64) ∗
          ptsToUninit (spF + 0x10c0#64) 64 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashB3.id + 0#64)
      (CodeAtomLoaded segDecHashB3 pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x6f50#64) .full m ∗
        ptsToUninit (spF + 0x68#64) 24 ∗
        uninitSlots spF 0xa19 1 7 ∗
        uninitSlots spF 0xa20 16 2 ∗
        uninitSlots spF 0x7770 8 4 ∗
        uninitSlots spF 0x10c0 16 4 ∗ R) post := by
  subst hsp
  have hsplit24 :
      ptsToUninit (rb.sp + 0x68#64) 24 =
        (ptsToUninit (rb.sp + 0x68#64) 4 ∗ ptsToUninit (rb.sp + 0x6c#64) 8 ∗
         ptsToUninit (rb.sp + 0x74#64) 8 ∗ ptsToUninit (rb.sp + 0x7c#64) 4) := by
    rw [uninit_split_at rb.sp 0x68 4 20, uninit_split_at rb.sp 0x6c 8 12,
        uninit_split_at rb.sp 0x74 8 4]
  sep_rw [hsplit24]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashB3 segDecHashB3_len segDecHashB3_norel segDecHashB3_al to 0x006c
  apply bind_regs; intro rb1 hrb1
  demote_ptsTo (rb.sp + 0x6f50#64) 32 hm
  demote_ptsTo (rb.sp + 0x10c0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x10d0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x10e0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x10f0#64) 16 (by simp)
  have hm10c0 :
      (ptsToUninit (rb.sp + 0x10c0#64) 16 ∗ ptsToUninit (rb.sp + 0x10d0#64) 16 ∗
       ptsToUninit (rb.sp + 0x10e0#64) 16 ∗ ptsToUninit (rb.sp + 0x10f0#64) 16) =
      ptsToUninit (rb.sp + 0x10c0#64) 64 := by
    rw [uninit_split_at rb.sp 0x10c0 16 48, uninit_split_at rb.sp 0x10d0 16 32,
        uninit_split_at rb.sp 0x10e0 16 16]
  have hdesc := keccak_desc_merge rb.sp 0x7770 (rb.sp + 0xa00#64) 64 (rb.sp + 0xa00#64) 64
  simp only [Nat.reduceAdd] at hdesc
  have hm_hPk :
      (ptsTo (rb.sp + 0xa20#64) .full (leBytes128 (word128OfBytesLE hPk 0)) ∗
       ptsTo (rb.sp + 0xa30#64) .full (leBytes128 (word128OfBytesLE hPk 16))) =
      ptsTo (rb.sp + 0xa20#64) .full hPk := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0xa20) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE hPk 0))
      (bs2 := leBytes128 (word128OfBytesLE hPk 16)) (by simp)
    have hp := leBytes128_pair_32 hhPk
    rw [AtomSep.readSlice_zero_full hhPk] at hp
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, hp] at h
    exact h
  have hm_u32 :
      (ptsTo (rb.sp + 0x68#64) .full (msgByteWord32 m 29) ∗
       ptsTo (rb.sp + 0x6c#64) .full (msgByteWord32 m 26 ++ msgByteWord32 m 27) ∗
       ptsTo (rb.sp + 0x74#64) .full (msgByteWord32 m 31 ++ msgByteWord32 m 30) ∗
       ptsTo (rb.sp + 0x7c#64) .full (msgByteWord32 m 28)) =
      ptsTo (rb.sp + 0x68#64) .full (decSpillB3 m) := by
    dsimp only [decSpillB3]
    have m3 := ptsTo_merge_at (base := rb.sp) (off := 0x74) (dq := .full)
      (bs1 := msgByteWord32 m 31 ++ msgByteWord32 m 30)
      (bs2 := msgByteWord32 m 28) (by simp)
    have m2 := ptsTo_merge_at (base := rb.sp) (off := 0x6c) (dq := .full)
      (bs1 := msgByteWord32 m 26 ++ msgByteWord32 m 27)
      (bs2 := (msgByteWord32 m 31 ++ msgByteWord32 m 30) ++ msgByteWord32 m 28) (by simp)
    have m1 := ptsTo_merge_at (base := rb.sp) (off := 0x68) (dq := .full)
      (bs1 := msgByteWord32 m 29)
      (bs2 := (msgByteWord32 m 26 ++ msgByteWord32 m 27) ++
        ((msgByteWord32 m 31 ++ msgByteWord32 m 30) ++ msgByteWord32 m 28)) (by simp)
    simp only [List.length_append, msgByteWord32_length, Nat.reduceAdd] at m3 m2 m1
    rw [m3, m2, m1]
    simp only [List.append_assoc]
  have hm_u8 :
      (ptsTo (rb.sp + 0xa19#64) .full [m.getD 25 0#8] ∗
       ptsTo (rb.sp + 0xa1a#64) .full [m.getD 26 0#8] ∗
       ptsTo (rb.sp + 0xa1b#64) .full [m.getD 27 0#8] ∗
       ptsTo (rb.sp + 0xa1c#64) .full [m.getD 28 0#8] ∗
       ptsTo (rb.sp + 0xa1d#64) .full [m.getD 29 0#8] ∗
       ptsTo (rb.sp + 0xa1e#64) .full [m.getD 30 0#8] ∗
       ptsTo (rb.sp + 0xa1f#64) .full [m.getD 31 0#8]) =
      ptsTo (rb.sp + 0xa19#64) .full (decU8B3 m) := by
    rw [ptsTo_byte_merge (base := rb.sp) (off := 0xa1e) (off2 := 0xa1f),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa1d) (off2 := 0xa1e),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa1c) (off2 := 0xa1d),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa1b) (off2 := 0xa1c),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa1a) (off2 := 0xa1b),
        ptsTo_byte_merge (base := rb.sp) (off := 0xa19) (off2 := 0xa1a)]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  simp +zetaDelta only [hx8, hx9, hx11, hx12, hv0, hv1,
    readSlice1_elem0, zext64_trunc32_eq, zext64_trunc8_eq,
    List.getD_eq_getElem?_getD, msgByteWord32] at hm_u32 hm_u8 ⊢
  sep_rw [hm10c0]; sep_rw [hdesc]; sep_rw [hm_hPk]; sep_rw [hm_u32]; sep_rw [hm_u8]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1a
