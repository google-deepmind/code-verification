/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# `kyber_generate_keypair` Prologue & `SHA3-512(d)` (`KyberKeyGenSamplePrologue`)

Leaf verification module for `+0x0044 .. +0x0238 → +0x025c` of `kyberKeyGenNeonAtom` (header
setup `kgHeaderSep`, `tHat` zero-init, Round-3 `SHA3-512(d)` yielding `(rho, sigma)` with swapped
`rho.drop 16` / `rho.take 16` at `[sp..sp+0x20)`, `SampleNTT` constant spills `[sp+0x40..0x110)`,
and `SampleNTT` row-loop body entry at `+0x025c`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSamplePrologue

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow AbiCallOk
  ptsTo ptsToUninit ptsTo_append regsOwn
)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  cst16_off2910Atom cst16_off2920Atom cst16_off2930Atom cst16_off2940Atom cst16_off2950Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_72_06Atom keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes
  keccak2_72_06SingleSpec keccak2_72_06SingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx KyberKeyGenSampleRoCtx
  kgHeaderSep ctx_kyberKeyGenNeon ctx_memset ctx_memcpy ctx_keccak ctx_keccakRc ctx_sampleRo
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  KgSamplePrologueSpec KgColRegs kgRowConsts kgScratchUninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots ptsToUninit_eq_uninitSlots dup2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs with_subAtom step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at ptsTo_merge_at keccak_desc_merge
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (bv64_aligned16_orr_11)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  step_sample_memset_uninit step_sample_memcpy_uninit
  ptsTo_split32_16_16 word128OfBytesLE_take16 word128OfBytesLE_drop16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  mapSimdLanes_getSimdLane64_0 mapSimdLanes_getSimdLane64_1
)

/-! ## 1. Sub-Atom Slices & `.rodata` Constants (`+0x0044 .. +0x0238 → +0x025c`) -/

private theorem kyberKeyGenNeonAtom_bytes_len :
    kyberKeyGenNeonAtom.bytes.length = 29396 := by decide +kernel

private theorem cst16_off2910_word128 :
    word128OfBytesLE cst16_off2910Atom.bytes 0 = 0xffffffffffffffffffffffffff0000ff#128 := by
  decide +kernel

private theorem cst16_off2920_word128 :
    word128OfBytesLE cst16_off2920Atom.bytes 0 = 0x000000000000000000000000001f0100#128 := by
  decide +kernel

private theorem cst16_off2930_word128 :
    word128OfBytesLE cst16_off2930Atom.bytes 0 = 0x000000000000000000000000001f0200#128 := by
  decide +kernel

private theorem cst16_off2940_word128 :
    word128OfBytesLE cst16_off2940Atom.bytes 0 = 0x000000000000000000000000001f0300#128 := by
  decide +kernel

private theorem cst16_off2950_word128 :
    word128OfBytesLE cst16_off2950Atom.bytes 0 = 0x00000000000000040000000000000000#128 := by
  decide +kernel

private def segKgProl1 : CodeAtom :=
  subAtom 6001 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0044 0x00c8)

private def segKgProl2 : CodeAtom :=
  subAtom 6002 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0110 0x0014)

private def segKgProl3 : CodeAtom :=
  subAtom 6003 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0128 0x0030)

private def segKgProl4 : CodeAtom :=
  subAtom 6004 (slice_atom_bytes% kyberKeyGenNeonAtom 0x015c 0x0044)

private def segKgProl5 : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 6005 }
    align := 4
    bytes := slice_atom_bytes% kyberKeyGenNeonAtom 0x01a4 0x0098
    relocs := [
      { offset := 0x20, kind := .adrpHi21, target := .atom cst16_off2910Atom.id 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .atom keccakRcAtom.id 0, addend := 0 },
      { offset := 0x30, kind := .addLo12, target := .atom keccakRcAtom.id 0, addend := 0 },
      { offset := 0x44, kind := .adrpHi21, target := .atom cst16_off2920Atom.id 0, addend := 0 },
      { offset := 0x60, kind := .ldst128Lo12, target := .atom cst16_off2910Atom.id 0, addend := 0 },
      { offset := 0x64, kind := .adrpHi21, target := .atom cst16_off2930Atom.id 0, addend := 0 },
      { offset := 0x6c, kind := .ldst128Lo12, target := .atom cst16_off2920Atom.id 0, addend := 0 },
      { offset := 0x70, kind := .adrpHi21, target := .atom cst16_off2950Atom.id 0, addend := 0 },
      { offset := 0x78, kind := .ldst128Lo12, target := .atom cst16_off2930Atom.id 0, addend := 0 },
      { offset := 0x7c, kind := .adrpHi21, target := .atom cst16_off2940Atom.id 0, addend := 0 },
      { offset := 0x84, kind := .ldst128Lo12, target := .atom cst16_off2940Atom.id 0, addend := 0 },
      { offset := 0x8c, kind := .ldst128Lo12, target := .atom cst16_off2950Atom.id 0, addend := 0 }
    ] }

private theorem subslice_kg_prol1 (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgProl1 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0044) (len := 0x00c8)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_kg_prol2 (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgProl2 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0110#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0110) (len := 0x0014)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_kg_prol3 (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgProl3 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0128#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0128) (len := 0x0030)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_kg_prol4 (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgProl4 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x015c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x015c) (len := 0x0044)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem segKgProl5_ok :
    checkSubCodeAtom kyberKeyGenNeonAtom segKgProl5 0x01a4 = true := by decide +kernel

private theorem rodata_kg_prol5_sub (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberKeyGenNeonAtom.id segKgProl5.id 0x01a4
    KyberKeyGenLoadedCtx pl ⊢
      (RODataAtomLoaded keccakRcAtom plSub ∗
       RODataAtomLoaded cst16_off2910Atom plSub ∗
       RODataAtomLoaded cst16_off2920Atom plSub ∗
       RODataAtomLoaded cst16_off2930Atom plSub ∗
       RODataAtomLoaded cst16_off2940Atom plSub ∗
       RODataAtomLoaded cst16_off2950Atom plSub) := by
  intro plSub
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := keccakRcAtom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2910Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2920Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2930Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2940Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2950Atom)]
  have hrc := Carbon.extract_pers (ctx_keccakRc pl)
  have hro := ctx_sampleRo pl
  refine Entails.trans hrc (Carbon.sepConj_mono_right _ ?_)
  unfold KyberKeyGenSampleRoCtx at hro
  exact hro

/-! ## 2. Arithmetic & Byte-Range Helpers -/

private theorem sp_off_va_bound {sp : BitVec 64} (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (off len : Nat) (hlen : off + len ≤ 0x6400 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hoff_lt : off < 2 ^ 64 := by omega
  have hbv : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt]
  by_cases hlen0 : len = 0
  · rw [hlen0, Nat.add_zero]; exact Nat.le_of_lt (sp + BitVec.ofNat 64 off).isLt
  · rw [BitVec.toNat_add_of_lt (by rw [hbv]; omega), hbv]; omega

private theorem leBytes128_zero :
    leBytes128 0#128 = List.replicate 16 (0#8 : BitVec 8) := by decide +kernel

private def zeroSlots16 (base : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 0#128) ∗
      zeroSlots16 base (startOff + 16) n

private theorem zeroSlots16_eq_replicate (base : BitVec 64) (startOff n : Nat)
    (hbnd : startOff + 16 * n ≤ 2 ^ 64) :
    zeroSlots16 base startOff n =
      ptsTo (base + BitVec.ofNat 64 startOff) .full (List.replicate (16 * n) 0#8) := by
  induction n generalizing startOff with
  | zero => simp [zeroSlots16]
  | succ m ih =>
    dsimp only [zeroSlots16]
    rw [ih (startOff + 16) (by omega), leBytes128_zero]
    have h := ptsTo_merge_at (base := base) (off := startOff) (dq := .full)
      (bs1 := List.replicate 16 (0#8 : BitVec 8))
      (bs2 := List.replicate (16 * m) (0#8 : BitVec 8)) (by simp only [List.length_replicate]; omega)
    simp only [List.length_replicate, List.replicate_append_replicate,
      show 16 + 16 * m = 16 * (m + 1) by omega] at h
    exact h

private theorem leBytes128_word128OfBytesLE_take16 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]

private theorem leBytes128_word128OfBytesLE_drop16 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      List.take_of_length_le (by simp [h])]

private theorem ptsTo_split64_4x16 (base : BitVec 64) (off : Nat) {g : List (BitVec 8)}
    (hg : g.length = 64) :
    let rho := g.take 32
    let sigma := (g.drop 32).take 32
    ptsTo (base + BitVec.ofNat 64 off) .full g =
      (ptsTo (base + BitVec.ofNat 64 off) .full (rho.take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (rho.drop 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (sigma.take 16) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (sigma.drop 16)) := by
  intro rho sigma
  have hrho : rho.length = 32 := by simp [rho, hg]
  have hsig : sigma.length = 32 := by simp [sigma, hg]
  have hsig_eq : sigma = g.drop 32 := List.take_of_length_le (by simp [hg])
  have hg_split : g = rho ++ sigma := by
    rw [hsig_eq]; exact (List.take_append_drop 32 g).symm
  have hr_split : rho = rho.take 16 ++ rho.drop 16 := (List.take_append_drop 16 rho).symm
  have hs_split : sigma = sigma.take 16 ++ sigma.drop 16 := (List.take_append_drop 16 sigma).symm
  have h1 := ptsTo_merge_at (base := base) (off := off) (dq := .full)
    (bs1 := rho) (bs2 := sigma) (by omega)
  have h2 := ptsTo_merge_at (base := base) (off := off) (dq := .full)
    (bs1 := rho.take 16) (bs2 := rho.drop 16) (by simp [hrho])
  have h3 := ptsTo_merge_at (base := base) (off := off + 32) (dq := .full)
    (bs1 := sigma.take 16) (bs2 := sigma.drop 16) (by simp [hsig])
  simp only [hrho, List.length_take, Nat.min_eq_left (by omega : 16 ≤ 32), hsig,
    show off + 32 + 16 = off + 48 by omega] at h1 h2 h3
  conv_lhs => rw [hg_split, ← h1, hr_split, ← h2, hs_split, ← h3, Carbon.sepConj_assoc]

private theorem ptsTo_replicate_split (base : BitVec 64) (off m n : Nat)
    (hbnd : m + n ≤ 2 ^ 64 := by decide) :
    ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate (m + n) (0#8 : BitVec 8)) =
      (ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate m 0#8) ∗
       ptsTo (base + BitVec.ofNat 64 (off + m)) .full (List.replicate n 0#8)) := by
  rw [← List.replicate_append_replicate]
  have h := (ptsTo_merge_at (base := base) (off := off) (dq := .full)
    (bs1 := List.replicate m (0#8 : BitVec 8))
    (bs2 := List.replicate n (0#8 : BitVec 8)) (by simp only [List.length_replicate]; exact hbnd)).symm
  simpa only [List.length_replicate] using h

private theorem kgCtx_keccak2_72_06_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KyberKeyGenLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (ctx_keccak pl) (hk.keccak2_72_06_single_ok onExit dqDesc dq p msg)

/-! ## 3. Straight-Line Segment Proofs (`segKgProl1 .. segKgProl5`) -/

private theorem step_prol1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp outPtr seedPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx0 : rb.x0 = outPtr) (hx1 : rb.x1 = seedPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 →
      rb1.x0 = sp + 0x29d0#64 → rb1.x1 = 0#64 → rb1.x2 = 0x600#64 →
      rb1.x19 = seedPtr → rb1.x20 = sp + 0x29d0#64 → rb1.x22 = sp + 0x5250#64 →
      rb1.x24 = sp + 0x61d0#64 → rb1.x25 = sp + 0x5bd0#64 → rb1.x27 = sp + 0x5cd8#64 →
      Reaches onExit (pl.atomAddr segKgProl1.id + 0x00c8#64)
        (CodeAtomLoaded segKgProl1 pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
          ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
          ptsTo (sp + 0x2fd0#64) .full (List.replicate 0x200 0#8) ∗ R) post) :
    Reaches onExit (pl.atomAddr segKgProl1.id + 0#64)
      (CodeAtomLoaded segKgProl1 pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x0030#64) 8 ∗
        ptsToUninit (sp + 0x0098#64) 8 ∗
        ptsToUninit (sp + 0x2fd0#64) 0x200 ∗ R) post := by
  subst hsp hx0 hx1
  have h2fd0 := ptsToUninit_eq_uninitSlots rb.sp 0x2fd0 16 32 (by decide)
  change ptsToUninit (rb.sp + 0x2fd0#64) 0x200 = _ at h2fd0
  sep_rw [h2fd0]
  simp only [uninitSlots, Nat.reduceAdd, Carbon.sepConj_emp]
  mlkem_chunk_steps (maxChunks := 4) to 0xc8
  apply bind_regs; intro rb1 hrb1
  have hz32 := zeroSlots16_eq_replicate rb.sp 0x2fd0 32 (by decide)
  change zeroSlots16 rb.sp 0x2fd0 32 =
    ptsTo (rb.sp + 0x2fd0#64) .full (List.replicate 0x200 0#8) at hz32
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  rw [← hz32]
  dsimp only [zeroSlots16, Nat.reduceAdd]
  simp only [Carbon.sepConj_emp]
  sep_frame

private theorem step_prol2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 →
      rb1.x0 = sp + 0x21d0#64 → rb1.x1 = sp + 0x29d0#64 → rb1.x2 = 0x800#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = rb.x22 ∧
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segKgProl2.id + 0x0014#64)
        (CodeAtomLoaded segKgProl2 pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr segKgProl2.id + 0#64)
      (CodeAtomLoaded segKgProl2 pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  mlkem_chunk_steps (maxChunks := 2) to 0x14
  apply bind_regs; intro rb1 hrb1
  exact hcont rb1
    (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem step_prol3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx20 : rb.x20 = sp + 0x29d0#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 →
      rb1.x0 = sp + 0x29d0#64 → rb1.x1 = 0#64 → rb1.x2 = 0x2800#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = rb.x22 ∧
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segKgProl3.id + 0x0030#64)
        (CodeAtomLoaded segKgProl3 pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
          ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
          ptsTo (sp + 0x51d0#64) .full (List.replicate 32 0#8) ∗ R) post) :
    Reaches onExit (pl.atomAddr segKgProl3.id + 0#64)
      (CodeAtomLoaded segKgProl3 pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x0020#64) 8 ∗
        ptsToUninit (sp + 0x0038#64) 8 ∗
        ptsToUninit (sp + 0x51d0#64) 32 ∗ R) post := by
  subst hsp
  have h51d0 : ptsToUninit (rb.sp + 0x51d0#64) 32 =
      (ptsToUninit (rb.sp + 0x51d0#64) 16 ∗ ptsToUninit (rb.sp + 0x51e0#64) 16) :=
    uninit_split_at rb.sp 0x51d0 16 16
  sep_rw [h51d0]
  mlkem_chunk_steps (maxChunks := 2) to 0x30
  apply bind_regs; intro rb1 hrb1
  have hadd_49d0 : (rb.sp + 0x29d0#64) + 0x2000#64 = rb.sp + 0x49d0#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hm51d0 :
      (ptsTo (rb.sp + 0x51d0#64) .full (leBytes128 0#128) ∗
       ptsTo (rb.sp + 0x51e0#64) .full (leBytes128 0#128)) =
      ptsTo (rb.sp + 0x51d0#64) .full (List.replicate 32 0#8) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x51d0) (dq := .full)
      (bs1 := leBytes128 0#128) (bs2 := leBytes128 0#128) (by simp)
    simp only [Carbon.Pure.leBytes128_length, Nat.reduceAdd] at h
    rw [h, show leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 by decide]
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  simp only [hx20, hadd_49d0]
  sep_rw [hm51d0]; sep_frame

private theorem step_prol4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp seedPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx19 : rb.x19 = seedPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 →
      rb1.x0 = sp + 0x5bd0#64 → rb1.x1 = sp + 0x5250#64 → rb1.x2 = sp + 0x0950#64 →
      rb1.x19 = sp + 0x0950#64 →
      rb1.x22 = rb.x22 ∧ rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segKgProl4.id + 0x0044#64)
        (CodeAtomLoaded segKgProl4 pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
          ptsToUninit (sp + 0x5250#64) 64 ∗
          ptsTo (sp + 0x5bd0#64) .full (keccakSlicePairBytes seedPtr 32 seedPtr 32) ∗ R) post) :
    Reaches onExit (pl.atomAddr segKgProl4.id + 0#64)
      (CodeAtomLoaded segKgProl4 pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x0028#64) 8 ∗
        ptsToUninit (sp + 0x5250#64) 64 ∗
        ptsToUninit (sp + 0x5bd0#64) 32 ∗ R) post := by
  subst hsp hx19
  have h5250 := ptsToUninit_eq_uninitSlots rb.sp 0x5250 16 4 (by decide)
  have h5bd0 := ptsToUninit_eq_uninitSlots rb.sp 0x5bd0 8 4 (by decide)
  change ptsToUninit (rb.sp + 0x5250#64) 64 = _ at h5250
  change ptsToUninit (rb.sp + 0x5bd0#64) 32 = _ at h5bd0
  sep_rw [h5250]; sep_rw [h5bd0]
  simp only [uninitSlots, Nat.reduceAdd, Carbon.sepConj_emp]
  mlkem_chunk_steps (maxChunks := 2) to 0x44
  apply bind_regs; intro rb1 hrb1
  demote_ptsTo (rb.sp + 0x5250#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x5260#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x5270#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x5280#64) 16 (by simp)
  have hm5250 :
      (ptsToUninit (rb.sp + 0x5250#64) 16 ∗ ptsToUninit (rb.sp + 0x5260#64) 16 ∗
       ptsToUninit (rb.sp + 0x5270#64) 16 ∗ ptsToUninit (rb.sp + 0x5280#64) 16) =
      ptsToUninit (rb.sp + 0x5250#64) 64 := by
    rw [uninit_split_at rb.sp 0x5250 16 48, uninit_split_at rb.sp 0x5260 16 32,
        uninit_split_at rb.sp 0x5270 16 16]
  have hdesc := keccak_desc_merge rb.sp 0x5bd0 rb.x19 32 rb.x19 32
  simp only [Nat.reduceAdd] at hdesc
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))
  sep_rw [hm5250]; sep_rw [hdesc]; sep_frame

set_option maxHeartbeats 400000 in
private theorem step_prol5 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {g : List (BitVec 8)} {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hg : g.length = 64)
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx22 : rb.x22 = sp + 0x5250#64) (hx25 : rb.x25 = sp + 0x5bd0#64)
    (hcont :
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      ∀ rb1 : MachineRegs,
        rb1.sp = sp → rb1.x29 = rb.x29 →
        rb1.x1 = 0#64 →
        rb1.x19 = rb.x19 →
        rb1.x20 = pl.atomAddr keccakRcAtom.id →
        rb1.x22 = sp + 0x5250#64 →
        rb1.x23 = 0x220#64 →
        rb1.x24 = rb.x24 →
        rb1.x25 = sp + 0x5bd0#64 →
        rb1.x26 = (sp + 0x5bd0#64) + 11#64 →
        rb1.x27 = rb.x27 →
        rb1.x28 = 0x100#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x025c#64)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗
            ptsTo sp .full (rho.drop 16) ∗
            ptsTo (sp + 0x0010#64) .full (rho.take 16) ∗
            ptsTo (sp + 0x0040#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
            ptsTo (sp + 0x0050#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
            ptsTo (sp + 0x0060#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
            ptsTo (sp + 0x0070#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
            ptsTo (sp + 0x0088#64) .full (leBytes64 ((sp + 0x5bd0#64) + 11#64)) ∗
            ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
            ptsTo (sp + 0x00c0#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
            ptsTo (sp + 0x00d0#64) .full
              (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
            ptsTo (sp + 0x00e0#64) .full
              (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
            ptsTo (sp + 0x00f0#64) .full
              (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
            ptsTo (sp + 0x0100#64) .full
              (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩))) ∗
            ptsTo (sp + 0x51f0#64) .full sigma ∗
            ptsTo (sp + 0x5250#64) .full g ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x01a4#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit sp 32 ∗
        ptsToUninit (sp + 0x0040#64) 64 ∗
        ptsToUninit (sp + 0x0088#64) 16 ∗
        ptsToUninit (sp + 0x00c0#64) 80 ∗
        ptsToUninit (sp + 0x51f0#64) 32 ∗
        ptsTo (sp + 0x5250#64) .full g ∗ R) post := by
  let plSub := shiftAtomPl pl kyberKeyGenNeonAtom.id segKgProl5.id 0x01a4
  let prol5Ctx :=
    CodeAtomLoaded segKgProl5 plSub ∗
    RODataAtomLoaded keccakRcAtom plSub ∗
    RODataAtomLoaded cst16_off2910Atom plSub ∗
    RODataAtomLoaded cst16_off2920Atom plSub ∗
    RODataAtomLoaded cst16_off2930Atom plSub ∗
    RODataAtomLoaded cst16_off2940Atom plSub ∗
    RODataAtomLoaded cst16_off2950Atom plSub
  have hpers : KyberKeyGenLoadedCtx pl ⊢ (prol5Ctx ∗ KyberKeyGenLoadedCtx pl) := by
    have hc := Carbon.extract_pers (Entails.trans (ctx_kyberKeyGenNeon pl)
      (codeAtomLoaded_subAtom segKgProl5_ok))
    have hr := Carbon.extract_pers (rodata_kg_prol5_sub pl)
    refine Entails.trans hc (Entails.trans (Carbon.sepConj_mono_right _ hr) ?_)
    dsimp only [prol5Ctx]; simp only [Carbon.sepConj_assoc]; exact Entails.refl _
  let rho := g.take 32
  let sigma := (g.drop 32).take 32
  have hrho : rho.length = 32 := by simp [rho, hg]
  have hsig : sigma.length = 32 := by simp [sigma, hg]
  have hr0_len : (rho.take 16).length = 16 := by simp [hrho]
  have hr1_len : (rho.drop 16).length = 16 := by simp [hrho]
  have hs0_len : (sigma.take 16).length = 16 := by simp [hsig]
  have hs1_len : (sigma.drop 16).length = 16 := by simp [hsig]
  have hg4 := ptsTo_split64_4x16 sp 0x5250 hg
  simp only [Nat.reduceAdd] at hg4
  have h40_split : ptsToUninit (sp + 0x0040#64) 64 = uninitSlots sp 0x0040 16 4 :=
    ptsToUninit_eq_uninitSlots sp 0x0040 16 4 (by decide)
  have hc0_split : ptsToUninit (sp + 0x00c0#64) 80 =
      (ptsToUninit (sp + 0x00c0#64) 16 ∗ ptsToUninit (sp + 0x00d0#64) 32 ∗
       ptsToUninit (sp + 0x00f0#64) 32) := by
    rw [uninit_split_at sp 0x00c0 16 64, uninit_split_at sp 0x00d0 32 32]
  have h51f0_split : ptsToUninit (sp + 0x51f0#64) 32 =
      (ptsToUninit (sp + 0x51f0#64) 16 ∗ ptsToUninit (sp + 0x5200#64) 16) :=
    uninit_split_at sp 0x51f0 16 16
  have hpc_in : pl.atomAddr kyberKeyGenNeonAtom.id + 0x01a4#64 =
      plSub.atomAddr segKgProl5.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre
    (P' := prol5Ctx ∗ regsOwn rb ∗
      ptsToUninit sp 32 ∗
      ptsToUninit (sp + 0x0040#64) 16 ∗ ptsToUninit (sp + 0x0050#64) 16 ∗
      ptsToUninit (sp + 0x0060#64) 16 ∗ ptsToUninit (sp + 0x0070#64) 16 ∗
      ptsToUninit (sp + 0x0088#64) 16 ∗
      ptsToUninit (sp + 0x00c0#64) 16 ∗ ptsToUninit (sp + 0x00d0#64) 32 ∗
      ptsToUninit (sp + 0x00f0#64) 32 ∗
      ptsToUninit (sp + 0x51f0#64) 16 ∗ ptsToUninit (sp + 0x5200#64) 16 ∗
      ptsTo (sp + 0x5250#64) .full (rho.take 16) ∗
      ptsTo (sp + 0x5260#64) .full (rho.drop 16) ∗
      ptsTo (sp + 0x5270#64) .full (sigma.take 16) ∗
      ptsTo (sp + 0x5280#64) .full (sigma.drop 16) ∗
      (KyberKeyGenLoadedCtx pl ∗ R))
    (by
      refine Entails.trans (Carbon.sepConj_mono_left _ hpers) ?_
      sep_rw [hg4]; sep_rw [h40_split]; sep_rw [hc0_split]; sep_rw [h51f0_split]
      simp only [uninitSlots, Nat.reduceAdd, Carbon.sepConj_emp]
      dsimp only [rho, sigma]; sep_frame) ?_
  dsimp only [prol5Ctx]
  subst hsp
  mlkem_chunk_steps (maxChunks := 4) to 0xb8
  refine bind_regs_code fun rb1 hrb1 => ?_
  have hor22 : (rb.sp + 0x5250#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 11#64)) =
      (rb.sp + 0x5250#64) + 11#64 :=
    bv64_aligned16_orr_11 (off := 0x5250#64) hsp16 (by decide)
  have hor25 : (rb.sp + 0x5bd0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 11#64)) =
      (rb.sp + 0x5bd0#64) + 11#64 :=
    bv64_aligned16_orr_11 (off := 0x5bd0#64) hsp16 (by decide)
  have hrc_ne : plSub.atomAddr keccakRcAtom.id = pl.atomAddr keccakRcAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberKeyGenNeonAtom.id segKgProl5.id keccakRcAtom.id 0x01a4
  have hpc_out : plSub.atomAddr segKgProl5.id + 0xb8#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x025c#64 := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self]
    exact Carbon.atomAddr_add_off_add (pl.atomAddr kyberKeyGenNeonAtom.id) 0x01a4 0xb8
  rw [hpc_out]
  simp only [hx22, hx25,
    cst16_off2910_word128, cst16_off2920_word128, cst16_off2930_word128,
    cst16_off2940_word128, cst16_off2950_word128,
    word128OfBytesLE_take16, word128OfBytesLE_drop16,
    mapSimdLanes_getSimdLane64_0, mapSimdLanes_getSimdLane64_1,
    leBytes128_word128OfBytesLE_take16 hrho,
    leBytes128_word128OfBytesLE_drop16 hrho,
    leBytes128_word128OfBytesLE_take16 hsig,
    leBytes128_word128OfBytesLE_drop16 hsig,
    hor22, hor25, hrc_ne] at hrb1 ⊢
  have hsp_pair :
      ptsTo rb.sp .full (rho.drop 16 ++ rho.take 16) =
        (ptsTo rb.sp .full (rho.drop 16) ∗ ptsTo (rb.sp + 0x0010#64) .full (rho.take 16)) := by
    rw [ptsTo_append (by omega), hr1_len]
  have h88_pair :
      ptsTo (rb.sp + 0x0088#64) .full
        (leBytes64 ((rb.sp + 0x5bd0#64) + 11#64) ++ leBytes64 ((rb.sp + 0x5250#64) + 11#64)) =
      (ptsTo (rb.sp + 0x0088#64) .full (leBytes64 ((rb.sp + 0x5bd0#64) + 11#64)) ∗
       ptsTo (rb.sp + 0x0090#64) .full (leBytes64 ((rb.sp + 0x5250#64) + 11#64))) := by
    rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length,
        Carbon.atomAddr_add_off_add rb.sp 0x0088 8]
  have hsp128 : ∀ (off : Nat) (a b : BitVec 128),
      ptsTo (rb.sp + BitVec.ofNat 64 off) .full (leBytes128 a ++ leBytes128 b) =
        (ptsTo (rb.sp + BitVec.ofNat 64 off) .full (leBytes128 a) ∗
         ptsTo (rb.sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 b)) := by
    intro off a b
    rw [ptsTo_append (by rw [Carbon.length_leBytes128, Carbon.length_leBytes128]; decide),
        Carbon.length_leBytes128, Carbon.atomAddr_add_off_add rb.sp off 16]
  have hm_sig :
      (ptsTo (rb.sp + 0x51f0#64) .full (sigma.take 16) ∗
       ptsTo (rb.sp + 0x5200#64) .full (sigma.drop 16)) =
      ptsTo (rb.sp + 0x51f0#64) .full sigma := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x51f0) (dq := .full)
      (bs1 := sigma.take 16) (bs2 := sigma.drop 16) (by simp [hsig])
    simpa only [hs0_len, Nat.reduceAdd, List.take_append_drop] using h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]; rfl) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]; rfl))
  refine Entails.trans ?_
    (Carbon.sepConj_elim_right prol5Ctx _)
  dsimp only [prol5Ctx]
  rw [hsp_pair, h88_pair, hsp128 0x00d0, hsp128 0x00f0,
      show rb.sp + BitVec.ofNat 64 (0x00d0 + 16) = rb.sp + 0x00e0#64 from rfl,
      show rb.sp + BitVec.ofNat 64 (0x00f0 + 16) = rb.sp + 0x0100#64 from rfl]
  sep_rw [hm_sig]
  sep_rw [← hg4]
  dsimp only [rho, sigma]
  sep_frame

/-! ## 4. Composed Strong Prologue (`+0x0044 .. +0x0238 → +0x025c`) -/

set_option maxHeartbeats 400000 in
private theorem step_kg_prologue_to_025c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) (hk : KeccakNeonContracts pl)
    {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
    {seed : List.Vector (BitVec 8) 64}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hrem : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_fp : rb.x29 = sp + 0x63a0#64)
    (hrb_x0 : rb.x0 = outPtr) (hrb_x1 : rb.x1 = seedPtr)
    (hcont :
      let g := sha3_512List (seed.toList.take 32)
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      ∀ rb0 : MachineRegs,
        rb0.sp = sp →
        rb0.x29 = sp + 0x63a0#64 →
        rb0.x1 = 0#64 →
        rb0.x19 = sp + 0x0950#64 →
        rb0.x20 = pl.atomAddr keccakRcAtom.id →
        rb0.x22 = sp + 0x5250#64 →
        rb0.x23 = 0x220#64 →
        rb0.x24 = sp + 0x61d0#64 →
        rb0.x25 = sp + 0x5bd0#64 →
        rb0.x26 = (sp + 0x5bd0#64) + 11#64 →
        rb0.x27 = sp + 0x5cd8#64 →
        rb0.x28 = 0x100#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x025c#64)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow sp remCap ∗
           ptsTo seedPtr dqSeed seed.toList ∗
           kgHeaderSep sp seedPtr outPtr rho ∗
           ptsTo (sp + 0x0040#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
           ptsTo (sp + 0x0050#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
           ptsTo (sp + 0x0060#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
           ptsTo (sp + 0x0070#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
           ptsToUninit (sp + 0x0080#64) 8 ∗
           ptsTo (sp + 0x0088#64) .full (leBytes64 ((sp + 0x5bd0#64) + 11#64)) ∗
           ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
           ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
           ptsToUninit (sp + 0x00a0#64) 32 ∗
           ptsTo (sp + 0x00c0#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
           ptsTo (sp + 0x00d0#64) .full
             (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
           ptsTo (sp + 0x00e0#64) .full
             (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
           ptsTo (sp + 0x00f0#64) .full
             (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
           ptsTo (sp + 0x0100#64) .full
             (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩))) ∗
           ptsToUninit (sp + 0x0110#64) 0x20c0 ∗
           ptsTo (sp + 0x21d0#64) .full (List.replicate 0x0800 0#8) ∗
           ptsTo (sp + 0x29d0#64) .full (List.replicate 0x2000 0#8) ∗
           ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
           ptsTo (sp + 0x51d0#64) .full (List.replicate 0x0020 0#8) ∗
           ptsTo (sp + 0x51f0#64) .full sigma ∗
           ptsToUninit (sp + 0x5210#64) 0x1150 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x6360 ∗ R) post := by
  have hcode : KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl :=
    ctx_kyberKeyGenNeon pl
  have hseed_len : seed.toList.length = 64 := seed.2
  refine Reaches.mono_pre
    (P' := ptsTo seedPtr dqSeed seed.toList ∗
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗ ptsToUninit sp 0x6360 ∗ R))
    (by sep_frame) ?_
  refine Carbon.Reaches_ptsTo_va_bound (by intro h; rw [h] at hseed_len; simp at hseed_len)
    fun hseed_va => ?_
  have hframe_part :
      ptsToUninit sp 0x6360 =
        (ptsToUninit sp 32 ∗ ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
         ptsToUninit (sp + 0x0030#64) 8 ∗ ptsToUninit (sp + 0x0038#64) 8 ∗
         ptsToUninit (sp + 0x0040#64) 64 ∗ ptsToUninit (sp + 0x0080#64) 8 ∗
         ptsToUninit (sp + 0x0088#64) 16 ∗ ptsToUninit (sp + 0x0098#64) 8 ∗
         ptsToUninit (sp + 0x00a0#64) 32 ∗ ptsToUninit (sp + 0x00c0#64) 80 ∗
         ptsToUninit (sp + 0x0110#64) 0x0840 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
         ptsToUninit (sp + 0x0990#64) 0x1840 ∗ ptsToUninit (sp + 0x21d0#64) 0x0800 ∗
         ptsToUninit (sp + 0x29d0#64) 0x0600 ∗ ptsToUninit (sp + 0x2fd0#64) 0x0200 ∗
         ptsToUninit (sp + 0x31d0#64) 0x2000 ∗ ptsToUninit (sp + 0x51d0#64) 32 ∗
         ptsToUninit (sp + 0x51f0#64) 32 ∗ ptsToUninit (sp + 0x5210#64) 0x0040 ∗
         ptsToUninit (sp + 0x5250#64) 64 ∗ ptsToUninit (sp + 0x5290#64) 0x0940 ∗
         ptsToUninit (sp + 0x5bd0#64) 32 ∗ ptsToUninit (sp + 0x5bf0#64) 0x0770) := by
    conv_lhs =>
      rw [← BitVec.add_zero sp, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at sp 0x0000 32 0x6340, uninit_split_at sp 0x0020 8 0x6338,
          uninit_split_at sp 0x0028 8 0x6330, uninit_split_at sp 0x0030 8 0x6328,
          uninit_split_at sp 0x0038 8 0x6320, uninit_split_at sp 0x0040 64 0x62e0,
          uninit_split_at sp 0x0080 8 0x62d8, uninit_split_at sp 0x0088 16 0x62c8,
          uninit_split_at sp 0x0098 8 0x62c0, uninit_split_at sp 0x00a0 32 0x62a0,
          uninit_split_at sp 0x00c0 80 0x6250, uninit_split_at sp 0x0110 0x0840 0x5a10,
          uninit_split_at sp 0x0950 64 0x59d0, uninit_split_at sp 0x0990 0x1840 0x4190,
          uninit_split_at sp 0x21d0 0x0800 0x3990, uninit_split_at sp 0x29d0 0x0600 0x3390,
          uninit_split_at sp 0x2fd0 0x0200 0x3190, uninit_split_at sp 0x31d0 0x2000 0x1190,
          uninit_split_at sp 0x51d0 32 0x1170, uninit_split_at sp 0x51f0 32 0x1150,
          uninit_split_at sp 0x5210 0x0040 0x1110, uninit_split_at sp 0x5250 64 0x10d0,
          uninit_split_at sp 0x5290 0x0940 0x0790, uninit_split_at sp 0x5bd0 32 0x0770]
    simp only [Nat.reduceAdd, BitVec.add_zero]
  let bgRest : SepProp :=
    ptsToUninit sp 32 ∗ ptsToUninit (sp + 0x0040#64) 64 ∗ ptsToUninit (sp + 0x0080#64) 8 ∗
    ptsToUninit (sp + 0x0088#64) 16 ∗ ptsToUninit (sp + 0x00a0#64) 32 ∗
    ptsToUninit (sp + 0x00c0#64) 80 ∗ ptsToUninit (sp + 0x0110#64) 0x0840 ∗
    ptsToUninit (sp + 0x0990#64) 0x1840 ∗ ptsToUninit (sp + 0x51f0#64) 32 ∗
    ptsToUninit (sp + 0x5210#64) 0x0040 ∗ ptsToUninit (sp + 0x5290#64) 0x0940 ∗
    ptsToUninit (sp + 0x5bf0#64) 0x0770 ∗ R
  -- 1. `segKgProl1`: `+0x0044 → +0x010c`
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x0044) _ _
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗
      (regsOwn rb ∗ ptsToUninit (sp + 0x0030#64) 8 ∗ ptsToUninit (sp + 0x0098#64) 8 ∗
        ptsToUninit (sp + 0x2fd0#64) 0x200 ∗
        (StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
          ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
          ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
          ptsToUninit (sp + 0x21d0#64) 0x0800 ∗ ptsToUninit (sp + 0x29d0#64) 0x0600 ∗
          ptsToUninit (sp + 0x31d0#64) 0x2000 ∗ ptsToUninit (sp + 0x51d0#64) 32 ∗
          ptsToUninit (sp + 0x5250#64) 64 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗ bgRest)))
    (by dsimp only [bgRest]; sep_rw [hframe_part]; sep_frame) ?_
  refine with_subAtom hcode (subslice_kg_prol1 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgProl1 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)) ∗
      regsOwn rb ∗ ptsToUninit (sp + 0x0030#64) 8 ∗ ptsToUninit (sp + 0x0098#64) 8 ∗
      ptsToUninit (sp + 0x2fd0#64) 0x200 ∗
      (KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
        ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
        ptsToUninit (sp + 0x21d0#64) 0x0800 ∗ ptsToUninit (sp + 0x29d0#64) 0x0600 ∗
        ptsToUninit (sp + 0x31d0#64) 0x2000 ∗ ptsToUninit (sp + 0x51d0#64) 32 ∗
        ptsToUninit (sp + 0x5250#64) 64 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗ bgRest))
    (by sep_frame) ?_
  refine step_prol1 hrb_sp hsp16 hrb_x0 hrb_x1
    fun rb1 hsp1 hfp1 hx0_1 hx1_1 hx2_1 hx19_1 hx20_1 hx22_1 hx24_1 hx25_1 hx27_1 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)).atomAddr
      segKgProl1.id + 0x00c8#64 = pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x010c by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  -- 2. Call 1 (`+0x010c`): `memset(sp + 0x29d0, 0, 0x600)`
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗
      (ptsToUninit (sp + 0x29d0#64) 0x0600 ∗
        (StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
          ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
          ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
          ptsTo (sp + 0x2fd0#64) .full (List.replicate 0x200 0#8) ∗
          ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
          ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
          ptsToUninit (sp + 0x21d0#64) 0x0800 ∗ ptsToUninit (sp + 0x31d0#64) 0x2000 ∗
          ptsToUninit (sp + 0x51d0#64) 32 ∗ ptsToUninit (sp + 0x5250#64) 64 ∗
          ptsToUninit (sp + 0x5bd0#64) 32 ∗ bgRest)))
    (by sep_cancel) ?_
  refine step_sample_memset_uninit hcode (ctx_memset pl) hpl.sym_memset
    (hpl.veneerAt_none (off := 0x010c)) (by decide +kernel) (by decide +kernel) rfl
    (by rw [hsp1]; exact hsp16) hx0_1 (by rw [hx1_1]; rfl) (by rw [hx2_1]; rfl)
    (sp_off_va_bound hsp_bnd 0x29d0 0x0600) fun rb2 hcs2 _ => ?_
  have hsp2 : rb2.sp = sp := hcs2.sp_eq.trans hsp1
  have hfp2 : rb2.x29 = sp + 0x63a0#64 := hcs2.x29_eq.trans (hfp1.trans hrb_fp)
  have hx19_2 : rb2.x19 = seedPtr := hcs2.x19_eq.trans hx19_1
  have hx20_2 : rb2.x20 = sp + 0x29d0#64 := hcs2.x20_eq.trans hx20_1
  have hx22_2 : rb2.x22 = sp + 0x5250#64 := hcs2.x22_eq.trans hx22_1
  have hx24_2 : rb2.x24 = sp + 0x61d0#64 := hcs2.x24_eq.trans hx24_1
  have hx25_2 : rb2.x25 = sp + 0x5bd0#64 := hcs2.x25_eq.trans hx25_1
  have hx27_2 : rb2.x27 = sp + 0x5cd8#64 := hcs2.x27_eq.trans hx27_1
  have hm29d0_800 :
      (ptsTo (sp + 0x29d0#64) .full (List.replicate 0x600 0#8) ∗
       ptsTo (sp + 0x2fd0#64) .full (List.replicate 0x200 0#8)) =
      ptsTo (sp + 0x29d0#64) .full (List.replicate 0x800 0#8) :=
    (ptsTo_replicate_split sp 0x29d0 0x600 0x200).symm
  -- 3. `segKgProl2`: `+0x0110 → +0x0124`
  refine with_subAtom hcode (subslice_kg_prol2 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgProl2 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0110#64)) ∗
      regsOwn rb2 ∗
      (KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
        ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
        ptsTo (sp + 0x29d0#64) .full (List.replicate 0x800 0#8) ∗
        ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
        ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
        ptsToUninit (sp + 0x21d0#64) 0x0800 ∗ ptsToUninit (sp + 0x31d0#64) 0x2000 ∗
        ptsToUninit (sp + 0x51d0#64) 32 ∗ ptsToUninit (sp + 0x5250#64) 64 ∗
        ptsToUninit (sp + 0x5bd0#64) 32 ∗ bgRest))
    (by sep_rw [hm29d0_800]; sep_frame) ?_
  refine step_prol2 hsp2 fun rb3 hsp3 hfp3 hx0_3 hx1_3 hx2_3 hcs3 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0110#64)).atomAddr
      segKgProl2.id + 0x0014#64 = pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x0124 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  -- 4. Call 2 (`+0x0124`): `memcpy(sp + 0x21d0, sp + 0x29d0, 0x800)`
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗
      (ptsToUninit (sp + 0x21d0#64) 0x0800 ∗
        (ptsTo (sp + 0x29d0#64) .full (List.replicate 0x800 0#8) ∗
          (StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
            ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
            ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
            ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
            ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
            ptsToUninit (sp + 0x31d0#64) 0x2000 ∗ ptsToUninit (sp + 0x51d0#64) 32 ∗
            ptsToUninit (sp + 0x5250#64) 64 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗ bgRest))))
    (by sep_cancel) ?_
  refine step_sample_memcpy_uninit hcode (ctx_memcpy pl) hpl.sym_memcpy
    (hpl.veneerAt_none (off := 0x0124)) (by decide +kernel) (by decide +kernel) rfl
    (by rw [hsp3]; exact hsp16) hx0_3 hx1_3 (by rw [hx2_3]; rfl) (List.length_replicate ..)
    (sp_off_va_bound hsp_bnd 0x21d0 0x0800) (sp_off_va_bound hsp_bnd 0x29d0 0x0800)
    fun rb4 hcs4 _ => ?_
  have hsp4 : rb4.sp = sp := hcs4.sp_eq.trans hsp3
  have hfp4 : rb4.x29 = sp + 0x63a0#64 := hcs4.x29_eq.trans (hfp3.trans hfp2)
  have hx19_4 : rb4.x19 = seedPtr := hcs4.x19_eq.trans (hcs3.1.trans hx19_2)
  have hx20_4 : rb4.x20 = sp + 0x29d0#64 := hcs4.x20_eq.trans (hcs3.2.1.trans hx20_2)
  have hx22_4 : rb4.x22 = sp + 0x5250#64 := hcs4.x22_eq.trans (hcs3.2.2.1.trans hx22_2)
  have hx24_4 : rb4.x24 = sp + 0x61d0#64 := hcs4.x24_eq.trans (hcs3.2.2.2.1.trans hx24_2)
  have hx25_4 : rb4.x25 = sp + 0x5bd0#64 := hcs4.x25_eq.trans (hcs3.2.2.2.2.1.trans hx25_2)
  have hx27_4 : rb4.x27 = sp + 0x5cd8#64 := hcs4.x27_eq.trans (hcs3.2.2.2.2.2.trans hx27_2)
  demote_ptsTo (sp + 0x29d0#64) 0x800 (List.length_replicate ..)
  have hm29d0_2800 :
      (ptsToUninit (sp + 0x29d0#64) 0x0800 ∗ ptsToUninit (sp + 0x31d0#64) 0x2000) =
      ptsToUninit (sp + 0x29d0#64) 0x2800 :=
    (uninit_split_at sp 0x29d0 0x0800 0x2000).symm
  -- 5. `segKgProl3`: `+0x0128 → +0x0158`
  refine with_subAtom hcode (subslice_kg_prol3 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgProl3 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0128#64)) ∗
      regsOwn rb4 ∗ ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0038#64) 8 ∗
      ptsToUninit (sp + 0x51d0#64) 32 ∗
      (KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
        ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
        ptsTo (sp + 0x21d0#64) .full (List.replicate 0x800 0#8) ∗
        ptsToUninit (sp + 0x0028#64) 8 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
        ptsToUninit (sp + 0x29d0#64) 0x2800 ∗ ptsToUninit (sp + 0x5250#64) 64 ∗
        ptsToUninit (sp + 0x5bd0#64) 32 ∗ bgRest))
    (by sep_rw [hm29d0_2800]; sep_frame) ?_
  refine step_prol3 hsp4 hsp16 hx20_4 fun rb5 hsp5 hfp5 hx0_5 hx1_5 hx2_5 hcs5 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0128#64)).atomAddr
      segKgProl3.id + 0x0030#64 = pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x0158 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  -- 6. Call 3 (`+0x0158`): `memset(sp + 0x29d0, 0, 0x2800)`
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗
      (ptsToUninit (sp + 0x29d0#64) 0x2800 ∗
        (StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
          ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
          ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
          ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
          ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
          ptsTo (sp + 0x21d0#64) .full (List.replicate 0x800 0#8) ∗
          ptsTo (sp + 0x51d0#64) .full (List.replicate 32 0#8) ∗
          ptsToUninit (sp + 0x0028#64) 8 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
          ptsToUninit (sp + 0x5250#64) 64 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗ bgRest)))
    (by sep_cancel) ?_
  refine step_sample_memset_uninit hcode (ctx_memset pl) hpl.sym_memset
    (hpl.veneerAt_none (off := 0x0158)) (by decide +kernel) (by decide +kernel) rfl
    (by rw [hsp5]; exact hsp16) hx0_5 (by rw [hx1_5]; rfl) (by rw [hx2_5]; rfl)
    (sp_off_va_bound hsp_bnd 0x29d0 0x2800) fun rb6 hcs6 _ => ?_
  have hsp6 : rb6.sp = sp := hcs6.sp_eq.trans hsp5
  have hfp6 : rb6.x29 = sp + 0x63a0#64 := hcs6.x29_eq.trans (hfp5.trans hfp4)
  have hx19_6 : rb6.x19 = seedPtr := hcs6.x19_eq.trans (hcs5.1.trans hx19_4)
  have hx22_6 : rb6.x22 = sp + 0x5250#64 := hcs6.x22_eq.trans (hcs5.2.2.1.trans hx22_4)
  have hx24_6 : rb6.x24 = sp + 0x61d0#64 := hcs6.x24_eq.trans (hcs5.2.2.2.1.trans hx24_4)
  have hx25_6 : rb6.x25 = sp + 0x5bd0#64 := hcs6.x25_eq.trans (hcs5.2.2.2.2.1.trans hx25_4)
  have hx27_6 : rb6.x27 = sp + 0x5cd8#64 := hcs6.x27_eq.trans (hcs5.2.2.2.2.2.trans hx27_4)
  -- 7. `segKgProl4`: `+0x015c → +0x01a0`
  refine with_subAtom hcode (subslice_kg_prol4 pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgProl4 (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x015c#64)) ∗
      regsOwn rb6 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗ ptsToUninit (sp + 0x5250#64) 64 ∗
      ptsToUninit (sp + 0x5bd0#64) 32 ∗
      (KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
        ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
        ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
        ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
        ptsTo (sp + 0x21d0#64) .full (List.replicate 0x800 0#8) ∗
        ptsTo (sp + 0x29d0#64) .full (List.replicate 0x2800 0#8) ∗
        ptsTo (sp + 0x51d0#64) .full (List.replicate 32 0#8) ∗
        ptsToUninit (sp + 0x0950#64) 64 ∗ bgRest))
    (by sep_frame) ?_
  refine step_prol4 hsp6 hsp16 hx19_6 fun rb7 hsp7 hfp7 hx0_7 hx1_7 hx2_7 hx19_7 hcs7 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x015c#64)).atomAddr
      segKgProl4.id + 0x0044#64 = pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x01a0 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  -- 8. Call 4 (`+0x01a0`): `keccak2_72_06` (`SHA3-512(seed[0..32))`)
  have hseed_split : ptsTo seedPtr dqSeed seed.toList =
      (ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
       ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 seed.toList]
    rw [ptsTo_append (by simp [hseed_len]), show (seed.toList.take 32).length = 32 by simp [hseed_len]]
  have htake32_len : (seed.toList.take 32).length = 32 := by simp [hseed_len]
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb7 ∗
      (StackBelow sp remCap ∗
        ptsTo (sp + 0x5bd0#64) .full (keccakSlicePairBytes seedPtr 32 seedPtr 32) ∗
        ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
        ptsToUninit (sp + 0x5250#64) 64 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
        (ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32) ∗
          ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
          ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
          ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
          ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
          ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
          ptsTo (sp + 0x21d0#64) .full (List.replicate 0x800 0#8) ∗
          ptsTo (sp + 0x29d0#64) .full (List.replicate 0x2800 0#8) ∗
          ptsTo (sp + 0x51d0#64) .full (List.replicate 32 0#8) ∗ bgRest)))
    (by sep_rw [hseed_split]; sep_cancel) ?_
  refine step_call26_kyber (cap := remCap)
    (r := { offset := 0x01a0, kind := .call26, target := .atom keccak2_72_06Atom.id 0, addend := 0 })
    (keccak2_72_06SingleSpec_frameX30 .full dqSeed seedPtr (seed.toList.take 32))
    hcode (by decide +kernel) (hpl.veneerAt_none (off := 0x01a0)) (BitVec.add_zero _)
    (kgCtx_keccak2_72_06_single_ok hk .full dqSeed seedPtr (seed.toList.take 32))
    (hndef := rfl) (hw0 := by decide +kernel) (hsp := by rw [hsp7]; exact hsp16)
    (hcap := by dsimp [keccak2_72_06SingleSpec]; omega)
    (hpre := by
      dsimp -zeta only [keccak2_72_06SingleSpec]
      have hφ : 32 < 72 ∧ seedPtr.toNat + 32 ≤ 2 ^ 64 := by
        refine ⟨by decide, ?_⟩
        rw [hseed_len] at hseed_va
        exact Nat.le_trans (m := Arm64.USER_VA_LIMIT) (by omega) (by decide)
      rw [hsp7, hx0_7, hx1_7, hx2_7, htake32_len, eq_true hφ, Carbon.pure_true, Carbon.emp_sepConj]
      sep_cancel; exact Entails.rfl)
    (hcont := fun rb8 hcs8 => ?_)
  dsimp -zeta only [keccak2_72_06SingleSpec]
  rw [hsp7, hx0_7, hx1_7, hx2_7]
  let g := sha3_512List (seed.toList.take 32)
  have hg_len : g.length = 64 := sha3_512List_length _
  have hsp8 : rb8.sp = sp := hcs8.sp_eq.trans hsp7
  have hfp8 : rb8.x29 = sp + 0x63a0#64 := hcs8.x29_eq.trans (hfp7.trans hfp6)
  have hx19_8 : rb8.x19 = sp + 0x0950#64 := hcs8.x19_eq.trans hx19_7
  have hx22_8 : rb8.x22 = sp + 0x5250#64 := hcs8.x22_eq.trans (hcs7.1.trans hx22_6)
  have hx24_8 : rb8.x24 = sp + 0x61d0#64 := hcs8.x24_eq.trans (hcs7.2.1.trans hx24_6)
  have hx25_8 : rb8.x25 = sp + 0x5bd0#64 := hcs8.x25_eq.trans (hcs7.2.2.1.trans hx25_6)
  have hx27_8 : rb8.x27 = sp + 0x5cd8#64 := hcs8.x27_eq.trans (hcs7.2.2.2.trans hx27_6)
  demote_ptsTo (sp + 0x0950#64) 64 hg_len
  demote_ptsTo (sp + 0x5bd0#64) 32 (by simp)
  -- 9. `segKgProl5`: `+0x01a4 .. +0x0238 → +0x025c`
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x01a4#64) _ _
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb8 ∗
      ptsToUninit sp 32 ∗ ptsToUninit (sp + 0x0040#64) 64 ∗ ptsToUninit (sp + 0x0088#64) 16 ∗
      ptsToUninit (sp + 0x00c0#64) 80 ∗ ptsToUninit (sp + 0x51f0#64) 32 ∗
      ptsTo (sp + 0x5250#64) .full g ∗
      (StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
        ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
        ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
        ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
        ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
        ptsTo (sp + 0x21d0#64) .full (List.replicate 0x800 0#8) ∗
        ptsTo (sp + 0x29d0#64) .full (List.replicate 0x2800 0#8) ∗
        ptsTo (sp + 0x51d0#64) .full (List.replicate 32 0#8) ∗
        ptsToUninit (sp + 0x0080#64) 8 ∗ ptsToUninit (sp + 0x00a0#64) 32 ∗
        ptsToUninit (sp + 0x0110#64) 0x0840 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
        ptsToUninit (sp + 0x0990#64) 0x1840 ∗ ptsToUninit (sp + 0x5210#64) 0x0040 ∗
        ptsToUninit (sp + 0x5290#64) 0x0940 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗
        ptsToUninit (sp + 0x5bf0#64) 0x0770 ∗ R))
    (by dsimp only [bgRest, g]; sep_rw [← hseed_split]; sep_frame) ?_
  refine step_prol5 hg_len hsp8 hsp16 hx22_8 hx25_8
    fun rb9 hsp9 hfp9 hx1_9 hx19_9 hx20_9 hx22_9 hx23_9 hx24_9 hx25_9 hx26_9 hx27_9 hx28_9 => ?_
  demote_ptsTo (sp + 0x5250#64) 64 hg_len
  have hm0110 :
      (ptsToUninit (sp + 0x0110#64) 0x0840 ∗ ptsToUninit (sp + 0x0950#64) 64 ∗
       ptsToUninit (sp + 0x0990#64) 0x1840) =
      ptsToUninit (sp + 0x0110#64) 0x20c0 := by
    rw [uninit_split_at sp 0x0110 0x0840 0x1880, uninit_split_at sp 0x0950 64 0x1840]
  have hm5210 :
      (ptsToUninit (sp + 0x5210#64) 0x0040 ∗ ptsToUninit (sp + 0x5250#64) 64 ∗
       ptsToUninit (sp + 0x5290#64) 0x0940 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗
       ptsToUninit (sp + 0x5bf0#64) 0x0770) =
      ptsToUninit (sp + 0x5210#64) 0x1150 := by
    rw [uninit_split_at sp 0x5210 0x0040 0x1110, uninit_split_at sp 0x5250 64 0x10d0,
        uninit_split_at sp 0x5290 0x0940 0x0790, uninit_split_at sp 0x5bd0 32 0x0770]
  have hs29d0 := ptsTo_replicate_split sp 0x29d0 0x2000 0x0800
  simp only [Nat.reduceAdd] at hs29d0
  refine Reaches.mono_pre ?_
    (hcont rb9 hsp9 (hfp9.trans hfp8) hx1_9 (hx19_9.trans hx19_8) hx20_9 hx22_9 hx23_9
      (hx24_9.trans hx24_8) hx25_9 hx26_9 (hx27_9.trans hx27_8) hx28_9)
  unfold kgHeaderSep
  sep_rw [hm0110]; sep_rw [hm5210]; sep_rw [hs29d0]
  dsimp only [g]
  sep_frame

/-- Discharges `KgSamplePrologueSpec` (`+0x0044 → +0x025c`). -/
theorem kg_sample_prologue_ok : KgSamplePrologueSpec := by
  constructor
  intro onExit pl hpl hk dqSeed sp seedPtr outPtr remCap seed rb R post
    hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x0 hrb_x1 hcont
  refine step_kg_prologue_to_025c hpl hk hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x0 hrb_x1
    fun rb0 hsp0 hfp0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 => ?_
  demote_ptsTo (sp + 0x21d0#64) 0x0800 (List.length_replicate ..)
  demote_ptsTo (sp + 0x29d0#64) 0x2000 (List.length_replicate ..)
  demote_ptsTo (sp + 0x51d0#64) 0x0020 (List.length_replicate ..)
  have hs0110 :
      (ptsToUninit (sp + 0x0110#64) 0x20c0 ∗ ptsToUninit (sp + 0x21d0#64) 0x0800) =
      (kgScratchUninit sp ∗ ptsToUninit (sp + 0x0950#64) 0x0880 ∗
       ptsToUninit (sp + 0x11d0#64) 0x1800) := by
    unfold kgScratchUninit
    rw [uninit_split_at sp 0x0110 0x0840 0x1880,
        uninit_split_at sp 0x0950 0x0880 0x1000,
        uninit_split_at sp 0x11d0 0x1000 0x0800]
    sep_perm
  refine Reaches.mono_pre ?_
    (hcont rb0 ⟨hsp0, hfp0, hx1, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩)
  unfold kgRowConsts
  sep_rw [hs0110]
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSamplePrologue
