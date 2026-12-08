/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Extra-Block Refill Iteration (`KyberKeyGenSampleKeccak3`)

Proves `kg_sample_keccak3_ok : KgSampleKeccak3Spec` (`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`
of `kyberKeyGenNeonAtom`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent MachineRegs SimdRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600Round keccakF1600 keccakAbsorb keccakPermuteN
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  clampSampled packHalfwordsLE RejSlotRawInv RejSlotClampedInv
  shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs lane64_simdZip1_2d lane64_simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon ctx_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  kgRefillHdrOff kgRefillK6Off kgPostRefillOff KgPostSqzRegs kgScratchUninit
  spDual spU16 kgExtraHdrVState kgExtraHdrSpills KgSampleRej2Spec KgSampleKeccak3Spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128BlockAt_of_permute_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec (
  decK6VState decK6Keep decK7VState decK7Keep
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  ptsToUninit_eq_uninit8Range uninit16Range ptsToUninit_eq_uninit16Range rate21LanesAt fold_rate21LanesAt
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4 sqz4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (ClampKeepGpr cnts4_sp_eq clamp2Simd)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  rej_extra1_clamped RowClampedInv bupd_uninit_at_tail enter_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (lane64_zext64_fin0)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a (
  enter_clamp2_block exit_clamp2_done_block exit_clamp2_more_block
)

attribute [local irreducible]
  keccakF1600 keccakF1600Round keccakAbsorb Arm64.leBytes64 Arm64.leBytes128
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128BlockAt

/-! ## 1. Tight Region Sub-Atoms (`+0x240c .. +0x31d0`) -/

private theorem kyberKeyGenNeonAtom_bytes_len : kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by decide +kernel
private def kgRefillRegionAtom : CodeAtom := subAtom 1300 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x240c 0xdc4)
private theorem kgRefillRegion_bytes_eq : kgRefillRegionAtom.bytes = (kyberKeyGenNeonAtom.bytes.drop 0x240c).take 0xdc4 := by decide +kernel
private theorem kgRefillRegion_norel :
    kyberKeyGenNeonAtom.relocs.all (fun r => decide (r.offset < 0x240c ∨ 0x240c + 0xdc4 ≤ r.offset)) = true := by decide +kernel

private theorem kgRefill_subslice_sub {pl : LinkPlacement} {idx rel len : Nat} {bs : List (BitVec 8)}
    (hbs : bs = (kgRefillRegionAtom.bytes.drop rel).take len)
    (hrel4 : rel % 4 = 0 := by decide) (hlen4 : len % 4 = 0 := by decide) (hbnd : rel + len ≤ 0xdc4 := by decide) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (0x240c + rel))) := by
  have hbsFull : bs = (kyberKeyGenNeonAtom.bytes.drop (0x240c + rel)).take len := by
    rw [hbs, kgRefillRegion_bytes_eq, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hrelSub : kyberKeyGenNeonAtom.relocs.all
      (fun r => decide (r.offset < 0x240c + rel ∨ (0x240c + rel) + len ≤ r.offset)) = true := by
    rw [List.all_eq_true]; intro r hr
    have h0 := of_decide_eq_true (List.all_eq_true.mp kgRefillRegion_norel r hr)
    exact decide_eq_true (by omega)
  exact codeAtomLoaded_subslice_noRelocs (start := 0x240c + rel) (len := len)
    kyberKeyGenNeonAtom_bytes_len hbsFull hlen4 (by omega) rfl (by omega) hrelSub

local macro "def_kg3_sub " nm:ident nmLen:ident nmNorel:ident nmAlign:ident nmSub:ident
    idx:num rel:num len:num absOff:num : command => `(
  private def $nm : CodeAtom := subAtom $idx (kyber_slice_bytes% kgRefillRegionAtom $rel $len)
  private theorem $nmLen : ($nm).bytes.length = $len := by decide +kernel
  private theorem $nmNorel : ($nm).relocs = [] := rfl
  private theorem $nmAlign : Nat.max ($nm).align 4 % 4 = 0 := rfl
  private theorem $nmSub (pl : LinkPlacement) :
      CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
        CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 $absOff)) :=
    kgRefill_subslice_sub (idx := $idx) (rel := $rel) (len := $len) (by decide +kernel))

def_kg3_sub kgExtraPreK6Atom kgExtraPreK6Atom_len kgExtraPreK6Atom_norel kgExtraPreK6Atom_align kgExtraPreK6Atom_sub 1301 0x0 0x4c 0x240c
def_kg3_sub kgK6Atom kgK6Atom_len kgK6Atom_norel kgK6Atom_align kgK6Atom_sub 1302 0x4c 0x338 0x2458
def_kg3_sub kgExtraK6ToK7Atom kgExtraK6ToK7Atom_len kgExtraK6ToK7Atom_norel kgExtraK6ToK7Atom_align kgExtraK6ToK7Atom_sub 1303 0x384 0x14c 0x2790
def_kg3_sub kgK7Atom kgK7Atom_len kgK7Atom_norel kgK7Atom_align kgK7Atom_sub 1304 0x4d0 0x33c 0x28dc
def_kg3_sub kgExtraSqueeze1Atom kgExtraSqueeze1Atom_len kgExtraSqueeze1Atom_norel kgExtraSqueeze1Atom_align kgExtraSqueeze1Atom_sub 1305 0x80c 0x1ac 0x2c18
def_kg3_sub kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align kgClamp2Atom_sub 1306 0xce8 0xdc 0x30f4

/-! ## 2. 24-Round Inline NEON `Keccak-f[1600]` Loops `kgK6` & `kgK7` -/

private def kgK6Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x800#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗
  ptsToUninit (sp + 0x840#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

private def kgK6ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗ ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16

set_option maxHeartbeats 400000 in
private theorem kgK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK6Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK6VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK6Atom.id + 0x338#64)
        (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK6ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK6Atom.id)
      (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗ kgK6Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 kgK6Atom kgK6Atom_len kgK6Atom_norel kgK6Atom_align
    kgK6Mem kgK6ExitMem decK6VState hsp16 0x2ac 0x334 0x338 9 0 1

private def kgK7Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16

private abbrev kgK7ExitMem := kgK7Mem

set_option maxHeartbeats 400000 in
private theorem kgK7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x930 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = 0#64) (hv : decK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK7Keep rb rb' → rb'.x10 = 0xc0#64 →
      decK7VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK7Atom.id + 0x33c#64)
        (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK7ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK7Atom.id)
      (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗ kgK7Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 kgK7Atom kgK7Atom_len kgK7Atom_norel kgK7Atom_align
    kgK7Mem kgK7Mem decK7VState hsp16 0x2e4 0x338 0x33c 11 0 1

/-! ## 3. Counter Clamping & Loop-Exit Stepper (`kgClamp2_ok`, `+0x30f4 → +0x31d0 | +0x240c`) -/

private def clamp2ReadKg (sp : BitVec 64)
    (w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128) : SepProp :=
  ptsTo (sp + 0x420#64) .full (leBytes128 w5) ∗ ptsTo (sp + 0x430#64) .full (leBytes128 w1) ∗
  ptsTo (sp + 0x440#64) .full (leBytes128 w17) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 w4) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 w25) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 w9) ∗
  ptsTo (sp + 0x4a0#64) .full (leBytes128 w29) ∗ ptsTo (sp + 0x680#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 w16) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 w26) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 w28) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 w6) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 w8) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 w14) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 w0) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 w7) ∗ ptsTo (sp + 0x900#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 w15) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 w3)

private def clamp2WriteUninitKg (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x450#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16

private def clamp2WrittenKg (sp : BitVec 64) (sv : SimdRegs) : SepProp :=
  ptsTo (sp + 0x450#64) .full (leBytes128 sv.v21) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 sv.v17) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 sv.v1) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 sv.v26) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 sv.v4) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 sv.v27) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 sv.v10) ∗ ptsTo (sp + 0x8e0#64) .full (leBytes128 sv.v31)

set_option maxHeartbeats 400000 in
private theorem kgClamp2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx28 : rb.x28 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr kgClamp2Atom.id + 0xdc#64)
        (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb' ∗ cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗
          clamp2WrittenKg sp rb.simd ∗
          clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 → RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 → RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr kgClamp2Atom.id - 0xce8#64)
        (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x61d0#64) (clampSampled s0) (clampSampled s1) (clampSampled s2) (clampSampled s3) ∗
          clamp2WrittenKg sp rb.simd ∗
          clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post) :
    Reaches onExit (pl.atomAddr kgClamp2Atom.id)
      (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb ∗ cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 ∗
        clamp2WriteUninitKg sp ∗
        clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post := by
  prove_clamp2 kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align
    0x61d0 clamp2WriteUninitKg clamp2WrittenKg clamp2ReadKg pl sp hsp16 hi0 hi1 hi2 hi3 rb hrb_sp hx28
    hcontDone hcontMore

/-! ## 4. Framing Helpers & Part 1 (`kg_refill_preK6_ok`, `+0x240c → +0x2458`) -/

private theorem kgPostSqzRegs_of_wrapKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : RejWrapKeep rb rb') : KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩, e1.trans h1⟩

private theorem kgPostSqzRegs_of_clampKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : ClampKeepGpr rb rb') : KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩, e1.trans h1⟩

private theorem fold_sqz4_168_kg (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x5bd0#64) .full b0 ∗ (ptsTo (sp + 0x5c78#64) .full b1 ∗
      (ptsTo (sp + 0x5d20#64) .full b2 ∗ ptsTo (sp + 0x5dc8#64) .full b3))) =
      sqz4 (sp + 0x5bd0#64) 168 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x5bd0#64) + BitVec.ofNat 64 168 = sp + 0x5c78#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x5d20#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x5dc8#64 by bv_omega]

private theorem bupd_sqz4_168_to_uninit_kg {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    {post : BitVec 64 → SepProp} (hb0 : b0.length = 168) (hb1 : b1.length = 168) (hb2 : b2.length = 168) (hb3 : b3.length = 168)
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsToUninit (sp + 0x5bd0#64) 672 ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x5bd0#64) 168 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x5bd0#64) + BitVec.ofNat 64 168 = sp + 0x5c78#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x5d20#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x5dc8#64 by bv_omega]
  simp only [AtomSep.sepConj_assoc]
  refine bupd_uninit_at_tail hb0 rfl ?_; pull_sp sp [0x5c78]; refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x5d20]; refine bupd_uninit_at_tail hb2 rfl ?_; pull_sp sp [0x5dc8]; refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x5bd0, 0x5c78, 0x5d20, 0x5dc8]
  have hmerge : (ptsToUninit (sp + 0x5bd0#64) 168 ∗ (ptsToUninit (sp + 0x5c78#64) 168 ∗
      (ptsToUninit (sp + 0x5d20#64) 168 ∗ ptsToUninit (sp + 0x5dc8#64) 168))) = ptsToUninit (sp + 0x5bd0#64) 672 := by
    symm; rw [show (672 : Nat) = 168 + (168 + (168 + 168)) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x5bd0 168,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x5c78 168,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x5d20 168]
  rw [hmerge]; exact hcont

private theorem slots4_0950_eq (sp : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) :
    slots4 (sp + 0x0950#64) h0 h1 h2 h3 =
      (ptsTo (sp + 0x0950#64) .full (packHalfwordsLE h0) ∗ ptsTo (sp + 0x0b70#64) .full (packHalfwordsLE h1) ∗
       ptsTo (sp + 0x0d90#64) .full (packHalfwordsLE h2) ∗ ptsTo (sp + 0x0fb0#64) .full (packHalfwordsLE h3)) := by
  unfold slots4
  rw [show (sp + 0x0950#64) + 544#64 = sp + 0x0b70#64 by bv_omega,
      show (sp + 0x0950#64) + 1088#64 = sp + 0x0d90#64 by bv_omega,
      show (sp + 0x0950#64) + 1632#64 = sp + 0x0fb0#64 by bv_omega]

private def kgMidV (rb : MachineRegs) (p0 p1 _p2 _p3 : KeccakState) : Prop :=
  rb.x8 = 0#64 ∧ decK6VState rb p0 p1

private def kgMidRestSpills (sp : BitVec 64) (p2 p3 : KeccakState) : SepProp :=
  spDual sp 0x410 p2 p3 20 ∗ spDual sp 0x450 p2 p3 0 ∗ spDual sp 0x490 p2 p3 21 ∗ spDual sp 0x680 p2 p3 22 ∗
  spDual sp 0x6a0 p2 p3 17 ∗ spDual sp 0x6b0 p2 p3 12 ∗ spDual sp 0x6c0 p2 p3 18 ∗ spDual sp 0x740 p2 p3 15 ∗
  spDual sp 0x750 p2 p3 16 ∗ spDual sp 0x760 p2 p3 7 ∗ spDual sp 0x770 p2 p3 8 ∗ spDual sp 0x790 p2 p3 11 ∗
  spDual sp 0x7a0 p2 p3 23 ∗ spDual sp 0x7e0 p2 p3 2 ∗ spDual sp 0x810 p2 p3 10 ∗ spDual sp 0x820 p2 p3 1 ∗
  spDual sp 0x870 p2 p3 3 ∗ spDual sp 0x880 p2 p3 5 ∗ spDual sp 0x890 p2 p3 13 ∗ spDual sp 0x8a0 p2 p3 19 ∗
  spDual sp 0x8b0 p2 p3 6 ∗ spDual sp 0x8c0 p2 p3 14 ∗ spDual sp 0x8e0 p2 p3 24 ∗ spDual sp 0x910 p2 p3 9 ∗
  spDual sp 0x920 p2 p3 4 ∗
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x130 ∗ spU16 sp 0x140 ∗ spU16 sp 0x150 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗
  spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗
  spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗
  spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗
  spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗
  spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗
  spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x460 ∗ spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗
  spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗ spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗
  spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗
  spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗
  spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x690 ∗ spU16 sp 0x6d0 ∗ spU16 sp 0x6e0 ∗ spU16 sp 0x6f0 ∗
  spU16 sp 0x700 ∗ spU16 sp 0x710 ∗ spU16 sp 0x720 ∗ spU16 sp 0x730 ∗ spU16 sp 0x780 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7c0

private def kgMidSpills (sp : BitVec 64) (p0 p1 p2 p3 : KeccakState) : SepProp :=
  kgK6Mem sp p0 p1 ∗ kgMidRestSpills sp p2 p3

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_refill_preK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {c : Nat} {p0 p1 p2 p3 : KeccakState} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hps : KgPostSqzRegs pl sp c rb) (hv : kgExtraHdrVState rb p0 p1 p2 p3)
    (hcont : ∀ rbM : MachineRegs, KgPostSqzRegs pl sp c rbM → kgMidV rbM p0 p1 p2 p3 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗ kgMidSpills sp p0 p1 p2 p3 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgExtraHdrSpills sp p0 p1 p2 p3 ∗ R) post := by
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩
  rcases hv with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w11, w13, w14, w15, w16, w17,
    w18, w20, w21, w22, w23, w25, w26, w28, w29, w30, w31⟩
  cases rb; rename_i sv; cases sv
  dsimp only at hsp hx29 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx1
  dsimp only at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17 w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  cases hsp.symm
  subst w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17 w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  unfold kgExtraHdrSpills spDual spU16; flat_sp
  refine enter_seg_block 0x240c (ctx_kyberKeyGenNeon pl) (kgExtraPreK6Atom_sub pl) ?_
  sym_sample_seg kgExtraPreK6Atom kgExtraPreK6Atom_len kgExtraPreK6Atom_norel kgExtraPreK6Atom_align hsp16 to 0x4c
  refine bind_regs_code fun rbM hrbM => ?_; exit_seg 0x240c 0x4c; flat_sp
  prep_sp16 sp [0x410, 0x450, 0x490, 0x680, 0x6a0, 0x6b0, 0x6c0, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0, 0x7e0, 0x810, 0x820, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8e0, 0x910, 0x920] [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x420, 0x430, 0x440, 0x460, 0x470, 0x480, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x690, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x780, 0x7b0, 0x7c0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbM ∗ (kgMidRestSpills sp p2 p3 ∗ _))) post
  prep_sp16 sp [0x7f0] [0x7d0, 0x800, 0x830, 0x840, 0x850, 0x860, 0x8d0, 0x8f0, 0x900, 0x930, 0x940]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbM ∗ (kgK6Mem sp p0 p1 ∗ (kgMidRestSpills sp p2 p3 ∗ R)))) post
  refine AtomSep.Reaches.mono_pre (by unfold kgMidSpills; sep_perm)
    (hcont rbM
      (by rw [hrbM]; exact ⟨⟨rfl, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩)
      (by rw [hrbM]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))

/-! ## 5. Part 2 (`kg_refill_postK6_ok`, `+0x2458 → +0x31d0 | +0x240c`) & Public Theorem -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_refill_postK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : KyberKeyGenPlacement pl) (hrej2 : KgSampleRej2Spec)
    {sp : BitVec 64} {rho : List (BitVec 8)} {c extra d0 d1 d2 d3 : Nat}
    {h0 h1 h2 h3 : List (BitVec 16)} {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    {rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hc : c < 4) (_hrho : rho.length = 32) (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))
    (hps : KgPostSqzRegs pl sp c rbM)
    (hvM : kgMidV rbM (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
      (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0))
    (hinv : RowClampedInv rho c extra d0 d1 d2 d3 h0 h1 h2 h3)
    (hcontDone : ∀ (rb' : MachineRegs) (h0' h1' h2' h3' : List (BitVec 16)),
      KgPostSqzRegs pl sp c rb' → RowClampedInv rho c (extra + 1) 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgScratchUninit sp ∗
         slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x5bd0#64) 672 ∗
         cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗ R) post)
    (hcontMore : ∀ (rb' : MachineRegs) (d0' d1' d2' d3' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      let p0' := keccakPermuteN ((extra + 1) + 2) s0_0; let p1' := keccakPermuteN ((extra + 1) + 2) s1_0
      let p2' := keccakPermuteN ((extra + 1) + 2) s2_0; let p3' := keccakPermuteN ((extra + 1) + 2) s3_0
      KgPostSqzRegs pl sp c rb' → kgExtraHdrVState rb' p0' p1' p2' p3' →
      (d0' < 256 ∨ d1' < 256 ∨ d2' < 256 ∨ d3' < 256) →
      RowClampedInv rho c (extra + 1) d0' d1' d2' d3' h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgExtraHdrSpills sp p0' p1' p2' p3' ∗
         slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x5bd0#64) 672 ∗
         cnts4 (sp + 0x61d0#64) d0' d1' d2' d3' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗
       kgMidSpills sp (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
         (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) ∗
       slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x5bd0#64) 672 ∗
       cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R) post := by
  have hsp950 : sp.toNat + 0x950 ≤ 2 ^ 64 := by omega
  have hsp930 : sp.toNat + 0x930 ≤ 2 ^ 64 := by omega
  set p01_0 := keccakPermuteN (extra + 2) s0_0; set p01_1 := keccakPermuteN (extra + 2) s1_0
  set p23_0 := keccakPermuteN (extra + 2) s2_0; set p23_1 := keccakPermuteN (extra + 2) s3_0
  have hb0_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p01_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)) by rw [← hs0])
  have hb1_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p01_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)) by rw [← hs1])
  have hb2_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p23_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)) by rw [← hs2])
  have hb3_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p23_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3)) by rw [← hs3])
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩
  rcases hvM with ⟨hx8_0, hvK6⟩
  unfold kgMidSpills; simp only [AtomSep.sepConj_assoc]
  refine step_keccak_block 0x2458 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK6Atom_sub pl) rfl (by decide)
    fun plSub6 hplSub6 hrcSub6 => ?_
  refine kgK6_ok hsp16 hsp950 p01_0 p01_1 hsp (by rw [hrcSub6]; exact hx20) hx8_0 hvK6 fun rbA6 hk6 _ hvA6 => ?_
  refine exit_keccak_block 0x2458 0x338 hplSub6 ?_
  have hpsA6 : KgPostSqzRegs pl sp c rbA6 := by
    rcases hk6 with ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp', _⟩
    exact ⟨⟨hsp'.trans hsp, h29.trans hx29, h19.trans hx19, h20.trans hx20, h21.trans hx21, h22.trans hx22,
            h23.trans hx23, h24.trans hx24, h25.trans hx25, h26.trans hx26, h27.trans hx27, h28.trans hx28⟩, h1.trans hx1⟩
  rcases hpsA6 with ⟨⟨hspA6, hx29A6, hx19A6, hx20A6, hx21A6, hx22A6, hx23A6, hx24A6, hx25A6, hx26A6, hx27A6, hx28A6⟩, hx1A6⟩
  rcases hvA6 with ⟨u6_0, u6_1, u6_2, u6_3, u6_4, u6_5, u6_6, u6_7, u6_8, u6_9, u6_10, u6_11,
    u6_12, u6_13, u6_14, u6_15, u6_16, u6_17, u6_18, u6_19, u6_20, u6_21, u6_22, u6_23⟩
  rcases rbA6 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, asv⟩; cases asv
  dsimp only at hspA6 hx29A6 hx19A6 hx20A6 hx21A6 hx22A6 hx23A6 hx24A6 hx25A6 hx26A6 hx27A6 hx28A6 hx1A6
  dsimp only at u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11 u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  cases hspA6.symm
  subst u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11 u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  unfold kgK6ExitMem kgMidRestSpills spDual spU16; flat_sp
  refine enter_seg_block 0x2790 (ctx_kyberKeyGenNeon pl) (kgExtraK6ToK7Atom_sub pl) ?_
  sym_sample_seg kgExtraK6ToK7Atom kgExtraK6ToK7Atom_len kgExtraK6ToK7Atom_norel kgExtraK6ToK7Atom_align hsp16 to 0x14c
  refine bind_regs_code fun rbK7 hrbK7 => ?_; exit_seg 0x2790 0x14c; flat_sp
  prep_sp16 sp [0x7e0, 0x810, 0x820, 0x870, 0x880, 0x910, 0x920] [0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8e0]
  refine step_keccak_block 0x28dc (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK7Atom_sub pl) rfl (by decide)
    fun plSub7 hplSub7 hrcSub7 => ?_
  refine kgK7_ok hsp16 hsp930 p23_0 p23_1 (by rw [hrbK7]) (by rw [hrbK7, hrcSub7]; exact hx20A6) (by rw [hrbK7])
    (by rw [hrbK7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA7 hk7 _ hvA7 => ?_
  refine exit_keccak_block 0x28dc 0x33c hplSub7 ?_
  rcases hk7 with ⟨_, h1_7, _, _, _, _, _, _, h8_7, h9_7, _, _, _, _, _, _, _, h19_7, h20_7, h21_7, h22_7, h23_7, h24_7, h25_7, h26_7, h27_7, h28_7, h29_7, _, hsp_7, _⟩
  rw [hrbK7] at h1_7 h8_7 h9_7 h19_7 h20_7 h21_7 h22_7 h23_7 h24_7 h25_7 h26_7 h27_7 h28_7 h29_7 hsp_7
  have hpsA7 : KgPostSqzRegs pl sp c rbA7 :=
    ⟨⟨hsp_7, h29_7.trans hx29A6, h19_7.trans hx19A6, h20_7.trans hx20A6, h21_7.trans hx21A6, h22_7.trans hx22A6,
      h23_7.trans hx23A6, h24_7.trans hx24A6, h25_7.trans hx25A6, h26_7.trans hx26A6, h27_7.trans hx27A6, h28_7.trans hx28A6⟩,
     h1_7.trans hx1A6⟩
  rcases hpsA7 with ⟨⟨hspA7, hx29A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, hx26A7, hx27A7, hx28A7⟩, hx1A7⟩
  rcases hvA7 with ⟨u7_0, u7_1, u7_2, u7_3, u7_4, u7_5, u7_6, u7_7, u7_8, u7_9, u7_10, u7_11, u7_12, u7_13, u7_14, u7_15, u7_16, u7_17⟩
  rcases rbA7 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bsv⟩; cases bsv
  dsimp only at hspA7 hx29A7 hx19A7 hx20A7 hx21A7 hx22A7 hx23A7 hx24A7 hx25A7 hx26A7 hx27A7 hx28A7 hx1A7 h8_7 h9_7
  dsimp only at u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  cases hspA7.symm; subst h8_7 h9_7 hx25A7 hx27A7
  subst u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  have hu84 := ptsToUninit_eq_uninit8Range (sp := sp) 0x5bd0 84 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu84
  unfold kgK7ExitMem kgK7Mem; flat_sp; pull_sp sp [0x5bd0]; rw [hu84]; clear hu84; flat_sp
  refine enter_seg_block 0x2c18 (ctx_kyberKeyGenNeon pl) (kgExtraSqueeze1Atom_sub pl) ?_
  sym_sample_seg_safe kgExtraSqueeze1Atom kgExtraSqueeze1Atom_len kgExtraSqueeze1Atom_norel kgExtraSqueeze1Atom_align hsp16 to 0x1a8
  sym_step; refine bind_regs_code fun rbSqz hrbSqz => ?_; exit_seg 0x2c18 0x1bc; flat_sp
  simp only [lane64_simdZip1_2d, lane64_simdZip2_2d, lane64_dualLane, lane64_zext64_fin0,
    Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
  pull_sp8_group sp 0x5bd0 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5bd0 (keccakF1600 p01_0) ∗ _))) post
  rw [fold_rate21LanesAt, hb0_succ.2]
  pull_sp8_group sp 0x5c78 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5c78 (keccakF1600 p01_1) ∗ _))) post
  rw [fold_rate21LanesAt, hb1_succ.2]
  pull_sp8_group sp 0x5d20 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5d20 (keccakF1600 p23_0) ∗ _))) post
  rw [fold_rate21LanesAt, hb2_succ.2]
  pull_sp8_group sp 0x5dc8 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5dc8 (keccakF1600 p23_1) ∗ _))) post
  rw [fold_rate21LanesAt, hb3_succ.2]
  have hpsSqz : KgPostSqzRegs pl sp c rbSqz := by
    rw [hrbSqz]; exact ⟨⟨rfl, hx29A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, rfl, hx26A7, rfl, hx28A7⟩, hx1A7⟩
  have hcnts : ∀ s0 s1 s2 s3, cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 =
      (ptsTo (sp + 0x61d0#64) .full (leBytes64 (BitVec.ofNat 64 s0)) ∗
       ptsTo (sp + 0x61d8#64) .full (leBytes64 (BitVec.ofNat 64 s1)) ∗
       ptsTo (sp + 0x61e0#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
       ptsTo (sp + 0x61e8#64) .full (leBytes64 (BitVec.ofNat 64 s3))) :=
    fun s0 s1 s2 s3 => cnts4_sp_eq sp 0x61d0 s0 s1 s2 s3
  rw [hcnts d0 d1 d2 d3, slots4_0950_eq sp h0 h1 h2 h3]; flat_sp
  pull_sp_group sp [0x0950, 0x0b70, 0x0d90, 0x0fb0]; rw [← slots4_0950_eq sp h0 h1 h2 h3]
  pull_sp_group sp [0x5bd0, 0x5c78, 0x5d20, 0x5dc8]; rw [fold_sqz4_168_kg]
  pull_sp_group sp [0x61d0, 0x61d8, 0x61e0, 0x61e8]; rw [← hcnts d0 d1 d2 d3]
  refine hrej2.run hsp16 hsp_bnd (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    hinv.1.sampled_le_256 hinv.2.1.sampled_le_256 hinv.2.2.1.sampled_le_256 hinv.2.2.2.sampled_le_256
    hinv.1.1 hinv.2.1.1 hinv.2.2.1.1 hinv.2.2.2.1
    (by rw [hrbSqz]) (by rw [hrbSqz]) (by rw [hrbSqz]; exact hx26A7)
    (by rw [hrbSqz]; exact hx19A7) (by rw [hrbSqz]; exact hx23A7) (by rw [hrbSqz]; exact hx24A7)
    fun rbW hkW hr0 hr1 hr2 hr3 => ?_
  rw [AtomSep.sepConj_left_comm (cnts4 _ _ _ _ _)]
  refine bupd_sqz4_168_to_uninit_kg (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) ?_
  have hpsW := kgPostSqzRegs_of_wrapKeep hpsSqz hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hcnts]; flat_sp
  prep_sp16_flat sp [] [0x450, 0x6c0, 0x740, 0x750, 0x770, 0x790, 0x7a0, 0x8e0]
  pull_sp_group sp [0x420, 0x430, 0x440, 0x460, 0x470, 0x480, 0x4a0, 0x680, 0x6d0, 0x6f0, 0x700, 0x7c0, 0x800, 0x840, 0x850, 0x860, 0x8d0, 0x900, 0x930, 0x940]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbW ∗ (clamp2ReadKg sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  pull_sp_group sp [0x450, 0x6c0, 0x740, 0x750, 0x770, 0x790, 0x7a0, 0x8e0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbW ∗ (clamp2WriteUninitKg sp ∗ _))) post
  pull_sp_group sp [0x61d0, 0x61d8, 0x61e0, 0x61e8]; rw [← hcnts]
  refine enter_clamp2_block 0x30f4 (ctx_kyberKeyGenNeon pl) (kgClamp2Atom_sub pl) ?_
  refine kgClamp2_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1.1 hpsW.1.2.2.2.2.2.2.2.2.2.2.2
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_) (fun rbM' hkM hsimdM hltM _ _ _ _ => ?_)
  · refine exit_clamp2_done_block 0x30f4 0xdc ?_
    rw [show extra + 2 + 1 = extra + 3 from rfl, ← parseRej12Candidates_shake128FirstBlocks_succ,
        show extra + 3 + 1 = (extra + 1) + 3 by omega] at hc0 hc1 hc2 hc3
    unfold clamp2WrittenKg clamp2ReadKg; flat_sp
    prep_sp16 sp [] [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940]
    have hm : uninit16Range sp 0x110 132 = kgScratchUninit sp := by
      rw [kgScratchUninit, show (0x0840 : Nat) = 16 * 132 from rfl, ptsToUninit_eq_uninit16Range (sp := sp) 0x110 132 (by decide)]
    simp only [uninit16Range, Nat.reduceAdd] at hm; rw [hm]
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontDone rbD _ _ _ _ (kgPostSqzRegs_of_clampKeep hpsW hkD) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp2_more_block 0x30f4 0xce8 (by decide) ?_
    have hp0_eq : keccakF1600 p01_0 = keccakPermuteN ((extra + 1) + 2) s0_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs0]; exact hb0_succ.1
    have hp1_eq : keccakF1600 p01_1 = keccakPermuteN ((extra + 1) + 2) s1_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs1]; exact hb1_succ.1
    have hp2_eq : keccakF1600 p23_0 = keccakPermuteN ((extra + 1) + 2) s2_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs2]; exact hb2_succ.1
    have hp3_eq : keccakF1600 p23_1 = keccakPermuteN ((extra + 1) + 2) s3_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs3]; exact hb3_succ.1
    have hvM' : kgExtraHdrVState rbM' (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) := by
      rw [← hp0_eq, ← hp1_eq, ← hp2_eq, ← hp3_eq]; unfold kgExtraHdrVState
      rw [hsimdM, hsimdW, hrbSqz]; dsimp +zetaDelta only [clamp2Simd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold clamp2WrittenKg clamp2ReadKg; rw [hsimdW, hrbSqz]; dsimp only
    rw [show extra + 2 + 1 = extra + 3 by omega] at hltM
    rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq]; flat_sp
    prep_sp16 sp [0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x4a0, 0x680, 0x690, 0x6a0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0, 0x7c0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940] [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x490, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x6b0, 0x720, 0x730, 0x780, 0x7b0, 0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0]
    change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbM' ∗
      (kgExtraHdrSpills sp (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) ∗ _))) post
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontMore rbM' _ _ _ _ _ _ _ _ (kgPostSqzRegs_of_clampKeep hpsW hkM) hvM' hltM
        ⟨rej_extra1_clamped c 0 extra hinv.1 rfl, rej_extra1_clamped c 1 extra hinv.2.1 rfl,
         rej_extra1_clamped c 2 extra hinv.2.2.1 rfl, rej_extra1_clamped c 3 extra hinv.2.2.2 rfl⟩)

/-- Discharges `KgSampleKeccak3Spec` (`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`). -/
theorem kg_sample_keccak3_ok : KgSampleKeccak3Spec :=
  ⟨kgMidV, kgMidSpills, kg_refill_preK6_ok, kg_refill_postK6_ok⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3
