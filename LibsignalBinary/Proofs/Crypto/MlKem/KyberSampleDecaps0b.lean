/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Decaps `SampleNTT` Initial Absorb `K0..K3` (`KyberSampleDecaps0b`)

Steps `kyberDecapsNeonAtom` from `+0x4144` (`ROW_BODY` entry) to `+0x5058` (`K3_TO_K4` entry),
discharging `memset(2176)`, `memset(712)`, and inline `Keccak-f[1600]` loops `decK0..decK3`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0b

open Arm64 (word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakAbsorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap ptsToUninit_eq_uninit16Range
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memset_uninit
  enter_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128InitState keccakF1600_shake128InitState
  hw_rho_lane0 hw_rho_lane1 hw_rho_lane2 hw_rho_lane3
  hw_lane4_pair01 hw_lane4_pair23 hw_lane20_fneg hw_lane_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec (
  decK0Atom decK0Atom_sub decK0ExitMem decK0_ok
  decK1Atom decK1Atom_sub decK1ExitMem decK1VState decK1_ok
  decK2Atom decK2Atom_sub decK2ExitMem decK2_ok
  decK3Atom decK3Atom_sub decK3ExitMem decK3VState decK3_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (
  spDual spU16 hw_ins_b0_i hw_lane5_pair23_zip2
  rw_head_ptsTo128 rw_group_head_ptsTo128 cnts4_zero_of_two128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (
  KyberSampleDecapsPlacement DecapsSampleCtx DecRowRegs decRowConsts decRowScratchUninit
)

attribute [local irreducible] keccakF1600 keccakAbsorb

/-! ## 1. Callee-Saved GPR Invariant & Sub-Atoms `1201..1206` -/

/-- Callee-saved GPR invariant maintained from `+0x4168` through `+0x5800`. -/
@[expose] def DecMidRegs (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = pl.atomAddr keccakRcAtom.id ∧ rb.x20 = sp + 0x7058#64 ∧
  rb.x21 = BitVec.ofNat 64 i ∧ rb.x22 = sp + 0x10c0#64 ∧
  rb.x23 = (sp + 0x6f50#64) + 11#64 ∧ rb.x24 = sp + 0x6750#64 ∧
  rb.x25 = 256#64 ∧ rb.x26 = sp + 0x6f50#64 ∧ rb.x27 = 544#64 ∧ rb.x29 = fp

theorem DecMidRegs.of_calleeSaved {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : DecMidRegs pl sp fp i rb) (hcs : CalleeSavedPreserved rb rb') :
    DecMidRegs pl sp fp i rb' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨hcs.sp_eq.trans h0, hcs.x19_eq.trans h1, hcs.x20_eq.trans h2,
         hcs.x21_eq.trans h3, hcs.x22_eq.trans h4, hcs.x23_eq.trans h5,
         hcs.x24_eq.trans h6, hcs.x25_eq.trans h7, hcs.x26_eq.trans h8,
         hcs.x27_eq.trans h9, hcs.x29_eq.trans h10⟩

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off kyberDecapsNeonAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem dec_reloc_4164 : relocSiteAt kyberDecapsNeonAtom.relocs 0x4164 = some ⟨0x4164, .call26, .sym "memset" false, 0⟩ := rfl
set_option maxRecDepth 8000 in
private theorem dec_w0_4164 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x4164) &&& 0xfc000000#32 = 0x94000000#32 := fast_call26_word
private theorem dec_reloc_491c : relocSiteAt kyberDecapsNeonAtom.relocs 0x491c = some ⟨0x491c, .call26, .sym "memset" false, 0⟩ := rfl
set_option maxRecDepth 8000 in
private theorem dec_w0_491c : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0x491c) &&& 0xfc000000#32 = 0x94000000#32 := fast_call26_word

local macro "def_dec_sub0b" nm:ident id:num off:num len:num : command => do
  let lenNm := Lean.mkIdent (nm.getId.appendAfter "_len")
  let nrNm := Lean.mkIdent (nm.getId.appendAfter "_norel")
  let alNm := Lean.mkIdent (nm.getId.appendAfter "_align")
  let subNm := Lean.mkIdent (nm.getId.appendAfter "_sub")
  `(@[expose] def $nm : CodeAtom := subAtom $id (slice_atom_bytes% kyberDecapsNeonAtom $off $len)
    theorem $lenNm : ($nm).bytes.length = $len := by
      rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
    theorem $nrNm : ($nm).relocs = [] := rfl
    theorem $alNm : Nat.max ($nm).align 4 % 4 = 0 := rfl
    set_option maxRecDepth 8000 in
    theorem $subNm (pl : LinkPlacement) :
        CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
          CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 $off)) := by
      rw [show $nm = subAtom $id ($nm).bytes from rfl]
      exact codeAtomLoaded_subslice_noRelocs (start := $off) (len := $len)
        kyberDecapsNeonAtom_bytes_len fast_slice_eq (by decide) (by decide)
        rfl (by decide) rfl)

def_dec_sub0b decPreMemset1Atom 1201 0x4144 0x20
def_dec_sub0b decPreK0Atom 1202 0x4168 0x88
def_dec_sub0b decK0ToK1Atom 1203 0x4508 0xcc
def_dec_sub0b decPreMemset2Atom 1204 0x48d0 0x4c
def_dec_sub0b decPostMemset2Atom 1205 0x4920 0x68
def_dec_sub0b decK2ToK3Atom 1206 0x4ca0 0x74

@[expose] def decAfterK1Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  spDual sp 0x360 s0_0 s1_0 0 ∗ spDual sp 0x370 s0_0 s1_0 18 ∗ spDual sp 0x380 s0_0 s1_0 20 ∗
  spDual sp 0x410 s0_0 s1_0 15 ∗ spDual sp 0x420 s0_0 s1_0 10 ∗ spDual sp 0x430 s0_0 s1_0 16 ∗
  spDual sp 0x440 s0_0 s1_0 5 ∗ spDual sp 0x450 s0_0 s1_0 17 ∗ spDual sp 0x460 s0_0 s1_0 11 ∗
  spDual sp 0x470 s0_0 s1_0 6 ∗ spDual sp 0x480 s0_0 s1_0 12 ∗ spDual sp 0x490 s0_0 s1_0 14 ∗
  spDual sp 0x530 s0_0 s1_0 21 ∗ spDual sp 0x610 s2_0 s3_0 1 ∗ spDual sp 0x620 s2_0 s3_0 7 ∗
  spDual sp 0x640 s2_0 s3_0 9 ∗ spDual sp 0x650 s0_0 s1_0 1 ∗ spDual sp 0x660 s0_0 s1_0 2 ∗
  spDual sp 0x670 s0_0 s1_0 8 ∗ spDual sp 0x680 s0_0 s1_0 9 ∗ spDual sp 0x6d0 s0_0 s1_0 7 ∗
  spDual sp 0x6e0 s0_0 s1_0 13 ∗ spDual sp 0x6f0 s0_0 s1_0 19 ∗ spDual sp 0x700 s0_0 s1_0 4 ∗
  spDual sp 0x7c0 s2_0 s3_0 4 ∗ spDual sp 0x870 s0_0 s1_0 23 ∗ spDual sp 0x880 s0_0 s1_0 3 ∗
  spDual sp 0x910 s0_0 s1_0 22 ∗ spDual sp 0x9b0 s0_0 s1_0 24 ∗ spU16 sp 0x110 ∗ spU16 sp 0x120 ∗
  spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗
  spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗
  spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗
  spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗
  spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x320 ∗
  spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗
  spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗
  spU16 sp 0x400 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗ spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗
  spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x520 ∗
  spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗
  spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗
  spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x630 ∗ spU16 sp 0x690 ∗
  spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x710 ∗ spU16 sp 0x720 ∗
  spU16 sp 0x730 ∗ spU16 sp 0x740 ∗ spU16 sp 0x750 ∗ spU16 sp 0x760 ∗ spU16 sp 0x770 ∗
  spU16 sp 0x780 ∗ spU16 sp 0x790 ∗ spU16 sp 0x7a0 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7d0 ∗
  spU16 sp 0x7e0 ∗ spU16 sp 0x7f0 ∗ spU16 sp 0x800 ∗ spU16 sp 0x810 ∗ spU16 sp 0x830 ∗
  spU16 sp 0x850 ∗ spU16 sp 0x890 ∗ spU16 sp 0x8a0 ∗ spU16 sp 0x8b0 ∗ spU16 sp 0x8c0 ∗
  spU16 sp 0x8d0 ∗ spU16 sp 0x8e0 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x920 ∗
  spU16 sp 0x930 ∗ spU16 sp 0x940 ∗ spU16 sp 0x950 ∗ spU16 sp 0x960 ∗ spU16 sp 0x970 ∗
  spU16 sp 0x980 ∗ spU16 sp 0x990 ∗ spU16 sp 0x9a0 ∗ spU16 sp 0x9c0 ∗ spU16 sp 0x9d0 ∗
  spU16 sp 0x9e0 ∗ spU16 sp 0x9f0

@[expose] def decAfterK3Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  let s0_1 := keccakF1600 s0_0; let s1_1 := keccakF1600 s1_0
  let s0_2 := keccakF1600 s0_1; let s1_2 := keccakF1600 s1_1
  spDual sp 0x120 s0_1 s1_1 20 ∗ spDual sp 0x240 s0_1 s1_1 0 ∗ spDual sp 0x250 s0_1 s1_1 10 ∗
  spDual sp 0x260 s0_1 s1_1 5 ∗ spDual sp 0x270 s0_1 s1_1 15 ∗ spDual sp 0x280 s0_1 s1_1 16 ∗
  spDual sp 0x290 s0_1 s1_1 6 ∗ spDual sp 0x2a0 s0_1 s1_1 11 ∗ spDual sp 0x2b0 s0_1 s1_1 12 ∗
  spDual sp 0x2c0 s0_1 s1_1 7 ∗ spDual sp 0x2d0 s0_1 s1_1 18 ∗ spDual sp 0x2e0 s0_1 s1_1 13 ∗
  spDual sp 0x2f0 s0_1 s1_1 14 ∗ spDual sp 0x300 s2_0 s3_0 0 ∗ spDual sp 0x310 s2_0 s3_0 20 ∗
  spDual sp 0x320 s2_0 s3_0 5 ∗ spDual sp 0x330 s2_0 s3_0 2 ∗ spDual sp 0x340 s2_0 s3_0 6 ∗
  spDual sp 0x350 s2_0 s3_0 3 ∗ spDual sp 0x360 s0_0 s1_0 0 ∗ spDual sp 0x370 s0_0 s1_0 18 ∗
  spDual sp 0x380 s0_0 s1_0 20 ∗ spDual sp 0x390 s2_0 s3_0 15 ∗ spDual sp 0x3a0 s2_0 s3_0 10 ∗
  spDual sp 0x3b0 s2_0 s3_0 16 ∗ spDual sp 0x3c0 s2_0 s3_0 17 ∗ spDual sp 0x3d0 s2_0 s3_0 11 ∗
  spDual sp 0x3e0 s2_0 s3_0 12 ∗ spDual sp 0x3f0 s2_0 s3_0 18 ∗ spDual sp 0x400 s2_0 s3_0 13 ∗
  spDual sp 0x410 s0_0 s1_0 15 ∗ spDual sp 0x420 s0_0 s1_0 10 ∗ spDual sp 0x430 s0_0 s1_0 16 ∗
  spDual sp 0x440 s0_0 s1_0 5 ∗ spDual sp 0x450 s0_0 s1_0 17 ∗ spDual sp 0x460 s0_0 s1_0 11 ∗
  spDual sp 0x470 s0_0 s1_0 6 ∗ spDual sp 0x480 s0_0 s1_0 12 ∗ spDual sp 0x490 s0_0 s1_0 14 ∗
  spDual sp 0x520 s2_0 s3_0 21 ∗ spDual sp 0x530 s0_0 s1_0 21 ∗ spDual sp 0x550 s0_1 s1_1 1 ∗
  spDual sp 0x560 s0_1 s1_1 2 ∗ spDual sp 0x570 s0_1 s1_1 3 ∗ spDual sp 0x580 s0_1 s1_1 8 ∗
  spDual sp 0x590 s0_1 s1_1 9 ∗ spDual sp 0x5f0 s0_1 s1_1 17 ∗ spDual sp 0x600 s0_1 s1_1 19 ∗
  spDual sp 0x610 s2_0 s3_0 1 ∗ spDual sp 0x620 s2_0 s3_0 7 ∗ spDual sp 0x630 s2_0 s3_0 8 ∗
  spDual sp 0x640 s2_0 s3_0 9 ∗ spDual sp 0x650 s0_0 s1_0 1 ∗ spDual sp 0x660 s0_0 s1_0 2 ∗
  spDual sp 0x670 s0_0 s1_0 8 ∗ spDual sp 0x680 s0_0 s1_0 9 ∗ spDual sp 0x6a0 s0_1 s1_1 4 ∗
  spDual sp 0x6b0 s2_0 s3_0 19 ∗ spDual sp 0x6c0 s2_0 s3_0 14 ∗ spDual sp 0x6d0 s0_0 s1_0 7 ∗
  spDual sp 0x6e0 s0_0 s1_0 13 ∗ spDual sp 0x6f0 s0_0 s1_0 19 ∗ spDual sp 0x700 s0_0 s1_0 4 ∗
  spDual sp 0x710 s2_0 s3_0 22 ∗ spDual sp 0x720 s0_2 s1_2 5 ∗ spDual sp 0x770 s0_2 s1_2 6 ∗
  spDual sp 0x7c0 s2_0 s3_0 4 ∗ spDual sp 0x850 s2_0 s3_0 23 ∗ spDual sp 0x880 s0_0 s1_0 3 ∗
  spDual sp 0x910 s0_0 s1_0 22 ∗ spDual sp 0x990 s2_0 s3_0 24 ∗ spDual sp 0x9a0 s0_2 s1_2 3 ∗
  spDual sp 0x9e0 s0_2 s1_2 2 ∗ spDual sp 0x9f0 s0_2 s1_2 4 ∗ spU16 sp 0x110 ∗ spU16 sp 0x1a0 ∗
  spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗
  spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x4a0 ∗
  spU16 sp 0x4b0 ∗ spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗ spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗
  spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x540 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗
  spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x690 ∗ spU16 sp 0x730 ∗
  spU16 sp 0x740 ∗ spU16 sp 0x750 ∗ spU16 sp 0x760 ∗ spU16 sp 0x780 ∗ spU16 sp 0x790 ∗
  spU16 sp 0x7a0 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7d0 ∗ spU16 sp 0x7e0 ∗ spU16 sp 0x7f0 ∗
  spU16 sp 0x800 ∗ spU16 sp 0x810 ∗ spU16 sp 0x830 ∗ spU16 sp 0x870 ∗ spU16 sp 0x890 ∗
  spU16 sp 0x8a0 ∗ spU16 sp 0x8b0 ∗ spU16 sp 0x8c0 ∗ spU16 sp 0x8d0 ∗ spU16 sp 0x8e0 ∗
  spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x920 ∗ spU16 sp 0x930 ∗ spU16 sp 0x940 ∗
  spU16 sp 0x950 ∗ spU16 sp 0x960 ∗ spU16 sp 0x970 ∗ spU16 sp 0x980 ∗ spU16 sp 0x9b0 ∗
  spU16 sp 0x9c0 ∗ spU16 sp 0x9d0

/-! ## 2. Phase A (`+0x4144 -> +0x48d0`): `memset(2176)` + `decK0` + `decK1` -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
theorem dec_k01_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dq108 : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i : Nat} (hi : i < 4) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hregs : DecRowRegs pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      let s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)
      let s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)
      let s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)
      let s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)
      DecMidRegs pl sp fp i rb' →
      decK1VState rb' s2_0 s3_0 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x48d0#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗
           decAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
           cnts4 (sp + 0x6750#64) 0 0 0 0 ∗
           ptsTo (sp + 0x10c0#64) .full (List.replicate 2176 0#8) ∗
           ptsToUninit (sp + 0x7770#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4144#64)
      (ctx ∗ (regsOwn rb ∗
        (decRowConsts sp dq108 rho ∗
         decRowScratchUninit sp ∗
         ptsToUninit (sp + 0x6750#64) 32 ∗
         ptsToUninit (sp + 0x10c0#64) 2176 ∗
         ptsToUninit (sp + 0x7770#64) 2016 ∗ R))) post := by
  have hspA00 : sp.toNat + 0xa00 ≤ 2 ^ 64 := by omega
  have h6750 : ptsToUninit (sp + 0x6750#64) 32 =
      (ptsToUninit (sp + 0x6750#64) 16 ∗ ptsToUninit (sp + 0x6760#64) 16) := by
    simpa [KyberSampleStep0.uninit16Range] using ptsToUninit_eq_uninit16Range (sp := sp) 0x6750 2 (by decide)
  rw [h6750]
  rcases hregs with ⟨hsp, hx1, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx29; cases hsp.symm; flat_sp
  refine enter_seg_block 0x4144 hctx.code (decPreMemset1Atom_sub pl) ?_
  sym_sample_seg decPreMemset1Atom decPreMemset1Atom_len decPreMemset1Atom_norel decPreMemset1Atom_align hsp16 to 0x20
  refine bind_regs_code fun rbM1 hrbM1 => ?_
  exit_seg 0x4144 0x20; flat_sp
  pull_sp_group sp [0x6750, 0x6760]; rw [cnts4_zero_of_two128 sp 0x6750 0x6760]; pull_sp sp [0x10c0]
  refine step_sample_memset_uninit hctx.code hctx.memset hpl.sym_memset hpl.ven_4164
    dec_reloc_4164 dec_w0_4164 rfl (by rw [hrbM1]; exact hsp16)
    (by rw [hrbM1]) (by rw [hrbM1]; rfl) (by rw [hrbM1]; rfl)
    (sp_off_no_wrap hspBnd (by decide)) fun rbP0 hcsM1 _ => ?_
  have hmidP0 : DecMidRegs pl sp fp i rbP0 :=
    DecMidRegs.of_calleeSaved (by rw [hrbM1]; exact ⟨rfl, hx19, hx20, hx1, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩) hcsM1
  rcases hmidP0 with ⟨hspP0, hx19P0, hx20P0, hx21P0, hx22P0, hx23P0, hx24P0, hx25P0, hx26P0, hx27P0, hx29P0⟩
  clear hcsM1 hrbM1
  rcases rbP0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv_⟩; cases sv_
  dsimp only at hspP0 hx19P0 hx20P0 hx21P0 hx22P0 hx23P0 hx24P0 hx25P0 hx26P0 hx27P0 hx29P0
  cases hspP0.symm; subst hx21P0
  unfold decRowConsts decRowScratchUninit; flat_sp
  refine enter_seg_block 0x4168 hctx.code (decPreK0Atom_sub pl) ?_
  sym_sample_seg decPreK0Atom decPreK0Atom_len decPreK0Atom_norel decPreK0Atom_align hsp16 to 0x88
  refine bind_regs_code fun rbK0 hrbK0 => ?_
  exit_seg 0x4168 0x88; flat_sp
  prep_sp16 sp [0x6d0] [0x650, 0x660, 0x670, 0x680, 0x6e0, 0x6f0, 0x700, 0x880, 0x9f0]
  refine rw_group_head_ptsTo128 (hw_lane_zero rho i 0 1 7 (by decide) (by decide) (by decide)) ?_
  refine step_keccak_block 0x41f0 hctx.code hctx.keccakRc (decK0Atom_sub pl) rfl (by decide)
    fun plSub0 hplSub0 hrcSub0 => ?_
  refine decK0_ok hsp16 hspA00 (shake128InitState rho i 0) (shake128InitState rho i 1)
    (by rw [hrbK0]) (by rw [hrbK0, hrcSub0]; exact hx19P0) (by rw [hrbK0])
    (by
      rw [hrbK0]
      refine ⟨hw_rho_lane0 rho i 0 1, hw_rho_lane1 rho i 0 1, hw_rho_lane2 rho i 0 1, hw_rho_lane3 rho i 0 1,
        by dsimp +zetaDelta only; rw [hw_ins_b0_i hi]; exact hw_lane4_pair01 rho hi,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw_lane20_fneg rho i 0 1, ?_, ?_, ?_, ?_⟩
      all_goals exact hw_lane_zero rho i 0 1 _ (by decide) (by decide) (by decide))
    fun rbA0 hk0 _ hvA0 => ?_
  refine exit_keccak_block 0x41f0 0x318 hplSub0 ?_
  rw [keccakF1600_shake128InitState hrho i 0, keccakF1600_shake128InitState hrho i 1] at hvA0 ⊢
  set s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)
  set s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)
  have hmidA0 : DecMidRegs pl sp fp i rbA0 := by
    rcases hk0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK0] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19P0, h20.trans hx20P0, h21, h22.trans hx22P0, h23.trans hx23P0,
           h24.trans hx24P0, h25.trans hx25P0, h26.trans hx26P0, h27.trans hx27P0, h29.trans hx29P0⟩
  rcases hmidA0 with ⟨hspA0, hx19A0, hx20A0, hx21A0, hx22A0, hx23A0, hx24A0, hx25A0, hx26A0, hx27A0, hx29A0⟩
  rcases hvA0 with ⟨hv0_0, hv0_1, hv0_2, hv0_3, hv0_4, hv0_5, hv0_6, hv0_8, hv0_9, hv0_10, hv0_11, hv0_12,
    hv0_13, hv0_14, hv0_15, hv0_16, hv0_17, hv0_18, hv0_19, hv0_20, hv0_21, hv0_22, hv0_23, hv0_24⟩
  clear hk0 hrbK0
  rcases rbA0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, asv⟩; cases asv
  dsimp only at hspA0 hx19A0 hx20A0 hx21A0 hx22A0 hx23A0 hx24A0 hx25A0 hx26A0 hx27A0 hx29A0
  dsimp only at hv0_0 hv0_1 hv0_2 hv0_3 hv0_4 hv0_5 hv0_6 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12
  dsimp only at hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  cases hspA0.symm
  subst hv0_0 hv0_1 hv0_2 hv0_3 hv0_4 hv0_5 hv0_6 hv0_8 hv0_9 hv0_10 hv0_11 hv0_12
  subst hv0_13 hv0_14 hv0_15 hv0_16 hv0_17 hv0_18 hv0_19 hv0_20 hv0_21 hv0_22 hv0_23 hv0_24
  unfold decK0ExitMem; flat_sp; pull_sp sp [0x9e0]
  refine rw_head_ptsTo128 (hw_ins_b0_i hi) ?_
  refine enter_seg_block 0x4508 hctx.code (decK0ToK1Atom_sub pl) ?_
  sym_sample_seg decK0ToK1Atom decK0ToK1Atom_len decK0ToK1Atom_norel decK0ToK1Atom_align hsp16 to 0xcc
  refine bind_regs_code fun rbK1 hrbK1 => ?_
  exit_seg 0x4508 0xcc; flat_sp
  pull_sp sp [0x620]; refine rw_head_ptsTo128 (hw_lane_zero rho i 2 3 7 (by decide) (by decide) (by decide)) ?_
  pull_sp sp [0x640]; refine rw_head_ptsTo128 (hw_lane_zero rho i 2 3 9 (by decide) (by decide) (by decide)) ?_
  pull_sp sp [0x7c0]; refine rw_head_ptsTo128 (hw_lane4_pair23 rho hi) ?_
  prep_sp16 sp [0x620, 0x640, 0x7c0] [0x610, 0x630, 0x6b0, 0x6c0, 0x850, 0x990, 0x9f0]
  refine step_keccak_block 0x45d4 hctx.code hctx.keccakRc (decK1Atom_sub pl) rfl (by decide)
    fun plSub1 hplSub1 hrcSub1 => ?_
  refine decK1_ok hsp16 hspA00 (shake128InitState rho i 2) (shake128InitState rho i 3)
    (by rw [hrbK1]) (by rw [hrbK1, hrcSub1]; exact hx19A0) (by rw [hrbK1])
    (by
      rw [hrbK1]
      refine ⟨hw_rho_lane0 rho i 2 3, hw_rho_lane1 rho i 2 3, hw_rho_lane2 rho i 2 3, hw_rho_lane3 rho i 2 3,
        hw_lane5_pair23_zip2 rho hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hw_lane20_fneg rho i 2 3, ?_, ?_, ?_, ?_⟩
      all_goals exact hw_lane_zero rho i 2 3 _ (by decide) (by decide) (by decide))
    fun rb' hk1 _ hv1 => ?_
  refine exit_keccak_block 0x45d4 0x2fc hplSub1 ?_
  rw [keccakF1600_shake128InitState hrho i 2, keccakF1600_shake128InitState hrho i 3] at hv1 ⊢
  set s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)
  set s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)
  have hmid' : DecMidRegs pl sp fp i rb' := by
    rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK1] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19A0, h20.trans hx20A0, h21.trans hx21A0, h22.trans hx22A0,
           h23.trans hx23A0, h24.trans hx24A0, h25.trans hx25A0, h26.trans hx26A0,
           h27.trans hx27A0, h29.trans hx29A0⟩
  unfold decK1ExitMem; flat_sp
  prep_sp16 sp [0x360, 0x370, 0x380, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x530, 0x610, 0x620, 0x640, 0x650, 0x660, 0x670, 0x680, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x7c0, 0x870, 0x880, 0x910, 0x9b0] [0x110, 0x120, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x630, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x830, 0x850, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x920, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0, 0x9c0, 0x9d0, 0x9e0, 0x9f0]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (decAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  pull_sp_group sp [0x0b0, 0x0c0, 0x0d0, 0x0e0, 0x0f8, 0x100, 0x108, 0x130, 0x140, 0x150, 0x160, 0x170]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (decRowConsts sp dq108 rho ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb' hmid' hv1)

/-! ## 3. Phase B (`+0x48d0 -> +0x5058`): `memset(712)` + `decK2` + `decK3` -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
theorem dec_k23_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    {i : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hmid : DecMidRegs pl sp fp i rb) (hv1 : decK1VState rb s2_0 s3_0)
    (hcont : ∀ rb' : MachineRegs,
      DecMidRegs pl sp fp i rb' →
      decK3VState rb' (keccakF1600 (keccakF1600 s0_0)) (keccakF1600 (keccakF1600 s1_0)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x5058#64)
        (ctx ∗ (regsOwn rb' ∗
          (decAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗
           ptsToUninit (sp + 0x7770#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x48d0#64)
      (ctx ∗ (regsOwn rb ∗
        (decAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         ptsToUninit (sp + 0x7770#64) 2016 ∗ R))) post := by
  have hspA00 : sp.toNat + 0xa00 ≤ 2 ^ 64 := by omega
  have h7770_split : ptsToUninit (sp + 0x7770#64) 2016 =
      (ptsToUninit (sp + 0x7770#64) 1304 ∗ ptsToUninit (sp + 0x7c88#64) 712) := by
    rw [show (2016 : Nat) = 1304 + 712 from rfl, AtomSep.ptsToUninit_add (by decide),
        AtomSep.atomAddr_add_off_add sp 0x7770 1304]
  rw [h7770_split]
  rcases hmid with ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv1 with ⟨hv6, hv23, hv28, hv8, hv20, hv22, hv9, hv15, hv14, hv30, hv26, hv12,
    hv25, hv29, hv4, hv11, hv17, hv16, hv27, hv31, hv18, hv19⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at hv6 hv23 hv28 hv8 hv20 hv22 hv9 hv15 hv14 hv30 hv26 hv12 hv25 hv29 hv4 hv11 hv17 hv16 hv27 hv31 hv18 hv19
  cases hsp.symm
  subst hv6 hv23 hv28 hv8 hv20 hv22 hv9 hv15 hv14 hv30 hv26 hv12 hv25 hv29 hv4 hv11 hv17 hv16 hv27 hv31 hv18 hv19
  unfold decAfterK1Spills spDual spU16; flat_sp
  refine enter_seg_block 0x48d0 hctx.code (decPreMemset2Atom_sub pl) ?_
  sym_sample_seg decPreMemset2Atom decPreMemset2Atom_len decPreMemset2Atom_norel decPreMemset2Atom_align hsp16 to 0x4c
  refine bind_regs_code fun rbM2 hrbM2 => ?_
  exit_seg 0x48d0 0x4c; flat_sp; pull_sp sp [0x7c88]
  refine step_sample_memset_uninit hctx.code hctx.memset hpl.sym_memset hpl.ven_491c
    dec_reloc_491c dec_w0_491c rfl (by rw [hrbM2]; exact hsp16)
    (by rw [hrbM2]) (by rw [hrbM2]; rfl) (by rw [hrbM2]; rfl)
    (sp_off_no_wrap hspBnd (by decide)) fun rbP2 hcsM2 _ => ?_
  refine bupd_uninit_at_tail List.length_replicate rfl ?_
  pull_sp_group sp [0x7770, 0x7c88]; rw [← h7770_split]
  have hmidP2 : DecMidRegs pl sp fp i rbP2 :=
    DecMidRegs.of_calleeSaved (by rw [hrbM2]; exact ⟨rfl, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩) hcsM2
  rcases hmidP2 with ⟨hspP2, hx19P2, hx20P2, hx21P2, hx22P2, hx23P2, hx24P2, hx25P2, hx26P2, hx27P2, hx29P2⟩
  clear hcsM2 hrbM2
  rcases rbP2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bsv⟩; cases bsv
  dsimp only at hspP2 hx19P2 hx20P2 hx21P2 hx22P2 hx23P2 hx24P2 hx25P2 hx26P2 hx27P2 hx29P2; cases hspP2.symm
  refine enter_seg_block 0x4920 hctx.code (decPostMemset2Atom_sub pl) ?_
  sym_sample_seg decPostMemset2Atom decPostMemset2Atom_len decPostMemset2Atom_norel decPostMemset2Atom_align hsp16 to 0x68
  refine bind_regs_code fun rbK2 hrbK2 => ?_
  exit_seg 0x4920 0x68; flat_sp
  prep_sp16 sp [0x6a0] [0x550, 0x560, 0x570, 0x580, 0x590, 0x5f0, 0x600, 0x870, 0x9b0, 0x9f0]
  refine step_keccak_block 0x4988 hctx.code hctx.keccakRc (decK2Atom_sub pl) rfl (by decide)
    fun plSub2 hplSub2 hrcSub2 => ?_
  refine decK2_ok hsp16 hspA00 s0_0 s1_0
    (by rw [hrbK2]) (by rw [hrbK2, hrcSub2]; exact hx19P2) (by rw [hrbK2])
    (by rw [hrbK2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA2 hk2 _ hvA2 => ?_
  refine exit_keccak_block 0x4988 0x318 hplSub2 ?_
  have hmidA2 : DecMidRegs pl sp fp i rbA2 := by
    rcases hk2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK2] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19P2, h20.trans hx20P2, h21.trans hx21P2, h22.trans hx22P2,
           h23.trans hx23P2, h24.trans hx24P2, h25.trans hx25P2, h26.trans hx26P2,
           h27.trans hx27P2, h29.trans hx29P2⟩
  rcases hmidA2 with ⟨hspA2, hx19A2, hx20A2, hx21A2, hx22A2, hx23A2, hx24A2, hx25A2, hx26A2, hx27A2, hx29A2⟩
  rcases hvA2 with ⟨w2_0, w2_1, w2_2, w2_3, w2_4, w2_5, w2_6, w2_7, w2_8, w2_9, w2_10, w2_11, w2_12, w2_13, w2_14, w2_15, w2_16, w2_17, w2_18, w2_19, w2_20, w2_21, w2_22, w2_23⟩
  clear hk2 hrbK2
  rcases rbA2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, csv⟩; cases csv
  dsimp only at hspA2 hx19A2 hx20A2 hx21A2 hx22A2 hx23A2 hx24A2 hx25A2 hx26A2 hx27A2 hx29A2
  dsimp only at w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11 w2_12 w2_13 w2_14 w2_15 w2_16 w2_17 w2_18 w2_19 w2_20 w2_21 w2_22 w2_23
  cases hspA2.symm
  subst w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11 w2_12 w2_13 w2_14 w2_15 w2_16 w2_17 w2_18 w2_19 w2_20 w2_21 w2_22 w2_23
  unfold decK2ExitMem; flat_sp
  refine enter_seg_block 0x4ca0 hctx.code (decK2ToK3Atom_sub pl) ?_
  sym_sample_seg decK2ToK3Atom decK2ToK3Atom_len decK2ToK3Atom_norel decK2ToK3Atom_align hsp16 to 0x74
  refine bind_regs_code fun rbK3 hrbK3 => ?_
  exit_seg 0x4ca0 0x74; flat_sp
  prep_sp16 sp [] [0x720, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x870, 0x980, 0x9a0, 0x9b0, 0x9c0, 0x9d0, 0x9e0, 0x9f0]
  refine step_keccak_block 0x4d14 hctx.code hctx.keccakRc (decK3Atom_sub pl) rfl (by decide)
    fun plSub3 hplSub3 hrcSub3 => ?_
  refine decK3_ok hsp16 hspA00 (keccakF1600 s0_0) (keccakF1600 s1_0)
    (by rw [hrbK3]) (by rw [hrbK3, hrcSub3]; exact hx19A2) (by rw [hrbK3])
    (by rw [hrbK3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rb' hk3 _ hv3 => ?_
  refine exit_keccak_block 0x4d14 0x344 hplSub3 ?_
  have hmid' : DecMidRegs pl sp fp i rb' := by
    rcases hk3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK3] at h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h19.trans hx19A2, h20.trans hx20A2, h21.trans hx21A2, h22.trans hx22A2,
           h23.trans hx23A2, h24.trans hx24A2, h25.trans hx25A2, h26.trans hx26A2,
           h27.trans hx27A2, h29.trans hx29A2⟩
  unfold decK3ExitMem; flat_sp
  prep_sp16 sp [0x120, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x520, 0x530, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x770, 0x7c0, 0x850, 0x880, 0x910, 0x990, 0x9a0, 0x9e0, 0x9f0] [0x110, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x540, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x690, 0x730, 0x740, 0x750, 0x760, 0x780, 0x790, 0x7a0, 0x7b0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x830, 0x870, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x920, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x9b0, 0x9c0, 0x9d0]
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (decAfterK3Spills sp s0_0 s1_0 s2_0 s3_0 ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb' hmid' hv3)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0b
