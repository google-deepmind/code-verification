/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
import ProofLib
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common

/-!
# `SHA3-256(pk)` & Output Packing (`KyberKeyGenPack`)

Proves `kg_trackD_pack_ok : TrackDPackSpec` (`+0x7178 .. +0x7270` of `kyberKeyGenNeonAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenPack

open Arm64 (leBytes64 leBytes128 USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedPreserved Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add Reaches_ptsToUninit_va_bound
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open CryptoGames.SHA3 (sha3_256List sha3_512List)
open CryptoGames.MLKEM (
  Poly zeroPoly polyAdd polyNtt byteEncode sampleNtt sampleMatrixWith
  sampleVecCbd2 vecDotNtt kyber1024KeyPairWith kyber1024KeyPair toByteVec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (bytes32_exists_pair reaches_forget_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx kgHeaderSep
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase (
  kg_drop_take_of_region kg_call_bl_of_region kg_sp_off_len_bound
  reaches_with_kg_code reaches_drop_kg_code reaches_enter_kg_subAtom reaches_exit_kg_subAtom
  step_kg_memcpy_uninit step_kg_keccak2_06_single
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackDPackSpec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length toByteVec_toList_of_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

/-! ## 1. Relocation-Free Sub-Atoms (`+0x7178 .. +0x726c`) -/

private def packRegionBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x7178 0xf8

private theorem packRegionBytes_eq :
    packRegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x7178).take 0xf8 := by decide +kernel

local macro "def_pack_blk" bNm:ident aNm:ident eqNm:ident idx:num start:num len:num rel:num : command => `(
  private def $bNm : List (BitVec 8) := slice_atom_bytes% kyberKeyGenNeonAtom $start $len
  private def $aNm : CodeAtom := subAtom $idx $bNm
  private theorem $eqNm : $bNm = (kyberKeyGenNeonAtom.bytes.drop $start).take $len := by
    rw [show ($start : Nat) = 0x7178 + $rel from rfl,
        kg_drop_take_of_region packRegionBytes_eq (rel := $rel) (len := $len)]; decide +kernel
)

def_pack_blk packBlk1Bytes packBlk1SubAtom packBlk1_eq 7201 0x7178 0x14 0x00
def_pack_blk packBlk2Bytes packBlk2SubAtom packBlk2_eq 7202 0x7190 0x14 0x18
def_pack_blk packBlk3Bytes packBlk3SubAtom packBlk3_eq 7203 0x71a8 0x18 0x30
def_pack_blk packBlk4Bytes packBlk4SubAtom packBlk4_eq 7204 0x71c4 0x18 0x4c
def_pack_blk packBlk5Bytes packBlk5SubAtom packBlk5_eq 7205 0x71e0 0x10 0x68
def_pack_blk packBlk6Bytes packBlk6SubAtom packBlk6_eq 7206 0x71f4 0x30 0x7c
def_pack_blk packBlk7Bytes packBlk7SubAtom packBlk7_eq 7207 0x7228 0x30 0xb0
def_pack_blk packBlk8Bytes packBlk8SubAtom packBlk8_eq 7208 0x725c 0x10 0xe4

/-! ## 2. Pure KeyPair Specification Bridge -/

private theorem range4_map_flatten {α : Type*} (f : Nat → List α) :
    ((List.range 4).map f).flatten = f 0 ++ (f 1 ++ (f 2 ++ f 3)) := by simp [List.range_succ]

private theorem kyber1024KeyPair_eq_of_vec (seed : List.Vector (BitVec 8) 64) :
    let g := sha3_512List (seed.toList.take 32)
    let rho := g.take 32
    let sigma := (g.drop 32).take 32
    let aMat := sampleMatrixWith sampleNtt 4 rho true
    let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
    let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
    let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
    let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
    let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
    let hPk := sha3_256List pk
    let z := (seed.toList.drop 32).take 32
    kyber1024KeyPair seed.toList = (pk, skPke ++ pk ++ hPk ++ z) := by
  intro g rho sigma aMat sHat eHat tHat pk skPke hPk z
  dsimp only [kyber1024KeyPair]
  have hseed : seed.toList.length = 64 := seed.2
  rw [toByteVec_toList_of_length hseed]
  dsimp only [kyber1024KeyPairWith]
  have hrho_len : rho.length = 32 := by simp [rho, g, sha3_512List_length]
  have hz_len : z.length = 32 := by simp [z, hseed]
  have hlen4 (arr : Array Poly) :
      (((List.range 4).map fun i => byteEncode 12 (arr.getD i zeroPoly)).flatten).length = 1536 := by
    rw [range4_map_flatten]; simp only [List.length_append, byteEncode_length]
  have hpk_len : pk.length = 1568 := by dsimp only [pk]; rw [List.length_append, hlen4, hrho_len]
  have hsk_len : (skPke ++ pk ++ hPk ++ z).length = 3168 := by
    simp only [List.length_append, skPke, hlen4, hpk_len, hPk, sha3_256List_length, hz_len]
  exact congrArg₂ Prod.mk (toByteVec_toList_of_length hpk_len) (toByteVec_toList_of_length hsk_len)

/-! ## 3. Main Theorem (`kg_trackD_pack_ok`) -/

attribute [local irreducible] byteEncode KyberKeyGenLoadedCtx sha3_256List sha3_512List kyber1024KeyPair

set_option maxHeartbeats 400000 in
/-- Discharges `TrackDPackSpec` (`+0x7178 → +0x7270`). -/
theorem kg_trackD_pack_ok : TrackDPackSpec := by
  constructor
  intro onExit pl hpl hk dqSeed sp seedPtr outPtr remCap seed rb5 R post
    hsp16 hsp_bnd hrem hrb_sp _hrb_fp hcont
  let d := seed.toList.take 32
  let z := (seed.toList.drop 32).take 32
  let g := sha3_512List d
  let rho := g.take 32
  let sigma := (g.drop 32).take 32
  let aMat := sampleMatrixWith sampleNtt 4 rho true
  let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
  let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
  let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
  let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
  let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
  let hPk := sha3_256List pk
  let sk := skPke ++ pk ++ hPk ++ z
  have hseed_len : seed.toList.length = 64 := seed.2
  have hd_len : d.length = 32 := by simp [d, hseed_len]
  have hz_len : z.length = 32 := by simp [z, hseed_len]
  have hz_eq : z = seed.toList.drop 32 := by dsimp only [z]; exact List.take_of_length_le (by simp [hseed_len])
  have hg_len : g.length = 64 := sha3_512List_length d
  have hrho_len : rho.length = 32 := by simp [rho, hg_len]
  have hrho_take_len : (rho.take 16).length = 16 := by simp [hrho_len]
  have hrho_drop_len : (rho.drop 16).length = 16 := by simp [hrho_len]
  have hskPke_len : skPke.length = 0x600 := by
    dsimp only [skPke]; rw [range4_map_flatten]; simp only [List.length_append, byteEncode_length]
  have hpk_len : pk.length = 0x620 := by
    dsimp only [pk]; rw [List.length_append, range4_map_flatten]
    simp only [List.length_append, byteEncode_length, hrho_len]
  have hhPk_len : hPk.length = 32 := sha3_256List_length pk
  have hsk_len : sk.length = 0xc60 := by simp [sk, hskPke_len, hpk_len, hhPk_len, hz_len]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (Reaches_ptsToUninit_va_bound (ptr := outPtr) (len := 4736) (by decide) fun hout_va => ?_)
  have hout_bnd : outPtr.toNat + 4736 ≤ 2 ^ 64 := by
    have hva_lim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hout_split : ptsToUninit outPtr 4736 =
      (ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620) := by
    rw [show (4736 : Nat) = 0xc60 + 0x620 from rfl, ptsToUninit_add (by decide)]
  have h0040_split : ptsToUninit (sp + 0x0040#64) 0x5210 =
      (ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0950#64) 0x0600 ∗
       ptsToUninit (sp + 0x0f50#64) 0x0620 ∗ ptsToUninit (sp + 0x1570#64) 0x0600 ∗
       ptsToUninit (sp + 0x1b70#64) 0x0620 ∗ ptsToUninit (sp + 0x2190#64) 0x0040 ∗
       ptsToUninit (sp + 0x21d0#64) 0x0020 ∗ ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗
       ptsToUninit (sp + 0x29d0#64) 0x0620 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260) := by
    rw [show (0x5210 : Nat) =
      0x0910 + (0x0600 + (0x0620 + (0x0600 + (0x0620 + (0x0040 + (0x0020 + (0x07e0 + (0x0620 + 0x2260)))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5870_split : ptsToUninit (sp + 0x5870#64) 0x0360 =
      (ptsToUninit (sp + 0x5870#64) 0x0340 ∗ ptsToUninit (sp + 0x5bb0#64) 16 ∗
       ptsToUninit (sp + 0x5bc0#64) 16) := by
    rw [show (0x0360 : Nat) = 0x0340 + (16 + 16) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗ _) (by sep_cancel; exact Entails.refl _)
    (reaches_with_kg_code ?_)
  -- Block 1 + Call 1 (`memcpy(sp + 0x950, sp + 0x5bd0, 0x600)`):
  refine reaches_enter_kg_subAtom (start := 0x7178) (len := 0x14) packBlk1SubAtom rfl packBlk1_eq fun pl1 hlink1 => ?_
  cases rb5; dsimp only at hrb_sp; cases hrb_sp.symm
  sym_steps to 0x14
  refine reaches_exit_kg_subAtom packBlk1SubAtom rfl hlink1 (endOff := 0x718c) (hperm := Entails.refl _) ?_
  rw [hout_split, h0040_split, h5870_split]
  refine step_kg_memcpy_uninit hpl .full skPke (off := 0x718c)
    (dst := sp + 0x0950#64) (src := sp + 0x5bd0#64) (len := 0x600)
    (hpl.veneerAt_none (off := 0x718c)) rfl hsp16 rfl rfl rfl hskPke_len
    (kg_sp_off_len_bound hsp_bnd 0x0950 0x600) (kg_sp_off_len_bound hsp_bnd 0x5bd0 0x600)
    (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb1 hcs1 => ?_)
  have hsp1 : rb1.sp = sp := hcs1.sp_eq; have hx19_1 : rb1.x19 = sp + 0x0950#64 := hcs1.x19_eq
  -- Block 2 + Call 2 (`memcpy(sp + 0xf50, sp + 0x5250, 0x620)`):
  refine reaches_enter_kg_subAtom (start := 0x7190) (len := 0x14) packBlk2SubAtom rfl packBlk2_eq fun pl2 hlink2 => ?_
  cases rb1; dsimp only at hsp1 hx19_1; cases hsp1.symm; subst hx19_1
  sym_steps to 0x14
  refine reaches_exit_kg_subAtom packBlk2SubAtom rfl hlink2 (endOff := 0x71a4) (hperm := Entails.refl _) ?_
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x71a4)
    (dst := sp + 0x0f50#64) (src := sp + 0x5250#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x71a4)) rfl hsp16 rfl rfl rfl hpk_len
    (kg_sp_off_len_bound hsp_bnd 0x0f50 0x620) (kg_sp_off_len_bound hsp_bnd 0x5250 0x620)
    (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb2 hcs2 => ?_)
  have hsp2 : rb2.sp = sp := hcs2.sp_eq; have hx19_2 : rb2.x19 = sp + 0x0950#64 := hcs2.x19_eq
  have hx20_2 : rb2.x20 = 0x620#64 := hcs2.x20_eq
  -- Block 3 + Call 3 (`memcpy(sp + 0x1570, sp + 0x950, 0x600)`):
  refine reaches_enter_kg_subAtom (start := 0x71a8) (len := 0x18) packBlk3SubAtom rfl packBlk3_eq fun pl3 hlink3 => ?_
  cases rb2; dsimp only at hsp2 hx19_2 hx20_2; cases hsp2.symm; subst hx19_2 hx20_2
  sym_steps to 0x18
  refine reaches_exit_kg_subAtom packBlk3SubAtom rfl hlink3 (endOff := 0x71c0) (hperm := Entails.refl _) ?_
  refine step_kg_memcpy_uninit hpl .full skPke (off := 0x71c0)
    (dst := sp + 0x1570#64) (src := sp + 0x0950#64) (len := 0x600)
    (hpl.veneerAt_none (off := 0x71c0)) rfl hsp16 rfl rfl rfl hskPke_len
    (kg_sp_off_len_bound hsp_bnd 0x1570 0x600) (kg_sp_off_len_bound hsp_bnd 0x0950 0x600)
    (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb3 hcs3 => ?_)
  have hsp3 : rb3.sp = sp := hcs3.sp_eq; have hx19_3 : rb3.x19 = sp + 0x0950#64 := hcs3.x19_eq
  have hx20_3 : rb3.x20 = 0x620#64 := hcs3.x20_eq; have hx21_3 : rb3.x21 = sp + 0x1570#64 := hcs3.x21_eq
  -- Block 4 + Call 4 (`memcpy(sp + 0x29d0, sp + 0xf50, 0x620)`):
  refine reaches_enter_kg_subAtom (start := 0x71c4) (len := 0x18) packBlk4SubAtom rfl packBlk4_eq fun pl4 hlink4 => ?_
  cases rb3; dsimp only at hsp3 hx19_3 hx20_3 hx21_3; cases hsp3.symm; subst hx19_3 hx20_3 hx21_3
  sym_steps to 0x18
  refine reaches_exit_kg_subAtom packBlk4SubAtom rfl hlink4 (endOff := 0x71dc) (hperm := Entails.refl _) ?_
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x71dc)
    (dst := sp + 0x29d0#64) (src := sp + 0x0f50#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x71dc)) rfl hsp16 rfl rfl rfl hpk_len
    (kg_sp_off_len_bound hsp_bnd 0x29d0 0x620) (kg_sp_off_len_bound hsp_bnd 0x0f50 0x620)
    (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb4 hcs4 => ?_)
  have hsp4 : rb4.sp = sp := hcs4.sp_eq; have hx19_4 : rb4.x19 = sp + 0x29d0#64 := hcs4.x19_eq
  have hx20_4 : rb4.x20 = 0x620#64 := hcs4.x20_eq; have hx21_4 : rb4.x21 = sp + 0x1570#64 := hcs4.x21_eq
  -- Block 5 + Call 5 (`memcpy(sp + 0x1b70, sp + 0x29d0, 0x620)`):
  refine reaches_enter_kg_subAtom (start := 0x71e0) (len := 0x10) packBlk5SubAtom rfl packBlk5_eq fun pl5 hlink5 => ?_
  cases rb4; dsimp only at hsp4 hx19_4 hx20_4 hx21_4; cases hsp4.symm; subst hx19_4 hx20_4 hx21_4
  sym_steps to 0x10
  refine reaches_exit_kg_subAtom packBlk5SubAtom rfl hlink5 (endOff := 0x71f0) (hperm := Entails.refl _) ?_
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x71f0)
    (dst := sp + 0x1b70#64) (src := sp + 0x29d0#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x71f0)) rfl hsp16 rfl rfl rfl hpk_len
    (kg_sp_off_len_bound hsp_bnd 0x1b70 0x620) (kg_sp_off_len_bound hsp_bnd 0x29d0 0x620)
    (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb5a hcs5a => ?_)
  have hsp5 : rb5a.sp = sp := hcs5a.sp_eq; have hx19_5 : rb5a.x19 = sp + 0x29d0#64 := hcs5a.x19_eq
  have hx20_5 : rb5a.x20 = 0x620#64 := hcs5a.x20_eq
  -- Forget `[sp + 0x0950 .. sp + 0x0f50)` (`skPke`) and split 32-B descriptor slots:
  refine reaches_forget_at hskPke_len (addr := sp + 0x0950#64) ?_
  have h0950_split : ptsToUninit (sp + 0x0950#64) 0x600 =
      (ptsToUninit (sp + 0x0950#64) 8 ∗ ptsToUninit (sp + 0x0958#64) 8 ∗
       ptsToUninit (sp + 0x0960#64) 8 ∗ ptsToUninit (sp + 0x0968#64) 8 ∗
       ptsToUninit (sp + 0x0970#64) 0x5e0) := by
    rw [show (0x600 : Nat) = 8 + (8 + (8 + (8 + 0x5e0))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h0950_split]
  -- Block 6 + Call 6 (`keccak2_136_06(sp + 0x950, sp + 0x5bb0, sp + 0x21d0)`):
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb5a ∗
      ptsToUninit (sp + 0x0950#64) 8 ∗ ptsToUninit (sp + 0x0958#64) 8 ∗
      ptsToUninit (sp + 0x0960#64) 8 ∗ ptsToUninit (sp + 0x0968#64) 8 ∗
      ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_enter_kg_subAtom (start := 0x71f4) (len := 0x30) packBlk6SubAtom rfl packBlk6_eq fun pl6 hlink6 => ?_
  cases rb5a; dsimp only at hsp5 hx19_5 hx20_5; cases hsp5.symm; subst hx19_5 hx20_5
  sym_steps to 0x30
  have hdesc_merge :
      (ptsTo (sp + 0x0950#64) .full (leBytes64 (sp + 0x29d0#64)) ∗
       ptsTo (sp + 0x0958#64) .full (leBytes64 0x620#64) ∗
       ptsTo (sp + 0x0960#64) .full (leBytes64 (sp + 0x29d0#64)) ∗
       ptsTo (sp + 0x0968#64) .full (leBytes64 0x620#64)) =
      ptsTo (sp + 0x0950#64) .full (keccakSlicePairBytes (sp + 0x29d0#64) pk.length (sp + 0x29d0#64) pk.length) := by
    unfold keccakSlicePairBytes; rw [hpk_len]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kg_subAtom packBlk6SubAtom rfl hlink6 (endOff := 0x7224) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn _ ∗
      (ptsTo (sp + 0x0950#64) .full (leBytes64 (sp + 0x29d0#64)) ∗
       ptsTo (sp + 0x0958#64) .full (leBytes64 0x620#64) ∗
       ptsTo (sp + 0x0960#64) .full (leBytes64 (sp + 0x29d0#64)) ∗
       ptsTo (sp + 0x0968#64) .full (leBytes64 0x620#64)) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hdesc_merge]
  refine reaches_forget_at (AtomSep.length_leBytes128 0#128) (addr := sp + 0x5bb0#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 0#128) (addr := sp + 0x5bc0#64) ?_
  have h5bb0_merge : (ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16) =
      ptsToUninit (sp + 0x5bb0#64) 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn _ ∗ KyberKeyGenLoadedCtx pl ∗
      (ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [h5bb0_merge]
  refine step_kg_keccak2_06_single hk .full .full pk (off := 0x7224) (cap := remCap)
    (descPtr := sp + 0x0950#64) (msgPtr := sp + 0x29d0#64)
    (out1 := sp + 0x5bb0#64) (out2 := sp + 0x21d0#64)
    (hpl.veneerAt_none (off := 0x7224)) rfl hsp16 (by omega)
    (by rw [hpk_len]; decide) (by rw [hpk_len]; exact kg_sp_off_len_bound hsp_bnd 0x29d0 0x620)
    rfl rfl rfl (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb6 hcs6 => ?_)
  have hsp6 : rb6.sp = sp := hcs6.sp_eq
  -- Block 7 + Call 7 (`memcpy(outPtr + 0xc60, sp + 0x29d0, 0x620)`):
  rcases bytes32_exists_pair hhPk_len with ⟨vh0, vh1, hhPk_pair⟩
  rcases bytes32_exists_pair hz_len with ⟨vz0, vz1, hz_pair⟩
  have hhdr_pair :
      (ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
       ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr)) =
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr ++ leBytes64 outPtr) := by
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hhPk_split : ptsTo (sp + 0x5bb0#64) .full hPk =
      (ptsTo (sp + 0x5bb0#64) .full (leBytes128 vh0) ∗ ptsTo (sp + 0x5bc0#64) .full (leBytes128 vh1)) := by
    rw [hhPk_pair, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hseed_split : ptsTo seedPtr dqSeed seed.toList =
      (ptsTo seedPtr dqSeed d ∗ ptsTo (seedPtr + 0x20#64) dqSeed (leBytes128 vz0 ++ leBytes128 vz1)) := by
    have hs64 : seed.toList = d ++ (leBytes128 vz0 ++ leBytes128 vz1) := by
      rw [← hz_pair, hz_eq]; exact (List.take_append_drop 32 seed.toList).symm
    rw [hs64, ptsTo_append (by simp [hd_len]), hd_len]
  have h2190_split : ptsToUninit (sp + 0x2190#64) 0x0040 =
      (ptsToUninit (sp + 0x2190#64) 16 ∗ ptsToUninit (sp + 0x21a0#64) 16 ∗
       ptsToUninit (sp + 0x21b0#64) 16 ∗ ptsToUninit (sp + 0x21c0#64) 16) := by
    change ptsToUninit (sp + 0x2190#64) (16 + (16 + (16 + 16))) = _
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold kgHeaderSep
  rw [hhPk_split, hseed_split, h2190_split]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb6 ∗
      (ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
       ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr)) ∗
      ptsTo (sp + 0x5bb0#64) .full (leBytes128 vh0) ∗ ptsTo (sp + 0x5bc0#64) .full (leBytes128 vh1) ∗
      ptsTo (seedPtr + 0x20#64) dqSeed (leBytes128 vz0 ++ leBytes128 vz1) ∗
      ptsToUninit (sp + 0x2190#64) 16 ∗ ptsToUninit (sp + 0x21a0#64) 16 ∗
      ptsToUninit (sp + 0x21b0#64) 16 ∗ ptsToUninit (sp + 0x21c0#64) 16 ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hhdr_pair]
  refine reaches_enter_kg_subAtom (start := 0x7228) (len := 0x30) packBlk7SubAtom rfl packBlk7_eq fun pl7 hlink7 => ?_
  cases rb6; dsimp only at hsp6; cases hsp6.symm
  sym_steps to 0x30
  have hsk_merge :
      (ptsTo (sp + 0x1570#64) .full skPke ∗ ptsTo (sp + 0x1b70#64) .full pk ∗
       ptsTo (sp + 0x2190#64) .full (leBytes128 vh0) ∗ ptsTo (sp + 0x21a0#64) .full (leBytes128 vh1) ∗
       ptsTo (sp + 0x21b0#64) .full (leBytes128 vz0) ∗ ptsTo (sp + 0x21c0#64) .full (leBytes128 vz1)) =
      ptsTo (sp + 0x1570#64) .full sk := by
    have hsk_eq : sk = skPke ++ (pk ++ (leBytes128 vh0 ++ (leBytes128 vh1 ++
        (leBytes128 vz0 ++ leBytes128 vz1)))) := by
      dsimp only [sk]; rw [hhPk_pair, hz_pair]; simp [List.append_assoc]
    rw [hsk_eq, ptsTo_append (bs1 := skPke) (by simp [hskPke_len, hpk_len]),
        ptsTo_append (bs1 := pk) (by simp [hpk_len]), ptsTo_append (bs1 := leBytes128 vh0) (by simp),
        ptsTo_append (bs1 := leBytes128 vh1) (by simp), ptsTo_append (bs1 := leBytes128 vz0) (by simp)]
    simp only [hskPke_len, hpk_len, AtomSep.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kg_subAtom packBlk7SubAtom rfl hlink7 (endOff := 0x7258) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn _ ∗ KyberKeyGenLoadedCtx pl ∗
      (ptsTo (sp + 0x1570#64) .full skPke ∗ ptsTo (sp + 0x1b70#64) .full pk ∗
       ptsTo (sp + 0x2190#64) .full (leBytes128 vh0) ∗ ptsTo (sp + 0x21a0#64) .full (leBytes128 vh1) ∗
       ptsTo (sp + 0x21b0#64) .full (leBytes128 vz0) ∗ ptsTo (sp + 0x21c0#64) .full (leBytes128 vz1)) ∗
      (ptsTo seedPtr dqSeed d ∗ ptsTo (seedPtr + 0x20#64) dqSeed (leBytes128 vz0 ++ leBytes128 vz1)) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hsk_merge, ← hseed_split]
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x7258)
    (dst := outPtr + 0xc60#64) (src := sp + 0x29d0#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x7258)) rfl hsp16 rfl rfl rfl hpk_len
    (kg_sp_off_len_bound hout_bnd 0xc60 0x620) (kg_sp_off_len_bound hsp_bnd 0x29d0 0x620)
    (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb7 hcs7 => ?_)
  have hsp7 : rb7.sp = sp := hcs7.sp_eq; have hx19_7 : rb7.x19 = outPtr := hcs7.x19_eq
  -- Block 8 + Call 8 (`memcpy(outPtr, sp + 0x1570, 0xc60)`):
  refine reaches_enter_kg_subAtom (start := 0x725c) (len := 0x10) packBlk8SubAtom rfl packBlk8_eq fun pl8 hlink8 => ?_
  cases rb7; dsimp only at hsp7 hx19_7; cases hsp7.symm; cases hx19_7.symm
  sym_steps to 0x10
  refine reaches_exit_kg_subAtom packBlk8SubAtom rfl hlink8 (endOff := 0x726c) (hperm := Entails.refl _) ?_
  refine step_kg_memcpy_uninit hpl .full sk (off := 0x726c)
    (dst := outPtr) (src := sp + 0x1570#64) (len := 0xc60)
    (hpl.veneerAt_none (off := 0x726c)) rfl hsp16 rfl rfl rfl hsk_len
    (by omega) (kg_sp_off_len_bound hsp_bnd 0x1570 0xc60)
    (kg_call_bl_of_region packRegionBytes_eq) (hcont := fun rb8 hcs8 => ?_)
  have hsp8 : rb8.sp = sp := hcs8.sp_eq
  -- Merge `[outPtr .. outPtr + 4736)` = `sk ++ pk`, forget stack slots, and close `+0x7270`:
  have hout_merge :
      (ptsTo outPtr .full sk ∗ ptsTo (outPtr + 0xc60#64) .full pk) = ptsTo outPtr .full (sk ++ pk) := by
    rw [ptsTo_append (bs1 := sk) (bs2 := pk) (by simp [hsk_len, hpk_len]), hsk_len]
  refine reaches_forget_at hrho_drop_len (addr := sp) ?_
  refine reaches_forget_at hrho_take_len (addr := sp + 0x0010#64) ?_
  refine reaches_forget_at (AtomSep.Pure.leBytes64_length (sp + 0x51d0#64)) (addr := sp + 0x0020#64) ?_
  refine reaches_forget_at (by simp : (leBytes64 seedPtr ++ leBytes64 outPtr).length = 16) (addr := sp + 0x0028#64) ?_
  refine reaches_forget_at (AtomSep.Pure.leBytes64_length (sp + 0x49d0#64)) (addr := sp + 0x0038#64) ?_
  refine reaches_forget_at (KeccakNeonSpec.keccakSlicePairBytes_length _ _ _ _) (addr := sp + 0x0950#64) ?_
  refine reaches_forget_at hpk_len (addr := sp + 0x0f50#64) ?_
  refine reaches_forget_at hsk_len (addr := sp + 0x1570#64) ?_
  refine reaches_forget_at hhPk_len (addr := sp + 0x21d0#64) ?_
  refine reaches_forget_at hpk_len (addr := sp + 0x29d0#64) ?_
  refine reaches_forget_at hpk_len (addr := sp + 0x5250#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vh0) (addr := sp + 0x5bb0#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vh1) (addr := sp + 0x5bc0#64) ?_
  refine reaches_forget_at hskPke_len (addr := sp + 0x5bd0#64) ?_
  have hstack_merge : ptsToUninit sp 0x6360 =
      (ptsToUninit sp 16 ∗ ptsToUninit (sp + 0x0010#64) 16 ∗
       ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 16 ∗
       ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0040#64) 0x0910 ∗
       ptsToUninit (sp + 0x0950#64) 32 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
       ptsToUninit (sp + 0x0f50#64) 0x0620 ∗ ptsToUninit (sp + 0x1570#64) 0x0c60 ∗
       ptsToUninit (sp + 0x21d0#64) 32 ∗ ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗
       ptsToUninit (sp + 0x29d0#64) 0x0620 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
       ptsToUninit (sp + 0x5250#64) 0x0620 ∗ ptsToUninit (sp + 0x5870#64) 0x0340 ∗
       ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x0600 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190) := by
    rw [show (0x6360 : Nat) =
      16 + (16 + (8 + (16 + (8 + (0x0910 + (32 + (0x05e0 + (0x0620 + (0x0c60 +
      (32 + (0x07e0 + (0x0620 + (0x2260 + (0x0620 + (0x0340 + (16 + (16 +
      (0x0600 + 0x0190)))))))))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcont' := hcont rb8 hsp8
  rw [kyber1024KeyPair_eq_of_vec seed] at hcont'
  refine reaches_drop_kg_code hcont' ?_
  rw [hstack_merge, ← hout_merge]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenPack
