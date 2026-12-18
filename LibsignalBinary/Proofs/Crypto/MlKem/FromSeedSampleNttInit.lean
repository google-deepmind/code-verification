/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16

/-!
# Stack Zeroing, `SHA3-512(d || [3])`, & `SampleNTT` Outer Setup (`FromSeedSampleNttInit`)

Proves `step_kp_zero` (`+0x0044 .. +0x01ac`), `step_kp_sha3` (`+0x01ac .. +0x0218`), and
`step_kp_init` (`+0x0044 .. +0x02d0`) on `generateKeypairAtom`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttInit

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Dfrac Reaches AbiCallOk StackBelow
  regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded relocSiteAt)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_29AtomId
  cst16_offbe0AtomId cst16_offbf0AtomId cst16_offc00AtomId cst16_offc10AtomId
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_72_06Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccak2_72_06SingleSpec keccak2_72_06SingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp (orr_11_eq_add_11)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
  ctx_genKp ctx_keccak ctx_sampleRo
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len step_call26_fast reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (kpHeaderSep aMat9Sep)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  cstBe0Val cstBf0Val cstC00Val cstC10Val
  cstBe0_bytes_eq cstBf0_bytes_eq cstC00_bytes_eq cstC10_bytes_eq
  reaches_with_ro_cst16 sp_off_bnd uninit_split_at ptsTo_merge_at ptsTo_uninit_len
  leBytes128_pair_32 lane64_word128_0 lane64_word128_1
  rhoDupVec rhoDupSlots kpConstLowSlots kpConstHighSlots kpOuterRegs
  zeroPoly16 poly32Bytes_zeroPoly16 genSlots16 reaches_with_genSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (
  csRegs step_kp_memset step_kp_memcpy
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch (kpPullFastTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep (kpSubStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)

private theorem leBytes128_zero :
    leBytes128 0#128 = List.replicate 16 0#8 := by
  decide +kernel

private theorem genSlots16_zero_eq_ptsTo (base : BitVec 64) (startOff n : Nat)
    (hbnd : startOff + 16 * n ≤ 2 ^ 64) :
    genSlots16 base startOff (fun _ => 0#128) n =
      ptsTo (base + BitVec.ofNat 64 startOff) .full (List.replicate (16 * n) 0#8) := by
  induction n generalizing startOff with
  | zero => simp [genSlots16]
  | succ m ih =>
    dsimp only [genSlots16]
    rw [ih (startOff + 16) (by omega), leBytes128_zero]
    have h := ptsTo_merge_at (base := base) (off := startOff) (dq := .full)
      (bs1 := List.replicate 16 (0#8 : BitVec 8))
      (bs2 := List.replicate (16 * m) (0#8 : BitVec 8)) (by simp only [List.length_replicate]; omega)
    simp only [List.length_replicate, List.replicate_append_replicate,
      show 16 + 16 * m = 16 * (m + 1) by omega] at h
    exact h

private theorem zeros_6208_to_aMat9 (sp : BitVec 64) :
    ptsTo (sp + 0x08d0#64) .full (List.replicate 0x1840 (0#8 : BitVec 8)) =
      (ptsTo (sp + 0x08d0#64) .full (List.replicate 0x0600 0#8) ∗
       aMat9Sep sp .full (fun _ _ => zeroPoly16) ∗
       ptsTo (sp + 0x20d0#64) .full (List.replicate 0x0040 0#8)) := by
  unfold aMat9Sep; rw [poly32Bytes_zeroPoly16]
  have hr : List.replicate 0x1840 (0#8 : BitVec 8) =
      List.replicate 0x0600 0#8 ++ (List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++
      (List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++
      (List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++
      (List.replicate 512 0#8 ++ List.replicate 0x0040 0#8))))))))) := by
    simp only [List.replicate_append_replicate]
  rw [hr]
  conv_lhs =>
    rw [ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
        ptsTo_append (by simp only [List.length_replicate]; decide)]
  simp only [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_perm

attribute [local irreducible] List.replicate sha3_512List

local macro "kp_pull" p:term:max : tactic =>
  `(tactic| refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.rfl : _ ⊢ $p ∗ _) ?_)

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off generateKeypairAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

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

local macro "kp_memset_at" hpl:term:max off:num hven:term:max dst:term:max len:num
    hsp:term:max hbnd:term:max : tactic =>
  `(tactic| (
    kp_pull (FromSeedLoadedCtx _ ∗ regsOwn _ ∗ StackBelow _ _ ∗ ptsToUninit $dst $len)
    simp only [AtomSep.sepConj_assoc]
    refine FromSeedSampleNttRules.step_kp_memset $hpl (off := $off) (len := $len) rfl $hven
      rfl rfl rfl fast_call26_word
      $hsp rfl rfl rfl $hbnd AtomSep.Entails.rfl (fun rbPost => ?_)
    rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    dsimp only [FromSeedSampleNttRules.csRegs]))

local macro "kp_memcpy_at" hpl:term:max off:num hven:term:max dst:term:max src:term:max len:num
    hsp:term:max hlen:term:max hdst:term:max hsrc:term:max : tactic =>
  `(tactic| (
    kp_pull (FromSeedLoadedCtx _ ∗ regsOwn _ ∗ StackBelow _ _ ∗ ptsToUninit $dst $len ∗ ptsTo $src .full _)
    simp only [AtomSep.sepConj_assoc]
    refine FromSeedSampleNttRules.step_kp_memcpy $hpl (off := $off) (len := $len) rfl $hven
      rfl rfl rfl fast_call26_word
      $hsp rfl rfl rfl $hlen $hdst $hsrc
      (by rw [← AtomSep.sepConj_assoc (ptsToUninit $dst $len)]; exact AtomSep.Entails.rfl)
      (fun rbPost => ?_)
    rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    dsimp only [FromSeedSampleNttRules.csRegs]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
/-- Steps `generateKeypairAtom` `+0x0044 .. +0x01ac` (stack zeroing & initial pointer spills). -/
theorem step_kp_zero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hrb_fp : rb.x29 = sp + 0x7550#64)
    (hrb_x0 : rb.x0 = seedPtr) (hrb_x1 : rb.x1 = outPtr)
    (hcont : ∀ rbZ : MachineRegs,
      rbZ.sp = sp → rbZ.x29 = sp + 0x7550#64 → rbZ.x19 = seedPtr → rbZ.x20 = sp + 0x6df8#64 →
      rbZ.x22 = sp + 0x08d0#64 → rbZ.x23 = sp + 0x6cf0#64 → rbZ.x24 = sp + 0x4410#64 →
      rbZ.x25 = sp + 0x2730#64 → rbZ.x26 = sp + 0x2110#64 → rbZ.x27 = sp + 0x6cf0#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x01ac#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbZ ∗ StackBelow sp remCap ∗
         (ptsTo sp .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x0008#64) 8 ∗
          ptsToUninit (sp + 0x0010#64) 16 ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
          ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
          ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0040#64) 8 ∗
          ptsToUninit (sp + 0x0048#64) 8 ∗ ptsToUninit (sp + 0x0050#64) 16 ∗
          ptsToUninit (sp + 0x0060#64) 16 ∗ ptsToUninit (sp + 0x0070#64) 16 ∗
          ptsToUninit (sp + 0x0088#64) 8 ∗ ptsToUninit (sp + 0x0090#64) 8 ∗
          ptsToUninit (sp + 0x0098#64) 8 ∗
          ptsTo (sp + 0x00a0#64) .full (leBytes64 (sp + 0x2838#64)) ∗
          ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64))) ∗
         (ptsToUninit (sp + 0x0180#64) 16 ∗ ptsToUninit (sp + 0x0190#64) 16 ∗
          ptsToUninit (sp + 0x01a0#64) 16 ∗ ptsToUninit (sp + 0x01b0#64) 16 ∗
          ptsToUninit (sp + 0x01c0#64) 16) ∗
         (ptsTo (sp + 0x08d0#64) .full (List.replicate 0x1840 0#8) ∗
          ptsTo (sp + 0x2110#64) .full (List.replicate 0x0620 0#8) ∗
          ptsTo (sp + 0x2730#64) .full (List.replicate 0x0620 0#8) ∗
          ptsTo (sp + 0x4410#64) .full (List.replicate 0x1840 0#8) ∗
          ptsTo (sp + 0x6270#64) .full (List.replicate 0x0600 0#8)) ∗
         (ptsToUninit (sp + 0x6cf0#64) 16 ∗ ptsToUninit (sp + 0x6d00#64) 16 ∗
          ptsToUninit (sp + 0x6d10#64) 1 ∗ ptsToUninit (sp + 0x7190#64) 8 ∗
          ptsToUninit (sp + 0x7198#64) 8 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗
          ptsToUninit (sp + 0x71a8#64) 8 ∗ ptsToUninit (sp + 0x7310#64) 16 ∗
          ptsToUninit (sp + 0x7320#64) 16) ∗
         (ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0080#64) 8 ∗
          ptsToUninit (sp + 0x00b0#64) 0x00d0 ∗ ptsToUninit (sp + 0x01d0#64) 0x0700 ∗
          ptsToUninit (sp + 0x2d50#64) 0x16c0 ∗ ptsToUninit (sp + 0x5c50#64) 0x0620 ∗
          ptsToUninit (sp + 0x6870#64) 0x0480 ∗ ptsToUninit (sp + 0x6d11#64) 0x047f ∗
          ptsToUninit (sp + 0x71b0#64) 0x0160 ∗ ptsToUninit (sp + 0x7330#64) 0x01e0) ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x0044#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
       ptsToUninit sp 0x7510 ∗ R) post := by
  have hframe_split :
      ptsToUninit sp 0x7510 =
        (ptsToUninit (sp + BitVec.ofNat 64 0x6670) (16 * 32) ∗
         ((ptsToUninit sp 8 ∗ ptsToUninit (sp + 0x0008#64) 8 ∗ ptsToUninit (sp + 0x0010#64) 16 ∗
           ptsToUninit (sp + 0x0028#64) 8 ∗ ptsToUninit (sp + 0x0030#64) 8 ∗
           ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0040#64) 8 ∗
           ptsToUninit (sp + 0x0048#64) 8 ∗ ptsToUninit (sp + 0x0050#64) 16 ∗
           ptsToUninit (sp + 0x0060#64) 16 ∗ ptsToUninit (sp + 0x0070#64) 16 ∗
           ptsToUninit (sp + 0x0088#64) 8 ∗ ptsToUninit (sp + 0x0090#64) 8 ∗
           ptsToUninit (sp + 0x0098#64) 8 ∗ ptsToUninit (sp + 0x00a0#64) 8 ∗
           ptsToUninit (sp + 0x00a8#64) 8) ∗
          (ptsToUninit (sp + 0x0180#64) 16 ∗ ptsToUninit (sp + 0x0190#64) 16 ∗
           ptsToUninit (sp + 0x01a0#64) 16 ∗ ptsToUninit (sp + 0x01b0#64) 16 ∗
           ptsToUninit (sp + 0x01c0#64) 16) ∗
          (ptsToUninit (sp + 0x08d0#64) 0x1800 ∗ ptsToUninit (sp + 0x20d0#64) 16 ∗
           ptsToUninit (sp + 0x20e0#64) 16 ∗ ptsToUninit (sp + 0x20f0#64) 0x0020 ∗
           ptsToUninit (sp + 0x2110#64) 0x0620 ∗ ptsToUninit (sp + 0x2730#64) 0x0600 ∗
           ptsToUninit (sp + 0x2d30#64) 16 ∗ ptsToUninit (sp + 0x2d40#64) 16 ∗
           ptsToUninit (sp + 0x4410#64) 0x1820 ∗ ptsToUninit (sp + 0x5c30#64) 16 ∗
           ptsToUninit (sp + 0x5c40#64) 16 ∗ ptsToUninit (sp + 0x6270#64) 0x0400) ∗
          (ptsToUninit (sp + 0x6cf0#64) 16 ∗ ptsToUninit (sp + 0x6d00#64) 16 ∗
           ptsToUninit (sp + 0x6d10#64) 1 ∗ ptsToUninit (sp + 0x7190#64) 8 ∗
           ptsToUninit (sp + 0x7198#64) 8 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗
           ptsToUninit (sp + 0x71a8#64) 8 ∗ ptsToUninit (sp + 0x7310#64) 16 ∗
           ptsToUninit (sp + 0x7320#64) 16) ∗
          (ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0080#64) 8 ∗
           ptsToUninit (sp + 0x00b0#64) 0x00d0 ∗ ptsToUninit (sp + 0x01d0#64) 0x0700 ∗
           ptsToUninit (sp + 0x2d50#64) 0x16c0 ∗ ptsToUninit (sp + 0x5c50#64) 0x0620 ∗
           ptsToUninit (sp + 0x6870#64) 0x0480 ∗ ptsToUninit (sp + 0x6d11#64) 0x047f ∗
           ptsToUninit (sp + 0x71b0#64) 0x0160 ∗ ptsToUninit (sp + 0x7330#64) 0x01e0))) := by
    change ptsToUninit sp 0x7510 = ptsToUninit (sp + 0x6670#64) 0x0200 ∗ _
    conv_lhs =>
      rw [← BitVec.add_zero sp, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at sp 0x0000 8 0x7508, uninit_split_at sp 0x0008 8 0x7500,
          uninit_split_at sp 0x0010 16 0x74f0, uninit_split_at sp 0x0020 8 0x74e8,
          uninit_split_at sp 0x0028 8 0x74e0, uninit_split_at sp 0x0030 8 0x74d8,
          uninit_split_at sp 0x0038 8 0x74d0, uninit_split_at sp 0x0040 8 0x74c8,
          uninit_split_at sp 0x0048 8 0x74c0, uninit_split_at sp 0x0050 16 0x74b0,
          uninit_split_at sp 0x0060 16 0x74a0, uninit_split_at sp 0x0070 16 0x7490,
          uninit_split_at sp 0x0080 8 0x7488, uninit_split_at sp 0x0088 8 0x7480,
          uninit_split_at sp 0x0090 8 0x7478, uninit_split_at sp 0x0098 8 0x7470,
          uninit_split_at sp 0x00a0 8 0x7468, uninit_split_at sp 0x00a8 8 0x7460,
          uninit_split_at sp 0x00b0 0x00d0 0x7390,
          uninit_split_at sp 0x0180 16 0x7380, uninit_split_at sp 0x0190 16 0x7370,
          uninit_split_at sp 0x01a0 16 0x7360, uninit_split_at sp 0x01b0 16 0x7350,
          uninit_split_at sp 0x01c0 16 0x7340,
          uninit_split_at sp 0x01d0 0x0700 0x6c40,
          uninit_split_at sp 0x08d0 0x1800 0x5440,
          uninit_split_at sp 0x20d0 16 0x5430, uninit_split_at sp 0x20e0 16 0x5420,
          uninit_split_at sp 0x20f0 0x0020 0x5400,
          uninit_split_at sp 0x2110 0x0620 0x4de0,
          uninit_split_at sp 0x2730 0x0600 0x47e0,
          uninit_split_at sp 0x2d30 16 0x47d0, uninit_split_at sp 0x2d40 16 0x47c0,
          uninit_split_at sp 0x2d50 0x16c0 0x3100,
          uninit_split_at sp 0x4410 0x1820 0x18e0,
          uninit_split_at sp 0x5c30 16 0x18d0, uninit_split_at sp 0x5c40 16 0x18c0,
          uninit_split_at sp 0x5c50 0x0620 0x12a0,
          uninit_split_at sp 0x6270 0x0400 0x0ea0,
          uninit_split_at sp 0x6670 0x0200 0x0ca0,
          uninit_split_at sp 0x6870 0x0480 0x0820,
          uninit_split_at sp 0x6cf0 16 0x0810, uninit_split_at sp 0x6d00 16 0x0800,
          uninit_split_at sp 0x6d10 1 0x07ff, uninit_split_at sp 0x6d11 0x047f 0x0380,
          uninit_split_at sp 0x7190 8 0x0378, uninit_split_at sp 0x7198 8 0x0370,
          uninit_split_at sp 0x71a0 8 0x0368, uninit_split_at sp 0x71a8 8 0x0360,
          uninit_split_at sp 0x71b0 0x0160 0x0200,
          uninit_split_at sp 0x7310 16 0x01f0, uninit_split_at sp 0x7320 16 0x01e0]
    simp only [Nat.reduceAdd, ← BitVec.ofNat_eq_ofNat]
    sep_perm
  rcases rb with ⟨x00, x01, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fp0, _, sp0, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hrb_sp hrb_fp hrb_x0 hrb_x1 ⊢
  cases hrb_sp.symm
  subst fp0 x00 x01
  have hsp_rb : sp.toNat % 16 = 0 := hsp16
  have hpull4 : ∀ (A B C X Rest : SepProp),
      (A ∗ B ∗ C ∗ (X ∗ Rest) ∗ R) = (X ∗ (A ∗ B ∗ C ∗ Rest ∗ R)) := by
    intros; sep_perm
  rw [hframe_split, hpull4]
  refine reaches_with_genSlots16 0x6670 32 (by decide) fun _ => ?_
  simp only [genSlots16, Nat.reduceAdd, ← BitVec.ofNat_eq_ofNat, AtomSep.sepConj_emp]
  kp_sub_steps to 0x108
  have hadd_all : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hadd_2730 : (sp + 8192#64) + 1840#64 = sp + 0x2730#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_6cf0 : (sp + 24576#64) + 3312#64 = sp + 0x6cf0#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_6270 : (sp + 24576#64) + 624#64 = sp + 0x6270#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_2838 : (sp + 0x2730#64) + 264#64 = sp + 0x2838#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_6df8 : (sp + 0x6cf0#64) + 264#64 = sp + 0x6df8#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_4410 : (sp + 16384#64) + 1040#64 = sp + 0x4410#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_2110 : (sp + 0x08d0#64) + 6208#64 = sp + 0x2110#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hb_6270_1024 := sp_off_bnd hsp_bnd 0x6270 1024 (by decide)
  have hb_6270_1536 := sp_off_bnd hsp_bnd 0x6270 1536 (by decide)
  have hb_2730_1536 := sp_off_bnd hsp_bnd 0x2730 1536 (by decide)
  have hb_2730_1568 := sp_off_bnd hsp_bnd 0x2730 1568 (by decide)
  have hb_08d0_6144 := sp_off_bnd hsp_bnd 0x08d0 6144 (by decide)
  have hb_08d0_6176 := sp_off_bnd hsp_bnd 0x08d0 6176 (by decide)
  have hb_08d0_6208 := sp_off_bnd hsp_bnd 0x08d0 6208 (by decide)
  have hb_4410_6176 := sp_off_bnd hsp_bnd 0x4410 6176 (by decide)
  have hb_4410_6208 := sp_off_bnd hsp_bnd 0x4410 6208 (by decide)
  have hb_2110_1568 := sp_off_bnd hsp_bnd 0x2110 1568 (by decide)
  have hx1_zero : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 := rfl
  simp only [hadd_all, hadd_2730, hadd_6cf0, hadd_6270, hadd_2838, hadd_6df8, hx1_zero,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64) = 1024#64 from rfl]
  -- 1. `+0x0108`: `memset(sp + 0x6270, 0, 1024)`
  kp_memset_at hpl 0x108 hpl.ven_0108 (sp + 0x6270#64) 0x0400 hsp_rb hb_6270_1024
  have hm_6670 := genSlots16_zero_eq_ptsTo sp 0x6670 8 (by decide)
  have hm_66f0 := genSlots16_zero_eq_ptsTo sp 0x66f0 8 (by decide)
  have hm_6770 := genSlots16_zero_eq_ptsTo sp 0x6770 8 (by decide)
  have hm_67f0 := genSlots16_zero_eq_ptsTo sp 0x67f0 8 (by decide)
  simp only [genSlots16, Nat.reduceAdd, ← BitVec.ofNat_eq_ofNat, AtomSep.sepConj_emp] at hm_6670 hm_66f0 hm_6770 hm_67f0
  sep_rw [hm_67f0]; sep_rw [hm_6770]; sep_rw [hm_66f0]; sep_rw [hm_6670]
  have hm_6270 :
      (ptsTo (sp + 0x6270#64) .full (List.replicate 1024 0#8) ∗
       ptsTo (sp + 0x6670#64) .full (List.replicate 128 0#8) ∗
       ptsTo (sp + 0x66f0#64) .full (List.replicate 128 0#8) ∗
       ptsTo (sp + 0x6770#64) .full (List.replicate 128 0#8) ∗
       ptsTo (sp + 0x67f0#64) .full (List.replicate 128 0#8)) =
      ptsTo (sp + 0x6270#64) .full (List.replicate 1536 0#8) := by
    have h4 := ptsTo_merge_at (base := sp) (off := 0x6770) (dq := .full)
      (bs1 := List.replicate 128 (0#8 : BitVec 8)) (bs2 := List.replicate 128 0#8) (by simp only [List.length_replicate]; decide)
    have h3 := ptsTo_merge_at (base := sp) (off := 0x66f0) (dq := .full)
      (bs1 := List.replicate 128 (0#8 : BitVec 8)) (bs2 := List.replicate 256 0#8) (by simp only [List.length_replicate]; decide)
    have h2 := ptsTo_merge_at (base := sp) (off := 0x6670) (dq := .full)
      (bs1 := List.replicate 128 (0#8 : BitVec 8)) (bs2 := List.replicate 384 0#8) (by simp only [List.length_replicate]; decide)
    have h1 := ptsTo_merge_at (base := sp) (off := 0x6270) (dq := .full)
      (bs1 := List.replicate 1024 (0#8 : BitVec 8)) (bs2 := List.replicate 512 0#8) (by simp only [List.length_replicate]; decide)
    simp only [List.length_replicate, Nat.reduceAdd, List.replicate_append_replicate] at h4 h3 h2 h1
    rw [h4, h3, h2, h1]
  sep_rw [hm_6270]
  -- 2. `+0x010c .. +0x012c`: `memcpy(sp + 0x2730, sp + 0x6270, 1536)`
  kp_sub_steps to 0x12c
  simp only [hadd_all, hadd_2730, hadd_6270,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 1536#64) = 1536#64 from rfl]
  kp_memcpy_at hpl 0x12c hpl.ven_012c (sp + 0x2730#64) (sp + 0x6270#64) 0x0600 hsp_rb (List.length_replicate ..) hb_2730_1536 hb_6270_1536
  -- 3. `+0x0130 .. +0x0154`: `memset(sp + 0x08d0, 0, 6144)`
  kp_sub_steps to 0x154
  simp only [hadd_all, hx1_zero,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 6144#64) = 6144#64 from rfl]
  kp_memset_at hpl 0x154 hpl.ven_0154 (sp + 0x08d0#64) 0x1800 hsp_rb hb_08d0_6144
  have hm_08d0 :
      (ptsTo (sp + 0x08d0#64) .full (List.replicate 6144 0#8) ∗
       ptsTo (sp + 0x20d0#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 0x20e0#64) .full (leBytes128 0#128)) =
      ptsTo (sp + 0x08d0#64) .full (List.replicate 0x1820 0#8) := by
    rw [leBytes128_zero]
    have m2 := ptsTo_merge_at (base := sp) (off := 0x20d0) (dq := .full)
      (bs1 := List.replicate 16 (0#8 : BitVec 8)) (bs2 := List.replicate 16 0#8) (by simp only [List.length_replicate]; decide)
    simp only [List.length_replicate, Nat.reduceAdd, List.replicate_append_replicate] at m2
    have m1 := ptsTo_merge_at (base := sp) (off := 0x08d0) (dq := .full)
      (bs1 := List.replicate 6144 (0#8 : BitVec 8)) (bs2 := List.replicate 32 0#8) (by simp only [List.length_replicate]; decide)
    simp only [List.length_replicate, Nat.reduceAdd, List.replicate_append_replicate] at m1
    rw [m2, m1]
  sep_rw [hm_08d0]
  -- 4. `+0x0158 .. +0x0170`: `memcpy(sp + 0x4410, sp + 0x08d0, 6176)`
  kp_sub_steps to 0x170
  simp only [hadd_all, hadd_4410,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 6176#64) = 6176#64 from rfl]
  kp_memcpy_at hpl 0x170 hpl.ven_0170 (sp + 0x4410#64) (sp + 0x08d0#64) 0x1820 hsp_rb (List.length_replicate ..) hb_4410_6176 hb_08d0_6176
  have hm_2730 : (ptsTo (sp + 0x2730#64) .full (List.replicate 1536 0#8) ∗
      ptsTo (sp + 0x2d30#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x2d40#64) .full (leBytes128 0#128)) =
      ptsTo (sp + 0x2730#64) .full (List.replicate 0x620 0#8) := by
    rw [leBytes128_zero]
    have m2 := ptsTo_merge_at (base := sp) (off := 0x2d30) (dq := .full) (bs1 := List.replicate 16 (0#8 : BitVec 8)) (bs2 := List.replicate 16 0#8) (by simp only [List.length_replicate]; decide)
    have m1 := ptsTo_merge_at (base := sp) (off := 0x2730) (dq := .full) (bs1 := List.replicate 1536 (0#8 : BitVec 8)) (bs2 := List.replicate 32 0#8) (by simp only [List.length_replicate]; decide)
    simp only [List.length_replicate, Nat.reduceAdd, List.replicate_append_replicate] at m2 m1; rw [m2, m1]
  have hm_4410 : (ptsTo (sp + 0x4410#64) .full (List.replicate 6176 0#8) ∗
      ptsTo (sp + 0x5c30#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x5c40#64) .full (leBytes128 0#128)) =
      ptsTo (sp + 0x4410#64) .full (List.replicate 0x1840 0#8) := by
    rw [leBytes128_zero]
    have m2 := ptsTo_merge_at (base := sp) (off := 0x5c30) (dq := .full) (bs1 := List.replicate 16 (0#8 : BitVec 8)) (bs2 := List.replicate 16 0#8) (by simp only [List.length_replicate]; decide)
    have m1 := ptsTo_merge_at (base := sp) (off := 0x4410) (dq := .full) (bs1 := List.replicate 6176 (0#8 : BitVec 8)) (bs2 := List.replicate 32 0#8) (by simp only [List.length_replicate]; decide)
    simp only [List.length_replicate, Nat.reduceAdd, List.replicate_append_replicate] at m2 m1; rw [m2, m1]
  sep_rw [hm_2730]; sep_rw [hm_4410]
  -- 5. `+0x0174 .. +0x0194`: `[sp + 0xa8] = sp + 0x2110`, `x26 = sp + 0x2110`, `memcpy(sp + 0x2110, sp + 0x2730, 1568)`
  kp_sub_steps to 0x194
  simp only [hadd_all, hadd_2730, hadd_2110,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 6208#64) = 6208#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 from rfl]
  kp_memcpy_at hpl 0x194 hpl.ven_0194 (sp + 0x2110#64) (sp + 0x2730#64) 0x0620 hsp_rb (List.length_replicate ..) hb_2110_1568 hb_2730_1568
  sep_apply (ptsTo_uninit_len (addr := sp + 0x08d0#64) (bs := List.replicate 0x1820 (0#8 : BitVec 8)) (n := 0x1820) (List.length_replicate ..))
  have hu_08d0 :
      (ptsToUninit (sp + 0x08d0#64) 0x1820 ∗ ptsToUninit (sp + 0x20f0#64) 0x0020) =
      ptsToUninit (sp + 0x08d0#64) 0x1840 :=
    (uninit_split_at sp 0x08d0 0x1820 0x0020).symm
  sep_rw [hu_08d0]
  -- 6. `+0x0198 .. +0x01a8`: `memcpy(sp + 0x08d0, sp + 0x4410, 6208)`
  kp_sub_steps to 0x1a8
  simp only [hadd_all, hadd_4410,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 6208#64) = 6208#64 from rfl]
  kp_memcpy_at hpl 0x1a8 hpl.ven_01a8 (sp + 0x08d0#64) (sp + 0x4410#64) 0x1840 hsp_rb (List.length_replicate ..) hb_08d0_6208 hb_4410_6208
  kp_pull (FromSeedLoadedCtx pl ∗ regsOwn _)
  rw [AtomSep.sepConj_assoc]
  refine FromSeedSubBase.bind_regs fun rbZ hrbZ => ?_
  refine Reaches.mono_pre ?_ (hcont rbZ (by rw [hrbZ]) (by rw [hrbZ, BitVec.ofNat_eq_ofNat]) (by rw [hrbZ])
    (by rw [hrbZ]) (by rw [hrbZ]) (by rw [hrbZ])
    (by rw [hrbZ]) (by rw [hrbZ]) (by rw [hrbZ]) (by rw [hrbZ]))
  sep_frame

private def sha3PrepBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x01ac 0x0068

private def sha3PrepSub : CodeAtom := subAtom 209 sha3PrepBytes

private theorem step_kp_sha3_single {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {off : Nat} {r : RelocSite}
    {Frame : SepProp} {rb : MachineRegs} {sp : BitVec 64} {cap : Nat}
    {descPtr msgPtr out1 out2 : BitVec 64} {msg : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r)
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0) (hcap : 720 ≤ cap)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = out2)
    (hlen : msg.length < 72) (hbnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hkind : r.kind = .call26 := by decide +kernel)
    (hadd : r.addend = 0 := by decide +kernel)
    (htgt : r.target = .atom keccak2_72_06Atom.id 0 := by decide +kernel)
    (hw0 : (Arm64.word32OfBytesLE generateKeypairAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel)
    (hcont : ∀ rb' : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 (off + 4))
        (FromSeedLoadedCtx pl ∗ regsOwn (csRegs rb rb') ∗ StackBelow sp cap ∗
         (ptsTo descPtr .full (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
          ptsTo msgPtr .full msg ∗
          ptsTo out1 .full (sha3_512List msg) ∗
          ptsTo out2 .full (sha3_512List msg)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      ((FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
        ptsTo descPtr .full (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
        ptsTo msgPtr .full msg ∗ ptsToUninit out1 64 ∗ ptsToUninit out2 64) ∗ Frame) post := by
  rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
  subst hrb_sp
  refine step_call26_fast (Frame := Frame) (keccak2_72_06SingleSpec_frameX30 .full .full msgPtr msg)
    (ctx_genKp pl) hrel hven (by rw [htgt]; simp [LinkPlacement.targetBase])
    (AbiCallOk.mono_ctx (ctx_keccak pl) (hk.keccak2_72_06_single_ok onExit .full .full msgPtr msg))
    hkind hadd (by rw [htgt]; rfl) hw0 (by decide +kernel) hsp hcap ?_ (fun rb' hcs => ?_)
  · dsimp only [keccak2_72_06SingleSpec]; rw [hx0, hx1, hx2, AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left (And.intro hlen hbnd) AtomSep.Entails.rfl))
  · dsimp only [keccak2_72_06SingleSpec]
    rw [hx0, hx1, hx2, FromSeedSampleNttRules.csRegs_eq_of_preserved hcs]
    refine Reaches.mono_pre ?_ (hcont rb')
    sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
/-- Steps `+0x01ac .. +0x0218` (`SHA3-512` input setup + `keccak2_72_06` call via `subAtom` + `step_call26_fast`). -/
private theorem step_kp_sha3_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl)
    {dqSeed : Dfrac} {sp seedPtr : BitVec 64} {remCap : Nat}
    {seed : List.Vector (BitVec 8) 64}
    {rbZ : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hrem : 1136 ≤ remCap)
    (hspZ : rbZ.sp = sp) (hfpZ : rbZ.x29 = sp + 0x7550#64)
    (hx19Z : rbZ.x19 = seedPtr) (hx20Z : rbZ.x20 = sp + 0x6df8#64)
    (hx22Z : rbZ.x22 = sp + 0x08d0#64) (hx23Z : rbZ.x23 = sp + 0x6cf0#64)
    (hx24Z : rbZ.x24 = sp + 0x4410#64) (hx25Z : rbZ.x25 = sp + 0x2730#64)
    (hx26Z : rbZ.x26 = sp + 0x2110#64) (hx27Z : rbZ.x27 = sp + 0x6cf0#64)
    (hcont : ∀ rbS : MachineRegs,
      rbS.sp = sp → rbS.x29 = sp + 0x7550#64 →
      rbS.x19 = sp + 0x4410#64 → rbS.x20 = sp + 0x6df8#64 →
      rbS.x21 = sp + 0x7190#64 → rbS.x22 = sp + 0x08d0#64 →
      rbS.x23 = sp + 0x6cf0#64 → rbS.x24 = sp + 0x4410#64 →
      rbS.x25 = sp + 0x2730#64 → rbS.x26 = sp + 0x2110#64 →
      rbS.x27 = sp + 0x6cf0#64 →
      let msg33 := seed.toList.take 32 ++ [3#8]
      let g := sha3_512List msg33
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x0218#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbS ∗ StackBelow sp remCap ∗
         ptsTo seedPtr dqSeed seed.toList ∗
         ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
         ptsTo (sp + 0x2730#64) .full g ∗
         ptsToUninit (sp + 0x2770#64) 0x05e0 ∗
         ptsTo (sp + 0x4410#64) .full g ∗
         ptsToUninit (sp + 0x4450#64) 0x1800 ∗
         ptsTo (sp + 0x6cf0#64) .full msg33 ∗
         ptsTo (sp + 0x7190#64) .full (keccakSlicePairBytes (sp + 0x6cf0#64) msg33.length (sp + 0x6cf0#64) msg33.length) ∗
         Rest) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x01ac#64)
      ((FromSeedLoadedCtx pl ∗ regsOwn rbZ ∗ StackBelow sp remCap ∗
        ptsTo seedPtr dqSeed seed.toList ∗
        ptsToUninit (sp + 0x0028#64) 8 ∗
        ptsTo (sp + 0x2730#64) .full (List.replicate 0x0620 0#8) ∗
        ptsTo (sp + 0x4410#64) .full (List.replicate 0x1840 0#8) ∗
        ptsToUninit (sp + 0x6cf0#64) 16 ∗ ptsToUninit (sp + 0x6d00#64) 16 ∗
        ptsToUninit (sp + 0x6d10#64) 1 ∗ ptsToUninit (sp + 0x7190#64) 8 ∗
        ptsToUninit (sp + 0x7198#64) 8 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗
        ptsToUninit (sp + 0x71a8#64) 8) ∗ Rest) post := by
  simp only [AtomSep.sepConj_assoc]
  have hseed_len : seed.toList.length = 64 := seed.2
  have htake32_len : (seed.toList.take 32).length = 32 := by simp [hseed_len]
  have hseed_split : ptsTo seedPtr dqSeed seed.toList =
      (ptsTo seedPtr dqSeed (leBytes128 (word128OfBytesLE (seed.toList.take 32) 0)) ∗
       ptsTo (seedPtr + 16#64) dqSeed (leBytes128 (word128OfBytesLE (seed.toList.take 32) 16)) ∗
       ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 seed.toList]
    rw [ptsTo_append (by simp [hseed_len]),
        show (seed.toList.take 32).length = 32 by simp [hseed_len]]
    conv_lhs => rw [← leBytes128_pair_32 htake32_len, ptsTo_append (by simp)]
    simp only [AtomSep.length_leBytes128, AtomSep.sepConj_assoc]
  rw [hseed_split]
  sep_apply (ptsTo_uninit_len (addr := sp + 0x2730#64) (bs := List.replicate 0x0620 (0#8 : BitVec 8)) (n := 0x0620) (List.length_replicate ..))
  sep_apply (ptsTo_uninit_len (addr := sp + 0x4410#64) (bs := List.replicate 0x1840 (0#8 : BitVec 8)) (n := 0x1840) (List.length_replicate ..))
  have hu_2730_split :
      ptsToUninit (sp + 0x2730#64) 0x0620 =
        (ptsToUninit (sp + 0x2730#64) 16 ∗ ptsToUninit (sp + 0x2740#64) 16 ∗
         ptsToUninit (sp + 0x2750#64) 16 ∗ ptsToUninit (sp + 0x2760#64) 16 ∗
         ptsToUninit (sp + 0x2770#64) 0x05e0) := by
    rw [uninit_split_at sp 0x2730 16 0x0610, uninit_split_at sp 0x2740 16 0x0600,
        uninit_split_at sp 0x2750 16 0x05f0, uninit_split_at sp 0x2760 16 0x05e0]
  have hu_4410_split :
      ptsToUninit (sp + 0x4410#64) 0x1840 =
        (ptsToUninit (sp + 0x4410#64) 64 ∗ ptsToUninit (sp + 0x4450#64) 0x1800) :=
    uninit_split_at sp 0x4410 64 0x1800
  sep_rw [hu_2730_split]; sep_rw [hu_4410_split]
  kp_pull (FromSeedLoadedCtx pl)
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (ctx_genKp pl)) ?_
  kp_pull (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rbZ)
  rw [AtomSep.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x01ac) (len := 0x0068)
    sha3PrepSub rfl generateKeypairAtom_len fast_slice_eq
    fun pl' hlink => ?_
  rcases rbZ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x19Z, x20Z, _, x22Z, x23Z, x24Z, x25Z, x26Z, x27Z, _, fpZ, _, spZ, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hspZ hfpZ hx19Z hx20Z hx22Z hx23Z hx24Z hx25Z hx26Z hx27Z
  subst spZ fpZ x19Z x20Z x22Z x23Z x24Z x25Z x26Z x27Z
  kp_sub_steps to 0x68
  refine reaches_exit_named_subAtom sha3PrepSub rfl hlink (endOff := 0x0214) (by decide) ?_
  -- Drop duplicate `CodeAtomLoaded`
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  have hadd_all : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hadd_2730 : (sp + 8192#64) + 1840#64 = sp + 0x2730#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_4410 : (sp + 16384#64) + 1040#64 = sp + 0x4410#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_7190 : (sp + 28672#64) + 400#64 = sp + 0x7190#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [hadd_all, hadd_7190, hadd_2730, hadd_4410,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).truncate 8 = 3#8 from rfl]
  have hm_msg33 :
      (ptsTo (sp + 0x6cf0#64) .full (leBytes128 (word128OfBytesLE (seed.toList.take 32) 0)) ∗
       ptsTo (sp + 0x6d00#64) .full (leBytes128 (word128OfBytesLE (seed.toList.take 32) 16)) ∗
       ptsTo (sp + 0x6d10#64) .full [3#8]) =
      ptsTo (sp + 0x6cf0#64) .full (seed.toList.take 32 ++ [3#8]) := by
    have m01 := ptsTo_merge_at (base := sp) (off := 0x6cf0) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (seed.toList.take 32) 0))
      (bs2 := leBytes128 (word128OfBytesLE (seed.toList.take 32) 16)) (by simp)
    simp only [AtomSep.length_leBytes128, Nat.reduceAdd, leBytes128_pair_32 htake32_len] at m01
    have m012 := ptsTo_merge_at (base := sp) (off := 0x6cf0) (dq := .full)
      (bs1 := seed.toList.take 32) (bs2 := [3#8]) (by simp [htake32_len])
    simp only [htake32_len, Nat.reduceAdd] at m012
    rw [← m012, ← m01]; sep_perm
  have hlen_msg33 : (seed.toList.take 32 ++ [3#8]).length = 33 := by simp [htake32_len]
  have hm_desc33 :
      (ptsTo (sp + 0x7190#64) .full (leBytes64 (sp + 0x6cf0#64)) ∗
       ptsTo (sp + 0x7198#64) .full (leBytes64 33#64) ∗
       ptsTo (sp + 0x71a0#64) .full (leBytes64 (sp + 0x6cf0#64)) ∗
       ptsTo (sp + 0x71a8#64) .full (leBytes64 33#64)) =
      ptsTo (sp + 0x7190#64) .full
        (keccakSlicePairBytes (sp + 0x6cf0#64) (seed.toList.take 32 ++ [3#8]).length
          (sp + 0x6cf0#64) (seed.toList.take 32 ++ [3#8]).length) := by
    rw [hlen_msg33]
    unfold keccakSlicePairBytes
    rw [List.append_assoc, List.append_assoc]
    conv_rhs =>
      rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_apply (ptsTo_uninit_len (addr := sp + 0x2730#64) (bs := leBytes128 0#128) (n := 16) rfl)
  sep_apply (ptsTo_uninit_len (addr := sp + 0x2740#64) (bs := leBytes128 0#128) (n := 16) rfl)
  sep_apply (ptsTo_uninit_len (addr := sp + 0x2750#64) (bs := leBytes128 0#128) (n := 16) rfl)
  sep_apply (ptsTo_uninit_len (addr := sp + 0x2760#64) (bs := leBytes128 0#128) (n := 16) rfl)
  have hu_2730_64 :
      (ptsToUninit (sp + 0x2730#64) 16 ∗ ptsToUninit (sp + 0x2740#64) 16 ∗
       ptsToUninit (sp + 0x2750#64) 16 ∗ ptsToUninit (sp + 0x2760#64) 16) =
      ptsToUninit (sp + 0x2730#64) 64 := by
    rw [uninit_split_at sp 0x2730 16 48, uninit_split_at sp 0x2740 16 32,
        uninit_split_at sp 0x2750 16 16]
  sep_rw [hm_msg33]; sep_rw [hm_desc33]; sep_rw [hu_2730_64]
  kp_pull (FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow sp remCap ∗
    ptsTo (sp + 0x7190#64) .full _ ∗ ptsTo (sp + 0x6cf0#64) .full _ ∗
    ptsToUninit (sp + 0x2730#64) 64 ∗ ptsToUninit (sp + 0x4410#64) 64)
  refine step_kp_sha3_single hk (off := 0x0214)
    rfl hpl.ven_0214 rfl hsp16 (by omega) rfl rfl rfl (by omega)
    (by have := sp_off_bnd hsp_bnd 0x6cf0 33 (by decide); omega)
    rfl rfl rfl fast_call26_word (fun rbPost => ?_)
  rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [csRegs]
  refine FromSeedSubBase.bind_regs fun rbS hrbS => ?_
  refine Reaches.mono_pre ?_ (hcont rbS (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS])
    (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS])
    (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS]))
  rw [hseed_split]
  sep_frame

private def postSha3Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x0218 0x0038

private def postSha3Sub : CodeAtom := subAtom 208 postSha3Bytes

private def postSha3RoBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x0250 0x0080

private def postSha3RoRelocs : List RelocSite := [
  { offset := 0x00, kind := .adrpHi21, target := .atom lanon_20fd3809e27370e8d94213001821c248_29AtomId 0, addend := 0 },
  { offset := 0x04, kind := .addLo12, target := .atom lanon_20fd3809e27370e8d94213001821c248_29AtomId 0, addend := 0 },
  { offset := 0x1c, kind := .adrpHi21, target := .atom cst16_offbe0AtomId 0, addend := 0 },
  { offset := 0x24, kind := .adrpHi21, target := .atom cst16_offc00AtomId 0, addend := 0 },
  { offset := 0x28, kind := .adrpHi21, target := .atom cst16_offc10AtomId 0, addend := 0 },
  { offset := 0x3c, kind := .ldst128Lo12, target := .atom cst16_offbe0AtomId 0, addend := 0 },
  { offset := 0x40, kind := .adrpHi21, target := .atom cst16_offbf0AtomId 0, addend := 0 },
  { offset := 0x4c, kind := .ldst128Lo12, target := .atom cst16_offbf0AtomId 0, addend := 0 },
  { offset := 0x58, kind := .ldst128Lo12, target := .atom cst16_offc00AtomId 0, addend := 0 },
  { offset := 0x60, kind := .ldst128Lo12, target := .atom cst16_offc10AtomId 0, addend := 0 }
]

private def postSha3RoSub : CodeAtom :=
  Decaps768SubReloc.subAtomRel 209 postSha3RoBytes postSha3RoRelocs

private theorem postSha3Ro_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded postSha3RoSub
        (Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 209) generateKeypairAtom.id 0x0250) :=
  Decaps768SubReloc.codeAtomLoaded_subslice (idx := 209) (start := 0x0250) (len := 0x0080)
    fast_slice_eq rfl (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega)
    (by decide) (by decide) (by decide) (by decide)

private theorem rho_word64_16_24 {rho : List (BitVec 8)} (hrho : rho.length = 32) :
    word64OfBytesLE (List.drop 16 rho) 0 = word64OfBytesLE rho 16 ∧
    word64OfBytesLE (List.drop 16 rho) 8 = word64OfBytesLE rho 24 ∧
    word128OfBytesLE rho 16 = word128OfBytesLE (List.drop 16 rho) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hc := congrArg (fun l => word64OfBytesLE l 0)
      (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := List.drop 16 rho) (off := 0) (by simp [hrho]) |>.trans
        (by rw [List.drop_zero, ← AtomSep.Pure.leBytes64_word64OfBytesLE (xs := rho) (off := 16) (by omega)]))
    simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using hc
  · have hc := congrArg (fun l => word64OfBytesLE l 0)
      (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := List.drop 16 rho) (off := 8) (by simp [hrho]) |>.trans
        (by rw [List.drop_drop, show 16 + 8 = 24 from rfl, ← AtomSep.Pure.leBytes64_word64OfBytesLE (xs := rho) (off := 24) (by omega)]))
    simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using hc
  · have hc := congrArg (fun l => word128OfBytesLE l 0)
      (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := rho) (off := 16) (by omega) |>.trans
        (by rw [← List.drop_zero (l := List.drop 16 rho),
                ← AtomSep.Pure.leBytes128_word128OfBytesLE (xs := List.drop 16 rho) (off := 0) (by simp [hrho])]))
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hc

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
/-- Steps `+0x0218 .. +0x02b8 -> +0x02d0` (`SHA3-512` output unpack + `.rodata` constant spills). -/
private theorem step_kp_post_sha3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {g : List (BitVec 8)} {rbS : MachineRegs} {Rest : SepProp}
    {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (hg_len : g.length = 64)
    (hspS : rbS.sp = sp) (hfpS : rbS.x29 = sp + 0x7550#64)
    (hx19S : rbS.x19 = sp + 0x4410#64) (hx20S : rbS.x20 = sp + 0x6df8#64)
    (hx21S : rbS.x21 = sp + 0x7190#64) (hx22S : rbS.x22 = sp + 0x08d0#64)
    (hx23S : rbS.x23 = sp + 0x6cf0#64) (hx24S : rbS.x24 = sp + 0x4410#64)
    (hx25S : rbS.x25 = sp + 0x2730#64) (hx26S : rbS.x26 = sp + 0x2110#64)
    (hx27S : rbS.x27 = sp + 0x6cf0#64)
    (hcont : ∀ rbP : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp 0#64) ∗
         ptsTo (sp + 0x2730#64) .full g ∗ ptsTo sp .full (g.take 32) ∗
         ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
         kpConstLowSlots sp ∗ kpConstHighSlots sp (g.take 32) ∗
         ptsTo (sp + 0x7310#64) .full ((g.drop 32).take 32) ∗ Rest) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x0218#64)
      ((FromSeedLoadedCtx pl ∗ regsOwn rbS ∗ ptsTo (sp + 0x2730#64) .full g ∗
        ptsTo sp .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x0008#64) 8 ∗
        ptsToUninit (sp + 0x0010#64) 16 ∗ ptsToUninit (sp + 0x0038#64) 8 ∗
        ptsToUninit (sp + 0x0040#64) 8 ∗ ptsToUninit (sp + 0x0048#64) 8 ∗
        ptsToUninit (sp + 0x0050#64) 16 ∗ ptsToUninit (sp + 0x0060#64) 16 ∗
        ptsToUninit (sp + 0x0070#64) 16 ∗ ptsToUninit (sp + 0x0080#64) 8 ∗
        ptsToUninit (sp + 0x0088#64) 8 ∗ ptsToUninit (sp + 0x0090#64) 8 ∗
        ptsToUninit (sp + 0x0098#64) 8 ∗ ptsTo (sp + 0x00a0#64) .full (leBytes64 (sp + 0x2838#64)) ∗
        ptsToUninit (sp + 0x0180#64) 16 ∗ ptsToUninit (sp + 0x0190#64) 16 ∗
        ptsToUninit (sp + 0x01a0#64) 16 ∗ ptsToUninit (sp + 0x01b0#64) 16 ∗
        ptsToUninit (sp + 0x01c0#64) 16 ∗ ptsToUninit (sp + 0x7310#64) 16 ∗
        ptsToUninit (sp + 0x7320#64) 16) ∗ Rest) post := by
  simp only [AtomSep.sepConj_assoc]
  rcases rbS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x19S, x20S, x21S, x22S, x23S, x24S, x25S, x26S, x27S, _, fpS, _, spS, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hspS hfpS hx19S hx20S hx21S hx22S hx23S hx24S hx25S hx26S hx27S
  subst spS fpS x19S x20S x21S x22S x23S x24S x25S x26S x27S
  have hrho_len : (g.take 32).length = 32 := by simp [hg_len]
  have hsigma_len : ((g.drop 32).take 32).length = 32 := by simp [hg_len]
  have hg_4cells : ptsTo (sp + 0x2730#64) .full g =
      (ptsTo (sp + 0x2730#64) .full (leBytes128 (word128OfBytesLE (g.take 32) 0)) ∗
       ptsTo (sp + 0x2740#64) .full (leBytes128 (word128OfBytesLE (g.take 32) 16)) ∗
       ptsTo (sp + 0x2750#64) .full (leBytes128 (word128OfBytesLE ((g.drop 32).take 32) 0)) ∗
       ptsTo (sp + 0x2760#64) .full (leBytes128 (word128OfBytesLE ((g.drop 32).take 32) 16))) := by
    have hg_split : g = g.take 32 ++ (g.drop 32).take 32 := by
      rw [show (g.drop 32).take 32 = g.drop 32 by rw [List.take_of_length_le (by simp [hg_len])]]
      exact (List.take_append_drop 32 g).symm
    conv_lhs => rw [hg_split, ← leBytes128_pair_32 hrho_len, ← leBytes128_pair_32 hsigma_len,
                    ptsTo_append (by simp), ptsTo_append (by simp)]
    conv_lhs => rhs; rw [ptsTo_append (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, AtomSep.sepConj_assoc]
  sep_apply (ptsTo_uninit_len (addr := sp) (bs := leBytes64 0#64) (n := 8) rfl)
  have hu_sp32 : (ptsToUninit sp 8 ∗ ptsToUninit (sp + 0x0008#64) 8 ∗ ptsToUninit (sp + 0x0010#64) 16) = ptsToUninit sp 32 := by
    rw [← AtomSep.sepConj_assoc, (ptsToUninit_add (m := 8) (n := 8) (by decide)).symm, (ptsToUninit_add (m := 16) (n := 16) (by decide)).symm]
  have hu_38_16 : (ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0040#64) 8) =
      ptsToUninit (sp + 0x0038#64) 16 := (uninit_split_at sp 0x0038 8 8).symm
  have hu_90_16 : (ptsToUninit (sp + 0x0090#64) 8 ∗ ptsToUninit (sp + 0x0098#64) 8) =
      ptsToUninit (sp + 0x0090#64) 16 := (uninit_split_at sp 0x0090 8 8).symm
  have hu_190_32 : (ptsToUninit (sp + 0x0190#64) 16 ∗ ptsToUninit (sp + 0x01a0#64) 16) =
      ptsToUninit (sp + 0x0190#64) 32 := (uninit_split_at sp 0x0190 16 16).symm
  have hu_1b0_32 : (ptsToUninit (sp + 0x01b0#64) 16 ∗ ptsToUninit (sp + 0x01c0#64) 16) =
      ptsToUninit (sp + 0x01b0#64) 32 := (uninit_split_at sp 0x01b0 16 16).symm
  sep_rw [hg_4cells]; sep_rw [hu_sp32]; sep_rw [hu_38_16]; sep_rw [hu_90_16]; sep_rw [hu_190_32]; sep_rw [hu_1b0_32]
  kp_pull (FromSeedLoadedCtx pl)
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (ctx_genKp pl)) ?_
  kp_pull (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [AtomSep.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x0218) (len := 0x0038)
    postSha3Sub rfl generateKeypairAtom_len fast_slice_eq fun pl' hlink => ?_
  kp_sub_steps to 0x38
  refine reaches_exit_named_subAtom postSha3Sub rfl hlink (endOff := 0x0250) (by decide) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  kp_pull (FromSeedLoadedCtx pl)
  refine reaches_with_ro_cst16 ((ctx_sampleRo pl).trans (AtomSep.sepConj_elim_left _ _))
    (hval := cstBe0_bytes_eq) (hcont := fun _hcbe0_al hcbe0_bd => ?_)
  refine reaches_with_ro_cst16 ((ctx_sampleRo pl).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)))
    (hval := cstBf0_bytes_eq) (hcont := fun _hcbf0_al hcbf0_bd => ?_)
  refine reaches_with_ro_cst16 ((ctx_sampleRo pl).trans ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))))
    (hval := cstC00_bytes_eq) (hcont := fun _hcc00_al hcc00_bd => ?_)
  refine reaches_with_ro_cst16 ((ctx_sampleRo pl).trans ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _))))
    (hval := cstC10_bytes_eq) (hcont := fun _hcc10_al hcc10_bd => ?_)
  let plSub := Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 209) generateKeypairAtom.id 0x0250
  have hSubAddr : plSub.atomAddr postSha3RoSub.id = pl.atomAddr generateKeypairAtom.id + 0x0250#64 := by
    simp only [plSub, postSha3RoSub, Decaps768SubReloc.subAtomRel, Decaps768SubReloc.shiftPlSub,
      beq_self_eq_true, ↓reduceIte]
  rw [← hSubAddr]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ ((ctx_genKp pl).trans (postSha3Ro_sub pl))) ?_
  kp_sub_steps to 0x80
  rw [show plSub.atomAddr postSha3RoSub.id + 0x80#64 = pl.atomAddr generateKeypairAtom.id + 0x02d0#64 by
    rw [hSubAddr, BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  have hadd_all2 : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hadd_0ed0 : (sp + 0x08d0#64) + 1536#64 = sp + 0x0ed0#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_4420 : (sp + 0x4410#64) + 16#64 = sp + 0x4420#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hadd_2c48 : (sp + 0x2730#64) + 1304#64 = sp + 0x2c48#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have horr_2730 : (sp + 0x2730#64) ||| 11#64 = (sp + 0x2730#64) + 11#64 :=
    orr_11_eq_add_11 (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  have horr_6cf0 : (sp + 0x6cf0#64) ||| 11#64 = (sp + 0x6cf0#64) + 11#64 :=
    orr_11_eq_add_11 (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  obtain ⟨hrho_16_0, hrho_16_8, hrho_w16⟩ := rho_word64_16_24 hrho_len
  simp only [hadd_all2, hadd_0ed0, hadd_4420, hadd_2c48,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 11#64) = 11#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 544#64) = 544#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 256#64) = 256#64 from rfl,
    show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, show (1 : Fin 2) = ⟨1, by decide⟩ from rfl,
    horr_2730, horr_6cf0, hrho_w16,
    lane64_word128_0 (bs := g.take 32) (by omega), lane64_word128_1 (bs := g.take 32) (by omega),
    lane64_word128_0 (bs := List.drop 16 (g.take 32)) (by simp [hrho_len]),
    lane64_word128_1 (bs := List.drop 16 (g.take 32)) (by simp [hrho_len]),
    hrho_16_0, hrho_16_8]
  rw [← hrho_w16]
  have hs_38 : ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64) ++ leBytes64 (sp + 0x4420#64)) =
      (ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗ ptsTo (sp + 0x0040#64) .full (leBytes64 (sp + 0x4420#64))) :=
    (ptsTo_merge_at (base := sp) (off := 0x0038) (dq := .full) (bs1 := leBytes64 (sp + 0x0ed0#64)) (bs2 := leBytes64 (sp + 0x4420#64)) (by simp)).symm
  have hs_90 : ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x2730#64) + 11#64) ++ leBytes64 (sp + 0x2c48#64)) =
      (ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x2730#64) + 11#64)) ∗ ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x2c48#64))) :=
    (ptsTo_merge_at (base := sp) (off := 0x0090) (dq := .full) (bs1 := leBytes64 ((sp + 0x2730#64) + 11#64)) (bs2 := leBytes64 (sp + 0x2c48#64)) (by simp)).symm
  have hs_190 : ∀ a b : BitVec 128, ptsTo (sp + 0x0190#64) .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo (sp + 0x0190#64) .full (leBytes128 a) ∗ ptsTo (sp + 0x01a0#64) .full (leBytes128 b)) :=
    fun a b => (ptsTo_merge_at (base := sp) (off := 0x0190) (dq := .full) (bs1 := leBytes128 a) (bs2 := leBytes128 b) (by simp)).symm
  have hs_1b0 : ∀ a b : BitVec 128, ptsTo (sp + 0x01b0#64) .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo (sp + 0x01b0#64) .full (leBytes128 a) ∗ ptsTo (sp + 0x01c0#64) .full (leBytes128 b)) :=
    fun a b => (ptsTo_merge_at (base := sp) (off := 0x01b0) (dq := .full) (bs1 := leBytes128 a) (bs2 := leBytes128 b) (by simp)).symm
  have hm_rho : ptsTo sp .full (leBytes128 (word128OfBytesLE (g.take 32) 0) ++ leBytes128 (word128OfBytesLE (g.take 32) 16)) =
      ptsTo sp .full (g.take 32) := by rw [leBytes128_pair_32 hrho_len]
  have hm_sigma : (ptsTo (sp + 0x7310#64) .full (leBytes128 (word128OfBytesLE ((g.drop 32).take 32) 0)) ∗
      ptsTo (sp + 0x7320#64) .full (leBytes128 (word128OfBytesLE ((g.drop 32).take 32) 16))) = ptsTo (sp + 0x7310#64) .full ((g.drop 32).take 32) := by
    have h := ptsTo_merge_at (base := sp) (off := 0x7310) (dq := .full) (bs1 := leBytes128 (word128OfBytesLE ((g.drop 32).take 32) 0))
      (bs2 := leBytes128 (word128OfBytesLE ((g.drop 32).take 32) 16)) (by simp)
    simpa [leBytes128_pair_32 hsigma_len] using h
  sep_rw [hs_38]; sep_rw [hs_90]; sep_rw [hs_190]; sep_rw [hs_1b0]; sep_rw [hm_rho]; sep_rw [hm_sigma]; sep_rw [← hg_4cells]
  kp_pull (FromSeedLoadedCtx pl ∗ regsOwn _)
  rw [AtomSep.sepConj_assoc]
  refine FromSeedSubBase.bind_regs fun rbP hrbP => ?_
  have hcont' := hcont rbP
  rw [show kpOuterRegs rbP pl sp 0#64 = rbP by rw [hrbP]; rfl] at hcont'
  refine Reaches.mono_pre ?_ hcont'
  unfold kpConstLowSlots kpConstHighSlots rhoDupSlots rhoDupVec
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl]
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
/-- Steps `generateKeypairAtom` `+0x0044 .. +0x02b8 -> +0x02d0`. -/
theorem step_kp_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl)
    {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
    {seed : List.Vector (BitVec 8) 64}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hrem : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_fp : rb.x29 = sp + 0x7550#64)
    (hrb_x0 : rb.x0 = seedPtr) (hrb_x1 : rb.x1 = outPtr)
    (hcont : ∀ rbP : MachineRegs,
      let g := sha3_512List (seed.toList.take 32 ++ [3#8])
      let rho := g.take 32
      let sigma := (g.drop 32).take 32
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp 0#64) ∗
         StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
         kpHeaderSep sp seedPtr outPtr rho ∗ kpConstLowSlots sp ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
         ptsToUninit (sp + 0x00b0#64) 0x00d0 ∗ kpConstHighSlots sp rho ∗
         ptsToUninit (sp + 0x01d0#64) 0x0700 ∗
         ptsTo (sp + 0x08d0#64) .full (List.replicate 0x0600 0#8) ∗
         aMat9Sep sp .full (fun _ _ => zeroPoly16) ∗
         ptsToUninit (sp + 0x20d0#64) 0x5240 ∗
         ptsTo (sp + 0x7310#64) .full sigma ∗
         ptsToUninit (sp + 0x7330#64) 0x01e0 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x0044#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x7510 ∗ R) post := by
  have hpull_seed :
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x7510 ∗ R) =
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
       ptsToUninit sp 0x7510 ∗ (ptsTo seedPtr dqSeed seed.toList ∗ R)) := by sep_perm
  rw [hpull_seed]
  refine step_kp_zero hpl hsp16 hsp_bnd hrb_sp hrb_fp hrb_x0 hrb_x1
    fun rbZ hspZ hfpZ hx19Z hx20Z hx22Z hx23Z hx24Z hx25Z hx26Z hx27Z => ?_
  kp_pull (FromSeedLoadedCtx pl ∗ regsOwn rbZ ∗ StackBelow sp remCap ∗
    ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit (sp + 0x0028#64) 8 ∗
    ptsTo (sp + 0x2730#64) .full (List.replicate 0x0620 0#8) ∗ ptsTo (sp + 0x4410#64) .full (List.replicate 0x1840 0#8) ∗
    ptsToUninit (sp + 0x6cf0#64) 16 ∗ ptsToUninit (sp + 0x6d00#64) 16 ∗ ptsToUninit (sp + 0x6d10#64) 1 ∗
    ptsToUninit (sp + 0x7190#64) 8 ∗ ptsToUninit (sp + 0x7198#64) 8 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗ ptsToUninit (sp + 0x71a8#64) 8)
  refine step_kp_sha3_block hpl hk hsp16 hsp_bnd hrem
    hspZ hfpZ hx19Z hx20Z hx22Z hx23Z hx24Z hx25Z hx26Z hx27Z
    fun rbS hspS hfpS hx19S hx20S hx21S hx22S hx23S hx24S hx25S hx26S hx27S => ?_
  dsimp only
  have hlen_msg33 : (seed.toList.take 32 ++ [3#8]).length = 33 := by simp
  generalize hg_def : sha3_512List (seed.toList.take 32 ++ [3#8]) = g
  have hg_len : g.length = 64 := hg_def ▸ sha3_512List_length _
  kp_pull (FromSeedLoadedCtx pl ∗ regsOwn rbS ∗ ptsTo (sp + 0x2730#64) .full g ∗
    ptsTo sp .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x0008#64) 8 ∗ ptsToUninit (sp + 0x0010#64) 16 ∗
    ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0040#64) 8 ∗ ptsToUninit (sp + 0x0048#64) 8 ∗
    ptsToUninit (sp + 0x0050#64) 16 ∗ ptsToUninit (sp + 0x0060#64) 16 ∗ ptsToUninit (sp + 0x0070#64) 16 ∗
    ptsToUninit (sp + 0x0080#64) 8 ∗ ptsToUninit (sp + 0x0088#64) 8 ∗ ptsToUninit (sp + 0x0090#64) 8 ∗
    ptsToUninit (sp + 0x0098#64) 8 ∗ ptsTo (sp + 0x00a0#64) .full (leBytes64 (sp + 0x2838#64)) ∗
    ptsToUninit (sp + 0x0180#64) 16 ∗ ptsToUninit (sp + 0x0190#64) 16 ∗ ptsToUninit (sp + 0x01a0#64) 16 ∗
    ptsToUninit (sp + 0x01b0#64) 16 ∗ ptsToUninit (sp + 0x01c0#64) 16 ∗
    ptsToUninit (sp + 0x7310#64) 16 ∗ ptsToUninit (sp + 0x7320#64) 16)
  refine step_kp_post_sha3 hsp16 hg_len
    hspS hfpS hx19S hx20S hx21S hx22S hx23S hx24S hx25S hx26S hx27S fun rbP => ?_
  sep_rw [zeros_6208_to_aMat9 sp]
  sep_apply (ptsTo_uninit_len (addr := sp + 0x20d0#64) (bs := List.replicate 0x0040 (0#8 : BitVec 8)) (n := 0x0040) (List.length_replicate ..))
  sep_apply (ptsTo_uninit_len (addr := sp + 0x2110#64) (bs := List.replicate 0x0620 (0#8 : BitVec 8)) (n := 0x0620) (List.length_replicate ..))
  sep_apply (ptsTo_uninit_len (addr := sp + 0x2730#64) (bs := g) (n := 0x0040) hg_len)
  sep_apply (ptsTo_uninit_len (addr := sp + 0x4410#64) (bs := g) (n := 0x0040) hg_len)
  sep_apply (ptsTo_uninit_len (addr := sp + 0x6270#64) (bs := List.replicate 0x0600 (0#8 : BitVec 8)) (n := 0x0600) (List.length_replicate ..))
  sep_apply (ptsTo_uninit_len (addr := sp + 0x6cf0#64) (bs := seed.toList.take 32 ++ [3#8]) (n := 33) hlen_msg33)
  sep_apply (ptsTo_uninit_len (addr := sp + 0x7190#64)
    (bs := keccakSlicePairBytes (sp + 0x6cf0#64) (seed.toList.take 32 ++ [3#8]).length
      (sp + 0x6cf0#64) (seed.toList.take 32 ++ [3#8]).length)
    (n := 0x0020) (by simp [KeccakNeonSpec.keccakSlicePairBytes_length]))
  have hu_5240 : ptsToUninit (sp + 0x20d0#64) 0x5240 =
      (ptsToUninit (sp + 0x20d0#64) 0x0040 ∗ ptsToUninit (sp + 0x2110#64) 0x0620 ∗
       ptsToUninit (sp + 0x2730#64) 0x0040 ∗ ptsToUninit (sp + 0x2770#64) 0x05e0 ∗
       ptsToUninit (sp + 0x2d50#64) 0x16c0 ∗ ptsToUninit (sp + 0x4410#64) 0x0040 ∗
       ptsToUninit (sp + 0x4450#64) 0x1800 ∗ ptsToUninit (sp + 0x5c50#64) 0x0620 ∗
       ptsToUninit (sp + 0x6270#64) 0x0600 ∗ ptsToUninit (sp + 0x6870#64) 0x0480 ∗
       ptsToUninit (sp + 0x6cf0#64) 33 ∗ ptsToUninit (sp + 0x6d11#64) 0x047f ∗
       ptsToUninit (sp + 0x7190#64) 0x0020 ∗ ptsToUninit (sp + 0x71b0#64) 0x0160) := by
    rw [uninit_split_at sp 0x20d0 0x0040 0x5200, uninit_split_at sp 0x2110 0x0620 0x4be0,
        uninit_split_at sp 0x2730 0x0040 0x4ba0, uninit_split_at sp 0x2770 0x05e0 0x45c0,
        uninit_split_at sp 0x2d50 0x16c0 0x2f00, uninit_split_at sp 0x4410 0x0040 0x2ec0,
        uninit_split_at sp 0x4450 0x1800 0x16c0, uninit_split_at sp 0x5c50 0x0620 0x10a0,
        uninit_split_at sp 0x6270 0x0600 0x0aa0, uninit_split_at sp 0x6870 0x0480 0x0620,
        uninit_split_at sp 0x6cf0 33 0x05ff, uninit_split_at sp 0x6d11 0x047f 0x0180,
        uninit_split_at sp 0x7190 0x0020 0x0160]
  have hcont' := hcont rbP; dsimp only at hcont'; rw [hg_def] at hcont'
  refine Reaches.mono_pre ?_ hcont'
  rw [hu_5240]; unfold kpHeaderSep; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttInit
