/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleDiv
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberAux
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Round-3 Kyber-1024 `SampleNTT` Non-Terminating Divergence Contracts (`SampleNttDivKyber`)

Proves end-to-end machine-level `SampleNTT` divergence (`SampleNttDivergesAtPl` /
`SampleNttStuckPost` / `SampleNttExcuseCtx` via `Carbon.ExecAt.stop_diverge_loop`) for
`libcrux_ml_kem::mlkem1024::kyber::encapsulate` (`kyberEncapsSym`) and
`libcrux_ml_kem::mlkem1024::kyber::decapsulate` (`kyberDecapsSym`) when
`¬ Kyber1024EncapsTerminates pkBs` / `¬ Kyber1024DecapsTerminates dkBs`, and exports
`AbiCallOk` stuckness and unconditional contracts for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac Entails ExecAt MachineRegs Reaches SepNoStop SepPersistent SepProp
  StackBelow emp pers_dup ptsTo ptsTo_append ptsToUninit pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_intro stopAllowed
  step_atom_jump26)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates Kyber1024DecapsTerminates Kyber1024KeyGenTerminates
  kyber1024Encaps kyber1024Decaps kyber1024KeyPair byteDecodeMod decodeAndDecompress polyNtt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_256List_length)
open LibsignalBinary.Proofs.Crypto.Spec (kyberEncapsSym kyberDecapsSym kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttDivergesAtPl SampleNttStuckPost SampleNttExcuseCtx
  sampleNttStuckPost_absorb reaches_of_sampleNttStuck
  SampleNttStuckPostKeygen SampleNttExcuseCtxKeygen reaches_of_sampleNttStuckKeygen)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect (IsNonZeroCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize (Deserialize11Ctx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsAtom kyberEncapsNeonAtom kyberDecapsAtom kyberDecapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberEncapsRodataCtx KyberDecapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  step_encaps_prologue_alloc step_decaps_prologue_alloc)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (encMsgSpillBytes uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit (step_encaps_init)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser (step_encaps_deser)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  encRowConsts encRowScratchUninit encLowScratchRanges enc_row_hdr_lt4 enc_setup_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps (
  sampleEncapsPlacement_of_kyber encapsSampleCtx_of_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS (step_decaps_deser_s)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat (step_decaps_uhat)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt (step_decaps_decrypt)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (
   KyberSampleDecapsPlacement DecapsSampleCtx
   decRowConsts decRowScratchUninit decLowInitPre dec_row_hdr_lt4 dec_setup_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 (
  kyber1024EncapsulateCallSpec kyber1024DecapsulateCallSpec
  kyber1024_encapsulate_sym_ok kyber1024_decapsulate_term_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  KyberKeyGenPlacement KyberKeyGenLoadedCtx kyberKeyGenCallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop (kyber1024_keygen_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleDiv (
  kyber1024_keygen_sampleNttStuckPost)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberAux (
  RowTerminates exists_first_div_row LoopMid reaches_back_loopMid
  EncLoopInv enc_row_term_ok enc_row_enter_hdr enc_loop_mid
  DecLoopInv dec_row_term_ok dec_row_enter_hdr dec_loop_mid)

/-! ## 1. `SepNoStop` Instances & Shared Matrix-Buffer Helpers -/

private instance (pl : LinkPlacement) : SepNoStop (KyberEncapsRodataCtx pl) := by unfold KyberEncapsRodataCtx; infer_instance
private instance (pl : LinkPlacement) : SepNoStop (KyberDecapsRodataCtx pl) := by unfold KyberDecapsRodataCtx; infer_instance
private instance (pl : LinkPlacement) : SepNoStop (KeccakNeonLoadedCtx pl) := by unfold KeccakNeonLoadedCtx; infer_instance
private instance (pl : LinkPlacement) : SepNoStop (Deserialize11Ctx pl) := by unfold Deserialize11Ctx; infer_instance
private instance (pl : LinkPlacement) : SepNoStop (ConstantTimeOpsCtx pl) := by unfold ConstantTimeOpsCtx IsNonZeroCtx; infer_instance
instance instSepNoStopKyber1024LoadedCtx (pl : LinkPlacement) : SepNoStop (Kyber1024LoadedCtx pl) := by
  unfold Kyber1024LoadedCtx; infer_instance

private theorem pc_ne_add_4c (base : BitVec 64) (off mid : Nat) (hne : BitVec.ofNat 64 mid ≠ BitVec.ofNat 64 off) :
    base + BitVec.ofNat 64 mid ≠ base + BitVec.ofNat 64 off := by bv_omega

private theorem replicate_row_split (sp : BitVec 64) (off : Nat) :
    ptsTo (sp + BitVec.ofNat 64 off) .full (List.replicate 0x800 0#8) =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 0x200)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 0x400)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 0x600)) .full (List.replicate 512 0#8)) := by
  have hr := fun m n : Nat => List.replicate_add m n 0#8
  rw [show (0x800 : Nat) = 512 + (512 + (512 + 512)) from rfl, hr 512 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, Carbon.atomAddr_add_off_add sp off 512, hr 512 _, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, Carbon.atomAddr_add_off_add sp (off + 512) 512, hr 512 512, ptsTo_append (by simp only [List.length_replicate]; decide),
      List.length_replicate, Carbon.atomAddr_add_off_add sp (off + 512 + 512) 512,
      show off + 512 = off + 0x200 from rfl, show off + 0x200 + 512 = off + 0x400 by omega, show off + 0x400 + 512 = off + 0x600 by omega]

private theorem replicate_8192_split16_at (sp : BitVec 64) (base : Nat) :
    ptsTo (sp + BitVec.ofNat 64 base) .full (List.replicate 0x2000 0#8) =
      (ptsTo (sp + BitVec.ofNat 64 base) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0x200)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (base + 0x400)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0x600)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (base + 0x800)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0xa00)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (base + 0xc00)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0xe00)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (base + 0x1000)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0x1200)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (base + 0x1400)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0x1600)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (base + 0x1800)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0x1a00)) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + BitVec.ofNat 64 (base + 0x1c00)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (base + 0x1e00)) .full (List.replicate 512 0#8)) := by
  have hr := fun m n : Nat => List.replicate_add m n 0#8
  rw [show (0x2000 : Nat) = 0x800 + (0x800 + (0x800 + 0x800)) from rfl,
      hr 0x800 _, ptsTo_append (by simp only [List.length_replicate]; decide), List.length_replicate, Carbon.atomAddr_add_off_add sp base 0x800,
      hr 0x800 _, ptsTo_append (by simp only [List.length_replicate]; decide), List.length_replicate, Carbon.atomAddr_add_off_add sp (base + 0x800) 0x800,
      hr 0x800 0x800, ptsTo_append (by simp only [List.length_replicate]; decide), List.length_replicate, Carbon.atomAddr_add_off_add sp (base + 0x800 + 0x800) 0x800,
      show base + 0x800 + 0x800 = base + 0x1000 by omega, show base + 0x1000 + 0x800 = base + 0x1800 by omega,
      replicate_row_split sp base, replicate_row_split sp (base + 0x800), replicate_row_split sp (base + 0x1000), replicate_row_split sp (base + 0x1800)]
  simp only [Nat.add_assoc, Nat.reduceAdd, Carbon.sepConj_assoc]

private theorem swap_row_pre (ctx reg c s u0 u1 u2 u3 p0 p1 p2 p3 tail : SepProp) :
    (ctx ∗ (reg ∗ (u0 ∗ (u1 ∗ (u2 ∗ (u3 ∗ (p0 ∗ (p1 ∗ (p2 ∗ (p3 ∗ (c ∗ (s ∗ tail)))))))))))) ⊢
      (ctx ∗ (reg ∗ (c ∗ s ∗ u1 ∗ u0 ∗ u2 ∗ u3 ∗ p0 ∗ p1 ∗ p2 ∗ p3 ∗ tail))) := by sep_perm

/-! ## 2. Encaps & Decaps Prefix Rows into Diverging Row Loop Header -/

set_option maxHeartbeats 400000 in
private theorem step_encaps_samplentt_div {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqPk dqRand : Dfrac} {pk : List.Vector (BitVec 8) 1568} {rand : List.Vector (BitVec 8) 32}
    {i₀ : Nat} (hi₀ : i₀ < 4)
    (hprev : ∀ r < i₀, RowTerminates ((pk.toList.drop 1536).take 32) r)
    (hdiv : ¬ RowTerminates ((pk.toList.drop 1536).take 32) i₀)
    {m kBar r tHatBs0 tHatBs1 tHatBs2 tHatBs3 : List (BitVec 8)}
    {rb : MachineRegs} {spF sretPtr pkPtr randPtr : BitVec 64} {R : SepProp}
    (hspF_va : spF.toNat + 32992 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8120#64)
    (hx19 : rb.x19 = spF + 0xa30#64) (hx20 : rb.x20 = pkPtr)
    (hx22 : rb.x22 = spF + 0x68c0#64) (hx24 : rb.x24 = spF + 0x69c8#64) :
    Reaches (fun _ => False) (pl.atomAddr kyberEncapsNeonAtom.id + 0x072c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo pkPtr dqPk pk.toList ∗ ptsTo randPtr dqRand rand.toList ∗
        ptsToUninit spF 0x08 ∗ ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) ∗ ptsToUninit (spF + 0x90#64) 0x58 ∗
        ptsTo (spF + 0xe8#64) .full (leBytes64 (spF + 0x71e8#64)) ∗ ptsToUninit (spF + 0xf0#64) 0x900 ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗ ptsTo (spF + 0xa10#64) .full r ∗
        ptsToUninit (spF + 0xa30#64) 0x2820 ∗
        ptsTo (spF + 0x3250#64) .full (List.replicate 0x2000 0#8) ∗
        ptsTo (spF + 0x5250#64) .full tHatBs0 ∗ ptsTo (spF + 0x5450#64) .full tHatBs1 ∗
        ptsTo (spF + 0x5650#64) .full tHatBs2 ∗ ptsTo (spF + 0x5850#64) .full tHatBs3 ∗
        ptsTo (spF + 0x5a50#64) .full (List.replicate 32 0#8) ∗
        ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R)
      (fun pc => ⌜pc = pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64⌝ ∗
        EncLoopInv pl (Kyber1024LoadedCtx pl) spF (spF + 0x8120#64)
          ((pk.toList.drop 1536).take 32) i₀ 0) := by
  let rho := (pk.toList.drop 1536).take 32
  have hrho_eq : pk.toList.drop 1536 = rho := by
    dsimp only [rho]; rw [List.take_of_length_le (by simp [pk.toList_length])]
  have hrho_len : rho.length = 32 := by dsimp only [rho]; simp [pk.toList_length]
  have hpk_split : ptsTo pkPtr dqPk pk.toList =
      (ptsTo pkPtr dqPk (pk.toList.take 1536) ∗ ptsTo (pkPtr + 0x600#64) dqPk rho) := by
    conv_lhs => rw [← List.take_append_drop 1536 pk.toList, hrho_eq]
    have ht1536 : (pk.toList.take 1536).length = 1536 := by simp [pk.toList_length]
    rw [ptsTo_append (by rw [ht1536, hrho_len]; decide), ht1536, show BitVec.ofNat 64 1536 = 0x600#64 from rfl]
  have h90_split : ptsToUninit (spF + 0x90#64) 0x58 =
      (ptsToUninit (spF + 0x90#64) 0x40 ∗ ptsToUninit (spF + 0xd0#64) 0x08 ∗ ptsToUninit (spF + 0xd8#64) 0x10) := by
    rw [show (0x58 : Nat) = 0x40 + (0x08 + 0x10) from rfl,
        uninit_split_at spF 0x90 0x40 (0x08 + 0x10), uninit_split_at spF 0xd0 0x08 0x10]
  have hf0_split : ptsToUninit (spF + 0xf0#64) 0x900 =
      (ptsToUninit (spF + 0xf0#64) 0x6f0 ∗ ptsToUninit (spF + 0x7e0#64) 0x10 ∗
        ptsToUninit (spF + 0x7f0#64) 0x10 ∗ ptsToUninit (spF + 0x800#64) 0x10 ∗
        ptsToUninit (spF + 0x810#64) 0x1a0 ∗ ptsToUninit (spF + 0x9b0#64) 0x40) := by
    rw [show (0x900 : Nat) = 0x6f0 + (0x10 + (0x10 + (0x10 + (0x1a0 + 0x40)))) from rfl,
        uninit_split_at spF 0xf0 0x6f0 _, uninit_split_at spF 0x7e0 0x10 _,
        uninit_split_at spF 0x7f0 0x10 _, uninit_split_at spF 0x800 0x10 _,
        uninit_split_at spF 0x810 0x1a0 0x40]
  have ha30_split : ptsToUninit (spF + 0xa30#64) 0x2820 =
      (ptsToUninit (spF + 0xa30#64) 2176 ∗ ptsToUninit (spF + 0x12b0#64) 0x1fa0) :=
    uninit_split_at spF 0xa30 2176 0x1fa0
  have h5a70_split : ptsToUninit (spF + 0x5a70#64) 0x2670 =
      (ptsToUninit (spF + 0x5a70#64) 0x650 ∗ ptsToUninit (spF + 0x60c0#64) 32 ∗
        ptsToUninit (spF + 0x60e0#64) 0x7e0 ∗ ptsToUninit (spF + 0x68c0#64) 672 ∗
        ptsToUninit (spF + 0x6b60#64) 0x580 ∗ ptsToUninit (spF + 0x70e0#64) 2016 ∗
        ptsToUninit (spF + 0x78c0#64) 0x820) := by
    rw [show (0x2670 : Nat) = 0x650 + (32 + (0x7e0 + (672 + (0x580 + (2016 + 0x820))))) from rfl,
        uninit_split_at spF 0x5a70 0x650 _, uninit_split_at spF 0x60c0 32 _,
        uninit_split_at spF 0x60e0 0x7e0 _, uninit_split_at spF 0x68c0 672 _,
        uninit_split_at spF 0x6b60 0x580 _, uninit_split_at spF 0x70e0 2016 0x820]
  rw [hpk_split, h90_split, hf0_split, ha30_split, h5a70_split]; flat_sp
  pull_sp_group spF [0x90, 0xd8, 0xf0, 0x7f0, 0x810]
  change Reaches _ _ (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ (encLowScratchRanges spF ∗ _))) _
  pull_sp spF [0xe8, 0x60c0, 0xa30, 0x68c0, 0x70e0, 0x3250]; pull_sp pkPtr [0x600]
  have hswap0 : ∀ (ctx reg pk e8 u60c0 ua30 u68c0 u70e0 m3250 low tail : SepProp),
      (ctx ∗ (reg ∗ (pk ∗ (e8 ∗ (u60c0 ∗ (ua30 ∗ (u68c0 ∗ (u70e0 ∗ (m3250 ∗ (low ∗ tail)))))))))) ⊢
      (ctx ∗ (reg ∗ (pk ∗ e8 ∗ low ∗ u60c0 ∗ ua30 ∗ u68c0 ∗ u70e0 ∗ m3250 ∗ tail))) := by intros; sep_perm
  refine Reaches.mono_pre (hswap0 _ _ _ _ _ _ _ _ _ _ _) ?_
  have hplE := sampleEncapsPlacement_of_kyber hpl
  have hctxE := encapsSampleCtx_of_kyber pl
  have hspBnd : spF.toNat + 0x8000 ≤ 2 ^ 64 := by omega
  rw [show (0x3250#64 : BitVec 64) = BitVec.ofNat 64 0x3250 from rfl, replicate_8192_split16_at spF 0x3250]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enc_setup_ok hctxE hspF_al hrho_len hsp hx19 hx20 hx22 hx24 hx29 fun rb0 hr0 => ?_
  flat_sp; pull_sp spF [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x3250, 0x3450, 0x3650, 0x3850]
  have hpk_swap : ∀ (a b c d : SepProp), (a ∗ (b ∗ (c ∗ d))) = (b ∗ (c ∗ (a ∗ d))) := by
    intro a b c d; apply Entails.antisymm <;> sep_perm
  rw [hpk_swap (ptsTo (pkPtr + 0x600#64) dqPk rho) (encRowConsts spF .full rho) (encRowScratchUninit spF)]
  by_cases hi0 : i₀ = 0
  · subst hi0; exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
      (enc_row_enter_hdr (i := 0) hplE hctxE hspF_al hspBnd hdiv hrho_len (by decide) hr0)
  refine Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_term_ok (i := 0) hplE hctxE hspF_al hspBnd (hprev 0 (by omega)) hrho_len (by decide) hr0
      fun rb0' _ _ _ _ hs0 hx1_0 h19_0 h21_0 h24_0 h26_0 h27_0 h29_0 _ _ _ _ => ?_)
  refine enc_row_hdr_lt4 (i := 1) hctxE hspF_al (by decide)
    hs0 hx1_0 h19_0 h21_0 h24_0 h26_0 h27_0 h29_0 fun rb1 hr1 => ?_
  flat_sp; pull_sp spF [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x3a50, 0x3c50, 0x3e50, 0x4050]
  by_cases hi1 : i₀ = 1
  · subst hi1; exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
      (enc_row_enter_hdr (i := 1) hplE hctxE hspF_al hspBnd hdiv hrho_len (by decide) hr1)
  refine Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_term_ok (i := 1) hplE hctxE hspF_al hspBnd (hprev 1 (by omega)) hrho_len (by decide) hr1
      fun rb1' _ _ _ _ hs1 hx1_1 h19_1 h21_1 h24_1 h26_1 h27_1 h29_1 _ _ _ _ => ?_)
  refine enc_row_hdr_lt4 (i := 2) hctxE hspF_al (by decide)
    hs1 hx1_1 h19_1 h21_1 h24_1 h26_1 h27_1 h29_1 fun rb2 hr2 => ?_
  flat_sp; pull_sp spF [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x4250, 0x4450, 0x4650, 0x4850]
  by_cases hi2 : i₀ = 2
  · subst hi2; exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
      (enc_row_enter_hdr (i := 2) hplE hctxE hspF_al hspBnd hdiv hrho_len (by decide) hr2)
  obtain rfl : i₀ = 3 := by omega
  refine Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_term_ok (i := 2) hplE hctxE hspF_al hspBnd (hprev 2 (by decide)) hrho_len (by decide) hr2
      fun rb2' _ _ _ _ hs2 hx1_2 h19_2 h21_2 h24_2 h26_2 h27_2 h29_2 _ _ _ _ => ?_)
  refine enc_row_hdr_lt4 (i := 3) hctxE hspF_al (by decide)
    hs2 hx1_2 h19_2 h21_2 h24_2 h26_2 h27_2 h29_2 fun rb3 hr3 => ?_
  flat_sp; pull_sp spF [0x0a30, 0x60c0, 0x68c0, 0x70e0, 0x4a50, 0x4c50, 0x4e50, 0x5050]
  exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (enc_row_enter_hdr (i := 3) hplE hctxE hspF_al hspBnd hdiv hrho_len (by decide) hr3)

set_option maxHeartbeats 400000 in
private theorem step_decaps_samplentt_div {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqSk : Dfrac} {sk : List.Vector (BitVec 8) 3168}
    {i₀ : Nat} (hi₀ : i₀ < 4)
    (hprev : ∀ r < i₀, RowTerminates ((sk.toList.drop 3072).take 32) r)
    (hdiv : ¬ RowTerminates ((sk.toList.drop 3072).take 32) i₀)
    {rb : MachineRegs} {spF skPtr : BitVec 64} {R : SepProp}
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx20 : rb.x20 = spF + 0x7058#64) (hx22 : rb.x22 = spF + 0x10c0#64)
    (hx26 : rb.x26 = spF + 0x6f50#64) :
    Reaches (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id + 0x408c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ ptsTo skPtr dqSk sk.toList ∗
        ptsToUninit (spF + 0x0b0#64) 0x58 ∗
        ptsTo (spF + 0x108#64) .full (leBytes64 (spF + 0x7878#64)) ∗
        ptsToUninit (spF + 0x110#64) 0x70 ∗ ptsToUninit (spF + 0x1a0#64) 0x6f0 ∗
        ptsTo (spF + 0x890#64) .full (leBytes64 skPtr) ∗
        ptsToUninit (spF + 0x898#64) 0x1a8 ∗ ptsToUninit (spF + 0xa80#64) 0x2e60 ∗
        ptsTo (spF + 0x38e0#64) .full (List.replicate 0x2000 0#8) ∗
        ptsToUninit (spF + 0x6100#64) 0x2600 ∗ R)
      (fun pc => ⌜pc = pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64⌝ ∗
        DecLoopInv pl (Kyber1024LoadedCtx pl) spF (spF + 0x8830#64)
          ((sk.toList.drop 3072).take 32) i₀ 0) := by
  let rho := (sk.toList.drop 3072).take 32
  have hrho_len : rho.length = 32 := by dsimp only [rho]; simp [sk.toList_length]
  have hsk_split : ptsTo skPtr dqSk sk.toList =
      (ptsTo skPtr dqSk (sk.toList.take 3072) ∗ ptsTo (skPtr + 0xc00#64) dqSk rho ∗
        ptsTo (skPtr + 0xc20#64) dqSk (sk.toList.drop 3104)) := by
    have h1 : sk.toList = sk.toList.take 3072 ++ (rho ++ sk.toList.drop 3104) := by
      conv_lhs => rw [← List.take_append_drop 3072 sk.toList]
      apply congrArg (sk.toList.take 3072 ++ ·)
      conv_lhs => rw [← List.take_append_drop 32 (sk.toList.drop 3072)]
      rw [List.drop_drop]
    have ht3072 : (sk.toList.take 3072).length = 3072 := by simp [sk.toList_length]
    have hd3104 : (sk.toList.drop 3104).length = 64 := by simp [sk.toList_length]
    conv_lhs => rw [h1]
    rw [ptsTo_append (by rw [ht3072, List.length_append, hrho_len, hd3104]; decide),
        ht3072, show BitVec.ofNat 64 3072 = 0xc00#64 from rfl,
        ptsTo_append (by rw [hrho_len, hd3104]; decide), hrho_len, Carbon.atomAddr_add_off_add skPtr 0xc00 32]
  have ha80_split : ptsToUninit (spF + 0xa80#64) 0x2e60 =
      (ptsToUninit (spF + 0xa80#64) 0x640 ∗ ptsToUninit (spF + 0x10c0#64) 2176 ∗ ptsToUninit (spF + 0x1940#64) 0x1fa0) := by
    rw [show (0x2e60 : Nat) = 0x640 + (2176 + 0x1fa0) from rfl,
        uninit_split_at spF 0xa80 0x640 (2176 + 0x1fa0), uninit_split_at spF 0x10c0 2176 0x1fa0]
  have h6100_split : ptsToUninit (spF + 0x6100#64) 0x2600 =
      (ptsToUninit (spF + 0x6100#64) 0x650 ∗ ptsToUninit (spF + 0x6750#64) 32 ∗
        ptsToUninit (spF + 0x6770#64) 0x7e0 ∗ ptsToUninit (spF + 0x6f50#64) 672 ∗
        ptsToUninit (spF + 0x71f0#64) 0x580 ∗ ptsToUninit (spF + 0x7770#64) 2016 ∗
        ptsToUninit (spF + 0x7f50#64) 0x7b0) := by
    rw [show (0x2600 : Nat) = 0x650 + (32 + (0x7e0 + (672 + (0x580 + (2016 + 0x7b0))))) from rfl,
        uninit_split_at spF 0x6100 0x650 _, uninit_split_at spF 0x6750 32 _,
        uninit_split_at spF 0x6770 0x7e0 _, uninit_split_at spF 0x6f50 672 _,
        uninit_split_at spF 0x71f0 0x580 _, uninit_split_at spF 0x7770 2016 0x7b0]
  rw [hsk_split, ha80_split, h6100_split]; flat_sp
  pull_sp_group spF [0x0b0, 0x108, 0x110, 0x1a0, 0x890, 0x898]
  change Reaches _ _ (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ (decLowInitPre spF skPtr ∗ _))) _
  pull_sp spF [0x6750, 0x10c0, 0x6f50, 0x7770, 0x38e0]; pull_sp skPtr [0xc00]
  have hswap0 : ∀ (ctx reg sk u6750 u10c0 u6f50 u7770 m38e0 low tail : SepProp),
      (ctx ∗ (reg ∗ (sk ∗ (u6750 ∗ (u10c0 ∗ (u6f50 ∗ (u7770 ∗ (m38e0 ∗ (low ∗ tail))))))))) ⊢
      (ctx ∗ (reg ∗ (sk ∗ low ∗ u6750 ∗ u10c0 ∗ u6f50 ∗ u7770 ∗ m38e0 ∗ tail))) := by intros; sep_perm
  refine Reaches.mono_pre (hswap0 _ _ _ _ _ _ _ _ _ _) ?_
  have hplD := KyberSampleDecapsPlacement.of_kyber1024 hpl
  have hctxD := DecapsSampleCtx.of_loadedCtx pl
  have hspBnd : spF.toNat + 0x8000 ≤ 2 ^ 64 := by omega
  rw [show (0x38e0#64 : BitVec 64) = BitVec.ofNat 64 0x38e0 from rfl, replicate_8192_split16_at spF 0x38e0]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine dec_setup_ok hctxD hspF_al hrho_len hsp hx20 hx22 hx26 hx29 fun rb0 hr0 => ?_
  flat_sp; pull_sp spF [0x10c0, 0x6750, 0x6f50, 0x7770, 0x38e0, 0x3ae0, 0x3ce0, 0x3ee0]
  have hsk_swap : ∀ (a b c d : SepProp), (a ∗ (b ∗ (c ∗ d))) = (b ∗ (c ∗ (a ∗ d))) := by
    intro a b c d; apply Entails.antisymm <;> sep_perm
  rw [hsk_swap (ptsTo (skPtr + 0xc00#64) dqSk rho) (decRowConsts spF .full rho) (decRowScratchUninit spF)]
  by_cases hi0 : i₀ = 0
  · subst hi0; exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dec_row_enter_hdr (i := 0) hplD hctxD hspF_al hspBnd hdiv hrho_len (by decide) hr0)
  refine Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_term_ok (i := 0) hplD hctxD hspF_al hspBnd (hprev 0 (by omega)) hrho_len (by decide) hr0
      fun rb0' _ _ _ _ hs0 hx1_0 h19_0 h20_0 h22_0 h24_0 h27_0 h29_0 _ _ _ _ => ?_)
  refine dec_row_hdr_lt4 (i := 1) hctxD hspF_al (by decide)
    hs0 hx1_0 h19_0 h20_0 h22_0 h24_0 h27_0 h29_0 fun rb1 hr1 => ?_
  flat_sp; pull_sp spF [0x10c0, 0x6750, 0x6f50, 0x7770, 0x40e0, 0x42e0, 0x44e0, 0x46e0]
  by_cases hi1 : i₀ = 1
  · subst hi1; exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dec_row_enter_hdr (i := 1) hplD hctxD hspF_al hspBnd hdiv hrho_len (by decide) hr1)
  refine Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_term_ok (i := 1) hplD hctxD hspF_al hspBnd (hprev 1 (by omega)) hrho_len (by decide) hr1
      fun rb1' _ _ _ _ hs1 hx1_1 h19_1 h20_1 h22_1 h24_1 h27_1 h29_1 _ _ _ _ => ?_)
  refine dec_row_hdr_lt4 (i := 2) hctxD hspF_al (by decide)
    hs1 hx1_1 h19_1 h20_1 h22_1 h24_1 h27_1 h29_1 fun rb2 hr2 => ?_
  flat_sp; pull_sp spF [0x10c0, 0x6750, 0x6f50, 0x7770, 0x48e0, 0x4ae0, 0x4ce0, 0x4ee0]
  by_cases hi2 : i₀ = 2
  · subst hi2; exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dec_row_enter_hdr (i := 2) hplD hctxD hspF_al hspBnd hdiv hrho_len (by decide) hr2)
  obtain rfl : i₀ = 3 := by omega
  refine Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_term_ok (i := 2) hplD hctxD hspF_al hspBnd (hprev 2 (by decide)) hrho_len (by decide) hr2
      fun rb2' _ _ _ _ hs2 hx1_2 h19_2 h20_2 h22_2 h24_2 h27_2 h29_2 _ _ _ _ => ?_)
  refine dec_row_hdr_lt4 (i := 3) hctxD hspF_al (by decide)
    hs2 hx1_2 h19_2 h20_2 h22_2 h24_2 h27_2 h29_2 fun rb3 hr3 => ?_
  flat_sp; pull_sp spF [0x10c0, 0x6750, 0x6f50, 0x7770, 0x50e0, 0x52e0, 0x54e0, 0x56e0]
  exact Reaches.mono_pre (swap_row_pre _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dec_row_enter_hdr (i := 3) hplD hctxD hspF_al hspBnd hdiv hrho_len (by decide) hr3)

/-! ## 3. Top-Level `stop_diverge_loop`, `SampleNttStuckPost`, & `AbiCallOk` Contracts -/

/-- `Carbon.ExecAt.stop_diverge_loop` closure at `pl.symAddr kyberEncapsSym` when
`¬ Kyber1024EncapsTerminates pkBs`. -/
theorem kyber1024_encaps_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac} {pkBs coinsBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed)
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600)) ⊢
      ExecAt onExit (pl.symAddr kyberEncapsSym) := by
  let pk : List.Vector (BitVec 8) 1568 := ⟨pkBs, hpk_len⟩
  let rand : List.Vector (BitVec 8) 32 := ⟨coinsBs, hcoins_len⟩
  let rho := (pk.toList.drop 1536).take 32
  have hrho_len : rho.length = 32 := by dsimp only [rho]; simp [pk.toList_length]
  obtain ⟨i₀, hi₀, hprev, hnot_row⟩ := exists_first_div_row (rho := rho) hdiv
  let sp1 := rb.sp - 160#64
  let spF := (sp1 - 32768#64) - 224#64
  refine Carbon.ExecAt.stop_diverge_loop
    (pc_hdr := pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
    (pc_mid := fun _ => pl.atomAddr kyberEncapsNeonAtom.id + 0x2a08#64)
    (Inv := EncLoopInv pl (Kyber1024LoadedCtx pl) spF (spF + 0x8120#64) rho i₀)
    (Mid := fun r => LoopMid (pl.atomAddr kyberEncapsNeonAtom.id + 0x2a08#64)
      (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
      (EncLoopInv pl (Kyber1024LoadedCtx pl) spF (spF + 0x8120#64) rho i₀ (r + 1)))
    (rb := rb) (ptr := rb.x0) (dq := dqPk) (bs := pkBs) (by sep_cancel) ?_
    (fun r => enc_loop_mid (encapsSampleCtx_of_kyber pl) hrho_len hnot_row r)
    (fun _ => reaches_back_loopMid)
    (fun _ => pc_ne_add_4c (pl.atomAddr kyberEncapsNeonAtom.id) 0x29bc 0x2a08 (by decide))
    (fun u hrun hpc hrb hbs hsteps => ?_)
  · rw [hpl.sym_kyber_encaps]
    have hwrap : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsAtom pl := by
      dsimp only [Kyber1024LoadedCtx]; sep_cancel
    have hneon : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
      dsimp only [Kyber1024LoadedCtx]; sep_cancel
    have hshr : StackBelow rb.sp stackNeed ⊢ StackBelow rb.sp 34288 := Carbon.stackBelow_shrink hstack
    have hdup : (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600) ⊢
        (CodeAtomLoaded kyberEncapsAtom pl ∗ Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 34288 ∗
          (ptsTo rb.x0 dqPk pk.toList ∗ ptsTo rb.x1 dqCoins rand.toList ∗ ptsToUninit rb.x8 1600)) := by
      conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
      dsimp only [pk, rand, List.Vector.toList]
      sep_rw [hshr]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ hwrap)
    refine Reaches.mono_pre hdup ?_
    sym_steps 3
    let rbW : MachineRegs := { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 }
    change Reaches (fun _ => False) (pl.atomAddr kyberEncapsAtom.id + BitVec.ofNat 64 0x0c) _ _
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbW ∗
        (StackBelow rbW.sp 34288 ∗ (ptsTo rbW.x1 dqPk pk.toList ∗ ptsTo rbW.x2 dqCoins rand.toList ∗ ptsToUninit rbW.x0 1600)))
      (by dsimp only [rbW]; sep_cancel) ?_
    refine step_atom_jump26 (atom := kyberEncapsAtom) (off := 0x0c)
      (r := { offset := 0x0c, kind := .jump26, target := .atom kyberEncapsNeonAtom.id 0, addend := 0 })
      hwrap (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide) ?_
    rw [show pl.callTarget kyberEncapsAtom.id 0x0c (.atom kyberEncapsNeonAtom.id 0) =
        pl.atomAddr kyberEncapsNeonAtom.id by
      simp [LinkPlacement.callTarget, hpl.ven_encaps_wrap, LinkPlacement.targetBase]]
    refine step_encaps_prologue_alloc (rb0 := rbW) hneon hsp
      fun rb1 _ hspF_va hspF_al hsp1 hx29_1 hx0_1 hx1_1 hx2_1 => ?_
    have hk := keccak_neon_holds hkeccak
    refine Reaches.mono_pre (by dsimp only [rbW, spF, sp1] at *; sep_frame; exact .rfl)
      (step_encaps_init hpl hk (pk := pk) (rand := rand)
        (spF := spF) (sretPtr := rbW.x0) (pkPtr := rbW.x1) (randPtr := rbW.x2)
        hspF_va hspF_al hsp1 hx29_1 hx0_1 hx1_1 hx2_1
        fun rb2 hsp2 hx29_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx26_2 => ?_)
    have hmhPk_len : (sha3_256List rand.toList ++ sha3_256List pk.toList).length = 64 := by
      rw [List.length_append, sha3_256List_length, sha3_256List_length]
    refine Reaches.mono_pre (by sep_frame; exact .rfl)
      (step_encaps_deser hpl (pk := pk) (rand := rand) hmhPk_len
        (spF := spF) (sretPtr := rbW.x0) (pkPtr := rbW.x1) (randPtr := rbW.x2)
        hspF_va hspF_al hsp2 hx29_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx26_2
        fun rb3 _ _ _ _ hsp3 hx29_3 hx19_3 hx20_3 hx22_3 hx24_3 _ _ _ _ => ?_)
    exact Reaches.mono_pre (by sep_frame; exact .rfl)
      (step_encaps_samplentt_div hpl hi₀ hprev hnot_row hspF_va hspF_al hsp3 hx29_3 hx19_3 hx20_3 hx22_3 hx24_3)
  · have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    rw [hpk_len, ← hx0] at hbs
    exact ⟨hrun, Or.inl ⟨hpc, hbs.symm ▸ hdiv⟩, hsteps⟩

/-- `Carbon.ExecAt.stop_diverge_loop` closure at `pl.symAddr kyberDecapsSym` when
`¬ Kyber1024DecapsTerminates dkBs`. -/
theorem kyber1024_decaps_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568)
    (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32)) ⊢
      ExecAt onExit (pl.symAddr kyberDecapsSym) := by
  let sk : List.Vector (BitVec 8) 3168 := ⟨dkBs, hdk_len⟩
  let ct : List.Vector (BitVec 8) 1568 := ⟨ctBs, hct_len⟩
  let rho := (sk.toList.drop 3072).take 32
  have hrho_len : rho.length = 32 := by dsimp only [rho]; simp [sk.toList_length]
  obtain ⟨i₀, hi₀, hprev, hnot_row⟩ := exists_first_div_row (rho := rho) hdiv
  let sp1 := rb.sp - 160#64
  let spF := (sp1 - 32768#64) - 2032#64
  refine Carbon.ExecAt.stop_diverge_loop
    (pc_hdr := pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
    (pc_mid := fun _ => pl.atomAddr kyberDecapsNeonAtom.id + 0x6378#64)
    (Inv := DecLoopInv pl (Kyber1024LoadedCtx pl) spF (spF + 0x8830#64) rho i₀)
    (Mid := fun r => LoopMid (pl.atomAddr kyberDecapsNeonAtom.id + 0x6378#64)
      (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
      (DecLoopInv pl (Kyber1024LoadedCtx pl) spF (spF + 0x8830#64) rho i₀ (r + 1)))
    (rb := rb) (ptr := rb.x0) (dq := dqDk) (bs := dkBs) (by sep_cancel) ?_
    (fun r => dec_loop_mid (DecapsSampleCtx.of_loadedCtx pl) hrho_len hnot_row r)
    (fun _ => reaches_back_loopMid)
    (fun _ => pc_ne_add_4c (pl.atomAddr kyberDecapsNeonAtom.id) 0x632c 0x6378 (by decide))
    (fun u hrun hpc hrb hbs hsteps => ?_)
  · rw [hpl.sym_kyber_decaps]
    have hwrap : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsAtom pl := by
      dsimp only [Kyber1024LoadedCtx]; sep_cancel
    have hneon : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
      dsimp only [Kyber1024LoadedCtx]; sep_cancel
    have hshr : StackBelow rb.sp stackNeed ⊢ StackBelow rb.sp 36096 := Carbon.stackBelow_shrink hstack
    have hdup : (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32) ⊢
        (CodeAtomLoaded kyberDecapsAtom pl ∗ Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 36096 ∗
          (ptsTo rb.x0 dqDk sk.toList ∗ ptsTo rb.x1 dqCt ct.toList ∗ ptsToUninit rb.x8 32)) := by
      conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
      dsimp only [sk, ct, List.Vector.toList]
      sep_rw [hshr]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ hwrap)
    refine Reaches.mono_pre hdup ?_
    sym_steps 3
    let rbW : MachineRegs := { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 }
    change Reaches (fun _ => False) (pl.atomAddr kyberDecapsAtom.id + BitVec.ofNat 64 0x0c) _ _
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbW ∗
        (StackBelow rbW.sp 36096 ∗ (ptsTo rbW.x1 dqDk sk.toList ∗ ptsTo rbW.x2 dqCt ct.toList ∗ ptsToUninit rbW.x0 32)))
      (by dsimp only [rbW]; sep_cancel) ?_
    refine step_atom_jump26 (atom := kyberDecapsAtom) (off := 0x0c)
      (r := { offset := 0x0c, kind := .jump26, target := .atom kyberDecapsNeonAtom.id 0, addend := 0 })
      hwrap (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide) ?_
    rw [show pl.callTarget kyberDecapsAtom.id 0x0c (.atom kyberDecapsNeonAtom.id 0) =
        pl.atomAddr kyberDecapsNeonAtom.id by
      simp [LinkPlacement.callTarget, hpl.ven_decaps_wrap, LinkPlacement.targetBase]]
    refine step_decaps_prologue_alloc (rb0 := rbW) hneon hsp
      fun rb1 _ hspF_va hspF_al hsp1 hx29_1 hx0_1 hx1_1 hx2_1 => ?_
    have hk := keccak_neon_holds hkeccak
    refine Reaches.mono_pre (by dsimp only [rbW, spF, sp1] at *; sep_frame; exact .rfl)
      (step_decaps_deser_s hpl (sk := sk) (spF := spF) (sretPtr := rbW.x0) (skPtr := rbW.x1) (ctPtr := rbW.x2)
        hspF_va hspF_al hsp1 hx29_1 hx0_1 hx1_1 hx2_1
        fun rb2 _ _ _ _ hsp2 hx29_2 hx19_2 hx20_2 hx23_2 hx26_2
          hs0_len hs1_len hs2_len hs3_len hs0_b hs1_b hs2_b hs3_b hs0_r hs1_r hs2_r hs3_r => ?_)
    refine Reaches.mono_pre (by sep_frame; exact .rfl)
      (step_decaps_uhat hpl (ct := ct) (spF := spF) (ctPtr := rbW.x2)
        hspF_va hspF_al hsp2 hx29_2 hx19_2 hx20_2 hx23_2 hx26_2
        fun rb3 _ _ _ _ hsp3 hx29_3 hx20_3 hx26_3 hx0_3 hx1_3 hx2_3
          hu0_len hu1_len hu2_len hu3_len hu0_b hu1_b hu2_b hu3_b hu0_r hu1_r hu2_r hu3_r => ?_)
    let sHat := #[byteDecodeMod 12 ((sk.toList.drop 0).take 384), byteDecodeMod 12 ((sk.toList.drop 384).take 384),
      byteDecodeMod 12 ((sk.toList.drop 768).take 384), byteDecodeMod 12 ((sk.toList.drop 1152).take 384)]
    let uHat := #[polyNtt (decodeAndDecompress 11 ((ct.toList.drop 0).take 352)),
      polyNtt (decodeAndDecompress 11 ((ct.toList.drop 352).take 352)),
      polyNtt (decodeAndDecompress 11 ((ct.toList.drop 704).take 352)),
      polyNtt (decodeAndDecompress 11 ((ct.toList.drop 1056).take 352))]
    refine Reaches.mono_pre (by sep_frame; exact .rfl)
      (step_decaps_decrypt hpl hk (sk := sk) (ct := ct) (spF := spF) (skPtr := rbW.x1) (ctPtr := rbW.x2)
        (sHat := sHat) (uHat := uHat) (Bs := 4095) (Bu := 1664)
        hspF_va hspF_al hsp3 hx29_3 hx20_3 hx26_3 hx0_3 hx1_3 hx2_3 (by decide) (by decide)
        hs0_len hs1_len hs2_len hs3_len hu0_len hu1_len hu2_len hu3_len
        hs0_b hs1_b hs2_b hs3_b hu0_b hu1_b hu2_b hu3_b hs0_r hs1_r hs2_r hs3_r hu0_r hu1_r hu2_r hu3_r
        fun rb4 _ _ _ _ hsp4 hx29_4 hx20_4 hx22_4 hx26_4 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    exact Reaches.mono_pre (by sep_frame; exact .rfl)
      (step_decaps_samplentt_div hpl hi₀ hprev hnot_row hspF_va hspF_al hsp4 hx29_4 hx20_4 hx22_4 hx26_4)
  · have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    rw [hdk_len, ← hx0] at hbs
    exact ⟨hrun, Or.inr (Or.inl ⟨hpc, hbs.symm ▸ hdiv⟩), hsteps⟩

/-- Direct entailment into `SampleNttDivBase.SampleNttStuckPost pl (pl.symAddr kyberEncapsSym)`. -/
theorem kyber1024_encaps_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac} {pkBs coinsBs : List (BitVec 8)}
    (Frame : SepProp) (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed)
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32) (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr kyberEncapsSym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr kyberEncapsSym) Frame)
  unfold SampleNttStuckPost
  let P_entry := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
    ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600
  exact Entails.trans
    (pure_sepConj_intro_left (fun _ => kyber1024_encaps_execAt_of_stop hpl hkeccak hsp hstack hpk_len hcoins_len hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr kyberEncapsSym)⌝ ∗ Q) P_entry)

/-- Direct entailment into `SampleNttDivBase.SampleNttStuckPost pl (pl.symAddr kyberDecapsSym)`. -/
theorem kyber1024_decaps_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (Frame : SepProp) (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568) (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr kyberDecapsSym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr kyberDecapsSym) Frame)
  unfold SampleNttStuckPost
  let P_entry := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
    ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32
  exact Entails.trans
    (pure_sepConj_intro_left (fun _ => kyber1024_decaps_execAt_of_stop hpl hkeccak hsp hstack hdk_len hct_len hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr kyberDecapsSym)⌝ ∗ Q) P_entry)

/-- `Reaches` contract at `pl.symAddr kyberEncapsSym` producing `SampleNttStuckPost pl`. -/
theorem kyber1024_encaps_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl) (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac} {pkBs coinsBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed) (hpk_len : pkBs.length = 1568)
    (hcoins_len : coinsBs.length = 32) (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    Reaches onExit (pl.symAddr kyberEncapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600 ∗ Frame)
      (SampleNttStuckPost pl) := by
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx) ?_) (Reaches.refl_post onExit (pl.symAddr kyberEncapsSym) (SampleNttStuckPost pl))
  exact Entails.trans (by sep_perm)
    (kyber1024_encaps_sampleNttStuckPost (dqPk := dqPk) (dqCoins := dqCoins) hpl hkeccak Frame hsp hstack hpk_len hcoins_len hdiv)

/-- `Reaches` contract at `pl.symAddr kyberDecapsSym` producing `SampleNttStuckPost pl`. -/
theorem kyber1024_decaps_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl) (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed) (hdk_len : dkBs.length = 3168)
    (hct_len : ctBs.length = 1568) (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    Reaches onExit (pl.symAddr kyberDecapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32 ∗ Frame)
      (SampleNttStuckPost pl) := by
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx) ?_) (Reaches.refl_post onExit (pl.symAddr kyberDecapsSym) (SampleNttStuckPost pl))
  exact Entails.trans (by sep_perm)
    (kyber1024_decaps_sampleNttStuckPost (dqDk := dqDk) (dqCt := dqCt) hpl hkeccak Frame hsp hstack hdk_len hct_len hdiv)

/-- Stuckness `AbiSpec` for `kyber::encapsulate` (`rfl`-aligned with `Cli.ExtDepsProtocol3.kyber1024EncapsStuckSpec`). -/
@[expose] def kyber1024EncapsulateStuckSpec (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
      pkBs.length = 1568 ∧ coinsBs.length = 32 ∧ ¬ Kyber1024EncapsTerminates pkBs⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ => ⌜False⌝

@[simp] theorem kyber1024EncapsulateStuckSpec_frameX16 (sret pk c : BitVec 64) (dq1 dq2 : Dfrac) (b1 b2 : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsulateStuckSpec sret pk c dq1 dq2 b1 b2 sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem kyber1024EncapsulateStuckSpec_frameX30 (sret pk c : BitVec 64) (dq1 dq2 : Dfrac) (b1 b2 : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsulateStuckSpec sret pk c dq1 dq2 b1 b2 sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Stuckness `AbiSpec` for `kyber::decapsulate` when `¬ Kyber1024DecapsTerminates dk`. -/
@[expose] def kyber1024DecapsulateStuckSpec (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64)
    (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
      dk.length = 3168 ∧ ct.length = 1568 ∧ ¬ Kyber1024DecapsTerminates dk⌝ ∗
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
  post := fun _ _ => ⌜False⌝

@[simp] theorem kyber1024DecapsulateStuckSpec_frameX16 (sn : Nat) (dkP ctP srP : BitVec 64) (dq1 dq2 : Dfrac) (dk ct : List (BitVec 8)) :
    (kyber1024DecapsulateStuckSpec sn dkP ctP srP dq1 dq2 dk ct).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem kyber1024DecapsulateStuckSpec_frameX30 (sn : Nat) (dkP ctP srP : BitVec 64) (dq1 dq2 : Dfrac) (dk ct : List (BitVec 8)) :
    (kyber1024DecapsulateStuckSpec sn dkP ctP srP dq1 dq2 dk ct).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem reaches_any_of_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx Rest P_core : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    {post : BitVec 64 → SepProp}
    (halign : (Kyber1024LoadedCtx pl ∗ Rest) ⊢ P_core)
    (hstuck : (P_core ∗ emp) ⊢ SampleNttStuckPost pl pc) :
    Reaches onExit pc (ctx ∗ Rest) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_; rw [sepConj_emp]
  have hboth : ctx ⊢ SampleNttExcuseCtx onExit pl ∗ Kyber1024LoadedCtx pl := by
    conv_lhs => rw [pers_dup ctx]
    exact Entails.trans (sepConj_mono_left _ hexc) (sepConj_mono_right _ hctx)
  have hcore : (Kyber1024LoadedCtx pl ∗ Rest) ⊢ SampleNttStuckPost pl pc := by
    rw [← sepConj_emp P_core] at halign; exact Entails.trans halign hstuck
  exact Entails.trans (sepConj_mono_left _ hboth) (Entails.trans (by sep_perm) (sepConj_mono_right _ hcore))

/-- `AbiCallOk` stuckness contract at `pl.symAddr kyberEncapsSym` discharging `SampleNttExcuseCtx`. -/
theorem kyber1024_encaps_diverge_stuck_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) (hstack : 34288 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberEncapsSym) ctx
      (kyber1024EncapsulateStuckSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [kyber1024EncapsulateStuckSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
      pkBs.length = 1568 ∧ coinsBs.length = 32 ∧ ¬ Kyber1024EncapsTerminates pkBs⌝ ∗
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs))))
    (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hx1, hpk_len, hcoins_len, hdiv⟩ => ?_)
  subst hx8 hx0 hx1
  exact reaches_any_of_stuck hctx hexc (by sep_perm)
    (kyber1024_encaps_sampleNttStuckPost (dqPk := dqPk) (dqCoins := dqCoins) hpl hkeccak emp hsp hstack hpk_len hcoins_len hdiv)

/-- `AbiCallOk` stuckness contract at `pl.symAddr kyberDecapsSym` discharging `SampleNttExcuseCtx`. -/
theorem kyber1024_decaps_diverge_stuck_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8))
    (hstack : 36096 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
      (kyber1024DecapsulateStuckSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [kyber1024DecapsulateStuckSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
      dk.length = 3168 ∧ ct.length = 1568 ∧ ¬ Kyber1024DecapsTerminates dk⌝ ∗
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32))))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8, hdk_len, hct_len, hdiv⟩ => ?_)
  subst hx0 hx1 hx8
  exact reaches_any_of_stuck hctx hexc (by sep_perm)
    (kyber1024_decaps_sampleNttStuckPost (dqDk := dqDk) (dqCt := dqCt) hpl hkeccak emp hsp hstack hdk_len hct_len hdiv)

/-- Unconditional `AbiSpec` for `kyber::encapsulate` without `Kyber1024EncapsTerminates`. -/
@[expose] noncomputable def kyber1024EncapsulateUncondSpec (sretPtr pkPtr coinsPtr : BitVec 64)
    (dqPk dqCoins : Dfrac) (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧ pkBs.length = 1568 ∧ coinsBs.length = 32 ∧
      pkPtr.toNat + 1568 ≤ 2 ^ 64 ∧ coinsPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 1600 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ => let (ctBs, ssBs) := kyber1024Encaps pkBs coinsBs
    ptsTo sretPtr .full (ctBs ++ ssBs) ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs

@[simp] theorem kyber1024EncapsulateUncondSpec_frameX16 (sr pk c : BitVec 64) (dq1 dq2 : Dfrac) (b1 b2 : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsulateUncondSpec sr pk c dq1 dq2 b1 b2 sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem kyber1024EncapsulateUncondSpec_frameX30 (sr pk c : BitVec 64) (dq1 dq2 : Dfrac) (b1 b2 : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsulateUncondSpec sr pk c dq1 dq2 b1 b2 sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

section UncondSpecs
attribute [local irreducible] kyber1024Encaps kyber1024Decaps

/-- Unconditional `AbiCallOk` at `pl.symAddr kyberEncapsSym` discharging non-terminating `pkBs`
via `SampleNttDivBase.SampleNttExcuseCtx onExit pl`. -/
theorem kyber1024_encapsulate_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) (hstack : 34288 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberEncapsSym) ctx
      (kyber1024EncapsulateUncondSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [kyber1024EncapsulateUncondSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧ pkBs.length = 1568 ∧ coinsBs.length = 32 ∧
      pkPtr.toNat + 1568 ≤ 2 ^ 64 ∧ coinsPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 1600 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs))))
    (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hx1, hpk_len, hcoins_len, hbPk, hbCoins, hbSret⟩ => ?_)
  by_cases hterm : Kyber1024EncapsTerminates pkBs
  · have hok := kyber1024_encapsulate_sym_ok (onExit := onExit) hpl hkeccak hctx
      sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed hstack rb stackNeed hsp (Nat.le_refl _)
    dsimp only [kyber1024EncapsulateCallSpec] at hok
    exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx8, hx0, hx1, hpk_len, hcoins_len, hterm, hbPk, hbCoins, hbSret⟩ Entails.rfl)))) hok
  · subst hx8 hx0 hx1
    exact reaches_any_of_stuck hctx hexc (by sep_perm)
      (kyber1024_encaps_sampleNttStuckPost (dqPk := dqPk) (dqCoins := dqCoins) hpl hkeccak emp hsp hstack hpk_len hcoins_len hterm)

/-- Unconditional caller-aligned `AbiCallOk` at `pl.symAddr kyberDecapsSym` discharging
non-terminating `dk` via `SampleNttDivBase.SampleNttExcuseCtx onExit pl`. -/
theorem kyber1024_decapsulate_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8))
    (hstack : 36096 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
      (kyber1024DecapsulateCallSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [kyber1024DecapsulateCallSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧ dk.length = 3168 ∧ ct.length = 1568 ∧
      dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32))))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8, hdk_len, hct_len, hbDk, hbCt, hbSret⟩ => ?_)
  by_cases hterm : Kyber1024DecapsTerminates dk
  · have hok := kyber1024_decapsulate_term_sym_ok (onExit := onExit) hpl hkeccak hctx
      stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct hstack rb stackNeed hsp (Nat.le_refl _)
    dsimp only [Kyber1024.kyber1024DecapsulateTermCallSpec] at hok
    exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hdk_len, hct_len, hterm, hbDk, hbCt, hbSret⟩ Entails.rfl)))) hok
  · subst hx0 hx1 hx8
    exact reaches_any_of_stuck hctx hexc (by sep_perm)
      (kyber1024_decaps_sampleNttStuckPost (dqDk := dqDk) (dqCt := dqCt) hpl hkeccak emp hsp hstack hdk_len hct_len hterm)

end UncondSpecs

/-! ## 6. Round-3 Kyber-1024 Keygen (`kyberKeyGenSym`, 6th `SampleNTT` Target) -/

/-- Stuckness `AbiSpec` for `mlkem1024::kyber::generate_key_pair` when
`¬ Kyber1024KeyGenTerminates seed`. -/
@[expose] def kyber1024KeyGenStuckSpec (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧ ¬ Kyber1024KeyGenTerminates seed⌝ ∗
    ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ => ⌜False⌝

@[simp] theorem kyber1024KeyGenStuckSpec_frameX16 (sret seedP : BitVec 64) (dq : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (kyber1024KeyGenStuckSpec sret seedP dq seed sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyber1024KeyGenStuckSpec_frameX30 (sret seedP : BitVec 64) (dq : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (kyber1024KeyGenStuckSpec sret seedP dq seed sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Unconditional `AbiSpec` for `mlkem1024::kyber::generate_key_pair` without
`Kyber1024KeyGenTerminates` (`4,736` B indirect output `[sk(3168) ‖ pk(1568)]`). -/
@[expose] noncomputable def kyber1024KeyGenUncondSpec (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 4736 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    let (pk, sk) := kyber1024KeyPair seed.toList
    ⌜Kyber1024KeyGenTerminates seed⌝ ∗
    ptsTo sretPtr .full (sk ++ pk) ∗ ptsTo seedPtr dqSeed seed.toList

@[simp] theorem kyber1024KeyGenUncondSpec_frameX16 (sret seedP : BitVec 64) (dq : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (kyber1024KeyGenUncondSpec sret seedP dq seed sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyber1024KeyGenUncondSpec_frameX30 (sret seedP : BitVec 64) (dq : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (kyber1024KeyGenUncondSpec sret seedP dq seed sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem reaches_any_of_kg_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx Rest P_core : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ KyberKeyGenLoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    {post : BitVec 64 → SepProp}
    (halign : (KyberKeyGenLoadedCtx pl ∗ Rest) ⊢ P_core)
    (hstuck : P_core ⊢ SampleNttStuckPostKeygen pl pc) :
    Reaches onExit pc (ctx ∗ Rest) post := by
  refine reaches_of_sampleNttStuckKeygen (pl := pl) (R := emp) ?_; rw [sepConj_emp]
  have hboth : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl ∗ KyberKeyGenLoadedCtx pl := by
    conv_lhs => rw [pers_dup ctx]
    exact Entails.trans (sepConj_mono_left _ hexc) (sepConj_mono_right _ hctx)
  have hcore : (KyberKeyGenLoadedCtx pl ∗ Rest) ⊢ SampleNttStuckPostKeygen pl pc :=
    Entails.trans halign hstuck
  exact Entails.trans (sepConj_mono_left _ hboth) (Entails.trans (by sep_perm) (sepConj_mono_right _ hcore))

/-- `AbiCallOk` stuckness contract at `pl.symAddr kyberKeyGenSym` discharging
`SampleNttExcuseCtxKeygen`. -/
theorem kyber1024_keygen_diverge_stuck_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : KyberKeyGenPlacement pl)
    (hctx : ctx ⊢ KyberKeyGenLoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 26736 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberKeyGenSym) ctx
      (kyber1024KeyGenStuckSpec sretPtr seedPtr dqSeed seed stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [kyber1024KeyGenStuckSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧ ¬ Kyber1024KeyGenTerminates seed⌝ ∗
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList))))
    (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hdiv⟩ => ?_)
  subst hx8 hx0
  exact reaches_any_of_kg_stuck hctx hexc (by sep_perm)
    (kyber1024_keygen_sampleNttStuckPost (dqSeed := dqSeed) hpl emp hsp hstack hdiv)

attribute [local irreducible] kyber1024KeyPair in
/-- Unconditional `AbiCallOk` at `pl.symAddr kyberKeyGenSym` discharging non-terminating `seed`
via `SampleNttDivBase.SampleNttExcuseCtxKeygen onExit pl` (`0-sorry` bifurcation). -/
theorem kyber1024_keygen_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : KyberKeyGenPlacement pl)
    (hctx : ctx ⊢ KyberKeyGenLoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 26736 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberKeyGenSym) ctx
      (kyber1024KeyGenUncondSpec sretPtr seedPtr dqSeed seed stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [kyber1024KeyGenUncondSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧
        seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 4736 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList))))
    (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hbSeed, hbSret⟩ => ?_)
  by_cases hterm : Kyber1024KeyGenTerminates seed
  · have hok := kyber1024_keygen_call_ok (onExit := onExit) hpl hctx
      sretPtr seedPtr dqSeed seed stackNeed hstack rb stackNeed hsp (Nat.le_refl _)
    dsimp only [kyberKeyGenCallSpec] at hok
    refine Reaches.conseq ?_ ?_ hok
    · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx8, hx0, hterm, hbSeed, hbSret⟩ Entails.rfl)))
    · intro _
      exact sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hterm Entails.rfl))))
  · subst hx8 hx0
    exact reaches_any_of_kg_stuck hctx hexc (by sep_perm)
      (kyber1024_keygen_sampleNttStuckPost (dqSeed := dqSeed) hpl emp hsp hstack hterm)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
