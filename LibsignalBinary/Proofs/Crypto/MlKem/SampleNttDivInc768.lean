/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Encaps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Decaps -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttInit
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedWrap
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# ML-KEM-768 Incremental `SampleNTT` Divergence & Unconditional Contracts (`SampleNttDivInc768`)

Proves `Carbon.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemFromSeedSym`
(`step_from_seed_diverge_execAt_of_onStop`), unites it with `SampleNttDivInc768Encaps` and
`SampleNttDivInc768Decaps` to discharge `SampleNttDivBase.SampleNttDivergesAtPl`,
`SampleNttDivBase.SampleNttStuckPost`, `CliSpqrSendExtDeps` stuckness obligations, and
unconditional `AbiCallOk` contracts under `SampleNttDivBase.SampleNttExcuseCtx` across all three
ML-KEM-768 incremental `SampleNTT` entry points (`mlkemFromSeedSym`, `mlkemEncaps1Sym`,
`mlkemDecapsSym`) for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768

open Arm64 (State Steps Program leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk AbiSpec Dfrac Entails ExecAt MachineRegs Reaches SepNoStop SepPersistent SepProp
  StackBelow affine_elim emp pers_dup ptsTo ptsToUninit ptsToUninit_add pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_intro stackBelow_alloc stackBelow_shrink stopAllowed)
open Carbon.ExecAt (stop_diverge_loop)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded step_atom_call26_frameX30)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX30)
open CryptoGames.MLKEM (Shake128MatrixTerminates Mlkem768FromSeedTerminates
  Mlkem768Encaps1Terminates Mlkem768DecapsTerminates mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttDivergesAtPl SampleNttStuckPost
  sampleNttStuckPost_absorb SampleNttExcuseCtx reaches_of_sampleNttStuck readBytes_len_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (probe_generate_keypair_compressed)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (fromSeedAtom generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx ctx_fromSeed ctx_genKp)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (bind_regs poly32Bytes_length stackBelow_sp_bound)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (kpHeaderSep aMat9Sep)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (uninit_split_at kpConstLowSlots kpConstHighSlots kpOuterRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract (reaches_of_entails)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttInit (step_kp_init)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (bv64_add_eq kpCtx_memset_uninit_ok
  reaches_forget_at reaches_with_kp_code reaches_enter_kp_subAtom reaches_exit_kp_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedWrap (kpPrologueSubAtom kpSub510SubAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch (kpPullFastTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop (mlkemFromSeedCallSpec mlkem_from_seed_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (Encaps1Placement Encaps1LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top (mlkem_encaps1_call_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn mlkemEncaps1CallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (Decaps768Placement Decaps768LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (mlKemDecapsCallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top (mlkem768_decapsulate_term_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux (RowTerm3 exists_first_div_idx3
  IncLoopMid reaches_back_incLoopMid bv_add_ne_of_ne bv64_sub_mod16 sp_toNat_sub_bnd
  reaches_demote_ptsTo step_atom_call26_enter KpLoopInv step_kp_term_col_lt2 step_kp_div_col_enter
  kp_loop_mid instSepNoStopKeccakNeonLoadedCtx instSepNoStopFromSeedLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Encaps (instSepNoStopEncaps1LoadedCtx step_encaps1_diverge_execAt_of_onStop)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Decaps (instSepNoStopDecaps768LoadedCtx step_decaps_diverge_execAt_of_onStop)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)

export LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux (instSepNoStopKeccakNeonLoadedCtx instSepNoStopFromSeedLoadedCtx)
export LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Encaps (instSepNoStopEncaps1LoadedCtx step_encaps1_diverge_execAt_of_onStop)
export LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Decaps (instSepNoStopDecaps768LoadedCtx step_decaps_diverge_execAt_of_onStop)

local macro "drop_frame" : tactic => `(tactic| (sep_cancel; try exact affine_elim _))

/-! ## 1. `KeyPairCompressedBytes::from_seed` Entry & Loop Divergence (`mlkemFromSeedSym`) -/

private theorem wrap_sp_buf_eq (sp0 : BitVec 64) : (sp0 - 0x30#64) - 0x960#64 = sp0 - 0x990#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem wrap_sp_save_eq (sp0 : BitVec 64) : (sp0 - 0x990#64) + 0x960#64 = sp0 - 0x30#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_frame_eq (sp0 : BitVec 64) : ((sp0 - 0xa0#64) - 28672#64) - 0x510#64 = sp0 - 0x75b0#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_fp_eq (sp0 : BitVec 64) : (sp0 - 0xa0#64) + 0x40#64 = (sp0 - 0x75b0#64) + 0x7550#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_probe_off_eq (sp0 : BitVec 64) : (sp0 - 0x75b0#64) + 0x510#64 = (sp0 - 0xa0#64) - 28672#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem kpSaveArea_split10 (spSave : BitVec 64) :
    ptsToUninit spSave 160 =
      (ptsToUninit spSave 16 ∗ ptsToUninit (spSave + 0x10#64) 16 ∗ ptsToUninit (spSave + 0x20#64) 16 ∗
       ptsToUninit (spSave + 0x30#64) 16 ∗ ptsToUninit (spSave + 0x40#64) 16 ∗ ptsToUninit (spSave + 0x50#64) 16 ∗
       ptsToUninit (spSave + 0x60#64) 16 ∗ ptsToUninit (spSave + 0x70#64) 16 ∗ ptsToUninit (spSave + 0x80#64) 16 ∗
       ptsToUninit (spSave + 0x90#64) 16) := by
  rw [show (160 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

set_option maxHeartbeats 800000 in
private theorem step_from_seed_to_02d0 {pl : LinkPlacement} (hpl : FromSeedPlacement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed)
    (hcont : ∀ rbP : MachineRegs,
      let sp := (rb0.sp - 0x990#64) - 0x75b0#64
      let rho := (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
      sp.toNat % 16 = 0 → sp.toNat + 0x75b0 ≤ 2 ^ 64 →
      Reaches (fun _ => False) (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp 0#64) ∗ StackBelow sp 1136 ∗
          ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
          ptsToUninit (sp + 0x00b0#64) 0x00d0 ∗ ptsToUninit (sp + 0x01d0#64) 0x0700 ∗
          ptsToUninit (sp + 0x2730#64) 0x05e8 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
          ptsToUninit (sp + 0x6cf0#64) 0x01f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x0010 ∗
          ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗
          ptsToUninit (sp + 0x0ed0#64) 512 ∗ ptsToUninit (sp + 0x14d0#64) 512 ∗ ptsToUninit (sp + 0x1ad0#64) 512 ∗
          ptsToUninit (sp + 0x10d0#64) 512 ∗ ptsToUninit (sp + 0x16d0#64) 512 ∗ ptsToUninit (sp + 0x1cd0#64) 512) post) :
    Reaches (fun _ => False) (pl.symAddr mlkemFromSeedSym)
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqSeed seed.toList) post := by
  rw [hpl.sym_from_seed]
  refine Reaches.mono_pre
    (P' := ⌜33712 ≤ rb0.sp.toNat⌝ ∗ (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 33712 ∗ ptsTo rb0.x0 dqSeed seed.toList))
    (by
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_shrink hstack)))) ?_
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ StackBelow rb0.sp 33712 ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ (stackBelow_sp_bound rb0.sp 33712)) (by sep_frame))
    (Reaches.pure_left fun hsp0_cap => ?_)
  let spBuf := rb0.sp - 0x990#64
  let spSaveW := rb0.sp - 0x30#64
  have hspBuf16 : spBuf.toNat % 16 = 0 := bv64_sub_mod16 hsp0
  have hspBuf_bnd : spBuf.toNat + 2400 ≤ 2 ^ 64 := by
    have hb := sp_toNat_sub_bnd (n := 2448) hsp0_cap (by decide)
    dsimp only [spBuf]; change (rb0.sp - 0x990#64).toNat + 2448 ≤ 2 ^ 64 at hb; omega
  refine Reaches.mono_pre
    (P' := ⌜2448 ≤ rb0.sp.toNat⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow spBuf 31264 ∗ ptsToUninit spBuf 8 ∗ ptsToUninit (spBuf + 8#64) 2392 ∗
       ptsToUninit spSaveW 16 ∗ ptsToUninit (spSaveW + 0x10#64) 8 ∗ ptsToUninit (spSaveW + 0x18#64) 8 ∗
       ptsToUninit (spSaveW + 0x20#64) 16 ∗ ptsTo rb0.x0 dqSeed seed.toList))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ StackBelow rb0.sp 33712 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc (sp := rb0.sp) (by decide : 2448 ≤ 33712))) ?_
      have hsplit : ptsToUninit spBuf 2448 = (ptsToUninit spBuf 8 ∗ ptsToUninit (spBuf + 8#64) 2392 ∗
          ptsToUninit spSaveW 16 ∗ ptsToUninit (spSaveW + 0x10#64) 8 ∗ ptsToUninit (spSaveW + 0x18#64) 8 ∗ ptsToUninit (spSaveW + 0x20#64) 16) := by
        rw [show (2448 : Nat) = 2400 + 48 from rfl, ptsToUninit_add (by decide)]; dsimp only [spBuf, spSaveW]
        rw [show BitVec.ofNat 64 2400 = 0x960#64 from rfl, wrap_sp_save_eq rb0.sp, show (2400 : Nat) = 8 + 2392 from rfl,
            ptsToUninit_add (by decide), show (48 : Nat) = 16 + (8 + (8 + 16)) from rfl]
        repeat rw [ptsToUninit_add (by decide)]
        simp only [sepConj_assoc, BitVec.add_assoc]; rfl
      dsimp only [spBuf] at hsplit ⊢; rw [show rb0.sp - BitVec.ofNat 64 2448 = rb0.sp - 0x990#64 from rfl, hsplit]; sep_frame)
    (Reaches.pure_left fun _ => ?_)
  refine Reaches.dupl_pers ?_
  rw [show (FromSeedLoadedCtx pl ∗ FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ _) = (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ FromSeedLoadedCtx pl ∗ _) by sep_perm]
  refine Reaches.mono_pre (sepConj_mono_left _ (ctx_fromSeed pl)) ?_
  rw [show pl.atomAddr fromSeedAtom.id = pl.atomAddr fromSeedAtom.id + 0#64 by simp]
  dsimp only [spBuf, spSaveW]; ntt768_chunk_steps to 0x2c
  simp only [bv64_add_eq, wrap_sp_buf_eq rb0.sp, BitVec.add_zero]
  refine reaches_forget_at (Carbon.Pure.leBytes64_length 0#64) (addr := rb0.sp - 0x990#64) ?_
  have hm_buf : (ptsToUninit spBuf 8 ∗ ptsToUninit (spBuf + 8#64) 2392) = ptsToUninit spBuf 2400 := by
    rw [show (2400 : Nat) = 8 + 2392 from rfl, ptsToUninit_add (by decide)]
  have hok_memset : AbiCallOk (fun _ => False) (pl.callTarget fromSeedAtom.id 0x2c (.sym "memset" false)) (FromSeedLoadedCtx pl) memsetUninitSpec := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_wrap_002c]; exact kpCtx_memset_uninit_ok hpl
  refine Reaches.mono_pre
    (P' := FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow spBuf 31264 ∗ (⌜spBuf.toNat + 2400 ≤ 2 ^ 64⌝ ∗ ptsToUninit spBuf 2400) ∗
      (CodeAtomLoaded fromSeedAtom pl ∗ ptsTo rb0.x0 dqSeed seed.toList))
    (by
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hspBuf_bnd Entails.rfl)))))
      dsimp only [spBuf] at hm_buf ⊢; rw [← hm_buf]; drop_frame) ?_
  refine step_atom_call26_frameX30 memsetUninitSpec_frameX30 (ctx_fromSeed pl)
    (r := { offset := 0x2c, kind := .call26, target := .sym "memset" false, addend := 0 })
    (by decide) rfl rfl rfl (by decide) (by decide) hspBuf16 (Nat.zero_le _) hok_memset ?_
  intro rbM hcsM; rw [Carbon.atomAddr_add_off_add4]; dsimp only [memsetUninitSpec]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rbM ∗ (FromSeedLoadedCtx pl ∗ StackBelow spBuf 31264 ∗ ptsTo rb0.x0 dqSeed seed.toList))
    (by drop_frame) ?_
  have hspM : rbM.sp = spBuf := hcsM.sp_eq; have hx19M : rbM.x19 = rb0.x0 := hcsM.x19_eq
  cases rbM; rename_i simdM; cases simdM; dsimp only at hspM hx19M ⊢; rw [hspM, hx19M]
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x38
  simp only [bv64_add_eq, BitVec.add_zero]
  refine Reaches.mono_pre (P' := FromSeedLoadedCtx pl ∗ regsOwn _ ∗ (StackBelow spBuf 31264 ∗ ptsTo rb0.x0 dqSeed seed.toList)) (by drop_frame) ?_
  refine step_atom_call26_enter (ctx_fromSeed pl)
    (r := { offset := 0x38, kind := .call26, target := .atom generateKeypairAtom.id 0, addend := 0 })
    (by decide) rfl rfl rfl hpl.ven_wrap_0038 (by decide) (by decide) ?_
  simp only [LinkPlacement.targetBase, BitVec.add_zero]
  refine bind_regs fun rbKp hrbKp => ?_
  have hkp_sp : rbKp.sp = spBuf := by subst hrbKp; rfl
  have hkp_x0 : rbKp.x0 = rb0.x0 := by subst hrbKp; rfl
  have hkp_x1 : rbKp.x1 = spBuf := by subst hrbKp; rfl
  refine Reaches.mono_pre
    (P' := ⌜31264 ≤ spBuf.toNat⌝ ∗ (FromSeedLoadedCtx pl ∗ regsOwn rbKp ∗ StackBelow spBuf 31264 ∗ ptsTo rb0.x0 dqSeed seed.toList))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ StackBelow spBuf 31264 ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ (stackBelow_sp_bound spBuf 31264)) (by sep_frame))
    (Reaches.pure_left fun hspKp_cap => ?_)
  let spSave := spBuf - 0xa0#64; let spProbe := spSave - 28672#64; let sp := spBuf - 0x75b0#64
  have hspSave16 : spSave.toNat % 16 = 0 := bv64_sub_mod16 hspBuf16
  have hsp16 : sp.toNat % 16 = 0 := bv64_sub_mod16 hspBuf16
  have hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64 := sp_toNat_sub_bnd (n := 0x75b0) hspKp_cap (by decide)
  refine Reaches.mono_pre
    (P' := ⌜160 ≤ spBuf.toNat⌝ ∗ (FromSeedLoadedCtx pl ∗ regsOwn rbKp ∗ StackBelow spSave 31104 ∗ ptsToUninit spSave 160 ∗ ptsTo rb0.x0 dqSeed seed.toList))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ StackBelow spBuf 31264 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc (sp := spBuf) (by decide : 160 ≤ 31264))) ?_
      dsimp only [spSave]; sep_frame)
    (Reaches.pure_left fun _ => ?_)
  cases rbKp; rename_i simdKp; cases simdKp
  dsimp only at hkp_sp hkp_x0 hkp_x1 ⊢; rw [hkp_sp, hkp_x0, hkp_x1]
  rw [show pl.atomAddr generateKeypairAtom.id = pl.atomAddr generateKeypairAtom.id + 0#64 by simp]
  refine reaches_with_kp_code ?_
  dsimp only [spSave]; rw [kpSaveArea_split10 (spBuf - 0xa0#64)]
  refine reaches_enter_kp_subAtom (start := 0x0000) (len := 0x2c) kpPrologueSubAtom rfl (by decide +kernel) fun plP hlinkP => ?_
  ntt768_chunk_steps to 0x2c
  refine reaches_exit_kp_subAtom kpPrologueSubAtom rfl hlinkP (endOff := 0x002c)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow spSave 31104 ∗ ptsTo rb0.x0 dqSeed seed.toList) rfl ?_ (by dsimp only [spSave]; drop_frame)
  refine Reaches.mono_pre (by drop_frame : _ ⊢ FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow spSave 31104 ∗ ptsTo rb0.x0 dqSeed seed.toList) ?_
  refine probe_generate_keypair_compressed (ctx_genKp pl) hspSave16 (by decide : 28672 ≤ 31104) ?_
  change Reaches (fun _ => False) _ (FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow spProbe 2432 ∗ ptsToUninit spProbe 28672 ∗ ptsTo rb0.x0 dqSeed seed.toList) _
  refine Reaches.mono_pre
    (P' := ⌜1296 ≤ spProbe.toNat⌝ ∗ (FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow sp 1136 ∗ ptsToUninit sp 0x7510 ∗ ptsTo rb0.x0 dqSeed seed.toList))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ StackBelow spProbe 2432 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc (sp := spProbe) (by decide : 1296 ≤ 2432))) ?_
      have hm7510 : (ptsToUninit sp 1296 ∗ ptsToUninit spProbe 28672) = ptsToUninit sp 0x7510 := by
        rw [show (0x7510 : Nat) = 1296 + 28672 from rfl, ptsToUninit_add (by decide)]; dsimp only [sp, spProbe, spSave]
        rw [show BitVec.ofNat 64 1296 = 0x510#64 from rfl, sp_probe_off_eq spBuf]
      have hsp_eq : spProbe - BitVec.ofNat 64 1296 = sp := sp_frame_eq spBuf
      rw [hsp_eq, ← hm7510]; sep_frame)
    (Reaches.pure_left fun _ => ?_)
  refine reaches_with_kp_code ?_
  refine reaches_enter_kp_subAtom (start := 0x0040) (len := 0x04) kpSub510SubAtom rfl (by decide +kernel) fun plS hlinkS => ?_
  ntt768_step
  refine reaches_exit_kp_subAtom kpSub510SubAtom rfl hlinkS (endOff := 0x0044)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp 1136 ∗ ptsTo rb0.x0 dqSeed seed.toList ∗ ptsToUninit sp 0x7510 ∗ emp) rfl ?_ (by rw [sepConj_emp]; sep_frame)
  refine Reaches.mono_pre (by drop_frame : _ ⊢ FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow sp 1136 ∗ ptsTo rb0.x0 dqSeed seed.toList ∗ ptsToUninit sp 0x7510 ∗ emp) ?_
  simp only [bv64_add_eq]; refine bind_regs fun rbInit hrbInit => ?_
  refine step_kp_init hpl (keccak_neon_holds hpl.toKeccak) (outPtr := spBuf) (R := emp) hsp16 hsp_bnd (by decide)
    (by rw [hrbInit]; exact sp_frame_eq spBuf) (by rw [hrbInit]; exact sp_fp_eq spBuf)
    (by rw [hrbInit]) (by rw [hrbInit]) fun rbP0 => ?_
  dsimp only; unfold kpHeaderSep aMat9Sep
  have hu5240 : ptsToUninit (sp + 0x20d0#64) 0x5240 =
      (ptsToUninit (sp + 0x20d0#64) 0x0660 ∗ ptsToUninit (sp + 0x2730#64) 0x05e8 ∗ ptsToUninit (sp + 0x2d18#64) 0x16f8 ∗
       ptsToUninit (sp + 0x4410#64) 1632 ∗ ptsToUninit (sp + 0x4a70#64) 0x2280 ∗ ptsToUninit (sp + 0x6cf0#64) 0x01f8 ∗
       ptsToUninit (sp + 0x6ee8#64) 0x0010 ∗ ptsToUninit (sp + 0x6ef8#64) 0x0298 ∗ ptsToUninit (sp + 0x7190#64) 16 ∗
       ptsToUninit (sp + 0x71a0#64) 8 ∗ ptsToUninit (sp + 0x71a8#64) 0x0168) := by
    rw [uninit_split_at sp 0x20d0 0x0660 0x4be0, uninit_split_at sp 0x2730 0x05e8 0x45f8,
        uninit_split_at sp 0x2d18 0x16f8 0x2f00, uninit_split_at sp 0x4410 1632 0x28a0,
        uninit_split_at sp 0x4a70 0x2280 0x0620, uninit_split_at sp 0x6cf0 0x01f8 0x0428,
        uninit_split_at sp 0x6ee8 0x0010 0x0418, uninit_split_at sp 0x6ef8 0x0298 0x0180,
        uninit_split_at sp 0x7190 16 0x0170, uninit_split_at sp 0x71a0 8 0x0168]
  kp_pull_fast (ptsToUninit (sp + 0x20d0#64) 0x5240); rw [hu5240]
  kp_pull_fast (ptsTo (sp + 0x0ed0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x10d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x14d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x16d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x1ad0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x1cd0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  exact Reaches.mono_pre (by drop_frame) (hcont rbP0 hsp16 hsp_bnd)

private theorem step_from_seed_to_hdr {pl : LinkPlacement} (hpl : FromSeedPlacement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    let rho := (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
    ∃ (sp : BitVec 64) (c : Nat), sp.toNat % 16 = 0 ∧ ¬ RowTerm3 rho c ∧
      Reaches (fun _ => False) (pl.symAddr mlkemFromSeedSym)
        (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqSeed seed.toList)
        (fun pc => ⌜pc = pl.atomAddr generateKeypairAtom.id + 0x2320#64⌝ ∗ KpLoopInv pl sp rho emp c 0) := by
  let g := sha3_512List (seed.toList.take 32 ++ [3#8]); let rho := g.take 32
  have hg_len : g.length = 64 := sha3_512List_length _
  have hrho : rho.length = 32 := by dsimp only [rho, g]; rw [List.length_take, hg_len]; decide
  have hmat_div : ¬ Shake128MatrixTerminates rho 3 := hdiv
  let sp := (rb0.sp - 0x990#64) - 0x75b0#64
  have hsp16 : sp.toNat % 16 = 0 := bv64_sub_mod16 (bv64_sub_mod16 hsp0)
  rcases exists_first_div_idx3 hrho hmat_div with hc0 | ⟨ht0, hc1⟩ | ⟨ht0, ht1, hc2⟩
  · refine ⟨sp, 0, hsp16, hc0, step_from_seed_to_02d0 hpl hsp0 hstack fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails (step_kp_div_col_enter (remCap := 1136) (Q := emp) hpl rbP h16 hbnd (by decide) hrho hc0) (by drop_frame)
  · refine ⟨sp, 1, hsp16, hc1, step_from_seed_to_02d0 hpl hsp0 hstack fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails
      (step_kp_term_col_lt2 (remCap := 1136) (c := 0) (dstOff := 0x0ed0)
        (dst0 := sp + 0x0ed0#64) (dst1 := sp + 0x14d0#64) (dst2 := sp + 0x1ad0#64) (Q := emp)
        hpl rbP h16 hbnd (by decide) hrho ht0 rfl (by change (sp + 0x0ed0#64) + 0#64 = _; rw [BitVec.add_zero]) rfl
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        fun rbP1 _ _ _ => reaches_of_entails (step_kp_div_col_enter (remCap := 1136) (Q := emp) hpl rbP1 h16 hbnd (by decide) hrho hc1) (by drop_frame))
      (by drop_frame)
  · refine ⟨sp, 2, hsp16, hc2, step_from_seed_to_02d0 hpl hsp0 hstack fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails
      (step_kp_term_col_lt2 (remCap := 1136) (c := 0) (dstOff := 0x0ed0) (dst0 := sp + 0x0ed0#64) (dst1 := sp + 0x14d0#64) (dst2 := sp + 0x1ad0#64)
        (Q := ptsToUninit (sp + 0x10d0#64) 512 ∗ ptsToUninit (sp + 0x16d0#64) 512 ∗ ptsToUninit (sp + 0x1cd0#64) 512)
        hpl rbP h16 hbnd (by decide) hrho ht0 rfl (by change (sp + 0x0ed0#64) + 0#64 = _; rw [BitVec.add_zero]) rfl
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) fun rbP1 _ _ _ => reaches_of_entails
          (step_kp_term_col_lt2 (remCap := 1136) (c := 1) (dstOff := 0x10d0)
            (dst0 := sp + 0x10d0#64) (dst1 := sp + 0x16d0#64) (dst2 := sp + 0x1cd0#64) (Q := emp)
            hpl rbP1 h16 hbnd (by decide) hrho ht1 rfl (by change (sp + 0x0ed0#64) + 0x200#64 = _; rw [BitVec.add_assoc]; rfl) rfl
            (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) fun rbP2 _ _ _ => reaches_of_entails
              (step_kp_div_col_enter (remCap := 1136) (Q := emp) hpl rbP2 h16 hbnd (by decide) hrho hc2) (by drop_frame))
          (by drop_frame))
      (by drop_frame)

/-- `Carbon.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemFromSeedSym`. -/
theorem step_from_seed_diverge_execAt_of_onStop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : FromSeedPlacement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemFromSeedSym →
      MachineRegs.ofState u = rb → u.mem.readBytes rb.x0 64 = seed.toList →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList)) ⊢
      ExecAt onExit (pl.symAddr mlkemFromSeedSym) := by
  obtain ⟨sp, col, hsp16, hcol_div, hEntry⟩ := step_from_seed_to_hdr hpl hsp hstack hdiv
  let pc_hdr := pl.atomAddr generateKeypairAtom.id + 0x2320#64
  let pc_mid := pl.atomAddr generateKeypairAtom.id + 0x237c#64
  let rho := (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
  exact stop_diverge_loop (pc_hdr := pc_hdr) (pc_mid := fun _ => pc_mid)
    (Inv := fun r => KpLoopInv pl sp rho emp col r)
    (Mid := fun r => IncLoopMid pc_mid pc_hdr (KpLoopInv pl sp rho emp col (r + 1)))
    (rb := rb) (ptr := rb.x0) (dq := dqSeed) (bs := seed.toList)
    (by sep_frame) hEntry (fun r => kp_loop_mid hsp16 hcol_div r) (fun _ => reaches_back_incLoopMid)
    (fun _ => bv_add_ne_of_ne _ 0x237c#64 0x2320#64 (by decide))
    (fun u hrun hpc hrb hbs hdiv_u => hstop u hrun hpc hrb (by rwa [seed.toList_length] at hbs) hdiv_u)

/-! ## 2. `SampleNttDivergesAtPl` & `SampleNttStuckPost` Discharge Across All 3 Entrypoints -/

theorem mlkem768_from_seed_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList)) ⊢
      ExecAt onExit (pl.symAddr mlkemFromSeedSym) :=
  step_from_seed_diverge_execAt_of_onStop hpl hsp hstack hdiv fun u hrun hpc hrb hbs hsteps => by
    have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    have hvec : (⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len_eq u.mem (u.readReg64 .x0) 64⟩ : List.Vector (BitVec 8) 64) = seed := by
      rcases seed with ⟨seedBs, hseed64⟩; exact Subtype.ext (hx0.symm ▸ hbs)
    exact ⟨hrun, Or.inr (Or.inr (Or.inl ⟨hpc, hvec.symm ▸ hdiv⟩)), hsteps⟩

theorem mlkem768_encaps1_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand)) ⊢
      ExecAt onExit (pl.symAddr mlkemEncaps1Sym) :=
  step_encaps1_diverge_execAt_of_onStop hpl hsp hstack hx1 hx6 hrand hdiv fun u hrun hpc hrb hbs hsteps => by
    have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    have hx1_u : (u.readReg64 .x1).toNat = hdr.length := by rw [← MachineRegs.readReg64_ofState u .x1, hrb]; exact hx1.symm
    have hbs_u : u.mem.readBytes (u.readReg64 .x0) (u.readReg64 .x1).toNat = hdr := by rw [hx0, hx1_u]; exact hbs
    exact ⟨hrun, Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hbs_u.symm ▸ hdiv⟩))), hsteps⟩

theorem mlkem768_decapsulate_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs)) ⊢
      ExecAt onExit (pl.symAddr mlkemDecapsSym) :=
  step_decaps_diverge_execAt_of_onStop hpl hsp hstack hct1 hct2 hdiv fun u hrun hpc hrb hbs hsteps => by
    have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    have hvec : (⟨u.mem.readBytes (u.readReg64 .x0) 2400, readBytes_len_eq u.mem (u.readReg64 .x0) 2400⟩ : List.Vector (BitVec 8) 2400) = dkVec := by
      rcases dkVec with ⟨dkBs, hdk2400⟩; exact Subtype.ext (hx0.symm ▸ hbs)
    exact ⟨hrun, Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, hvec.symm ▸ hdiv⟩))), hsteps⟩

theorem mlkem768_from_seed_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64} (Frame : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    ((FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr mlkemFromSeedSym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr mlkemFromSeedSym) Frame)
  unfold SampleNttStuckPost; let P_entry := FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList
  exact Entails.trans (pure_sepConj_intro_left (fun _ => mlkem768_from_seed_execAt_of_stop hpl hsp hstack hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr mlkemFromSeedSym)⌝ ∗ Q) P_entry)

theorem mlkem768_encaps1_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)} (Frame : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    ((Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr mlkemEncaps1Sym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr mlkemEncaps1Sym) Frame)
  unfold SampleNttStuckPost; let P_entry := Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand
  exact Entails.trans (pure_sepConj_intro_left (fun _ => mlkem768_encaps1_execAt_of_stop hpl hsp hstack hx1 hx6 hrand hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr mlkemEncaps1Sym)⌝ ∗ Q) P_entry)

theorem mlkem768_decapsulate_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (Frame : SepProp) (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    ((Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr mlkemDecapsSym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr mlkemDecapsSym) Frame)
  unfold SampleNttStuckPost; let P_entry := Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs
  exact Entails.trans (pure_sepConj_intro_left (fun _ => mlkem768_decapsulate_execAt_of_stop hpl hsp hstack hct1 hct2 hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr mlkemDecapsSym)⌝ ∗ Q) P_entry)

/-! ## 3. `Reaches` Contracts Producing `SampleNttStuckPost` & `CliSpqrSendExtDeps` Discharge -/

/-- `Reaches` contract at `pl.symAddr mlkemFromSeedSym` producing `SampleNttStuckPost pl`. -/
theorem mlkem768_from_seed_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList ∗ Frame) (SampleNttStuckPost pl) :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx)
      (Entails.trans (by sep_perm) (mlkem768_from_seed_sampleNttStuckPost (dqSeed := dqSeed) hpl Frame hsp hstack hdiv)))
    (Reaches.refl_post onExit (pl.symAddr mlkemFromSeedSym) (SampleNttStuckPost pl))

/-- `Reaches` contract at `pl.symAddr mlkemEncaps1Sym` producing `SampleNttStuckPost pl`. -/
theorem mlkem768_encaps1_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand ∗ Frame)
      (SampleNttStuckPost pl) :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx)
      (Entails.trans (by sep_perm) (mlkem768_encaps1_sampleNttStuckPost (dqHdr := dqHdr) (dqRand := dqRand) hpl Frame hsp hstack hx1 hx6 hrand hdiv)))
    (Reaches.refl_post onExit (pl.symAddr mlkemEncaps1Sym) (SampleNttStuckPost pl))

/-- `Reaches` contract at `pl.symAddr mlkemDecapsSym` producing `SampleNttStuckPost pl`. -/
theorem mlkem768_decapsulate_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr mlkemDecapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs ∗ Frame)
      (SampleNttStuckPost pl) :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx)
      (Entails.trans (by sep_perm) (mlkem768_decapsulate_sampleNttStuckPost (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2) hpl Frame hsp hstack hct1 hct2 hdiv)))
    (Reaches.refl_post onExit (pl.symAddr mlkemDecapsSym) (SampleNttStuckPost pl))

theorem mlkem768_from_seed_call_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl)
    (rb : MachineRegs) (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ cap)
    (hx0 : rb.x0 = seedPtr) (_hx8 : rb.x8 = sretPtr) (hdiv : ¬ Mlkem768FromSeedTerminates seed)
    (_hbSeed : seedPtr.toNat + 64 ≤ 2 ^ 64) (_hbSret : sretPtr.toNat + 2400 ≤ 2 ^ 64) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList)
      (SampleNttStuckPost pl) := by
  subst hx0; exact Reaches.mono_pre (by sep_perm)
    (mlkem768_from_seed_stuck_ok (dqSeed := dqSeed) (Frame := ptsToUninit sretPtr 2400) hpl hctx hsp hstack hdiv)

theorem mlkem768_encaps1_call_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl)
    (rb : MachineRegs) (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ cap)
    (hx0 : rb.x0 = hdrPtr) (hx1 : rb.x1 = BitVec.ofNat 64 hdr.length) (hx2 : rb.x2 = randPtr)
    (_hx3 : rb.x3 = esPtr) (_hx4 : rb.x4 = 2080#64) (_hx5 : rb.x5 = ssPtr) (hx6 : rb.x6 = 32#64)
    (_hx8 : rb.x8 = sretPtr) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) (hlt : hdr.length < 2 ^ 64)
    (_hbHdr : hdrPtr.toNat + hdr.length ≤ 2 ^ 64) (_hbRand : randPtr.toNat + 32 ≤ 2 ^ 64)
    (_hbEs : esPtr.toNat + 2080 ≤ 2 ^ 64) (_hbSs : ssPtr.toNat + 32 ≤ 2 ^ 64) (_hbSret : sretPtr.toNat + 961 ≤ 2 ^ 64) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 961 ∗
        ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList)
      (SampleNttStuckPost pl) := by
  subst hx0 hx2
  have hlen : hdr.length = rb.x1.toNat := by rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hx6_ge : 32 ≤ rb.x6.toNat := by rw [hx6]; decide
  exact Reaches.mono_pre (by sep_perm)
    (mlkem768_encaps1_stuck_ok (dqHdr := dqHdr) (dqRand := dqRand)
      (Frame := ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32)
      hpl hctx hsp hstack hlen hx6_ge rand.toList_length hdiv)

/-! ## 4. `SampleNttExcuseCtx` Discharge & Unconditional `AbiCallOk` Contracts -/

private theorem reaches_any_of_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx Loaded Rest P_core : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ Loaded) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl) {post : BitVec 64 → SepProp}
    (halign : (Loaded ∗ Rest) ⊢ P_core) (hstuck : (P_core ∗ emp) ⊢ SampleNttStuckPost pl pc) :
    Reaches onExit pc (ctx ∗ Rest) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_; rw [sepConj_emp]
  have hboth : ctx ⊢ SampleNttExcuseCtx onExit pl ∗ Loaded := by
    conv_lhs => rw [pers_dup ctx]
    exact Entails.trans (sepConj_mono_left _ hexc) (sepConj_mono_right _ hctx)
  have hcore : (Loaded ∗ Rest) ⊢ SampleNttStuckPost pl pc := by rw [← sepConj_emp P_core] at halign; exact Entails.trans halign hstuck
  exact Entails.trans (sepConj_mono_left _ hboth) (Entails.trans (by sep_perm) (sepConj_mono_right _ hcore))

/-- `SampleNttExcuseCtx`-backed divergence discharge at `pl.symAddr mlkemFromSeedSym`. -/
theorem mlkem768_from_seed_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R)) post :=
  reaches_any_of_stuck hctx hexc (by drop_frame) (mlkem768_from_seed_sampleNttStuckPost (dqSeed := dqSeed) hpl emp hsp hstack hdiv)

/-- `SampleNttExcuseCtx`-backed divergence discharge at `pl.symAddr mlkemEncaps1Sym`. -/
theorem mlkem768_encaps1_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand ∗ R)) post :=
  reaches_any_of_stuck hctx hexc (by drop_frame) (mlkem768_encaps1_sampleNttStuckPost (dqHdr := dqHdr) (dqRand := dqRand) hpl emp hsp hstack hx1 hx6 hrand hdiv)

/-- `SampleNttExcuseCtx`-backed divergence discharge at `pl.symAddr mlkemDecapsSym`. -/
theorem mlkem768_decapsulate_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr mlkemDecapsSym)
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs ∗ R)) post :=
  reaches_any_of_stuck hctx hexc (by drop_frame)
    (mlkem768_decapsulate_sampleNttStuckPost (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2) hpl emp hsp hstack hct1 hct2 hdiv)

/-- Unconditional (`SampleNttExcuseCtx`-backed) `from_seed` call specification (`rfl`-identical to
`Incremental768.mlkemFromSeedUncondCallSpec`). -/
@[expose] def mlkemFromSeedUncondCallSpec (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧ seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ => ptsTo sretPtr .full (K.keyPair seed).toList ∗ ptsTo seedPtr dqSeed seed.toList

@[simp] theorem mlkemFromSeedUncondCallSpec_frameX16 (K : MlKem) (s sr : BitVec 64) (dq : Dfrac) (sd : List.Vector (BitVec 8) 64) (sn : Nat) :
    (mlkemFromSeedUncondCallSpec K s sr dq sd sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem mlkemFromSeedUncondCallSpec_frameX30 (K : MlKem) (s sr : BitVec 64) (dq : Dfrac) (sd : List.Vector (BitVec 8) 64) (sn : Nat) :
    (mlkemFromSeedUncondCallSpec K s sr dq sd sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Unconditional (`SampleNttExcuseCtx`-backed) `encapsulate1` call specification (`rfl`-identical to
`Incremental768.mlkemEncaps1UncondCallSpec`). -/
@[expose] def mlkemEncaps1UncondCallSpec (K : MlKem)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧ rb.x2 = randPtr ∧ rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧
      rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧ hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      randPtr.toNat + 32 ≤ 2 ^ 64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList
  post := fun _ _ => MlkemEncaps1OutOwn sretPtr esPtr ssPtr (K.encaps1 hdr rand) ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList

@[simp] theorem mlkemEncaps1UncondCallSpec_frameX16 (K : MlKem) (hp rp ep sp srp : BitVec 64)
    (dq1 dq2 : Dfrac) (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (sn : Nat) :
    (mlkemEncaps1UncondCallSpec K hp rp ep sp srp dq1 dq2 hdr rand sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem mlkemEncaps1UncondCallSpec_frameX30 (K : MlKem) (hp rp ep sp srp : BitVec 64)
    (dq1 dq2 : Dfrac) (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (sn : Nat) :
    (mlkemEncaps1UncondCallSpec K hp rp ep sp srp dq1 dq2 hdr rand sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

section UncondSymOk
attribute [local irreducible] mlkem768Incremental

theorem mlkem768_from_seed_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 33712 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
      (mlkemFromSeedUncondCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed) := by
  by_cases hterm : Mlkem768FromSeedTerminates seed
  · exact AbiCallOk.conseq
      (spec := mlkemFromSeedCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed)
      (Nat.le_refl stackNeed)
      (fun _ => by
        dsimp only [mlkemFromSeedUncondCallSpec, mlkemFromSeedCallSpec]
        apply pure_sepConj_elim_left; intro ⟨hx0, hx8, hb1, hb2⟩
        exact pure_sepConj_intro_left ⟨hx0, hx8, hterm, hb1, hb2⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (mlkem_from_seed_call_ok hpl hctx seedPtr sretPtr dqSeed seed stackNeed hstack)
  · apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [mlkemFromSeedUncondCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧ seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ (ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList))))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, _, _, _⟩ => ?_)
    subst hx0; exact Reaches.mono_pre (by sep_perm)
      (mlkem768_from_seed_reaches_stuck (dqSeed := dqSeed) (R := ptsToUninit sretPtr 2400) hpl hctx hexc hsp hstack hterm)

theorem mlkem768_encaps1_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat)
    (hstack : 18336 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) ctx
      (mlkemEncaps1UncondCallSpec mlkem768Incremental hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed) := by
  by_cases hterm : Mlkem768Encaps1Terminates hdr
  · exact AbiCallOk.conseq
      (spec := mlkemEncaps1CallSpec mlkem768Incremental hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed)
      (Nat.le_refl stackNeed)
      (fun _ => by
        dsimp only [mlkemEncaps1UncondCallSpec, mlkemEncaps1CallSpec]
        apply pure_sepConj_elim_left; intro ⟨h0, h1, h2, h3, h4, h5, h6, h8, hlt, hb0, hb1, hb2, hb3, hb4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h8, hterm, hlt, hb0, hb1, hb2, hb3, hb4⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx hctx (mlkem_encaps1_call_ok onExit hpl hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed hstack))
  · apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [mlkemEncaps1UncondCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧ rb.x2 = randPtr ∧ rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧
          rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧ hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
          randPtr.toNat + 32 ≤ 2 ^ 64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList))))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, _, _, _, hx6, _, hlt, _⟩ => ?_)
    subst hx0 hx2
    have hlen : hdr.length = rb.x1.toNat := by rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hx6_ge : 32 ≤ rb.x6.toNat := by rw [hx6]; decide
    exact Reaches.mono_pre (by sep_perm)
      (mlkem768_encaps1_reaches_stuck (dqHdr := dqHdr) (dqRand := dqRand)
        (R := ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32)
        hpl hctx hexc hsp hstack hlen hx6_ge rand.toList_length hterm)

theorem mlkem768_decapsulate_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960) (ct2Vec : List.Vector (BitVec 8) 128)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  by_cases hterm : Mlkem768DecapsTerminates dkVec
  · exact mlkem768_decapsulate_term_sym_ok hpl hctx stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
      dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hterm hstack
  · apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [mlKemDecapsCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧ rb.x8 = sretPtr ∧
          dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
          ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
            ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32))))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, _, _, _, _, _⟩ => ?_)
    subst hx0 hx1 hx2
    exact Reaches.mono_pre (by sep_perm)
      (mlkem768_decapsulate_reaches_stuck (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2)
        (R := ptsToUninit sretPtr 32)
        hpl hctx hexc hsp hstack ct1Vec.toList_length ct2Vec.toList_length hterm)

end UncondSymOk

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768
