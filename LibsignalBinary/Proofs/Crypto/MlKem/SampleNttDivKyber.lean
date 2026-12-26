/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5KeyGen
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5Encaps
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5Decaps
meta import ProofLib.Arm64

/-!
# Round-3 Kyber-1024 `SampleNTT` Non-Terminating Divergence Contracts (`SampleNttDivKyber`)

Thin ProofLib V5 top-level wrapper delegating end-to-end machine-level `SampleNTT`
divergence (`SampleNttDivergesAtPl` / `SampleNttStuckPost` / `SampleNttExcuseCtx` and
`SampleNttStuckPostKeygen` / `SampleNttExcuseCtxKeygen`) to
`SampleNttDivKyberV5KeyGen`, `SampleNttDivKyberV5Encaps`, and `SampleNttDivKyberV5Decaps`,
and exporting `AbiCallOk` stuckness and unconditional contracts for
`libcrux_ml_kem::mlkem1024::kyber::{generate_key_pair,encapsulate,decapsulate}` for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac Entails ExecAt MachineRegs Reaches SepNoStop SepPersistent SepProp
  StackBelow emp pers_dup ptsTo ptsToUninit pure_sepConj_intro_left regsOwn
  sepConj_emp sepConj_mono_left sepConj_mono_right stopAllowed)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates Kyber1024DecapsTerminates Kyber1024KeyGenTerminates
  kyber1024Encaps kyber1024Decaps kyber1024KeyPair)
open LibsignalBinary.Proofs.Crypto.Spec (kyberEncapsSym kyberDecapsSym kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttDivergesAtPl SampleNttStuckPost SampleNttExcuseCtx
  reaches_of_sampleNttStuck
  SampleNttStuckPostKeygen SampleNttExcuseCtxKeygen reaches_of_sampleNttStuckKeygen)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 (
  kyber1024EncapsulateCallSpec kyber1024DecapsulateCallSpec
  kyber1024_encapsulate_sym_ok kyber1024_decapsulate_term_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  KyberKeyGenPlacement KyberKeyGenLoadedCtx kyberKeyGenCallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop (kyber1024_keygen_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5KeyGen (
  kyber1024_keygen_sampleNttStuckPost)

/-! ## 1. `SepNoStop` Instance -/

private instance (pl : LinkPlacement) :
    SepNoStop (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.KyberEncapsRodataCtx pl) := by
  unfold LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.KyberEncapsRodataCtx; infer_instance
private instance (pl : LinkPlacement) :
    SepNoStop (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.KyberDecapsRodataCtx pl) := by
  unfold LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.KyberDecapsRodataCtx; infer_instance
private instance (pl : LinkPlacement) :
    SepNoStop (LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.KeccakNeonLoadedCtx pl) := by
  unfold LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.KeccakNeonLoadedCtx; infer_instance
private instance (pl : LinkPlacement) :
    SepNoStop (LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize.Deserialize11Ctx pl) := by
  unfold LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize.Deserialize11Ctx; infer_instance
private instance (pl : LinkPlacement) :
    SepNoStop (LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps.ConstantTimeOpsCtx pl) := by
  unfold LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps.ConstantTimeOpsCtx
    LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect.IsNonZeroCtx
  infer_instance
instance instSepNoStopKyber1024LoadedCtx (pl : LinkPlacement) : SepNoStop (Kyber1024LoadedCtx pl) := by
  unfold Kyber1024LoadedCtx; infer_instance

/-! ## 2. Top-Level `stop_diverge_loop`, `SampleNttStuckPost`, & `AbiCallOk` Contracts -/

/-- `AtomSep.ExecAt.stop_diverge_loop` closure at `pl.symAddr kyberEncapsSym` when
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
      ExecAt onExit (pl.symAddr kyberEncapsSym) :=
  SampleNttDivKyberV5Encaps.kyber1024_encaps_execAt_of_stop hpl hkeccak hsp hstack hpk_len hcoins_len hdiv

/-- `AtomSep.ExecAt.stop_diverge_loop` closure at `pl.symAddr kyberDecapsSym` when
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
      ExecAt onExit (pl.symAddr kyberDecapsSym) :=
  SampleNttDivKyberV5Decaps.kyber1024_decaps_execAt_of_stop hpl hkeccak hsp hstack hdk_len hct_len hdiv

/-- Direct entailment into `SampleNttDivBase.SampleNttStuckPost pl (pl.symAddr kyberEncapsSym)`. -/
theorem kyber1024_encaps_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac} {pkBs coinsBs : List (BitVec 8)}
    (Frame : SepProp) (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed)
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32) (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr kyberEncapsSym) :=
  SampleNttDivKyberV5Encaps.kyber1024_encaps_sampleNttStuckPost hpl hkeccak Frame hsp hstack hpk_len hcoins_len hdiv

/-- Direct entailment into `SampleNttDivBase.SampleNttStuckPost pl (pl.symAddr kyberDecapsSym)`. -/
theorem kyber1024_decaps_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (Frame : SepProp) (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568) (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr kyberDecapsSym) :=
  SampleNttDivKyberV5Decaps.kyber1024_decaps_sampleNttStuckPost hpl hkeccak Frame hsp hstack hdk_len hct_len hdiv

/-- `Reaches` contract at `pl.symAddr kyberEncapsSym` producing `SampleNttStuckPost pl`. -/
theorem kyber1024_encaps_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl) (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac} {pkBs coinsBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed) (hpk_len : pkBs.length = 1568)
    (hcoins_len : coinsBs.length = 32) (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    Reaches onExit (pl.symAddr kyberEncapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600 ∗ Frame)
      (SampleNttStuckPost pl) :=
  SampleNttDivKyberV5Encaps.kyber1024_encaps_stuck_ok hpl hkeccak hctx hsp hstack hpk_len hcoins_len hdiv

/-- `Reaches` contract at `pl.symAddr kyberDecapsSym` producing `SampleNttStuckPost pl`. -/
theorem kyber1024_decaps_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl) (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed) (hdk_len : dkBs.length = 3168)
    (hct_len : ctBs.length = 1568) (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    Reaches onExit (pl.symAddr kyberDecapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32 ∗ Frame)
      (SampleNttStuckPost pl) :=
  SampleNttDivKyberV5Decaps.kyber1024_decaps_stuck_ok hpl hkeccak hctx hsp hstack hdk_len hct_len hdiv

/-- Stuckness `AbiSpec` for `kyber::encapsulate` (`rfl`-aligned with `Cli.ExtDepsProtocol3.kyber1024EncapsStuckSpec`). -/
@[expose] def kyber1024EncapsulateStuckSpec (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
      pkBs.length = 1568 ∧ coinsBs.length = 32 ∧ ¬ Kyber1024EncapsTerminates pkBs⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ => ⌜False⌝

#derive_abi_frames kyber1024EncapsulateStuckSpec

/-- Stuckness `AbiSpec` for `kyber::decapsulate` when `¬ Kyber1024DecapsTerminates dk`. -/
@[expose] def kyber1024DecapsulateStuckSpec (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64)
    (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
      dk.length = 3168 ∧ ct.length = 1568 ∧ ¬ Kyber1024DecapsTerminates dk⌝ ∗
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
  post := fun _ _ => ⌜False⌝

#derive_abi_frames kyber1024DecapsulateStuckSpec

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
      (kyber1024EncapsulateStuckSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed) :=
  SampleNttDivKyberV5Encaps.kyber1024_encaps_diverge_stuck_ok
    hpl hkeccak hctx hexc sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed hstack

/-- `AbiCallOk` stuckness contract at `pl.symAddr kyberDecapsSym` discharging `SampleNttExcuseCtx`. -/
theorem kyber1024_decaps_diverge_stuck_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8))
    (hstack : 36096 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
      (kyber1024DecapsulateStuckSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct) :=
  SampleNttDivKyberV5Decaps.kyber1024_decaps_diverge_stuck_ok
    hpl hkeccak hctx hexc stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct hstack

/-- Unconditional `AbiSpec` for `kyber::encapsulate` without `Kyber1024EncapsTerminates`. -/
@[expose] noncomputable def kyber1024EncapsulateUncondSpec (sretPtr pkPtr coinsPtr : BitVec 64)
    (dqPk dqCoins : Dfrac) (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧ pkBs.length = 1568 ∧ coinsBs.length = 32 ∧
      pkPtr.toNat + 1568 ≤ 2 ^ 64 ∧ coinsPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 1600 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ => let (ctBs, ssBs) := kyber1024Encaps pkBs coinsBs
    ptsTo sretPtr .full (ctBs ++ ssBs) ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs

set_option maxRecDepth 4096 in
#derive_abi_frames kyber1024EncapsulateUncondSpec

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

/-! ## 3. Round-3 Kyber-1024 Keygen (`kyberKeyGenSym`, 6th `SampleNTT` Target) -/

/-- Stuckness `AbiSpec` for `mlkem1024::kyber::generate_key_pair` when
`¬ Kyber1024KeyGenTerminates seed`. -/
@[expose] def kyber1024KeyGenStuckSpec (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧ ¬ Kyber1024KeyGenTerminates seed⌝ ∗
    ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ => ⌜False⌝

#derive_abi_frames kyber1024KeyGenStuckSpec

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

set_option maxRecDepth 4096 in
#derive_abi_frames kyber1024KeyGenUncondSpec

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
      exact sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hterm Entails.rfl))))
  · subst hx8 hx0
    exact reaches_any_of_kg_stuck hctx hexc (by sep_perm)
      (kyber1024_keygen_sampleNttStuckPost (dqSeed := dqSeed) hpl emp hsp hstack hterm)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
