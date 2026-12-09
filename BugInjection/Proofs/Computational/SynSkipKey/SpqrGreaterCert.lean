/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynSkipKey.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1

/-!
# Shared `Ordering::Greater` SPQR Certificate & `.gib2` CLI Wrapper (`SynSkipKey.SpqrGreaterCert`)

Instantiates `SpqrRecvNoDecaps.spqr_recv_greater_cli_pool_ok` for the fixed-point chained SPQR
state `spqrState1 pqr0` and 3-byte `Ordering::Greater` message `spqrMsgGreater := [2, 1, 0]`
shared by both `Synthetic/Bug08` and `Synthetic/Bug15`:
- `spqrState1_greaterWitness`: concrete `SpqrRecvGreaterWitness` with zero ML-KEM decaps calls;
- `spqrState1_greaterBudgetOk`: proves `greaterWitnessBudgetOk 208 cliProtocolOps.callStack`;
- `cli_spqr_recv_greater_pool_ok`: turnkey `.gib2` `Cli.ExtDepsProtocol3.spqrRecvSpec` contract
  matching `CliExtProtocol.spqr_recv_ok` using only core runtime/mallocng/wire/spqr/sha256
  contexts (zero `CliAllLoadedCtx`, zero `SampleNttExcuseCtx`, zero `CliRuntimeFmtCtx`,
  zero `lseFlag`, zero `SpqrMaxLogOffCtx`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.SpqrGreaterCert

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails GName SepPersistent SepProp
  sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (
  CALLOC_ALLZEROP_ZERO_MAX callocAtom malloc_allzeropAtom
)
open VerifiedLibraries.MuslRust (memmoveSpec memsetSpec memsetUninitSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.LibsignalSpqrV1 (Authenticator)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_length_le
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrExtRoCtx SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Defs (extMemsetSym extSha256CompressSym spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  SpqrPoolEnv
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (
  CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS
  chainRecvKeyPoolPhys chainRecvKeyPoolSN chainRecvKeyPoolSlots chainRecvKeySmallB
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4 (
  spqrDecodeStatePoolPhys spqrDecodeStatePoolPhys_le
  spqrDecodeStatePoolSN spqrDecodeStatePoolSlots spqrDecodeStatePoolSlots_le
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed_le_reserveStepPhys pqRatchetEncodeSlotsNeed_le_32
  pqRatchetEncodeStackNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (reserveStepPhys)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (cliStartupPlacement_of_full)
open BugInjection.Proofs.Computational.SynSkipKey.SpqrRecvNoDecaps (
  SpqrRecvGreaterWitness greaterWitnessBudgetOk spqr_recv_greater_cli_pool_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (
  msgPreamble_spqrMsgGreater spqrCh0 spqrCh0_fromPb_intoPb spqrCh0_recvKey_zero
  spqrDecodeState_state1 spqrMsgGreater spqrPb1 spqrState1 spqrTopStateTight_state1
)

/-- Concrete `SpqrRecvGreaterWitness` for `(spqrState1 pqr0, spqrMsgGreater)`. -/
@[expose] noncomputable def spqrState1_greaterWitness (pqr0 : BitVec 256) :
    SpqrRecvGreaterWitness realCrypto.F realPqxdhPrims.K (spqrState1 pqr0) spqrMsgGreater where
  mp := { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] }
  pre := spqrPb1 pqr0
  vn := { authKey := keyToBytes32 pqr0, direction := 0#32, minVersion := 1#32,
          chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
  pb := { innerState := some (.keysUnsampled
            { uc := some {
                epoch := 1#64,
                auth := some {
                  rootKey := (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).rootKey,
                  macKey := (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).macKey } } }) }
  cpb := (spqrCh0 pqr0).intoPb
  ch0 := spqrCh0 pqr0
  ch1 := spqrCh0 pqr0
  rawKey := []
  hmp := msgPreamble_spqrMsgGreater
  hdec := spqrDecodeState_state1 pqr0
  hvn := rfl
  hinner := rfl
  hmin := by dsimp only; decide
  hgt := by decide
  hch := rfl
  hfp := spqrCh0_fromPb_intoPb pqr0
  hrk := spqrCh0_recvKey_zero pqr0

private theorem spqrCh0_smallB (pqr0 : BitVec 256) :
    chainRecvKeySmallB (spqrCh0 pqr0) = true := by
  simp [chainRecvKeySmallB, spqrCh0,
    CryptoVerification.LibsignalSpqrV1.Chain.cedForDirection,
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new,
    CryptoVerification.LibsignalSpqrV1.KeyHistory.new]
  decide

private theorem reserveStepPhys_mono {a b : Nat} (h : a ≤ b) :
    reserveStepPhys a ≤ reserveStepPhys b := by
  unfold reserveStepPhys Arm64.Process.pageAlignUp
  have hdiv : (a + 20 + (Arm64.Obj.pageSize - 1)) / Arm64.Obj.pageSize ≤
      (b + 20 + (Arm64.Obj.pageSize - 1)) / Arm64.Obj.pageSize :=
    Nat.div_le_div_right (by omega)
  have hmul := Nat.mul_le_mul_right Arm64.Obj.pageSize hdiv
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.add_le_add_right hmul 16384) (Nat.le_max_right _ _)⟩

private theorem spqrState1_greaterWitness_stOut (pqr0 : BitVec 256) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeState
      (spqrState1_greaterWitness pqr0).stOut = spqrState1 pqr0 := by
  dsimp only [SpqrRecvGreaterWitness.stOut, spqrState1_greaterWitness, spqrState1,
    CryptoVerification.LibsignalSpqrV1.spqrDeps,
    CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState,
    spqrPb1, WitnessBase.spqrPb0]
  congr 1

/-- Budget discharge for `spqrState1_greaterWitness pqr0` under `compressSN = 208` and
`cliProtocolOps.callStack`. -/
theorem spqrState1_greaterBudgetOk (pqr0 : BitVec 256) :
    greaterWitnessBudgetOk 208 cliProtocolOps.callStack (spqrState1_greaterWitness pqr0) := by
  have htight := spqrTopStateTight_state1 pqr0
  have hdecP := spqrDecodeStatePoolPhys_le realCrypto.F realPqxdhPrims.K (spqrState1 pqr0) htight
  have hdecS := spqrDecodeStatePoolSlots_le realCrypto.F realPqxdhPrims.K (spqrState1 pqr0) htight
  have hsm := spqrCh0_smallB pqr0
  have hrkP : chainRecvKeyPoolPhys (spqrCh0 pqr0) 0#64 0#32 = CHAIN_RECV_KEY_POOL_PHYS := by
    unfold chainRecvKeyPoolPhys; rw [hsm]; rfl
  have hrkS : chainRecvKeyPoolSlots (spqrCh0 pqr0) 0#64 0#32 = CHAIN_RECV_KEY_POOL_SLOTS := by
    unfold chainRecvKeyPoolSlots; rw [hsm]; rfl
  have hlen1 : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
      (spqrState1_greaterWitness pqr0).stOut).length ≤ 286196 := by
    rw [spqrState1_greaterWitness_stOut]
    exact topStateTight_length_le realCrypto.F realPqxdhPrims.K htight
  have hencP : LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
      (spqrState1_greaterWitness pqr0).stOut ≤ reserveStepPhys 286196 :=
    Nat.le_trans (pqRatchetEncodePhysNeed_le_reserveStepPhys _) (reserveStepPhys_mono hlen1)
  have hencS := pqRatchetEncodeSlotsNeed_le_32 (spqrState1_greaterWitness pqr0).stOut
  have hlinks : (spqrCh0 pqr0).links.length = 1 := rfl
  have hch0 : (spqrState1_greaterWitness pqr0).ch0 = spqrCh0 pqr0 := rfl
  have hch1 : (spqrState1_greaterWitness pqr0).ch1 = spqrCh0 pqr0 := rfl
  have hmpi : (spqrState1_greaterWitness pqr0).mp.index = 0#32 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hch0, hch1, hmpi, hrkP, hlinks]
    have hsum : 4000000 + CHAIN_RECV_KEY_POOL_PHYS +
        LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocPhysCost (112 * 1) +
        reserveStepPhys 286196 ≤ SPQR_SHARED_MARGINAL_PHYS := by
      unfold CHAIN_RECV_KEY_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS reserveStepPhys; decide
    omega
  · rw [hch0, hch1, hmpi, hrkS, hlinks]
    have hsum : 600 + CHAIN_RECV_KEY_POOL_SLOTS +
        LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost (112 * 1) +
        32 ≤ SPQR_SHARED_MARGINAL_SLOTS := by
      unfold CHAIN_RECV_KEY_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS; decide
    omega
  · dsimp only [cliProtocolOps, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
      pqRatchetEncodeStackNeed]
    decide

/-- Turnkey `.gib2` `spqrRecvSpec` contract for the singleton `Ordering::Greater` witness
`(spqrState1 pqr0, spqrMsgGreater)` using only minimal core/SPQR/Wire/SHA-256 loaded contexts. -/
theorem cli_spqr_recv_greater_pool_ok {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (pqr0 : BitVec 256)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hspqr : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hwctx : ctx ⊢ WireLoadedCtx pl)
    (hcalloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hallzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (hcompress : ∀ stPtr blkPtr dq st bs,
      AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
        (pl.symAddr extSha256CompressSym) ctx
        (sha256CompressSpec realCrypto.F (cliShaHwStorageInv pl) stPtr blkPtr dq st bs 208))
    (hmemset : ∀ oldBs,
      AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
        (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemsetU :
      AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
        (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs,
      AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
        (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K (TopStateTight realCrypto.F realPqxdhPrims.K)
        (fun st msg => st = spqrState1 pqr0 ∧ msg = spqrMsgGreater)
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS cliProtocolOps.callStack) := by
  intro onExit m
  let env : SpqrPoolEnv onExit pl ctx γ :=
    { hplM := hfull.mallocng
      muslDeps := LibsignalBinary.Proofs.Cli.MainExecStartup1.cliMuslAllocDepsGib2 _
        hfull.cliAll hfull.extra.sym_errno
      auxvPtr := AtomSep.Process.execveAuxvPtr sp0 (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
      pairs := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentAuxvEntries
        (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr
      randPtr := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr
        (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
      rand16 := (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i).init.auxv.randomBytes
      secureByte := 0#8
      hplR := hfull.runtime
      hrt := hrt
      hm := hm }
  have hok := spqr_recv_greater_cli_pool_ok realCrypto.F realPqxdhPrims.K
    (TopStateTight realCrypto.F realPqxdhPrims.K)
    (fun st msg => st = spqrState1 pqr0 ∧ msg = spqrMsgGreater)
    env hfull.spqrFull hspqr hro hfull.wire hwctx 208 4928 hcompress
    (fun g m1 m2 pf sf pa' sa' =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.rust_alloc_zeroed_callout_mShared_ok
        env hfull.cliAll.mallocngExt hcalloc hallzerop hmemsetU g m1 m2 pf sf pa' sa')
    hmemset hmemmove stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cliProtocolOps.callStack
    (fun _ _ _ ⟨hst, hmsg⟩ => by
      subst hst; subst hmsg
      exact ⟨spqrState1_greaterWitness pqr0, spqrState1_greaterBudgetOk pqr0⟩)
  refine LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok (Nat.le_refl _)
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec,
        m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame, env, SpqrPoolEnv.mGib2]
      sep_perm)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec,
        m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame, env, SpqrPoolEnv.mGib2]
      refine sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      sep_perm)

end BugInjection.Proofs.Computational.SynSkipKey.SpqrGreaterCert
