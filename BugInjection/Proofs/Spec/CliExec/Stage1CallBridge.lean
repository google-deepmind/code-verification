/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64.Logic.Core
public import ProofLib.Arm64.Object.StaticTypes
public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1HookRules -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1PartialBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2aEdwardsSeq -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2aPartialBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastMlKem -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2bPartialBridge -- proof-setup: allow-public-import

/-!
# Call-Level Partial + Hoare-Hook Execution Combinators (`Stage1CallBridge`)

Cycle-free top-level bridge imported by generated `Call<k>.lean` aggregators, combining
`PlacedExecSpec`, `ElfFullSpecDirect`, `Stage1PartialBridge`, `Stage2aPartialBridge`, and
`Stage2bPartialBridge` into `ElfPartialExecReachable` and turnkey `cliRunElf_of_partialFinal*`
adequacy theorems.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1CallBridge

open Arm64 Arm64.Mem Arm64.Process
open AtomSep (Entails SepProp codeAt memPool)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (edBasepoint edSmul encodeEd leBytesToNat)
open ProofLib.Core.FastExec (keepsFrozen_trans)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FastOutcomeAgrees FrozenRange NoSvcInMem PartialReachableGuarded
  fastRunChunkPartial fastRunExactPartial inFrozenRanges isTerminatedStatus maskMem
  monStepReachesTrace_bind monStepReachesTrace_mono tryForkCbzPartial tryForkCbzPartial_guardedStatic
)
open CryptoVerification.SignalSession (
  CliElfAddrs Inputs Outcome OutcomeMatchesProcess cliProcessInputs cliRunElf filesOf
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableInnerSym edwardsCompressSym edwardsScalarMulBasepointTableSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx EdwardsPlacement)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519DiffieHellmanSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519LoadedCtx Curve25519Placement)
open LibsignalBinary.Proofs.Crypto.Spec (
  kyberDecapsSym kyberEncapsSym kyberKeyGenSym
  mlkemDecapsSym mlkemEncaps1Sym mlkemFromSeedSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  KyberKeyGenLoadedCtx KyberKeyGenPlacement
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024LoadedCtx Kyber1024Placement
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  FromSeedLoadedCtx FromSeedPlacement
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  Encaps1LoadedCtx Encaps1Placement
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  Decaps768LoadedCtx Decaps768Placement
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx ProtocolPlacementExtra derivePublicKeyBytesSym
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (publicKeyVerifySigPure publicKeyVerifySigSym)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  CliTerminatesWith checkCliPartialAborted_sound checkCliPartialExited_sound
  cliRunElf_of_monStepReachesTrace_cliTerminatesWith cliRunElf_of_monStepReachesTrace_terminated
  exists_terminatedOutcome_of_agrees
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullSpecPlaced ElfFullValidElf MkPartialCkpt
  checkPartialFinalAborted checkPartialFinalExactAborted checkPartialFinalExactExited
  checkPartialFinalExactExited0 checkPartialFinalExited checkPartialFinalExited0
  initPartialStateForElf partialCkptInit runPartialChunkLHS runPartialChunkRHS runPartialExactLHS
  runPartialForkLHS runPartialForkRHS tryForkCbzPartial_guarded_mon_sound
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules (
  VerifySigLoadedCtx VerifySigPlacement sha512HwStorageAddr
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge (
  PartialExecInv applyVerifySigHook checkHookPre_derivePk checkHookPre_dh checkHookPre_verifySig
  loadMem_eq_of_elfFullValidElf partialExecInv_init partialExecInv_step_chunk
  partialExecInv_step_derivePk partialExecInv_step_dh partialExecInv_step_exact
  partialExecInv_step_fastChunk partialExecInv_step_fastExact partialExecInv_step_reachableGuarded
  partialExecInv_step_verifySig partialExecInv_storage_of_guardedPreserved runElfHookDerivePkLHS
  runElfHookDhLHS runElfHookLHS runElfHookVerifySigLHS
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2aEdwardsSeq (checkEdwardsMulCompressSeq16)
open Symbolic.BugInjection.Proofs.CliExec.Stage2aPartialBridge (
  applyEdwardsMulCompressHook checkHookPre_edwardsMulCompress
  partialExecInv_step_edwardsMulCompress runElfHookEdwardsMulCompressLHS
)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastMlKem (
  fastKyber1024Decaps fastKyber1024Encaps fastKyber1024KeyPair
  fastMlkem768Decaps fastMlkem768Encaps1 fastMlkem768FromSeed
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2bPartialBridge (
  checkHookPre_kyber1024Decaps checkHookPre_kyber1024Encaps checkHookPre_kyber1024Keygen
  checkHookPre_mlkem768Decaps checkHookPre_mlkem768Encaps1 checkHookPre_mlkem768FromSeed
  partialExecInv_step_kyber1024Decaps partialExecInv_step_kyber1024Encaps
  partialExecInv_step_kyber1024Keygen partialExecInv_step_mlkem768Decaps
  partialExecInv_step_mlkem768Encaps1 partialExecInv_step_mlkem768FromSeed
  runElfHookKyber1024DecapsLHS runElfHookKyber1024EncapsLHS runElfHookKyber1024KeygenLHS
  runElfHookMlkem768DecapsLHS runElfHookMlkem768Encaps1LHS runElfHookMlkem768FromSeedLHS
)

/-! ## 1. Composable `ElfPartialExecReachable` Chain -/

@[expose] def ElfPartialExecReachable
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (storageAddr? : Option (BitVec 64)) (dst : MkPartialCkpt) : Prop :=
  ∀ (addrs : CliElfAddrs) (elf : ElfImage) (cpu : Arm64.CpuProfile)
    (ps0 : Arm64PartialFastState) (s0 : State),
    ElfFullValidElf addrs elf fs →
    initPartialStateForElf fs pinputs = some ps0 →
    elf.loadState pinputs cpu = .ok s0 →
    PartialExecInv s0 storageAddr? ps0 false s0 →
    MonStepReachesTrace Program.pureMem (fun mon sf _ =>
      PartialExecInv s0 storageAddr? (dst ps0) mon sf) false s0 []

theorem ElfPartialExecReachable.init
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    (storageAddr? : Option (BitVec 64) := none) :
    ElfPartialExecReachable fs pinputs storageAddr? partialCkptInit :=
  fun _ _ _ _ _ _ _ _ hinv0 => .here hinv0

theorem ElfPartialExecReachable.step_of_partialExecInv
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hstep : ∀ (addrs : CliElfAddrs) (elf : ElfImage) (cpu : Arm64.CpuProfile)
      (ps0 : Arm64PartialFastState) (s0 s1 : State) (mon : Bool) (tr : List Effect),
      ElfFullValidElf addrs elf fs →
      initPartialStateForElf fs pinputs = some ps0 →
      elf.loadState pinputs cpu = .ok s0 →
      PartialExecInv s0 storageAddr? (src ps0) mon s1 →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? (dst ps0) mon' sf) mon s1 tr) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf cpu ps0 s0 hv hinit hload hinv0 =>
    monStepReachesTrace_bind (hprev addrs elf cpu ps0 s0 hv hinit hload hinv0) fun mon s1 tr hinv1 =>
      hstep addrs elf cpu ps0 s0 s1 mon tr hv hinit hload hinv1

theorem ElfPartialExecReachable.step_of_elfMut_partialExecInv
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hstep : ∀ (ps0 : Arm64PartialFastState) (s0 s0Mut s1 : State) (mon : Bool) (tr : List Effect),
      initPartialStateForElf fs pinputs = some ps0 →
      elfMut.loadState pinputs = .ok s0Mut →
      s0Mut.mem = s0.mem →
      PartialExecInv s0 storageAddr? (src ps0) mon s1 →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? (dst ps0) mon' sf) mon s1 tr) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  intro addrs elf cpu ps0 s0 hv hinit hload hinv0
  obtain ⟨s0Mut, hloadMut, hmem_eq⟩ := loadMem_eq_of_elfFullValidElf (cpu2 := .baseline) hv hvMut hload
  exact monStepReachesTrace_bind (hprev addrs elf cpu ps0 s0 hv hinit hload hinv0) fun mon s1 tr hinv1 =>
    hstep ps0 s0 s0Mut s1 mon tr hinit hloadMut hmem_eq hinv1

theorem ElfPartialExecReachable.step_reachableGuarded
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hstep : ∀ ps0, initPartialStateForElf fs pinputs = some ps0 →
      PartialReachableGuarded (src ps0) (dst ps0)) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf cpu ps0 s0 hv hinit hload hinv0 =>
    monStepReachesTrace_bind (hprev addrs elf cpu ps0 s0 hv hinit hload hinv0) fun _ _ _ hinv1 =>
      partialExecInv_step_reachableGuarded hinv1 (hstep ps0 hinit)

theorem ElfPartialExecReachable.step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf cpu ps0 s0 hv hinit hload hinv0 =>
    partialExecInv_step_chunk hinit (hprev addrs elf cpu ps0 s0 hv hinit hload hinv0) hchunk

theorem ElfPartialExecReachable.step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf cpu ps0 s0 hv hinit hload hinv0 =>
    partialExecInv_step_exact hinit (hprev addrs elf cpu ps0 s0 hv hinit hload hinv0) hchunk

private theorem ElfPartialExecReachable.step_of_hookLHS
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage}
    {chk : Arm64PartialFastState → Bool}
    {app : Arm64PartialFastState → Option Arm64PartialFastState}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hstate : runElfHookLHS fs pinputs src chk app = runPartialChunkRHS fs pinputs dst)
    (hstep : ∀ (ps0 : Arm64PartialFastState) (s0 s0Mut s1 : State) (mon : Bool) (tr : List Effect),
      elfMut.loadState pinputs = .ok s0Mut →
      s0Mut.mem = s0.mem →
      PartialExecInv s0 storageAddr? (src ps0) mon s1 →
      chk (src ps0) = true →
      app (src ps0) = some (dst ps0) →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? (dst ps0) mon' sf) mon s1 tr) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  refine hprev.step_of_elfMut_partialExecInv hvMut fun ps0 s0 s0Mut s1 mon tr hinit hloadMut hmem_eq hinv1 => ?_
  unfold runElfHookLHS runPartialChunkRHS at hstate
  rw [hinit] at hstate; dsimp only at hstate
  cases hpre : chk (src ps0) with
  | false => rw [hpre] at hstate; nomatch hstate
  | true =>
    rw [hpre] at hstate; simp only [↓reduceIte] at hstate
    exact hstep ps0 s0 s0Mut s1 mon tr hloadMut hmem_eq hinv1 hpre hstate

/-! ## 2. Verified Stage-1, Stage-2a, & Stage-2b Hoare-Hook Step Combinators -/

theorem ElfPartialExecReachable.step_dh
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs pkBs outBs : List (BitVec 8)}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr x25519DiffieHellmanSym = entryPc)
    (hpl : Curve25519Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl))
    (hstate : runElfHookDhLHS fs pinputs src entryPc frozenRanges skBs pkBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_dh hinv1 hpre happly hspec hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_derivePk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs outBs : List (BitVec 8)}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr derivePublicKeyBytesSym = entryPc)
    (hpl : Curve25519Placement pl) (hplExtra : ProtocolPlacementExtra pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)))
    (hstate : runElfHookDerivePkLHS fs pinputs src entryPc frozenRanges skBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_derivePk hinv1 hpre happly hspec hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hplExtra

theorem ElfPartialExecReachable.step_verifySig
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc storageAddr libcAddr auxvPtr : BitVec 64}
    {pkBs msgBs sigBs : List (BitVec 8)} {hpk_len : pkBs.length = 32}
    {pairs : List (BitVec 64 × BitVec 64)}
    {retBool needStorageConc : Bool}
    (hprev : ElfPartialExecReachable fs pinputs (some storageAddr) src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr publicKeyVerifySigSym = entryPc)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hlibc_eq : pl.symAddr "__libc" = libcAddr)
    (hpl : VerifySigPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl))
    (hstate : runElfHookVerifySigLHS fs pinputs src entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs retBool needStorageConc =
      runPartialChunkRHS fs pinputs dst)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool) :
    ElfPartialExecReachable fs pinputs (some storageAddr) dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_verifySig hinv1 hpre (Option.some.inj happly) hpk_len hspec hentry
      hstorage_eq hlibc_eq (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_edwards_mul_compress
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc tableInnerVa : BitVec 64} {tmpOff outOff : Nat}
    {slice scalarBs outBs : List (BitVec 8)}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (htable : pl.symAddr ed25519BasepointTableInnerSym = tableInnerVa)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) entryPc tmpOff outOff slice = true)
    (hpl : EdwardsPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt entryPc slice)))
    (hstate : runElfHookEdwardsMulCompressLHS fs pinputs src entryPc tableInnerVa tmpOff outOff
      frozenRanges scalarBs outBs = runPartialChunkRHS fs pinputs dst)
    (hspec : encodeEd (edSmul (leBytesToNat scalarBs) edBasepoint) = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_edwardsMulCompress hinv1 hpre (Option.some.inj happly) hspec htable hseq
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_kyber1024_keygen
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs pkBs skBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberKeyGenSym = entryPc)
    (hpl : KyberKeyGenPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> KyberKeyGenLoadedCtx pl))
    (hstate : runElfHookKyber1024KeygenLHS fs pinputs src entryPc frozenRanges seedBs (skBs ++ pkBs) =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024KeyPair seedBs maxBlocks = some (pkBs, skBs)) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Keygen hinv1 hpre happly hfast rfl hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_kyber1024_encaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {pkBs coinsBs ctBs ssBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberEncapsSym = entryPc)
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hstate : runElfHookKyber1024EncapsLHS fs pinputs src entryPc frozenRanges pkBs coinsBs (ctBs ++ ssBs) =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024Encaps pkBs coinsBs maxBlocks = some (ctBs, ssBs)) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Encaps hinv1 hpre happly hfast rfl hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hkeccak

theorem ElfPartialExecReachable.step_kyber1024_decaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ctBs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberDecapsSym = entryPc)
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hstate : runElfHookKyber1024DecapsLHS fs pinputs src entryPc frozenRanges dkBs ctBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024Decaps dkBs ctBs maxBlocks = some outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Decaps hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hkeccak

theorem ElfPartialExecReachable.step_mlkem768_from_seed
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemFromSeedSym = entryPc)
    (hpl : FromSeedPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> FromSeedLoadedCtx pl))
    (hstate : runElfHookMlkem768FromSeedLHS fs pinputs src entryPc frozenRanges seedBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768FromSeed seedBs maxBlocks = some outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768FromSeed hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_mlkem768_encaps1
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {hdrBs randBs : List (BitVec 8)}
    {expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemEncaps1Sym = entryPc)
    (hpl : Encaps1Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Encaps1LoadedCtx pl))
    (hstate : runElfHookMlkem768Encaps1LHS fs pinputs src entryPc frozenRanges hdrBs randBs expectedRes =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768Encaps1 hdrBs randBs maxBlocks = some expectedRes) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768Encaps1 hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_mlkem768_decaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ct1Bs ct2Bs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemDecapsSym = entryPc)
    (hpl : Decaps768Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Decaps768LoadedCtx pl))
    (hstate : runElfHookMlkem768DecapsLHS fs pinputs src entryPc frozenRanges dkBs ct1Bs ct2Bs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768Decaps dkBs ct1Bs ct2Bs maxBlocks = some outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768Decaps hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

/-! ## 3. Turnkey `cliRunElf` Adequacy Bridges (Chunk & Exact × Exited0 / Exited / Aborted) -/

theorem cliRunElf_of_partialExecInv_terminated
    {elf : ElfImage} {addrs : CliElfAddrs} {realInp : Inputs}
    {storageAddr? : Option (BitVec 64)} {psFinal : Arm64PartialFastState} {o : Outcome}
    (hruns : ∀ (cpu : Arm64.CpuProfile), cpu.Valid →
      cpu.AuxvConsistent (cliProcessInputs realInp).init.auxv →
      ∃ s0 : State, elf.loadState (cliProcessInputs realInp) cpu = .ok s0 ∧
        MonStepReachesTrace Program.pureMem (fun mon sf _ =>
          PartialExecInv s0 storageAddr? psFinal mon sf) false s0 [])
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → OutcomeMatchesProcess o out) :
    cliRunElf elf addrs realInp = some o :=
  cliRunElf_of_monStepReachesTrace_terminated
    (fun cpu hvalid hauxv =>
      let ⟨s0, hload, hreach⟩ := hruns cpu hvalid hauxv
      ⟨s0, hload, monStepReachesTrace_mono (fun _ _ _ hinv => hinv.1) hreach⟩)
    hterm hpost

private theorem cliRunElf_of_partialFinal_aux
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {storageAddr? : Option (BitVec 64)} {src : MkPartialCkpt} {o : Outcome}
    {stepFn : Arm64PartialFastState → Option Arm64PartialFastState}
    {chkFn : Arm64PartialFastState → Bool}
    (hv : ElfFullValidElf addrs elf fs)
    (hreach : ElfPartialExecReachable fs (cliProcessInputs realInp) storageAddr? src)
    (hstep_sound : ∀ {s0 s1 ps1 psf mon tr}, PartialExecInv s0 storageAddr? ps1 mon s1 →
      stepFn ps1 = some psf →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? psf mon' sf) mon s1 tr)
    (hchk_sound : ∀ {psf}, chkFn psf = true →
      isTerminatedStatus psf.fs.status = true ∧
      (∀ out, FastOutcomeAgrees psf out → OutcomeMatchesProcess o out))
    (hok : (match initPartialStateForElf fs (cliProcessInputs realInp) with
      | none => false
      | some ps0 => match stepFn (src ps0) with | none => false | some psf => chkFn psf) = true) :
    cliRunElf elf addrs realInp = some o := by
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : stepFn (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok; dsimp only at hok
      obtain ⟨hterm, hpost⟩ := hchk_sound hok
      refine cliRunElf_of_partialExecInv_terminated (storageAddr? := storageAddr?) ?_ hterm hpost
      intro cpu _ hauxv
      obtain ⟨s0, hload, hinv0⟩ := partialExecInv_init (storageAddr? := storageAddr?) hv hinit hauxv
      have hfinal := monStepReachesTrace_bind (hreach addrs elf cpu ps0 s0 hv hinit hload hinv0) fun _ _ _ hinv =>
        hstep_sound hinv hrun
      exact ⟨s0, hload, hfinal⟩

theorem cliRunElf_of_partialFinalChunk_exited
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExited fs fastInp k src code fastStdout outFiles = true)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp = some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hinp hstd hcode
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastChunk
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem cliRunElf_of_partialFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalChunk_exited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalChunk_aborted
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalAborted fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastChunk
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem cliRunElf_of_partialFinalExact_exited
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExactExited fs fastInp n src code fastStdout outFiles = true)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp = some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hinp hstd hcode
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastExact
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem cliRunElf_of_partialFinalExact
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExactExited0 fs fastInp n src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalExact_exited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalExact_aborted
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExactAborted fs fastInp n src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastExact
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

/-! ## 4. Branching `ElfPartialExecEndsWith` Trees (Interleaved Hooks + Explicit `cbz` Forks) -/

/-- Backward-inductive demonic termination tree rooted at checkpoint `src` under `PartialExecInv`,
supporting interleaved chunks, exact steps, Stage-1 / Stage-2a / Stage-2b Hoare hooks, and
explicit binary `cbz`/`cbnz` branch forks. -/
@[expose] def ElfPartialExecEndsWith
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (storageAddr? : Option (BitVec 64)) (o : Outcome) (src : MkPartialCkpt) : Prop :=
  ∃ ps0 : Arm64PartialFastState,
    initPartialStateForElf fs pinputs = some ps0 ∧
    ∀ (addrs : CliElfAddrs) (elf : ElfImage) (cpu : Arm64.CpuProfile)
      (s0 s1 : State) (mon : Bool) (tr : List Effect),
      ElfFullValidElf addrs elf fs →
      elf.loadState pinputs cpu = .ok s0 →
      PartialExecInv s0 storageAddr? (src ps0) mon s1 →
      MonStepReachesTrace Program.pureMem (fun _ sf _ => CliTerminatesWith o sf) mon s1 tr

private theorem elfPartialExecEndsWith_of_final
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src : MkPartialCkpt} {o : Outcome}
    {stepFn : Arm64PartialFastState → Option Arm64PartialFastState}
    {chkFn : Arm64PartialFastState → Bool}
    (hstep_sound : ∀ {s0 s1 ps1 psf mon tr}, PartialExecInv s0 storageAddr? ps1 mon s1 →
      stepFn ps1 = some psf →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? psf mon' sf) mon s1 tr)
    (hchk_sound : ∀ {psf}, chkFn psf = true →
      isTerminatedStatus psf.fs.status = true ∧
      (∀ out, FastOutcomeAgrees psf out → OutcomeMatchesProcess o out))
    (hok : (match initPartialStateForElf fs pinputs with
      | none => false
      | some ps0 => match stepFn (src ps0) with | none => false | some psf => chkFn psf) = true) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src := by
  cases hinit : initPartialStateForElf fs pinputs with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : stepFn (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok; dsimp only at hok
      obtain ⟨hterm, hpost⟩ := hchk_sound hok
      refine ⟨ps0, hinit, fun _ _ _ _ s1 _ _ _ _ hinv1 => ?_⟩
      refine monStepReachesTrace_bind (hstep_sound hinv1 hrun) fun _ sf _ hinvf => ?_
      obtain ⟨ρ', hag'⟩ := hinvf.1
      obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
      exact .here ⟨out, hto, hpost out hoag⟩

theorem ElfPartialExecEndsWith.finalChunk_exited
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExited fs pinputs k src code outStdout outFiles = true) :
    ElfPartialExecEndsWith fs pinputs storageAddr?
      (.exited (code.toNat % 256) outStdout (filesOf outFiles)) src :=
  elfPartialExecEndsWith_of_final partialExecInv_step_fastChunk
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialExecEndsWith.finalChunk_exited0
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExited0 fs pinputs k src outStdout outFiles = true) :
    ElfPartialExecEndsWith fs pinputs storageAddr?
      (.exited 0 outStdout (filesOf outFiles)) src :=
  ElfPartialExecEndsWith.finalChunk_exited hok

theorem ElfPartialExecEndsWith.finalChunk_aborted
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    (hok : checkPartialFinalAborted fs pinputs k src = true) :
    ElfPartialExecEndsWith fs pinputs storageAddr? .aborted src :=
  elfPartialExecEndsWith_of_final partialExecInv_step_fastChunk
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialExecEndsWith.finalExact_exited
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExactExited fs pinputs n src code outStdout outFiles = true) :
    ElfPartialExecEndsWith fs pinputs storageAddr?
      (.exited (code.toNat % 256) outStdout (filesOf outFiles)) src :=
  elfPartialExecEndsWith_of_final partialExecInv_step_fastExact
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialExecEndsWith.finalExact_exited0
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExactExited0 fs pinputs n src outStdout outFiles = true) :
    ElfPartialExecEndsWith fs pinputs storageAddr?
      (.exited 0 outStdout (filesOf outFiles)) src :=
  ElfPartialExecEndsWith.finalExact_exited hok

theorem ElfPartialExecEndsWith.finalExact_aborted
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    (hok : checkPartialFinalExactAborted fs pinputs n src = true) :
    ElfPartialExecEndsWith fs pinputs storageAddr? .aborted src :=
  elfPartialExecEndsWith_of_final partialExecInv_step_fastExact
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialExecEndsWith.step_of_partialExecInv
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    (hstep : ∀ (addrs : CliElfAddrs) (elf : ElfImage) (cpu : Arm64.CpuProfile)
      (ps0 : Arm64PartialFastState) (s0 s1 : State) (mon : Bool) (tr : List Effect),
      ElfFullValidElf addrs elf fs →
      initPartialStateForElf fs pinputs = some ps0 →
      elf.loadState pinputs cpu = .ok s0 →
      PartialExecInv s0 storageAddr? (src ps0) mon s1 →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? (dst ps0) mon' sf) mon s1 tr)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  refine ⟨ps0, hinit, fun addrs elf cpu s0 s1 mon tr hv hload hinv1 => ?_⟩
  exact monStepReachesTrace_bind (hstep addrs elf cpu ps0 s0 s1 mon tr hv hinit hload hinv1)
    fun mon2 s2 tr2 hinv2 => hcont addrs elf cpu s0 s2 mon2 tr2 hv hload hinv2

theorem ElfPartialExecEndsWith.step_of_elfMut_partialExecInv
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hstep : ∀ (ps0 : Arm64PartialFastState) (s0 s0Mut s1 : State) (mon : Bool) (tr : List Effect),
      initPartialStateForElf fs pinputs = some ps0 →
      elfMut.loadState pinputs = .ok s0Mut →
      s0Mut.mem = s0.mem →
      PartialExecInv s0 storageAddr? (src ps0) mon s1 →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? (dst ps0) mon' sf) mon s1 tr)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_partialExecInv
    (fun _ _ _ ps0 s0 s1 mon tr hv hinit hload hinv1 =>
      let ⟨s0Mut, hloadMut, hmem_eq⟩ := loadMem_eq_of_elfFullValidElf (cpu2 := .baseline) hv hvMut hload
      hstep ps0 s0 s0Mut s1 mon tr hinit hloadMut hmem_eq hinv1)
    hrest

theorem ElfPartialExecEndsWith.step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {k : Nat} {src dst : MkPartialCkpt}
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_partialExecInv
    (fun _ _ _ _ _ _ _ _ _ hinit _ hinv1 => by
      unfold runPartialChunkLHS runPartialChunkRHS at hchunk
      rw [hinit] at hchunk
      exact partialExecInv_step_fastChunk hinv1 hchunk)
    hrest

theorem ElfPartialExecEndsWith.step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {n : Nat} {src dst : MkPartialCkpt}
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_partialExecInv
    (fun _ _ _ _ _ _ _ _ _ hinit _ hinv1 => by
      unfold runPartialExactLHS runPartialChunkRHS at hchunk
      rw [hinit] at hchunk
      exact partialExecInv_step_fastExact hinv1 hchunk)
    hrest

theorem ElfPartialExecEndsWith.fork
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst0 dst1 : MkPartialCkpt}
    (hfork : runPartialForkLHS fs pinputs src = runPartialForkRHS fs pinputs dst0 dst1)
    (h0 : ElfPartialExecEndsWith fs pinputs storageAddr? o dst0)
    (h1 : ElfPartialExecEndsWith fs pinputs storageAddr? o dst1) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src := by
  obtain ⟨ps0, hinit0, hcont0⟩ := h0
  obtain ⟨ps0', hinit1, hcont1⟩ := h1
  rw [hinit0] at hinit1
  injection hinit1 with hps
  subst hps
  unfold runPartialForkLHS runPartialForkRHS at hfork
  rw [hinit0] at hfork
  obtain ⟨hgs0, hgs1⟩ := tryForkCbzPartial_guardedStatic hfork
  refine ⟨ps0, hinit0, fun addrs elf cpu s0 s1 mon tr hv hload hinv1 => ?_⟩
  obtain ⟨⟨ρ, hag⟩, hgm, hkf, hst, hle⟩ := hinv1
  refine tryForkCbzPartial_guarded_mon_sound hag hle hfork ?_ ?_
  · intro s' tr' hag0 hle0 _ hkf' hg0
    obtain ⟨hgm0, hgp0⟩ := hg0 hgm
    exact hcont0 addrs elf cpu s0 s' mon tr' hv hload
      ⟨⟨ρ, hag0⟩, hgm0, keepsFrozen_trans hkf hkf',
        partialExecInv_storage_of_guardedPreserved ⟨⟨ρ, hag⟩, hgm, hkf, hst, hle⟩ hgs0 hgp0, hle0⟩
  · intro s' tr' hag1 hle1 _ hkf' hg1
    obtain ⟨hgm1, hgp1⟩ := hg1 hgm
    exact hcont1 addrs elf cpu s0 s' mon tr' hv hload
      ⟨⟨ρ, hag1⟩, hgm1, keepsFrozen_trans hkf hkf',
        partialExecInv_storage_of_guardedPreserved ⟨⟨ρ, hag⟩, hgm, hkf, hst, hle⟩ hgs1 hgp1, hle1⟩

private theorem ElfPartialExecEndsWith.step_of_hookLHS
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage}
    {chk : Arm64PartialFastState → Bool}
    {app : Arm64PartialFastState → Option Arm64PartialFastState}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hstate : runElfHookLHS fs pinputs src chk app = runPartialChunkRHS fs pinputs dst)
    (hstep : ∀ (ps0 : Arm64PartialFastState) (s0 s0Mut s1 : State) (mon : Bool) (tr : List Effect),
      elfMut.loadState pinputs = .ok s0Mut →
      s0Mut.mem = s0.mem →
      PartialExecInv s0 storageAddr? (src ps0) mon s1 →
      chk (src ps0) = true →
      app (src ps0) = some (dst ps0) →
      MonStepReachesTrace Program.pureMem (fun mon' sf _ =>
        PartialExecInv s0 storageAddr? (dst ps0) mon' sf) mon s1 tr)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src := by
  refine step_of_elfMut_partialExecInv hvMut (fun ps0 s0 s0Mut s1 mon tr hinit hloadMut hmem_eq hinv1 => ?_) hrest
  unfold runElfHookLHS runPartialChunkRHS at hstate
  rw [hinit] at hstate; dsimp only at hstate
  cases hpre : chk (src ps0) with
  | false => rw [hpre] at hstate; nomatch hstate
  | true =>
    rw [hpre] at hstate; simp only [↓reduceIte] at hstate
    exact hstep ps0 s0 s0Mut s1 mon tr hloadMut hmem_eq hinv1 hpre hstate

theorem ElfPartialExecEndsWith.step_dh
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs pkBs outBs : List (BitVec 8)}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr x25519DiffieHellmanSym = entryPc)
    (hpl : Curve25519Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl))
    (hstate : runElfHookDhLHS fs pinputs src entryPc frozenRanges skBs pkBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = outBs)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_dh hinv1 hpre happly hspec hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl) hrest

theorem ElfPartialExecEndsWith.step_derivePk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs outBs : List (BitVec 8)}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr derivePublicKeyBytesSym = entryPc)
    (hpl : Curve25519Placement pl) (hplExtra : ProtocolPlacementExtra pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)))
    (hstate : runElfHookDerivePkLHS fs pinputs src entryPc frozenRanges skBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = outBs)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_derivePk hinv1 hpre happly hspec hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hplExtra) hrest

theorem ElfPartialExecEndsWith.step_verifySig
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc storageAddr libcAddr auxvPtr : BitVec 64}
    {pkBs msgBs sigBs : List (BitVec 8)} {hpk_len : pkBs.length = 32}
    {pairs : List (BitVec 64 × BitVec 64)}
    {retBool needStorageConc : Bool}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr publicKeyVerifySigSym = entryPc)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hlibc_eq : pl.symAddr "__libc" = libcAddr)
    (hpl : VerifySigPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl))
    (hstate : runElfHookVerifySigLHS fs pinputs src entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs retBool needStorageConc =
      runPartialChunkRHS fs pinputs dst)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool)
    (hrest : ElfPartialExecEndsWith fs pinputs (some storageAddr) o dst) :
    ElfPartialExecEndsWith fs pinputs (some storageAddr) o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_verifySig hinv1 hpre (Option.some.inj happly) hpk_len hspec hentry
      hstorage_eq hlibc_eq (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl) hrest

theorem ElfPartialExecEndsWith.step_edwards_mul_compress
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc tableInnerVa : BitVec 64} {tmpOff outOff : Nat}
    {slice scalarBs outBs : List (BitVec 8)}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (htable : pl.symAddr ed25519BasepointTableInnerSym = tableInnerVa)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) entryPc tmpOff outOff slice = true)
    (hpl : EdwardsPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt entryPc slice)))
    (hstate : runElfHookEdwardsMulCompressLHS fs pinputs src entryPc tableInnerVa tmpOff outOff
      frozenRanges scalarBs outBs = runPartialChunkRHS fs pinputs dst)
    (hspec : encodeEd (edSmul (leBytesToNat scalarBs) edBasepoint) = outBs)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_edwardsMulCompress hinv1 hpre (Option.some.inj happly) hspec htable hseq
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl) hrest

theorem ElfPartialExecEndsWith.step_kyber1024_keygen
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs pkBs skBs : List (BitVec 8)} {maxBlocks : Nat}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberKeyGenSym = entryPc)
    (hpl : KyberKeyGenPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> KyberKeyGenLoadedCtx pl))
    (hstate : runElfHookKyber1024KeygenLHS fs pinputs src entryPc frozenRanges seedBs (skBs ++ pkBs) =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024KeyPair seedBs maxBlocks = some (pkBs, skBs))
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Keygen hinv1 hpre happly hfast rfl hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl) hrest

theorem ElfPartialExecEndsWith.step_kyber1024_encaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {pkBs coinsBs ctBs ssBs : List (BitVec 8)} {maxBlocks : Nat}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberEncapsSym = entryPc)
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hstate : runElfHookKyber1024EncapsLHS fs pinputs src entryPc frozenRanges pkBs coinsBs (ctBs ++ ssBs) =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024Encaps pkBs coinsBs maxBlocks = some (ctBs, ssBs))
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Encaps hinv1 hpre happly hfast rfl hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hkeccak) hrest

theorem ElfPartialExecEndsWith.step_kyber1024_decaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ctBs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberDecapsSym = entryPc)
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hstate : runElfHookKyber1024DecapsLHS fs pinputs src entryPc frozenRanges dkBs ctBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024Decaps dkBs ctBs maxBlocks = some outBs)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Decaps hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hkeccak) hrest

theorem ElfPartialExecEndsWith.step_mlkem768_from_seed
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemFromSeedSym = entryPc)
    (hpl : FromSeedPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> FromSeedLoadedCtx pl))
    (hstate : runElfHookMlkem768FromSeedLHS fs pinputs src entryPc frozenRanges seedBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768FromSeed seedBs maxBlocks = some outBs)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768FromSeed hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl) hrest

theorem ElfPartialExecEndsWith.step_mlkem768_encaps1
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {hdrBs randBs : List (BitVec 8)}
    {expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    {maxBlocks : Nat}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemEncaps1Sym = entryPc)
    (hpl : Encaps1Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Encaps1LoadedCtx pl))
    (hstate : runElfHookMlkem768Encaps1LHS fs pinputs src entryPc frozenRanges hdrBs randBs expectedRes =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768Encaps1 hdrBs randBs maxBlocks = some expectedRes)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768Encaps1 hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl) hrest

theorem ElfPartialExecEndsWith.step_mlkem768_decaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {o : Outcome} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ct1Bs ct2Bs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemDecapsSym = entryPc)
    (hpl : Decaps768Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Decaps768LoadedCtx pl))
    (hstate : runElfHookMlkem768DecapsLHS fs pinputs src entryPc frozenRanges dkBs ct1Bs ct2Bs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768Decaps dkBs ct1Bs ct2Bs maxBlocks = some outBs)
    (hrest : ElfPartialExecEndsWith fs pinputs storageAddr? o dst) :
    ElfPartialExecEndsWith fs pinputs storageAddr? o src :=
  step_of_hookLHS hvMut hstate (fun _ _ _ s1 _ _ hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768Decaps hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl) hrest

theorem cliRunElf_of_partialExecReachable_endsWith
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {mid : MkPartialCkpt} {o : Outcome}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? mid)
    (hends : ElfPartialExecEndsWith fs fastInp storageAddr? o mid) :
    cliRunElf elf addrs realInp = some o := by
  subst hinp
  obtain ⟨ps0, hinit, hcont⟩ := hends
  refine cliRunElf_of_monStepReachesTrace_cliTerminatesWith fun cpu _ hauxv => ?_
  obtain ⟨s0, hload, hinv0⟩ := partialExecInv_init (storageAddr? := storageAddr?) hv hinit hauxv
  have hmid := hreach addrs elf cpu ps0 s0 hv hinit hload hinv0
  have hterm := monStepReachesTrace_bind hmid fun mon1 s1 tr1 hinv1 =>
    hcont addrs elf cpu s0 s1 mon1 tr1 hv hload hinv1
  exact ⟨s0, hload, hterm⟩

theorem cliRunElf_of_partialExecEndsWith_exited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {code : BitVec 64} {exitCode : Nat}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hends : ElfPartialExecEndsWith fs fastInp storageAddr?
      (.exited (code.toNat % 256) fastStdout (filesOf outFiles)) partialCkptInit)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp =
      some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hstd hcode
  exact cliRunElf_of_partialExecReachable_endsWith hv hinp
    (ElfPartialExecReachable.init storageAddr?) hends

theorem cliRunElf_of_partialExecEndsWith
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hends : ElfPartialExecEndsWith fs fastInp storageAddr?
      (.exited 0 fastStdout (filesOf outFiles)) partialCkptInit) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) := by
  subst hstd
  exact cliRunElf_of_partialExecReachable_endsWith hv hinp
    (ElfPartialExecReachable.init storageAddr?) hends

theorem cliRunElf_of_partialExecEndsWith_aborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hends : ElfPartialExecEndsWith fs fastInp storageAddr? .aborted partialCkptInit) :
    cliRunElf elf addrs realInp = some .aborted :=
  cliRunElf_of_partialExecReachable_endsWith hv hinp
    (ElfPartialExecReachable.init storageAddr?) hends

end Symbolic.BugInjection.Proofs.CliExec.Stage1CallBridge

end
