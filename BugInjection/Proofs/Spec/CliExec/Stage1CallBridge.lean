/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Logic.Core
public import ProofLib.Object.StaticTypes
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialFastState -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialCkptCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSound -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.HoareHookBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1HookRules -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1CarveSupport -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1PartialBridge -- proof-setup: allow-public-import

/-!
# Call-Level Stage-1 Partial + Hoare-Hook Execution Combinators (`Stage1CallBridge`)

Cycle-free top-level bridge imported by generated `Call<k>.lean` aggregators, combining:
- `PartialEvalSound` (`partialExecInv_init_of_elfFullValidPlaced`, `partialExecInv_step_chunk`,
  `partialExecInv_step_exact`, `cliRun_of_partialExecInv_final*`), and
- `Stage1PartialBridge` (`partialExecInv_step_dh`, `partialExecInv_step_derivePk`,
  `partialExecInv_step_verifySig`, `loadMem_eq_of_elfFullValidPlaced`)

into a single composable `ElfPartialExecReachable` chain and turnkey `cliRunElf_of_partialFinal*`
adequacy theorems with the exact same polymorphic `{elf : ElfImage}` signature as
`ElfRunDirectSound`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1CallBridge

open Arm64 Arm64.Mem Arm64.Process
open AtomSep (Entails SepProp memPool)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.SignalSession (
  CliElfAddrs Inputs cliProcessInputs cliRun cliRunElf filesOf
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519DiffieHellmanSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519LoadedCtx Curve25519Placement)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx ProtocolPlacementExtra derivePublicKeyBytesSym
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (publicKeyVerifySigPure publicKeyVerifySigSym)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced prebuiltOfFullPlaced
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced (ElfFullValidPlaced)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (PartialFastState)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState (
  initPartialStateFromBasePlacedProcess
)
open Symbolic.BugInjection.Proofs.CliExec.PartialCkptCore (
  MkPartialCkpt partialCkptInit
  runElfChunkPartialLHS runElfExactPartialLHS runElfChunkPartialRHS
  checkElfFinalChunkPartialExited0 checkElfFinalChunkPartialExited checkElfFinalChunkPartialAborted
  checkElfFinalExactPartialExited0 checkElfFinalExactPartialExited checkElfFinalExactPartialAborted
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundCore (
  PartialProgSound stepReaches_bind
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSound (
  partialExecInv_init_of_elfFullValidPlaced
  partialExecInv_step_chunk
  partialExecInv_step_exact
  cliRun_of_partialExecInv_finalChunk_exited
  cliRun_of_partialExecInv_finalChunk_exited0
  cliRun_of_partialExecInv_finalChunk_aborted
  cliRun_of_partialExecInv_finalExact_exited
  cliRun_of_partialExecInv_finalExact_exited0
  cliRun_of_partialExecInv_finalExact_aborted
)
open Symbolic.BugInjection.Proofs.CliExec.HoareHookBridge (NoSvcInMem maskMem)
open Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules (
  VerifySigLoadedCtx VerifySigPlacement sha512HwStorageAddr
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1CarveSupport (FrozenRange inFrozenRanges)
open Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge (
  PartialExecInv loadMem_eq_of_elfFullValidPlaced
  partialExecInv_step_dh partialExecInv_step_derivePk partialExecInv_step_verifySig
  runElfHookDhLHS runElfHookDerivePkLHS runElfHookVerifySigLHS
)

/-- Polymorphic-ELF partial execution reachability from `partialCkptInit` to `dst`, threading
`PartialExecInv` across interleaved `pow2` chunks, `exact` chunks, and verified Stage-1 Hoare
hooks (`dh`, `derive_pk`, `verify_sig`). -/
def ElfPartialExecReachable
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (storageAddr? : Option (BitVec 64)) (dst : MkPartialCkpt) : Prop :=
  ∀ (elf : ElfImage) (ps0 : PartialFastState) (s0 : State),
    ElfFullValidPlaced elf fs →
    initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs = some ps0 →
    elf.loadState pinputs = .ok s0 →
    PartialExecInv s0 storageAddr? ps0 s0 →
    PartialProgSound (prebuiltOfFullPlaced fs).prog s0.mem →
    StepReaches Program.pureMem
      (PartialExecInv s0 storageAddr? (dst (prebuiltOfFullPlaced fs) ps0)) s0

/-- Base case: `partialCkptInit` is reachable in 0 steps. -/
theorem ElfPartialExecReachable.init
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    (storageAddr? : Option (BitVec 64) := none) :
    ElfPartialExecReachable fs pinputs storageAddr? partialCkptInit := by
  intro _ _ _ _ _ _ hinv0 _
  exact .here hinv0

/-- Advance across a `2 ^ k`-step partial chunk (`C*.lean`). -/
theorem ElfPartialExecReachable.step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hchunk : runElfChunkPartialLHS fs pinputs k src = runElfChunkPartialRHS fs pinputs dst) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  intro elf ps0 s0 hv hinit hload hinv0 hfp
  exact partialExecInv_step_chunk hfp hinit (hprev elf ps0 s0 hv hinit hload hinv0 hfp) hchunk

/-- Advance across an arbitrary `n`-step partial chunk (`C*.lean`). -/
theorem ElfPartialExecReachable.step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hchunk : runElfExactPartialLHS fs pinputs n src = runElfChunkPartialRHS fs pinputs dst) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  intro elf ps0 s0 hv hinit hload hinv0 hfp
  exact partialExecInv_step_exact hfp hinit (hprev elf ps0 s0 hv hinit hload hinv0 hfp) hchunk

private theorem initFastState_of_initPartialState
    {elf : ElfImage} {pb : PlacedExecCore.PrebuiltElfPlaced} {pinputs : ProcessInputs}
    {ps0 : PartialFastState}
    (hinit : initPartialStateFromBasePlacedProcess elf pb pinputs = some ps0) :
    ∃ fs0 : FastState.FastState,
      PlacedExecCore.initFastStateFromBasePlacedProcess elf pb pinputs = some fs0 := by
  unfold initPartialStateFromBasePlacedProcess at hinit
  cases hf : PlacedExecCore.initFastStateFromBasePlacedProcess elf pb pinputs with
  | none => rw [hf] at hinit; nomatch hinit
  | some fs0 => exact ⟨fs0, rfl⟩

/-- Advance across a verified Stage-1 `StaticSecret::diffie_hellman` Hoare hook (`H*.lean`). -/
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
      ElfImage.parse rawBytes = .ok img →
      img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges frozenRanges a = true)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl))
    (hstate : runElfHookDhLHS fs pinputs src entryPc frozenRanges skBs pkBs outBs =
      runElfChunkPartialRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  intro elf ps0 s0 hv hinit hload hinv0 hfp
  unfold runElfHookDhLHS runElfChunkPartialRHS at hstate
  dsimp only at hstate
  rw [hinit] at hstate
  dsimp only at hstate
  cases hpre : Stage1PartialBridge.checkHookPre_dh (src (prebuiltOfFullPlaced fs) ps0)
      entryPc frozenRanges skBs pkBs outBs with
  | false => rw [hpre] at hstate; nomatch hstate
  | true =>
    rw [hpre] at hstate
    simp only [↓reduceIte] at hstate
    obtain ⟨fs0, hinit_fs⟩ := initFastState_of_initPartialState hinit
    obtain ⟨s0Mut, hloadMut, hmem_eq⟩ := loadMem_eq_of_elfFullValidPlaced hv hvMut hinit_fs hload
    exact stepReaches_bind (hprev elf ps0 s0 hv hinit hload hinv0 hfp) fun s1 hinv1 =>
      partialExecInv_step_dh hinv1 hpre hstate hspec hentry
        (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

/-- Advance across a verified Stage-1 `PrivateKey::derive_public_key_bytes` Hoare hook (`H*.lean`). -/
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
    (hpl : Curve25519Placement pl)
    (hplExtra : ProtocolPlacementExtra pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img →
      img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges frozenRanges a = true)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)))
    (hstate : runElfHookDerivePkLHS fs pinputs src entryPc frozenRanges skBs outBs =
      runElfChunkPartialRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  intro elf ps0 s0 hv hinit hload hinv0 hfp
  unfold runElfHookDerivePkLHS runElfChunkPartialRHS at hstate
  dsimp only at hstate
  rw [hinit] at hstate
  dsimp only at hstate
  cases hpre : Stage1PartialBridge.checkHookPre_derivePk (src (prebuiltOfFullPlaced fs) ps0)
      entryPc frozenRanges skBs outBs with
  | false => rw [hpre] at hstate; nomatch hstate
  | true =>
    rw [hpre] at hstate
    simp only [↓reduceIte] at hstate
    obtain ⟨fs0, hinit_fs⟩ := initFastState_of_initPartialState hinit
    obtain ⟨s0Mut, hloadMut, hmem_eq⟩ := loadMem_eq_of_elfFullValidPlaced hv hvMut hinit_fs hload
    exact stepReaches_bind (hprev elf ps0 s0 hv hinit hload hinv0 hfp) fun s1 hinv1 =>
      partialExecInv_step_derivePk hinv1 hpre hstate hspec hentry
        (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hplExtra

/-- Advance across a verified Stage-1 `PublicKey::verify_signature` Hoare hook (`H*.lean`). -/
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
      ElfImage.parse rawBytes = .ok img →
      img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges frozenRanges a = true)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl))
    (hstate : runElfHookVerifySigLHS fs pinputs src entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs retBool needStorageConc =
      runElfChunkPartialRHS fs pinputs dst)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool) :
    ElfPartialExecReachable fs pinputs (some storageAddr) dst := by
  intro elf ps0 s0 hv hinit hload hinv0 hfp
  unfold runElfHookVerifySigLHS runElfChunkPartialRHS at hstate
  dsimp only at hstate
  rw [hinit] at hstate
  dsimp only at hstate
  cases hpre : Stage1PartialBridge.checkHookPre_verifySig (src (prebuiltOfFullPlaced fs) ps0)
      entryPc storageAddr libcAddr auxvPtr frozenRanges pkBs msgBs sigBs pairs needStorageConc with
  | false => rw [hpre] at hstate; nomatch hstate
  | true =>
    rw [hpre] at hstate
    simp only [↓reduceIte] at hstate
    have happly : Stage1PartialBridge.applyVerifySigHook (src (prebuiltOfFullPlaced fs) ps0)
        storageAddr retBool = dst (prebuiltOfFullPlaced fs) ps0 :=
      Option.some.inj hstate
    obtain ⟨fs0, hinit_fs⟩ := initFastState_of_initPartialState hinit
    obtain ⟨s0Mut, hloadMut, hmem_eq⟩ := loadMem_eq_of_elfFullValidPlaced hv hvMut hinit_fs hload
    exact stepReaches_bind (hprev elf ps0 s0 hv hinit hload hinv0 hfp) fun s1 hinv1 =>
      partialExecInv_step_verifySig hinv1 hpre happly hpk_len hspec hentry hstorage_eq hlibc_eq
        (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

/-! ## Turnkey `cliRunElf` Adequacy Bridges (Chunk & Exact × Exited0 / Exited / Aborted) -/

theorem cliRunElf_of_partialFinalChunk_exited
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkElfFinalChunkPartialExited fs fastInp k src code fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  have hok' := hok
  unfold checkElfFinalChunkPartialExited at hok'; dsimp only at hok'
  cases hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp with
  | none => rw [hinit] at hok'; nomatch hok'
  | some ps0 =>
    obtain ⟨s0, hload, hinv0, hfp⟩ :=
      partialExecInv_init_of_elfFullValidPlaced (storageAddr? := storageAddr?) hv hinit
    have hprev := hreach elf ps0 s0 hv hinit hload hinv0 hfp
    have hload' : elf.loadState (cliProcessInputs realInp) = .ok s0 := by rw [hinp]; exact hload
    exact cliRun_of_partialExecInv_finalChunk_exited hload' hinp hstd hfp hinit hprev hok

theorem cliRunElf_of_partialFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkElfFinalChunkPartialExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalChunk_exited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalChunk_aborted
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkElfFinalChunkPartialAborted fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  have hok' := hok
  unfold checkElfFinalChunkPartialAborted at hok'; dsimp only at hok'
  cases hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp with
  | none => rw [hinit] at hok'; nomatch hok'
  | some ps0 =>
    obtain ⟨s0, hload, hinv0, hfp⟩ :=
      partialExecInv_init_of_elfFullValidPlaced (storageAddr? := storageAddr?) hv hinit
    have hprev := hreach elf ps0 s0 hv hinit hload hinv0 hfp
    have hload' : elf.loadState (cliProcessInputs realInp) = .ok s0 := by rw [hinp]; exact hload
    exact cliRun_of_partialExecInv_finalChunk_aborted hload' hinp hfp hinit hprev hok

theorem cliRunElf_of_partialFinalExact_exited
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkElfFinalExactPartialExited fs fastInp n src code fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  have hok' := hok
  unfold checkElfFinalExactPartialExited at hok'; dsimp only at hok'
  cases hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp with
  | none => rw [hinit] at hok'; nomatch hok'
  | some ps0 =>
    obtain ⟨s0, hload, hinv0, hfp⟩ :=
      partialExecInv_init_of_elfFullValidPlaced (storageAddr? := storageAddr?) hv hinit
    have hprev := hreach elf ps0 s0 hv hinit hload hinv0 hfp
    have hload' : elf.loadState (cliProcessInputs realInp) = .ok s0 := by rw [hinp]; exact hload
    exact cliRun_of_partialExecInv_finalExact_exited hload' hinp hstd hfp hinit hprev hok

theorem cliRunElf_of_partialFinalExact
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkElfFinalExactPartialExited0 fs fastInp n src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalExact_exited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalExact_aborted
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkElfFinalExactPartialAborted fs fastInp n src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  have hok' := hok
  unfold checkElfFinalExactPartialAborted at hok'; dsimp only at hok'
  cases hinit : initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) fastInp with
  | none => rw [hinit] at hok'; nomatch hok'
  | some ps0 =>
    obtain ⟨s0, hload, hinv0, hfp⟩ :=
      partialExecInv_init_of_elfFullValidPlaced (storageAddr? := storageAddr?) hv hinit
    have hprev := hreach elf ps0 s0 hv hinit hload hinv0 hfp
    have hload' : elf.loadState (cliProcessInputs realInp) = .ok s0 := by rw [hinp]; exact hload
    exact cliRun_of_partialExecInv_finalExact_aborted hload' hinp hfp hinit hprev hok

end Symbolic.BugInjection.Proofs.CliExec.Stage1CallBridge

end
