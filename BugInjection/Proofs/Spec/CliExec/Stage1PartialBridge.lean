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
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.RadixMem -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatched -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.InitPlacedSound -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialFastState -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialCkptCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundMem -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundVm -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.HoareHookBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1HookRules -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1CarveSupport -- proof-setup: allow-public-import

/-!
# Stage-1 `PartialFastState`-to-`PartialFastState` Hoare Hook Bridge (`Stage1PartialBridge`)

Connects the `Arm64.State`-level verified Stage-1 crypto/protocol hook rules (`Stage1HookRules`)
and per-mutant ELF carves (`Stage1CarveSupport`) with `PartialFastState.Agrees` and
`PartialEvalSoundVm.applyHookReturn_agrees`:

1. **Fast `rfl_kernel`-checkable boolean precondition checkers** (`checkHookPre_dh`,
   `checkHookPre_derivePk`, `checkHookPre_verifySig`) supporting BOTH concrete static/stack
   pointers (`.static`) AND relocatable non-fixed `SYS_mmap` pointers (`.rel`), with line-batched
   `FastMem.allPermB` stack writability checks.
2. **Post-state transformers** (`applyDhHook`, `applyDerivePkHook`, `applyVerifySigHook`) and
   `ElfFullSpecPlaced` wrappers (`runElfHookDhLHS`, `runElfHookDerivePkLHS`,
   `runElfHookVerifySigLHS`) matching `CkptDump.CommonPlaced.execStage1Hook` byte-for-byte.
3. **Turnkey `StepReaches Program.pureMem` transition theorems** (`partial_hook_x25519_dh`,
   `partial_hook_derive_pk`, `partial_hook_verify_sig`) plus `PartialExecInv` preserving
   `PartialFastState.Agrees`, `GuardedStaticMapped`, `KeepsFrozen`, and the `STORAGE.0` side
   invariant across chained `verify_signature` / `dh` / `derive_pk` calls.

NOTE (PR #1743 spec-decoupling): Imported ONLY by `Call<k>.lean` and `Call<k>/H*.lean`, NEVER by
spec-free `Call<k>/C*.lean`, `Call<k>/Ckpt*.lean`, `PartialCkptMacro.lean`, or `CkptDump/*.lean`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge

open Arm64 Arm64.Mem Arm64.Process
open AtomSep (CalleeSavedPreserved Entails MachineRegs SepProp memPool)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.MuslRust (encodeAuxvPairs lookupAuxvFirst)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519DiffieHellmanSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519LoadedCtx Curve25519Placement)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx ProtocolPlacementExtra derivePublicKeyBytesSym
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (publicKeyVerifySigPure publicKeyVerifySigSym)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced prebuiltOfFullPlaced
)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (
  ByteTag LineTag MAX_MMAP_COUNT MAX_MMAP_SIZE MmapRegion PartialFastState
  SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE shadowBaseOfId shadowBaseOfId_add_toNat
  shadowBaseOfId_toNat
)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState (
  GuardedPreserved HookMemWrite InActiveMmap MemAgrees ResolvedAddr applyHookReturn
  getMemTagAt initPartialStateFromBasePlacedProcess overlapsGuarded
  overlapsGuarded_false_disjoint withGuardedStatic
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore (resolvedOverlapsGuarded)
open Symbolic.BugInjection.Proofs.CliExec.PartialCkptCore (MkPartialCkpt)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux (
  fastMemToMemory fastMem_agrees_toMemory readReg64_eq_of_conc resolvePtrVal_sound
  resolvePtr_sound resolvedAddrValid resolved_byte_corresp shadowBaseOfId_props
)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem (GuardedStaticMapped)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundVm (
  PartialCalleeSaved PartialHookPost applyHookReturn_agrees
)
open Symbolic.BugInjection.Proofs.CliExec.HoareHookBridge (
  NoSvcInMem maskMem stepReaches_mono
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules (
  ReadableBytes Stage1HookPost VerifySigLoadedCtx VerifySigPlacement WritableRange
  derivePkWritableDom hook_derive_pk_stepReaches hook_verify_sig_stepReaches
  hook_x25519_dh_stepReaches inRange sha512HwStorageAddr stackRange verifySigWritableDom
  x25519DhWritableDom
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1CarveSupport (
  FrozenRange inFrozenRanges
)

/-! ## 1. Low-Level Boolean Precondition Checkers -/

/-- Line-batched `Perm.rw` check over `[ra.shadowEa, ra.shadowEa + len)`. -/
@[expose] def checkShadowPermRw (fm : FastMem) (ra : ResolvedAddr) (len : Nat) : Bool :=
  fm.allPermB (fun op => op == some Perm.rw) ra.shadowEa len

/-- Exact byte-wise concrete readable check over `[addr, addr + bs.length)`.
Short-circuits `!p.x` so `frozenRanges` is only consulted on executable bytes. -/
@[expose] def checkReadableBytesLoop (fm : FastMem) (mt : BinTree LineTag)
    (frozenRanges : List FrozenRange) (isStatic : Bool) (addr : BitVec 64) :
    List (BitVec 8) → Bool
  | [] => true
  | b :: rest =>
    let p := fm.perm addr
    p.r && (!p.x || (isStatic && inFrozenRanges frozenRanges addr)) &&
    (getMemTagAt mt addr.toNat == .conc) &&
    (fm.read8 addr == b) &&
    checkReadableBytesLoop fm mt frozenRanges isStatic (addr + 1#64) rest

/-- Check readable concrete bytes at resolved address `ra` (static or relocatable `mmap`). -/
@[expose] def checkShadowReadableBytes (ps : PartialFastState) (frozenRanges : List FrozenRange)
    (ra : ResolvedAddr) (bs : List (BitVec 8)) : Bool :=
  let isStatic := match ra with | .static _ => true | .rel _ _ _ => false
  checkReadableBytesLoop ps.fs.mem ps.memTags frozenRanges isStatic ra.shadowEa bs

/-- Exact disjointness test between two resolved memory ranges `(ra1, len1)` and `(ra2, len2)`.
Sound whenever both are valid (`resolvedAddrValid`) and any `.static` side is mapped in `ps.fs.mem`
(active `.rel` regions are automatically disjoint from all mapped static addresses and from
distinct active `.rel` regions by `MemAgrees`). -/
@[expose] def resolvedDisjoint (ra1 : ResolvedAddr) (len1 : Nat)
    (ra2 : ResolvedAddr) (len2 : Nat) : Bool :=
  match ra1, ra2 with
  | .static a1, .static a2 =>
    decide (a1.toNat + len1 ≤ a2.toNat ∨ a2.toNat + len2 ≤ a1.toNat)
  | .static _, .rel _ _ _ => true
  | .rel _ _ _, .static _ => true
  | .rel id1 _ off1, .rel id2 _ off2 =>
    if id1 != id2 then true
    else decide (off1.toNat + len1 ≤ off2.toNat ∨ off2.toNat + len2 ≤ off1.toNat)

/-- `rfl_kernel`-checkable precondition for `StaticSecret::diffie_hellman` (`stackNeed = 1808`). -/
@[expose] def checkHookPre_dh (ps : PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (skBs pkBs expectedOut : List (BitVec 8)) : Bool :=
  (ps.fs.status == .Running) &&
  ps.fs.exclFails.isEmpty &&
  (ps.fs.pc == entryPc) &&
  (ps.getGprTag Reg.x30 == .conc) &&
  decide (ps.fs.sp.toNat % 16 = 0) &&
  decide (1808 ≤ ps.fs.sp.toNat) &&
  decide (ps.fs.sp.toNat ≤ USER_VA_LIMIT) &&
  (skBs.length == 32) &&
  (pkBs.length == 32) &&
  (expectedOut.length == 32) &&
  match ps.resolvePtr Reg.x0 32, ps.resolvePtr Reg.x1 32, ps.resolvePtr Reg.x8 32 with
  | some skRa, some pkRa, some sretRa =>
    let stackRa : ResolvedAddr := .static (ps.fs.sp - 1808#64)
    checkShadowPermRw ps.fs.mem stackRa 1808 &&
    checkShadowPermRw ps.fs.mem sretRa 32 &&
    checkShadowReadableBytes ps frozenRanges skRa skBs &&
    checkShadowReadableBytes ps frozenRanges pkRa pkBs &&
    resolvedDisjoint stackRa 1808 sretRa 32 &&
    resolvedDisjoint stackRa 1808 skRa 32 &&
    resolvedDisjoint sretRa 32 skRa 32 &&
    resolvedDisjoint stackRa 1808 pkRa 32 &&
    resolvedDisjoint sretRa 32 pkRa 32 &&
    !overlapsGuarded ps.guardedStatic (ps.fs.sp - 1808#64) 1808 &&
    !resolvedOverlapsGuarded ps sretRa 32
  | _, _, _ => false

/-- `rfl_kernel`-checkable precondition for `PrivateKey::derive_public_key_bytes` (`stackNeed = 1920`). -/
@[expose] def checkHookPre_derivePk (ps : PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (skBs expectedOut : List (BitVec 8)) : Bool :=
  (ps.fs.status == .Running) &&
  ps.fs.exclFails.isEmpty &&
  (ps.fs.pc == entryPc) &&
  (ps.getGprTag Reg.x30 == .conc) &&
  decide (ps.fs.sp.toNat % 16 = 0) &&
  decide (1920 ≤ ps.fs.sp.toNat) &&
  decide (ps.fs.sp.toNat ≤ USER_VA_LIMIT) &&
  (skBs.length == 32) &&
  (expectedOut.length == 32) &&
  match ps.resolvePtr Reg.x0 32, ps.resolvePtr Reg.x8 32 with
  | some skRa, some sretRa =>
    let stackRa : ResolvedAddr := .static (ps.fs.sp - 1920#64)
    checkShadowPermRw ps.fs.mem stackRa 1920 &&
    checkShadowPermRw ps.fs.mem sretRa 32 &&
    checkShadowReadableBytes ps frozenRanges skRa skBs &&
    resolvedDisjoint stackRa 1920 sretRa 32 &&
    resolvedDisjoint stackRa 1920 skRa 32 &&
    resolvedDisjoint sretRa 32 skRa 32 &&
    !overlapsGuarded ps.guardedStatic (ps.fs.sp - 1920#64) 1920 &&
    !resolvedOverlapsGuarded ps sretRa 32
  | _, _ => false

/-- `rfl_kernel`-checkable precondition for `PublicKey::verify_signature` (`stackNeed = 9472`). -/
@[expose] def checkHookPre_verifySig (ps : PartialFastState)
    (entryPc storageAddr libcAddr auxvPtr : BitVec 64)
    (frozenRanges : List FrozenRange)
    (pkBs msgBs sigBs : List (BitVec 8))
    (pairs : List (BitVec 64 × BitVec 64))
    (needStorageConc : Bool) : Bool :=
  let errnoAddr := ps.fs.tpidrEl0 - 0xa4#64
  let libcAuxvAddr := libcAddr + 8#64
  let auxvLen := (pairs.length + 1) * 16
  (ps.fs.status == .Running) &&
  ps.fs.exclFails.isEmpty &&
  (ps.fs.pc == entryPc) &&
  (ps.getGprTag Reg.x30 == .conc) &&
  (ps.getGprTag Reg.x2 == .conc) &&
  (ps.getGprTag Reg.x4 == .conc) &&
  (ps.fs.readReg64 Reg.x2 == BitVec.ofNat 64 msgBs.length) &&
  (ps.fs.readReg64 Reg.x4 == BitVec.ofNat 64 sigBs.length) &&
  decide (ps.fs.sp.toNat % 16 = 0) &&
  decide (9472 ≤ ps.fs.sp.toNat) &&
  decide (ps.fs.sp.toNat ≤ USER_VA_LIMIT) &&
  (pkBs.length == 32) &&
  decide (msgBs.length < 2 ^ 61) &&
  decide (sigBs.length < 2 ^ 61) &&
  decide (storageAddr.toNat + 1 ≤ USER_VA_LIMIT) &&
  decide (errnoAddr.toNat + 4 ≤ USER_VA_LIMIT) &&
  decide (libcAuxvAddr.toNat + 8 ≤ USER_VA_LIMIT) &&
  decide (auxvPtr.toNat + auxvLen ≤ USER_VA_LIMIT) &&
  pairs.all (fun p => p.1 != 0#64) &&
  ((lookupAuxvFirst pairs 16#64 &&& 2228224#64) != 0#64) &&
  (if needStorageConc then
     (getMemTagAt ps.memTags storageAddr.toNat == .conc) &&
     (ps.fs.mem.read8 storageAddr == 0xff#8 || ps.fs.mem.read8 storageAddr == 1#8)
   else
     ps.guardedStatic.any (fun p => p.1 == storageAddr && p.2 == 1)) &&
  match ps.resolvePtr Reg.x0 32, ps.resolvePtr Reg.x1 msgBs.length, ps.resolvePtr Reg.x3 sigBs.length with
  | some pkRa, some msgRa, some sigRa =>
    let stackRa : ResolvedAddr := .static (ps.fs.sp - 9472#64)
    let storageRa : ResolvedAddr := .static storageAddr
    let errnoRa : ResolvedAddr := .static errnoAddr
    let libcRa : ResolvedAddr := .static libcAuxvAddr
    let auxvRa : ResolvedAddr := .static auxvPtr
    checkShadowPermRw ps.fs.mem stackRa 9472 &&
    checkShadowPermRw ps.fs.mem storageRa 1 &&
    checkShadowPermRw ps.fs.mem errnoRa 4 &&
    checkShadowReadableBytes ps frozenRanges pkRa pkBs &&
    checkShadowReadableBytes ps frozenRanges msgRa msgBs &&
    checkShadowReadableBytes ps frozenRanges sigRa sigBs &&
    checkShadowReadableBytes ps frozenRanges libcRa (Arm64.leBytes64 auxvPtr) &&
    checkShadowReadableBytes ps frozenRanges auxvRa (encodeAuxvPairs pairs) &&
    resolvedDisjoint stackRa 9472 storageRa 1 &&
    resolvedDisjoint stackRa 9472 errnoRa 4 &&
    resolvedDisjoint storageRa 1 errnoRa 4 &&
    resolvedDisjoint stackRa 9472 pkRa 32 &&
    resolvedDisjoint storageRa 1 pkRa 32 &&
    resolvedDisjoint errnoRa 4 pkRa 32 &&
    resolvedDisjoint stackRa 9472 msgRa msgBs.length &&
    resolvedDisjoint storageRa 1 msgRa msgBs.length &&
    resolvedDisjoint errnoRa 4 msgRa msgBs.length &&
    resolvedDisjoint stackRa 9472 sigRa sigBs.length &&
    resolvedDisjoint storageRa 1 sigRa sigBs.length &&
    resolvedDisjoint errnoRa 4 sigRa sigBs.length &&
    resolvedDisjoint stackRa 9472 libcRa 8 &&
    resolvedDisjoint storageRa 1 libcRa 8 &&
    resolvedDisjoint errnoRa 4 libcRa 8 &&
    resolvedDisjoint stackRa 9472 auxvRa auxvLen &&
    resolvedDisjoint storageRa 1 auxvRa auxvLen &&
    resolvedDisjoint errnoRa 4 auxvRa auxvLen
  | _, _, _ => false

/-! ## 2. Post-Hook State Transformers & `ElfFullSpecPlaced` Wrappers -/

@[expose] def applyDhHook (ps : PartialFastState) (expectedOut : List (BitVec 8)) :
    Option PartialFastState :=
  match ps.resolvePtr Reg.x8 32 with
  | some sretRa =>
    some (ps.applyHookReturn 1808 [{ shadowAddr := sretRa.shadowEa, bytes := expectedOut }] [] [])
  | none => none

@[expose] def applyDerivePkHook (ps : PartialFastState) (expectedOut : List (BitVec 8)) :
    Option PartialFastState :=
  match ps.resolvePtr Reg.x8 32 with
  | some sretRa =>
    some (ps.applyHookReturn 1920 [{ shadowAddr := sretRa.shadowEa, bytes := expectedOut }] [] [])
  | none => none

@[expose] def applyVerifySigHook (ps : PartialFastState) (storageAddr : BitVec 64)
    (retBool : Bool) : PartialFastState :=
  let errnoAddr := ps.fs.tpidrEl0 - 0xa4#64
  let psPost0 := ps.applyHookReturn 9472 []
    [(Reg.x0, if retBool then 1#64 else 0#64)]
    [(storageAddr, 1), (errnoAddr, 4)]
  let hasGuard := psPost0.guardedStatic.any fun p => p.1 == storageAddr && p.2 == 1
  let gs := if hasGuard then psPost0.guardedStatic else (storageAddr, 1) :: psPost0.guardedStatic
  psPost0.withGuardedStatic gs

/-- `rfl_kernel` LHS combining `checkHookPre_dh` and `applyDhHook` on `src pb ps0`. -/
@[expose] def runElfHookDhLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (skBs pkBs expectedOut : List (BitVec 8)) : Option PartialFastState :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some ps0 =>
    let ps1 := src pb ps0
    if checkHookPre_dh ps1 entryPc frozenRanges skBs pkBs expectedOut then
      applyDhHook ps1 expectedOut
    else none

/-- `rfl_kernel` LHS combining `checkHookPre_derivePk` and `applyDerivePkHook` on `src pb ps0`. -/
@[expose] def runElfHookDerivePkLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (skBs expectedOut : List (BitVec 8)) : Option PartialFastState :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some ps0 =>
    let ps1 := src pb ps0
    if checkHookPre_derivePk ps1 entryPc frozenRanges skBs expectedOut then
      applyDerivePkHook ps1 expectedOut
    else none

/-- `rfl_kernel` LHS combining `checkHookPre_verifySig` and `applyVerifySigHook` on `src pb ps0`. -/
@[expose] def runElfHookVerifySigLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc storageAddr libcAddr auxvPtr : BitVec 64)
    (frozenRanges : List FrozenRange)
    (pkBs msgBs sigBs : List (BitVec 8))
    (pairs : List (BitVec 64 × BitVec 64))
    (retBool needStorageConc : Bool) : Option PartialFastState :=
  let pb := prebuiltOfFullPlaced fs
  match initPartialStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some ps0 =>
    let ps1 := src pb ps0
    if checkHookPre_verifySig ps1 entryPc storageAddr libcAddr auxvPtr
        frozenRanges pkBs msgBs sigBs pairs needStorageConc then
      some (applyVerifySigHook ps1 storageAddr retBool)
    else none

/-! ## 3. Soundness Helpers for Precondition Checkers & `Stage1HookPost` -/

private theorem bv64_add_succ (a : BitVec 64) (k : Nat) :
    (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

private theorem mem_allPerm_index {m : Memory} {pred : Option Perm → Bool} :
    ∀ {n : Nat} {base : BitVec 64},
      m.allPerm pred base n = true →
      ∀ i, i < n → pred (m.perm (base + BitVec.ofNat 64 i)) = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, base, h, i, hi => by
    unfold Mem.allPerm at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [BitVec.add_zero] using h.1
    | succ i' =>
      have ih := mem_allPerm_index h.2 i' (by omega)
      rwa [bv64_add_succ] at ih

private theorem checkShadowPermRw_shadow {fm : FastMem} {ra : ResolvedAddr} {len : Nat}
    (h : checkShadowPermRw fm ra len = true) :
    ∀ i, i < len → fm.perm (ra.shadowEa + BitVec.ofNat 64 i) = some Perm.rw := by
  unfold checkShadowPermRw at h
  have hag := fastMem_agrees_toMemory fm
  rw [← FastMem.allPerm_eq_batched, FastMem.allPerm_eq hag] at h
  intro i hi
  have hi' := mem_allPerm_index h i hi
  rw [← FastMem.perm_eq hag] at hi'
  exact eq_of_beq hi'

private theorem checkShadowPermRw_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra)
    (h : checkShadowPermRw ps.fs.mem ra len = true) :
    WritableRange m (ra.realEa ρ) len := by
  have hsh := checkShadowPermRw_shadow h
  intro i hi
  have hp := hsh i hi
  have hmp : (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 i)).mapped = true := by
    rw [hp]; rfl
  have hcor := resolved_byte_corresp hm hv hi
    (by cases ra with | static _ => exact Or.inl hmp | rel _ _ _ => trivial)
  exact ⟨by rw [hcor.1, hp], hcor.2.2.1⟩

private theorem checkReadableBytesLoop_shadow {fm : FastMem} {mt : BinTree LineTag}
    {frozenRanges : List FrozenRange} {isStatic : Bool} :
    ∀ {bs : List (BitVec 8)} {base : BitVec 64},
      checkReadableBytesLoop fm mt frozenRanges isStatic base bs = true →
      ∀ i (hi : i < bs.length),
        let a := base + BitVec.ofNat 64 i
        (fm.perm a).r = true ∧
        ((fm.perm a).x = false ∨ (isStatic = true ∧ inFrozenRanges frozenRanges a = true)) ∧
        getMemTagAt mt a.toNat = .conc ∧
        fm.read8 a = bs[i]'hi
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: rest, base, h, i, hi => by
    unfold checkReadableBytesLoop at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    cases i with
    | zero =>
      simpa only [BitVec.add_zero] using ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have ih := checkReadableBytesLoop_shadow h.2 i' hi'
      simpa only [bv64_add_succ, List.getElem_cons_succ] using ih

private theorem perm_mapped_of_r {op : Option Perm} (hr : op.r = true) : op.mapped = true := by
  cases op with
  | none => cases hr
  | some _ => rfl

private theorem checkShadowReadableBytes_mapped {ps : PartialFastState}
    {frozenRanges : List FrozenRange} {ra : ResolvedAddr} {bs : List (BitVec 8)}
    (h : checkShadowReadableBytes ps frozenRanges ra bs = true) :
    ∀ i, i < bs.length → (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 i)).mapped = true := by
  unfold checkShadowReadableBytes at h
  intro i hi
  exact perm_mapped_of_r (checkReadableBytesLoop_shadow h i hi).1

private theorem checkShadowReadableBytes_sound {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {m : Memory} (hm : MemAgrees ρ ps m) {frozenRanges : List FrozenRange}
    {ra : ResolvedAddr} {bs : List (BitVec 8)}
    (hv : resolvedAddrValid ps bs.length ra)
    (h : checkShadowReadableBytes ps frozenRanges ra bs = true) :
    ReadableBytes m (inFrozenRanges frozenRanges) (ra.realEa ρ) bs := by
  unfold checkShadowReadableBytes at h
  have hsh := checkReadableBytesLoop_shadow h
  intro i hi
  obtain ⟨hr, hx, htag, hb⟩ := hsh i hi
  have hmp : (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 i)).mapped = true :=
    perm_mapped_of_r hr
  have hcor := resolved_byte_corresp hm hv hi
    (by cases ra with | static _ => exact Or.inl hmp | rel _ _ _ => trivial)
  have hreal_b : m.read8 (ra.realEa ρ + BitVec.ofNat 64 i) = bs[i]'hi := by
    have hbt := hcor.2.2.2.2 hmp
    dsimp only [PartialFastState.getMemTag] at hbt
    rw [htag] at hbt
    exact hbt.trans hb
  refine ⟨by rw [hcor.1, hr], ?_, hcor.2.2.1, hreal_b⟩
  rcases hx with hnx | ⟨hstat, hfrz⟩
  · exact Or.inl (by rw [hcor.1, hnx])
  · cases ra with
    | static a => exact Or.inr hfrz
    | rel _ _ _ => cases hstat

private theorem resolved_realEa_bounds {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) :
    (ra.realEa ρ).toNat + len ≤ USER_VA_LIMIT := by
  cases ra with
  | static a => exact hv
  | rel id sz off =>
    rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
    have hrb := (hm.relBounds r hrmem).2.2
    have hadd : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
      unfold USER_VA_LIMIT at hrb
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    dsimp only [ResolvedAddr.realEa]; omega

private theorem resolved_realEa_noWrap {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) :
    (ra.realEa ρ).toNat + len ≤ 2 ^ 64 := by
  have h := resolved_realEa_bounds hm hv
  unfold USER_VA_LIMIT at h; omega

private theorem inRange_bounds_of_noWrap {base a : BitVec 64} {len : Nat}
    (hnoWrap : base.toNat + len ≤ 2 ^ 64) (ha : inRange base len a) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  unfold inRange at ha
  have hbl := base.isLt; have hal := a.isLt
  by_cases hle : base.toNat ≤ a.toNat
  · have hsub : (a - base).toNat = a.toNat - base.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    omega
  · have hsub : (a - base).toNat = 2 ^ 64 - base.toNat + a.toNat := by
      rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem inRange_of_bounds {base a : BitVec 64} {len : Nat}
    (hlo : base.toNat ≤ a.toNat) (hhi : a.toNat < base.toNat + len) :
    inRange base len a := by
  unfold inRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlo)]; omega

private theorem stackRange_iff_bounds {sp a : BitVec 64} {cap : Nat}
    (hge : cap ≤ sp.toNat) :
    stackRange sp cap a ↔ sp.toNat - cap ≤ a.toNat ∧ a.toNat < sp.toNat := by
  have hsub : (sp - BitVec.ofNat 64 cap).toNat = sp.toNat - cap := by
    have hsp := sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hge)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnw : (sp - BitVec.ofNat 64 cap).toNat + cap ≤ 2 ^ 64 := by
    have hsp := sp.isLt; omega
  constructor
  · intro h
    have hb := inRange_bounds_of_noWrap hnw h
    omega
  · intro ⟨hlo, hhi⟩
    exact inRange_of_bounds (by omega) (by omega)

private def StaticMappedIfStatic (ps : PartialFastState) (ra : ResolvedAddr) (len : Nat) : Prop :=
  match ra with
  | .static a => ∀ i, i < len → (ps.fs.mem.perm (a + BitVec.ofNat 64 i)).mapped = true
  | .rel _ _ _ => True

private theorem execStatus_eq_running_of_beq {st : ExecStatus}
    (h : (st == .Running) = true) : st = .Running := by
  cases st <;> first | rfl | cases h

private theorem resolved_static_disj_rel {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {a1 : BitVec 64} {len1 : Nat} {id2 sz2 : Nat} {off2 : BitVec 64}
    {len2 : Nat}
    (hv1 : resolvedAddrValid ps len1 (.static a1))
    (hv2 : resolvedAddrValid ps len2 (.rel id2 sz2 off2))
    (hmap1 : ∀ i, i < len1 → (ps.fs.mem.perm (a1 + BitVec.ofNat 64 i)).mapped = true)
    {a : BitVec 64} (h1 : inRange a1 len1 a) (h2 : inRange (ρ id2 + off2) len2 a) : False := by
  have hb1 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv1) h1
  have hb2 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv2) h2
  dsimp only [ResolvedAddr.realEa] at hb1 hb2
  rcases hv2 with ⟨r, hrmem, rfl, rfl, hact, hle⟩
  have hrb := (hm.relBounds r hrmem).2.2
  have hadd2 : (ρ r.id + off2).toNat = (ρ r.id).toNat + off2.toNat := by
    unfold USER_VA_LIMIT at hrb; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hidx1 : a.toNat - a1.toNat < len1 := by omega
  have ha1_eq : a1 + BitVec.ofNat 64 (a.toNat - a1.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    have : a1.toNat + len1 ≤ USER_VA_LIMIT := hv1
    unfold USER_VA_LIMIT at this
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hm_true : (ps.fs.mem.perm a).mapped = true := by
    rw [← ha1_eq]; exact hmap1 _ hidx1
  have hoff : a.toNat - (ρ r.id).toNat < r.size := by omega
  have ha2_eq : ρ r.id + BitVec.ofNat 64 (a.toNat - (ρ r.id).toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold USER_VA_LIMIT at hrb
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hm_false := hm.relDisjointStatic r hrmem hact (a.toNat - (ρ r.id).toNat) hoff
  rw [ha2_eq, hm_true] at hm_false; cases hm_false

private theorem resolvedDisjoint_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra1 ra2 : ResolvedAddr} {len1 len2 : Nat}
    (hv1 : resolvedAddrValid ps len1 ra1) (hv2 : resolvedAddrValid ps len2 ra2)
    (hmap1 : StaticMappedIfStatic ps ra1 len1)
    (hmap2 : StaticMappedIfStatic ps ra2 len2)
    (hdisj : resolvedDisjoint ra1 len1 ra2 len2 = true) :
    ∀ a : BitVec 64, inRange (ra1.realEa ρ) len1 a → ¬ inRange (ra2.realEa ρ) len2 a := by
  intro a h1 h2
  cases ra1 with
  | static a1 =>
    cases ra2 with
    | static a2 =>
      have hb1 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv1) h1
      have hb2 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv2) h2
      dsimp only [resolvedDisjoint] at hdisj
      have hd := of_decide_eq_true hdisj
      dsimp only [ResolvedAddr.realEa] at hb1 hb2; omega
    | rel id2 sz2 off2 =>
      exact resolved_static_disj_rel hm hv1 hv2 hmap1 h1 h2
  | rel id1 sz1 off1 =>
    cases ra2 with
    | static a2 =>
      exact resolved_static_disj_rel hm hv2 hv1 hmap2 h2 h1
    | rel id2 sz2 off2 =>
      have hb1 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv1) h1
      have hb2 := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv2) h2
      rcases hv1 with ⟨r1, hr1, rfl, rfl, hact1, hle1⟩
      rcases hv2 with ⟨r2, hr2, rfl, rfl, hact2, hle2⟩
      have hrb1 := (hm.relBounds r1 hr1).2.2
      have hrb2 := (hm.relBounds r2 hr2).2.2
      have hadd1 : (ρ r1.id + off1).toNat = (ρ r1.id).toNat + off1.toNat := by
        unfold USER_VA_LIMIT at hrb1; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hadd2 : (ρ r2.id + off2).toNat = (ρ r2.id).toNat + off2.toNat := by
        unfold USER_VA_LIMIT at hrb2; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      dsimp only [ResolvedAddr.realEa] at hb1 hb2
      dsimp only [resolvedDisjoint] at hdisj
      by_cases heq : r1.id = r2.id
      · simp [heq] at hdisj
        rw [heq] at hadd1 hb1; omega
      · have hrel_d := hm.relDisjoint r1 hr1 r2 hr2 hact1 hact2 heq
        omega

private theorem stage1HookPost_to_partial {w : BitVec 64 → Prop} {s0 sf : State}
    (h : Stage1HookPost w s0 sf) : PartialHookPost w s0 sf where
  status_eq := h.status_eq
  pc_eq := h.pc_eq
  os_eq := h.os_eq
  tpidrEl0_eq := h.tpidrEl0_eq
  excl_suffix := h.excl_suffix
  calleeSaved :=
    { sp := h.calleeSaved.sp_eq
      gpr := fun idx hlo hhi => by
        have hcs := h.calleeSaved
        change sf.readReg64 (.gpr idx) = s0.readReg64 (.gpr idx)
        have h19 : idx.toNat = 19 ∨ idx.toNat = 20 ∨ idx.toNat = 21 ∨ idx.toNat = 22 ∨
            idx.toNat = 23 ∨ idx.toNat = 24 ∨ idx.toNat = 25 ∨ idx.toNat = 26 ∨
            idx.toNat = 27 ∨ idx.toNat = 28 ∨ idx.toNat = 29 := by omega
        rcases h19 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
        · have : idx = 19#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x19_eq
        · have : idx = 20#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x20_eq
        · have : idx = 21#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x21_eq
        · have : idx = 22#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x22_eq
        · have : idx = 23#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x23_eq
        · have : idx = 24#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x24_eq
        · have : idx = 25#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x25_eq
        · have : idx = 26#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x26_eq
        · have : idx = 27#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x27_eq
        · have : idx = 28#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x28_eq
        · have : idx = 29#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.x29_eq
      vreg_lo64 := fun idx hlo hhi => by
        have hcs := h.calleeSaved
        have h8 : idx.toNat = 8 ∨ idx.toNat = 9 ∨ idx.toNat = 10 ∨ idx.toNat = 11 ∨
            idx.toNat = 12 ∨ idx.toNat = 13 ∨ idx.toNat = 14 ∨ idx.toNat = 15 := by omega
        rcases h8 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
        · have : idx = 8#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d8_eq
        · have : idx = 9#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d9_eq
        · have : idx = 10#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d10_eq
        · have : idx = 11#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d11_eq
        · have : idx = 12#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d12_eq
        · have : idx = 13#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d13_eq
        · have : idx = 14#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d14_eq
        · have : idx = 15#5 := BitVec.eq_of_toNat_eq h1; subst this; exact hcs.d15_eq }
  userVaMapped := h.userVaMapped
  sigStateInv := h.sigStateInv
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_lazyFree := h.mem_lazyFree
  keepsFrozen := h.keepsFrozen

private theorem read8_of_readBytes_eq {m : Memory} :
    ∀ {n : Nat} {base : BitVec 64} {bs : List (BitVec 8)},
      m.readBytes base n = bs →
      ∀ k (hk : k < bs.length), m.read8 (base + BitVec.ofNat 64 k) = bs[k]'hk
  | 0, _, bs, h, _, hk => by subst h; cases hk
  | n + 1, base, bs, h, k, hk => by
    subst h
    cases k with
    | zero => simp [Mem.readBytes]
    | succ k' =>
      have hk' : k' < (m.readBytes (base + 1#64) n).length := by
        simpa [Mem.readBytes] using hk
      have ih := read8_of_readBytes_eq (m := m) (n := n) (base := base + 1#64) rfl k' hk'
      rw [bv64_add_succ] at ih
      simpa [Mem.readBytes] using ih

private theorem inRange_rel_implies_inActive {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {m : Memory} (hm : MemAgrees ρ ps m) {id sz : Nat} {off : BitVec 64} {len : Nat}
    (hv : resolvedAddrValid ps len (.rel id sz off))
    {a : BitVec 64} (ha : inRange (ρ id + off) len a) :
    ∃ r ∈ ps.mmaps, InActiveMmap ρ r a := by
  have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv) ha
  dsimp only [ResolvedAddr.realEa] at hb
  rcases hv with ⟨r, hrmem, rfl, rfl, hact, hle⟩
  have hrb := (hm.relBounds r hrmem).2.2
  have hadd : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
    unfold USER_VA_LIMIT at hrb; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨r, hrmem, hact, by omega, by omega⟩

private theorem inRange_static_disj_activeMmap {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {m : Memory} (hm : MemAgrees ρ ps m) {base : BitVec 64} {len : Nat}
    (hv : resolvedAddrValid ps len (.static base))
    (hmap : ∀ i, i < len → (ps.fs.mem.perm (base + BitVec.ofNat 64 i)).mapped = true)
    {r : MmapRegion} (hr : r ∈ ps.mmaps) (hact : r.active = true) {off : Nat} (hoff : off < r.size)
    (hin : inRange base len (ρ r.id + BitVec.ofNat 64 off)) : False := by
  have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv) hin
  dsimp only [ResolvedAddr.realEa] at hb
  set x := ρ r.id + BitVec.ofNat 64 off
  have hidx : x.toNat - base.toNat < len := by omega
  have hxeq : base + BitVec.ofNat 64 (x.toNat - base.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    have : base.toNat + len ≤ USER_VA_LIMIT := hv
    unfold USER_VA_LIMIT at this
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hm_t : (ps.fs.mem.perm x).mapped = true := by rw [← hxeq]; exact hmap _ hidx
  have hm_f := hm.relDisjointStatic r hr hact off hoff
  rw [hm_t] at hm_f; cases hm_f

private theorem sret_dom_mmap {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {sretRa : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len sretRa)
    (hmap_sret : StaticMappedIfStatic ps sretRa len)
    {r : MmapRegion} (hr : r ∈ ps.mmaps) (hact : r.active = true) {off : Nat} (hoff : off < r.size)
    (hin : inRange (sretRa.realEa ρ) len (ρ r.id + BitVec.ofNat 64 off)) :
    ∃ off0 : BitVec 64, sretRa = .rel r.id r.size off0 ∧
      sretRa.shadowEa.toNat ≤ (r.shadowBase + BitVec.ofNat 64 off).toNat ∧
      (r.shadowBase + BitVec.ofNat 64 off).toNat < sretRa.shadowEa.toNat + len := by
  cases sretRa with
  | static a =>
    exact False.elim (inRange_static_disj_activeMmap hm hv hmap_sret hr hact hoff hin)
  | rel id0 sz0 off0 =>
    have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv) hin
    rcases hv with ⟨r0, hr0, rfl, rfl, hact0, hle0⟩
    have hrb := (hm.relBounds r hr).2.2
    have hrb0 := (hm.relBounds r0 hr0).2.2
    have hx_toNat : (ρ r.id + BitVec.ofNat 64 off).toNat = (ρ r.id).toNat + off := by
      unfold USER_VA_LIMIT at hrb
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    have hbase0 : (ρ r0.id + off0).toNat = (ρ r0.id).toNat + off0.toNat := by
      unfold USER_VA_LIMIT at hrb0; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    dsimp only [ResolvedAddr.realEa] at hb
    have hid_eq : r0.id = r.id := by
      by_contra hne
      have hd := hm.relDisjoint r0 hr0 r hr hact0 hact hne
      omega
    have hr_eq : r0 = r := hm.mmapsWf.2.2.2 r0 hr0 r hr hid_eq
    subst r0
    have hwf := hm.mmapsWf.2.1 r hr
    have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1
    have hsh_off := shadowBaseOfId_add_toNat hcnt (show off ≤ MAX_MMAP_SIZE by omega)
    have hsh_off0 := shadowBaseOfId_add_toNat hcnt (show off0.toNat ≤ MAX_MMAP_SIZE by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hsh_off0
    refine ⟨off0, rfl, ?_, ?_⟩
    · dsimp only [ResolvedAddr.shadowEa, MmapRegion.shadowBase]
      rw [hsh_off, hsh_off0]; omega
    · dsimp only [ResolvedAddr.shadowEa, MmapRegion.shadowBase]
      rw [hsh_off, hsh_off0]; omega

private theorem guarded_not_in_range {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps)
    {ra : ResolvedAddr} {len : Nat} (hv : resolvedAddrValid ps len ra)
    (hno : resolvedOverlapsGuarded ps ra len = false)
    {p : BitVec 64 × Nat} (hp : p ∈ ps.guardedStatic) {a : BitVec 64}
    (ha : p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2) :
    ¬ inRange (ra.realEa ρ) len a := by
  intro hin
  cases ra with
  | static b =>
    have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hm hv) hin
    exact overlapsGuarded_false_disjoint hno p hp a ha hb
  | rel id sz off =>
    obtain ⟨hlim, hmap⟩ := hgm p hp
    have hmp := hmap a ha
    have hv_p : resolvedAddrValid ps p.2 (.static p.1) := hlim
    have hmap_p : ∀ i, i < p.2 → (ps.fs.mem.perm (p.1 + BitVec.ofNat 64 i)).mapped = true := by
      intro i hi
      apply hmap (p.1 + BitVec.ofNat 64 i)
      unfold USER_VA_LIMIT at hlim
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hp_in : inRange p.1 p.2 a := inRange_of_bounds ha.1 ha.2
    exact resolved_static_disj_rel hm hv_p hv hmap_p hp_in hin

/-! ## 4. Turnkey `PartialFastState`-to-`PartialFastState` Stage-1 Hook Transitions -/

/-- Turnkey `PartialFastState` Hoare-hook transition for `StaticSecret::diffie_hellman`
(`stackNeed = 1808`, supports static/stack and relocatable `mmap` inputs/outputs). -/
theorem partial_hook_x25519_dh
    {ρ : Nat → BitVec 64} {ps1 ps2 : PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs pkBs expectedOut : List (BitVec 8)}
    (hag : ps1.Agrees ρ s)
    (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_dh ps1 entryPc frozenRanges skBs pkBs expectedOut = true)
    (happly : applyDhHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = expectedOut)
    (hentry : pl.symAddr x25519DiffieHellmanSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges frozenRanges a = true)))
    (hpl : Curve25519Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧
      GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧
      GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkHookPre_dh at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrun, hexcl_b⟩, hpc_sh⟩, hlr⟩, hsp16⟩, hsp_ge⟩, hsp_lim⟩, hsk_len⟩, hpk_len⟩, hout_len⟩, hrest⟩ := hpre
  cases hsk : ps1.resolvePtr Reg.x0 32 with
  | none => rw [hsk] at hrest; cases hrest
  | some skRa =>
    cases hpk : ps1.resolvePtr Reg.x1 32 with
    | none => rw [hsk, hpk] at hrest; cases hrest
    | some pkRa =>
      cases hsret : ps1.resolvePtr Reg.x8 32 with
      | none => rw [hsk, hpk, hsret] at hrest; cases hrest
      | some sretRa =>
        rw [hsk, hpk, hsret] at hrest
        dsimp only at hrest
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstack_rw_b, hsret_rw_b⟩, hsk_rd_b⟩, hpk_rd_b⟩, hd_st_sr⟩, hd_st_sk⟩, hd_sr_sk⟩, hd_st_pk⟩, hd_sr_pk⟩, hng_st⟩, hng_sr⟩ := hrest
        unfold applyDhHook at happly
        rw [hsret] at happly
        injection happly with hps2_eq
        subst hps2_eq
        have hrunEq : ps1.fs.status = .Running := execStatus_eq_running_of_beq hrun
        have hexcl : ps1.fs.exclFails = [] := List.isEmpty_iff.mp hexcl_b
        obtain ⟨hsk_v, _, hsk_re⟩ := resolvePtr_sound hag hsk
        obtain ⟨hpk_v, _, hpk_re⟩ := resolvePtr_sound hag hpk
        obtain ⟨hsret_v, _, hsret_re⟩ := resolvePtr_sound hag hsret
        have hstack_v : resolvedAddrValid ps1 1808 (.static (ps1.fs.sp - 1808#64)) := by
          dsimp only [resolvedAddrValid]
          have hsub : (ps1.fs.sp - 1808#64).toNat = ps1.fs.sp.toNat - 1808 := by
            have := ps1.fs.sp.isLt
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)), BitVec.toNat_ofNat]
          omega
        have hstack_map : StaticMappedIfStatic ps1 (.static (ps1.fs.sp - 1808#64)) 1808 := fun i hi => by
          have hp := checkShadowPermRw_shadow hstack_rw_b i hi
          dsimp only [ResolvedAddr.shadowEa] at hp
          rw [hp]; rfl
        have hsret_map : StaticMappedIfStatic ps1 sretRa 32 := by
          cases sretRa with
          | static a =>
            intro i hi
            have hp := checkShadowPermRw_shadow hsret_rw_b i hi
            dsimp only [ResolvedAddr.shadowEa] at hp
            rw [hp]; rfl
          | rel _ _ _ => trivial
        have hsk_map : StaticMappedIfStatic ps1 skRa 32 := by
          cases skRa with
          | static a => exact fun i hi => checkShadowReadableBytes_mapped hsk_rd_b i (hsk_len.symm ▸ hi)
          | rel _ _ _ => trivial
        have hpk_map : StaticMappedIfStatic ps1 pkRa 32 := by
          cases pkRa with
          | static a => exact fun i hi => checkShadowReadableBytes_mapped hpk_rd_b i (hpk_len.symm ▸ hi)
          | rel _ _ _ => trivial
        have hreach := hook_x25519_dh_stepReaches
          (s0 := s) (pl := pl) (frozenDom := inFrozenRanges frozenRanges)
          (skPtr := skRa.realEa ρ) (pkPtr := pkRa.realEa ρ) (sretPtr := sretRa.realEa ρ)
          (skBs := skBs) (pkBs := pkBs)
          (by rw [← hag.status, hrunEq])
          (by rw [← hag.pc, hpc_sh, hentry])
          (by rw [← hag.sp]; exact hsp16)
          (by rw [← hag.sp]; exact hsp_ge)
          hsk_re.symm hpk_re.symm hsret_re.symm
          hsk_len hpk_len
          (resolved_realEa_noWrap hag.mem hsk_v)
          (resolved_realEa_noWrap hag.mem hpk_v)
          (resolved_realEa_noWrap hag.mem hsret_v)
          (by rw [← hag.sp]; exact checkShadowPermRw_sound hag.mem hstack_v hstack_rw_b)
          (checkShadowPermRw_sound hag.mem hsret_v hsret_rw_b)
          (checkShadowReadableBytes_sound hag.mem (hsk_len.symm ▸ hsk_v) hsk_rd_b)
          (checkShadowReadableBytes_sound hag.mem (hpk_len.symm ▸ hpk_v) hpk_rd_b)
          (fun a ha => by
            rw [← hag.sp] at ha
            exact resolvedDisjoint_sound hag.mem hstack_v hsret_v hstack_map hsret_map hd_st_sr a ha)
          (fun a hw => by
            rcases hw with hst | hsr
            · rw [← hag.sp] at hst
              exact resolvedDisjoint_sound hag.mem hstack_v hsk_v hstack_map hsk_map hd_st_sk a hst
            · exact resolvedDisjoint_sound hag.mem hsret_v hsk_v hsret_map hsk_map hd_sr_sk a hsr)
          (fun a hw => by
            rcases hw with hst | hsr
            · rw [← hag.sp] at hst
              exact resolvedDisjoint_sound hag.mem hstack_v hpk_v hstack_map hpk_map hd_st_pk a hst
            · exact resolvedDisjoint_sound hag.mem hsret_v hpk_v hsret_map hpk_map hd_sr_pk a hsr)
          hag.mem.userVa hag.sigInv hfrozen hns_svc hpl hctx
        refine stepReaches_mono ?_ hreach
        intro sf ⟨hpost, hrb⟩
        rw [hspec] at hrb
        have hpostP := stage1HookPost_to_partial hpost
        have ⟨hag', hgm'⟩ := applyHookReturn_agrees hag hgm hpostP hrunEq hexcl hlr 1808 hsp_ge
          [(sretRa, expectedOut)] [] []
          (fun _ hp => nomatch hp)
          (fun t ht => by
            rcases List.mem_singleton.mp ht with rfl; dsimp only; rw [hout_len]; exact hsret_v)
          (fun t ht k hk => by
            rcases List.mem_singleton.mp ht with rfl; exact read8_of_readBytes_eq hrb k hk)
          (fun t1 ht1 t2 ht2 a h1 h2 => by
            rcases List.mem_singleton.mp ht1 with rfl
            rcases List.mem_singleton.mp ht2 with rfl; rfl)
          (fun a ha hnot _ hw => by
            rcases hw with hst | hsr
            · rw [← hag.sp] at hst
              exact Or.inl ((stackRange_iff_bounds hsp_ge).mp hst)
            · cases sretRa with
              | static sb =>
                have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag.mem hsret_v) hsr
                exact Or.inr (Or.inr ⟨(.static sb, expectedOut), List.mem_singleton_self _, rfl,
                  by dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at hb ⊢; omega⟩)
              | rel id sz off =>
                obtain ⟨r, hr, hact⟩ := inRange_rel_implies_inActive hag.mem hsret_v hsr
                exact False.elim (hnot r hr hact))
          (fun r hr hact off hoff hw => by
            rcases hw with hst | hsr
            · rw [← hag.sp] at hst
              exact False.elim (inRange_static_disj_activeMmap hag.mem hstack_v hstack_map hr hact hoff hst)
            · obtain ⟨off0, hrel, hlo, hhi⟩ := sret_dom_mmap hag.mem hsret_v hsret_map hr hact hoff hsr
              exact Or.inr (Or.inr ⟨(sretRa, expectedOut), List.mem_singleton_self _, off0, hrel,
                by omega, by rw [hout_len]; exact hhi⟩))
          (fun _ hp => nomatch hp)
        have hgp : GuardedPreserved ps1.guardedStatic s.mem sf.mem := by
          intro p hp a ha
          apply hpost.mem_outside a
          intro hw
          rcases hw with hst | hsr
          · rw [← hag.sp] at hst
            exact guarded_not_in_range hag.mem hgm hstack_v hng_st hp ha hst
          · exact guarded_not_in_range hag.mem hgm hsret_v hng_sr hp ha hsr
        exact ⟨hag', hgm', hpost.keepsFrozen, hgp⟩

/-- Turnkey `PartialFastState` Hoare-hook transition for `PrivateKey::derive_public_key_bytes`
(`stackNeed = 1920`, supports static/stack and relocatable `mmap` inputs/outputs). -/
theorem partial_hook_derive_pk
    {ρ : Nat → BitVec 64} {ps1 ps2 : PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs expectedOut : List (BitVec 8)}
    (hag : ps1.Agrees ρ s)
    (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_derivePk ps1 entryPc frozenRanges skBs expectedOut = true)
    (happly : applyDerivePkHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = expectedOut)
    (hentry : pl.symAddr derivePublicKeyBytesSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges frozenRanges a = true)))
    (hpl : Curve25519Placement pl)
    (hplExtra : ProtocolPlacementExtra pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧
      GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧
      GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkHookPre_derivePk at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrun, hexcl_b⟩, hpc_sh⟩, hlr⟩, hsp16⟩, hsp_ge⟩, hsp_lim⟩, hsk_len⟩, hout_len⟩, hrest⟩ := hpre
  cases hsk : ps1.resolvePtr Reg.x0 32 with
  | none => rw [hsk] at hrest; cases hrest
  | some skRa =>
    cases hsret : ps1.resolvePtr Reg.x8 32 with
    | none => rw [hsk, hsret] at hrest; cases hrest
    | some sretRa =>
      rw [hsk, hsret] at hrest
      dsimp only at hrest
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
      obtain ⟨⟨⟨⟨⟨⟨⟨hstack_rw_b, hsret_rw_b⟩, hsk_rd_b⟩, hd_st_sr⟩, hd_st_sk⟩, hd_sr_sk⟩, hng_st⟩, hng_sr⟩ := hrest
      unfold applyDerivePkHook at happly
      rw [hsret] at happly
      injection happly with hps2_eq
      subst hps2_eq
      have hrunEq : ps1.fs.status = .Running := execStatus_eq_running_of_beq hrun
      have hexcl : ps1.fs.exclFails = [] := List.isEmpty_iff.mp hexcl_b
      obtain ⟨hsk_v, _, hsk_re⟩ := resolvePtr_sound hag hsk
      obtain ⟨hsret_v, _, hsret_re⟩ := resolvePtr_sound hag hsret
      have hstack_v : resolvedAddrValid ps1 1920 (.static (ps1.fs.sp - 1920#64)) := by
        dsimp only [resolvedAddrValid]
        have hsub : (ps1.fs.sp - 1920#64).toNat = ps1.fs.sp.toNat - 1920 := by
          have := ps1.fs.sp.isLt
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)), BitVec.toNat_ofNat]
        omega
      have hstack_map : StaticMappedIfStatic ps1 (.static (ps1.fs.sp - 1920#64)) 1920 := fun i hi => by
        have hp := checkShadowPermRw_shadow hstack_rw_b i hi
        dsimp only [ResolvedAddr.shadowEa] at hp
        rw [hp]; rfl
      have hsret_map : StaticMappedIfStatic ps1 sretRa 32 := by
        cases sretRa with
        | static a =>
          intro i hi
          have hp := checkShadowPermRw_shadow hsret_rw_b i hi
          dsimp only [ResolvedAddr.shadowEa] at hp
          rw [hp]; rfl
        | rel _ _ _ => trivial
      have hsk_map : StaticMappedIfStatic ps1 skRa 32 := by
        cases skRa with
        | static a => exact fun i hi => checkShadowReadableBytes_mapped hsk_rd_b i (hsk_len.symm ▸ hi)
        | rel _ _ _ => trivial
      have hreach := hook_derive_pk_stepReaches
        (s0 := s) (pl := pl) (frozenDom := inFrozenRanges frozenRanges)
        (skPtr := skRa.realEa ρ) (sretPtr := sretRa.realEa ρ) (skBs := skBs)
        (by rw [← hag.status, hrunEq])
        (by rw [← hag.pc, hpc_sh, hentry])
        (by rw [← hag.sp]; exact hsp16)
        (by rw [← hag.sp]; exact hsp_ge)
        hsk_re.symm hsret_re.symm hsk_len
        (resolved_realEa_noWrap hag.mem hsk_v)
        (resolved_realEa_noWrap hag.mem hsret_v)
        (by rw [← hag.sp]; exact checkShadowPermRw_sound hag.mem hstack_v hstack_rw_b)
        (checkShadowPermRw_sound hag.mem hsret_v hsret_rw_b)
        (checkShadowReadableBytes_sound hag.mem (hsk_len.symm ▸ hsk_v) hsk_rd_b)
        (fun a ha => by
          rw [← hag.sp] at ha
          exact resolvedDisjoint_sound hag.mem hstack_v hsret_v hstack_map hsret_map hd_st_sr a ha)
        (fun a hw => by
          rcases hw with hst | hsr
          · rw [← hag.sp] at hst
            exact resolvedDisjoint_sound hag.mem hstack_v hsk_v hstack_map hsk_map hd_st_sk a hst
          · exact resolvedDisjoint_sound hag.mem hsret_v hsk_v hsret_map hsk_map hd_sr_sk a hsr)
        hag.mem.userVa hag.sigInv hfrozen hns_svc hpl hplExtra hctx
      refine stepReaches_mono ?_ hreach
      intro sf ⟨hpost, hrb⟩
      rw [hspec] at hrb
      have hpostP := stage1HookPost_to_partial hpost
      have ⟨hag', hgm'⟩ := applyHookReturn_agrees hag hgm hpostP hrunEq hexcl hlr 1920 hsp_ge
        [(sretRa, expectedOut)] [] []
        (fun _ hp => nomatch hp)
        (fun t ht => by
          rcases List.mem_singleton.mp ht with rfl; dsimp only; rw [hout_len]; exact hsret_v)
        (fun t ht k hk => by
          rcases List.mem_singleton.mp ht with rfl; exact read8_of_readBytes_eq hrb k hk)
        (fun t1 ht1 t2 ht2 a h1 h2 => by
          rcases List.mem_singleton.mp ht1 with rfl
          rcases List.mem_singleton.mp ht2 with rfl; rfl)
        (fun a ha hnot _ hw => by
          rcases hw with hst | hsr
          · rw [← hag.sp] at hst
            exact Or.inl ((stackRange_iff_bounds hsp_ge).mp hst)
          · cases sretRa with
            | static sb =>
              have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag.mem hsret_v) hsr
              exact Or.inr (Or.inr ⟨(.static sb, expectedOut), List.mem_singleton_self _, rfl,
                by dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at hb ⊢; omega⟩)
            | rel id sz off =>
              obtain ⟨r, hr, hact⟩ := inRange_rel_implies_inActive hag.mem hsret_v hsr
              exact False.elim (hnot r hr hact))
        (fun r hr hact off hoff hw => by
          rcases hw with hst | hsr
          · rw [← hag.sp] at hst
            exact False.elim (inRange_static_disj_activeMmap hag.mem hstack_v hstack_map hr hact hoff hst)
          · obtain ⟨off0, hrel, hlo, hhi⟩ := sret_dom_mmap hag.mem hsret_v hsret_map hr hact hoff hsr
            exact Or.inr (Or.inr ⟨(sretRa, expectedOut), List.mem_singleton_self _, off0, hrel,
              by omega, by rw [hout_len]; exact hhi⟩))
        (fun _ hp => nomatch hp)
      have hgp : GuardedPreserved ps1.guardedStatic s.mem sf.mem := by
        intro p hp a ha
        apply hpost.mem_outside a
        intro hw
        rcases hw with hst | hsr
        · rw [← hag.sp] at hst
          exact guarded_not_in_range hag.mem hgm hstack_v hng_st hp ha hst
        · exact guarded_not_in_range hag.mem hgm hsret_v hng_sr hp ha hsr
      exact ⟨hag', hgm', hpost.keepsFrozen, hgp⟩

private theorem inRange_one_eq {b a : BitVec 64} : inRange b 1 a ↔ a = b := by
  unfold inRange
  constructor
  · intro h
    have hz : (a - b).toNat = 0 := by omega
    have h0 : a - b = 0#64 := BitVec.eq_of_toNat_eq hz
    have := congrArg (· + b) h0
    simpa [BitVec.sub_add_cancel] using this
  · rintro rfl; simp

private theorem encodeAuxvPairs_length :
    ∀ pairs : List (BitVec 64 × BitVec 64), (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16
  | [] => by simp [encodeAuxvPairs, Arm64.leBytes64]
  | _ :: tl => by
    have ih := encodeAuxvPairs_length tl
    simp [encodeAuxvPairs, Arm64.leBytes64] at ih ⊢; omega

private theorem agrees_withGuardedStatic {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    {gs : List (BitVec 64 × Nat)} (h : ps.Agrees ρ s) :
    (ps.withGuardedStatic gs).Agrees ρ s :=
  { gprs := h.gprs
    vregs := h.vregs
    sp := h.sp
    pc := h.pc
    pstate := h.pstate
    fpsr := h.fpsr
    mem :=
      { mmapsWf := h.mem.mmapsWf
        relBounds := h.mem.relBounds
        relDisjoint := h.mem.relDisjoint
        relDisjointStatic := h.mem.relDisjointStatic
        staticGapBounds := h.mem.staticGapBounds
        staticGapUnmapped := h.mem.staticGapUnmapped
        shadowFresh := h.mem.shadowFresh
        shadowPerm := h.mem.shadowPerm
        userVa := h.mem.userVa
        noLazyFree := h.mem.noLazyFree
        shadowNoLazyFree := h.mem.shadowNoLazyFree
        staticCells := h.mem.staticCells
        mmapCells := h.mem.mmapCells }
    tpidrEl0 := h.tpidrEl0
    brkStart := h.brkStart
    brk := h.brk
    physMemAvail := h.physMemAvail
    fs := h.fs
    exclFails := h.exclFails
    trace := h.trace
    status := h.status
    sigAltStack := h.sigAltStack
    sigInv := h.sigInv }

private theorem guardedStaticMapped_withGuardedStatic_add {ps : PartialFastState}
    {addr : BitVec 64} {len : Nat}
    (hgm : GuardedStaticMapped ps)
    (hlim : addr.toNat + len ≤ USER_VA_LIMIT)
    (hmap : ∀ a : BitVec 64, addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + len →
      (ps.fs.mem.perm a).mapped = true) :
    GuardedStaticMapped (ps.withGuardedStatic
      (if ps.guardedStatic.any (fun p => p.1 == addr && p.2 == len)
       then ps.guardedStatic else (addr, len) :: ps.guardedStatic)) := by
  intro p hp
  dsimp only [PartialFastState.withGuardedStatic] at hp ⊢
  split at hp
  · exact hgm p hp
  · rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hlim, hmap⟩
    · exact hgm p hp'

private theorem applyHookRegWrites_mem_eq (ps : PartialFastState)
    (regWrites : List (Reg × BitVec 64)) :
    (PartialFastState.applyHookRegWrites ps regWrites).fs.mem = ps.fs.mem := by
  induction regWrites generalizing ps with
  | nil => rfl
  | cons hd tl ih =>
    unfold PartialFastState.applyHookRegWrites
    rw [ih]
    cases hreg : hd.1 with
    | gpr idx =>
      dsimp only [PartialFastState.setGprTag]
      split
      · simp only [FastState.FastState.writeReg64]; split <;> rfl
      · simp only [RadixMemAux.withForcedBinTree_eq, FastState.FastState.writeReg64]; split <;> rfl
    | sp =>
      dsimp only [PartialFastState.setGprTag, FastState.FastState.writeReg64]
      cases hd.2.toNat <;> rfl
    | xzr => simp [PartialFastState.setGprTag, FastState.FastState.writeReg64]

private theorem applyHookReturn_mem_eq_of_nil (ps : PartialFastState) (stackNeed : Nat)
    (regWrites : List (Reg × BitVec 64)) (extraPoison : List (BitVec 64 × Nat)) :
    (ps.applyHookReturn stackNeed [] regWrites extraPoison).fs.mem = ps.fs.mem := by
  unfold applyHookReturn
  dsimp only [PartialFastState.applyHookMemWrites]
  rw [applyHookRegWrites_mem_eq]
  dsimp only [FastState.FastState.setPC]
  cases (ps.fs.readReg64 Reg.x30).toNat <;> rfl

set_option maxHeartbeats 800000 in
/-- Turnkey `PartialFastState` Hoare-hook transition for `PublicKey::verify_signature`
(`stackNeed = 9472`, supports static/stack and relocatable `mmap` inputs, plus automatic `STORAGE.0`
guard installation for chained `verify_signature` calls). -/
theorem partial_hook_verify_sig
    {ρ : Nat → BitVec 64} {ps1 : PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc storageAddr libcAddr auxvPtr : BitVec 64}
    {pkBs msgBs sigBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × BitVec 64)}
    {retBool needStorageConc : Bool}
    (hag : ps1.Agrees ρ s)
    (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_verifySig ps1 entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs needStorageConc = true)
    (hpk_len : pkBs.length = 32)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool)
    (hentry : pl.symAddr publicKeyVerifySigSym = entryPc)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hlibc_eq : pl.symAddr "__libc" = libcAddr)
    (hstorage_inv : needStorageConc = false →
      (storageAddr, 1) ∈ ps1.guardedStatic →
      s.mem.read8 storageAddr = 0xff#8 ∨ s.mem.read8 storageAddr = 1#8)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (fun a => inFrozenRanges frozenRanges a = true)))
    (hpl : VerifySigPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl) :
    let ps2 := applyVerifySigHook ps1 storageAddr retBool
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧
      GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧
      (sf.mem.read8 storageAddr = 0xff#8 ∨ sf.mem.read8 storageAddr = 1#8)) s := by
  unfold checkHookPre_verifySig at hpre
  dsimp only at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrun, hexcl_b⟩, hpc_sh⟩, hlr⟩, hx2_c⟩, hx4_c⟩, hx2_val⟩, hx4_val⟩,
    hsp16⟩, hsp_ge⟩, hsp_lim⟩, _⟩, hmsg_lt⟩, hsig_lt⟩, hst_lim⟩, herr_lim⟩, hlibc_lim⟩, hauxv_lim⟩,
    hauxv_nz_b⟩, hhw_b⟩, hst_chk⟩, hrest⟩ := hpre
  cases hpk : ps1.resolvePtr Reg.x0 32 with
  | none => rw [hpk] at hrest; cases hrest
  | some pkRa =>
    cases hmsg : ps1.resolvePtr Reg.x1 msgBs.length with
    | none => rw [hpk, hmsg] at hrest; cases hrest
    | some msgRa =>
      cases hsig : ps1.resolvePtr Reg.x3 sigBs.length with
      | none => rw [hpk, hmsg, hsig] at hrest; cases hrest
      | some sigRa =>
        rw [hpk, hmsg, hsig] at hrest
        dsimp only at hrest
        simp only [Bool.and_eq_true] at hrest
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstack_rw_b, hst_rw_b⟩, herr_rw_b⟩, hpk_rd_b⟩, hmsg_rd_b⟩,
          hsig_rd_b⟩, hlibc_rd_b⟩, hauxv_rd_b⟩, hd_st_sto⟩, hd_st_err⟩, hd_sto_err⟩,
          hd_st_pk⟩, hd_sto_pk⟩, hd_err_pk⟩, hd_st_msg⟩, hd_sto_msg⟩, hd_err_msg⟩,
          hd_st_sig⟩, hd_sto_sig⟩, hd_err_sig⟩, hd_st_libc⟩, hd_sto_libc⟩, hd_err_libc⟩,
          hd_st_aux⟩, hd_sto_aux⟩, hd_err_aux⟩ := hrest
        have hrunEq : ps1.fs.status = .Running := execStatus_eq_running_of_beq hrun
        have hexcl : ps1.fs.exclFails = [] := List.isEmpty_iff.mp hexcl_b
        obtain ⟨hpk_v, _, hpk_re⟩ := resolvePtr_sound hag hpk
        obtain ⟨hmsg_v, _, hmsg_re⟩ := resolvePtr_sound hag hmsg
        obtain ⟨hsig_v, _, hsig_re⟩ := resolvePtr_sound hag hsig
        set errnoAddr : BitVec 64 := ps1.fs.tpidrEl0 - 0xa4#64
        set libcAuxvAddr : BitVec 64 := libcAddr + 8#64
        set auxvLen : Nat := (pairs.length + 1) * 16
        have hstack_v : resolvedAddrValid ps1 9472 (.static (ps1.fs.sp - 9472#64)) := by
          dsimp only [resolvedAddrValid]
          have hsub : (ps1.fs.sp - 9472#64).toNat = ps1.fs.sp.toNat - 9472 := by
            have := ps1.fs.sp.isLt
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)), BitVec.toNat_ofNat]
          omega
        have hst_v : resolvedAddrValid ps1 1 (.static storageAddr) := hst_lim
        have herr_v : resolvedAddrValid ps1 4 (.static errnoAddr) := herr_lim
        have hlibc_v : resolvedAddrValid ps1 8 (.static libcAuxvAddr) := hlibc_lim
        have hauxv_v : resolvedAddrValid ps1 auxvLen (.static auxvPtr) := hauxv_lim
        have hlibc_len : (Arm64.leBytes64 auxvPtr).length = 8 := by simp [Arm64.leBytes64]
        have hauxv_len : (encodeAuxvPairs pairs).length = auxvLen := encodeAuxvPairs_length pairs
        have hstack_map : StaticMappedIfStatic ps1 (.static (ps1.fs.sp - 9472#64)) 9472 := fun i hi => by
          have hp := checkShadowPermRw_shadow hstack_rw_b i hi
          dsimp only [ResolvedAddr.shadowEa] at hp
          rw [hp]; rfl
        have hst_map : StaticMappedIfStatic ps1 (.static storageAddr) 1 := fun i hi => by
          have hp := checkShadowPermRw_shadow hst_rw_b i hi
          dsimp only [ResolvedAddr.shadowEa] at hp
          rw [hp]; rfl
        have herr_map : StaticMappedIfStatic ps1 (.static errnoAddr) 4 := fun i hi => by
          have hp := checkShadowPermRw_shadow herr_rw_b i hi
          dsimp only [ResolvedAddr.shadowEa] at hp
          rw [hp]; rfl
        have hpk_map : StaticMappedIfStatic ps1 pkRa 32 := by
          cases pkRa with
          | static a => exact fun i hi => checkShadowReadableBytes_mapped hpk_rd_b i (hpk_len.symm ▸ hi)
          | rel _ _ _ => trivial
        have hmsg_map : StaticMappedIfStatic ps1 msgRa msgBs.length := by
          cases msgRa with
          | static a => exact fun i hi => checkShadowReadableBytes_mapped hmsg_rd_b i hi
          | rel _ _ _ => trivial
        have hsig_map : StaticMappedIfStatic ps1 sigRa sigBs.length := by
          cases sigRa with
          | static a => exact fun i hi => checkShadowReadableBytes_mapped hsig_rd_b i hi
          | rel _ _ _ => trivial
        have hlibc_map : StaticMappedIfStatic ps1 (.static libcAuxvAddr) 8 := fun i hi =>
          checkShadowReadableBytes_mapped hlibc_rd_b i (hlibc_len.symm ▸ hi)
        have hauxv_map : StaticMappedIfStatic ps1 (.static auxvPtr) auxvLen := fun i hi =>
          checkShadowReadableBytes_mapped hauxv_rd_b i (hauxv_len.symm ▸ hi)
        have hstorage_val : s.mem.read8 storageAddr = 0xff#8 ∨ s.mem.read8 storageAddr = 1#8 := by
          cases hnc : needStorageConc with
          | true =>
            rw [hnc] at hst_chk
            simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hst_chk
            have hmp0 : (ps1.fs.mem.perm (storageAddr + BitVec.ofNat 64 0)).mapped = true := hst_map 0 (by omega)
            have hcor := resolved_byte_corresp hag.mem hst_v (k := 0) (by omega) (Or.inl hmp0)
            have hbt := hcor.2.2.2.2 hmp0
            simp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa, BitVec.add_zero,
              PartialFastState.getMemTag] at hbt
            rw [hst_chk.1] at hbt
            rw [hbt]; exact hst_chk.2
          | false =>
            rw [hnc] at hst_chk
            simp only [Bool.false_eq_true, ↓reduceIte] at hst_chk
            obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hst_chk
            simp only [Bool.and_eq_true, beq_iff_eq] at hp_eq
            rcases p with ⟨pa, pl_len⟩
            dsimp only at hp_eq
            obtain ⟨rfl, rfl⟩ := hp_eq
            exact hstorage_inv hnc hp_mem
        have hauxv_nz : ∀ p ∈ pairs, p.1 ≠ 0#64 := fun p hp => by
          have h1 := List.all_eq_true.mp hauxv_nz_b p hp
          simpa [bne_iff_ne] using h1
        have hhw_bit : (lookupAuxvFirst pairs 16#64 &&& 2228224#64) ≠ 0#64 := by
          simpa [bne_iff_ne] using hhw_b
        have hreach := hook_verify_sig_stepReaches
          (s0 := s) (pl := pl) (frozenDom := inFrozenRanges frozenRanges)
          (pkPtr := pkRa.realEa ρ) (msgPtr := msgRa.realEa ρ)
          (sigPtr := sigRa.realEa ρ) (auxvPtr := auxvPtr)
          (pk := ⟨⟨pkBs, hpk_len⟩⟩) (msgBs := msgBs) (sigBs := sigBs) (pairs := pairs)
          (by rw [← hag.status, hrunEq])
          (by rw [← hag.pc, hpc_sh, hentry])
          (by rw [← hag.sp]; exact hsp16)
          (by rw [← hag.sp]; exact hsp_ge)
          hpk_re.symm hmsg_re.symm
          (by rw [← readReg64_eq_of_conc hag hx2_c, hx2_val])
          hsig_re.symm
          (by rw [← readReg64_eq_of_conc hag hx4_c, hx4_val])
          (resolved_realEa_noWrap hag.mem hpk_v)
          hmsg_lt hsig_lt
          (resolved_realEa_noWrap hag.mem hmsg_v)
          (resolved_realEa_noWrap hag.mem hsig_v)
          hauxv_nz
          (resolved_realEa_noWrap hag.mem hauxv_v)
          hhw_bit
          (by rw [← hag.sp]; exact checkShadowPermRw_sound hag.mem hstack_v hstack_rw_b)
          (by rw [hstorage_eq]; exact checkShadowPermRw_sound hag.mem hst_v hst_rw_b)
          (by rw [hstorage_eq]; exact hstorage_val)
          (by rw [← hag.tpidrEl0]; exact checkShadowPermRw_sound hag.mem herr_v herr_rw_b)
          (checkShadowReadableBytes_sound hag.mem (hpk_len.symm ▸ hpk_v) hpk_rd_b)
          (checkShadowReadableBytes_sound hag.mem hmsg_v hmsg_rd_b)
          (checkShadowReadableBytes_sound hag.mem hsig_v hsig_rd_b)
          (by rw [hlibc_eq]; exact checkShadowReadableBytes_sound hag.mem (hlibc_len.symm ▸ hlibc_v) hlibc_rd_b)
          (checkShadowReadableBytes_sound hag.mem (hauxv_len.symm ▸ hauxv_v) hauxv_rd_b)
          (fun hst => by
            rw [← hag.sp, hstorage_eq] at hst
            exact resolvedDisjoint_sound hag.mem hstack_v hst_v hstack_map hst_map hd_st_sto
              storageAddr hst (inRange_one_eq.mpr rfl))
          (fun a hst => by
            rw [← hag.sp] at hst; rw [← hag.tpidrEl0]
            exact resolvedDisjoint_sound hag.mem hstack_v herr_v hstack_map herr_map hd_st_err a hst)
          (fun herr => by
            rw [← hag.tpidrEl0, hstorage_eq] at herr
            exact resolvedDisjoint_sound hag.mem hst_v herr_v hst_map herr_map hd_sto_err
              storageAddr (inRange_one_eq.mpr rfl) herr)
          (fun a hw => by
            rcases hw with hst | heq_s | herr
            · rw [← hag.sp] at hst
              exact resolvedDisjoint_sound hag.mem hstack_v hpk_v hstack_map hpk_map hd_st_pk a hst
            · rw [heq_s, hstorage_eq]
              exact resolvedDisjoint_sound hag.mem hst_v hpk_v hst_map hpk_map hd_sto_pk
                storageAddr (inRange_one_eq.mpr rfl)
            · rw [← hag.tpidrEl0] at herr
              exact resolvedDisjoint_sound hag.mem herr_v hpk_v herr_map hpk_map hd_err_pk a herr)
          (fun a hw => by
            rcases hw with hst | heq_s | herr
            · rw [← hag.sp] at hst
              exact resolvedDisjoint_sound hag.mem hstack_v hmsg_v hstack_map hmsg_map hd_st_msg a hst
            · rw [heq_s, hstorage_eq]
              exact resolvedDisjoint_sound hag.mem hst_v hmsg_v hst_map hmsg_map hd_sto_msg
                storageAddr (inRange_one_eq.mpr rfl)
            · rw [← hag.tpidrEl0] at herr
              exact resolvedDisjoint_sound hag.mem herr_v hmsg_v herr_map hmsg_map hd_err_msg a herr)
          (fun a hw => by
            rcases hw with hst | heq_s | herr
            · rw [← hag.sp] at hst
              exact resolvedDisjoint_sound hag.mem hstack_v hsig_v hstack_map hsig_map hd_st_sig a hst
            · rw [heq_s, hstorage_eq]
              exact resolvedDisjoint_sound hag.mem hst_v hsig_v hst_map hsig_map hd_sto_sig
                storageAddr (inRange_one_eq.mpr rfl)
            · rw [← hag.tpidrEl0] at herr
              exact resolvedDisjoint_sound hag.mem herr_v hsig_v herr_map hsig_map hd_err_sig a herr)
          (fun a hw => by
            rw [hlibc_eq]
            rcases hw with hst | heq_s | herr
            · rw [← hag.sp] at hst
              exact resolvedDisjoint_sound hag.mem hstack_v hlibc_v hstack_map hlibc_map hd_st_libc a hst
            · rw [heq_s, hstorage_eq]
              exact resolvedDisjoint_sound hag.mem hst_v hlibc_v hst_map hlibc_map hd_sto_libc
                storageAddr (inRange_one_eq.mpr rfl)
            · rw [← hag.tpidrEl0] at herr
              exact resolvedDisjoint_sound hag.mem herr_v hlibc_v herr_map hlibc_map hd_err_libc a herr)
          (fun a hw => by
            rcases hw with hst | heq_s | herr
            · rw [← hag.sp] at hst
              exact resolvedDisjoint_sound hag.mem hstack_v hauxv_v hstack_map hauxv_map hd_st_aux a hst
            · rw [heq_s, hstorage_eq]
              exact resolvedDisjoint_sound hag.mem hst_v hauxv_v hst_map hauxv_map hd_sto_aux
                storageAddr (inRange_one_eq.mpr rfl)
            · rw [← hag.tpidrEl0] at herr
              exact resolvedDisjoint_sound hag.mem herr_v hauxv_v herr_map hauxv_map hd_err_aux a herr)
          hag.mem.userVa hag.sigInv hfrozen hns_svc hpl hctx
        refine stepReaches_mono ?_ hreach
        intro sf ⟨hpost, hx0_out, hst_out⟩
        rw [hspec] at hx0_out
        rw [hstorage_eq] at hst_out
        have hpostP := stage1HookPost_to_partial hpost
        have ⟨hag0, hgm0⟩ := applyHookReturn_agrees hag hgm hpostP hrunEq hexcl hlr 9472 hsp_ge
          [] [(Reg.x0, if retBool then 1#64 else 0#64)]
          [(storageAddr, 1), (errnoAddr, 4)]
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · dsimp only; unfold USER_VA_LIMIT at hst_lim; omega
            · rcases List.mem_singleton.mp hp' with rfl; dsimp only; unfold USER_VA_LIMIT at herr_lim; omega)
          (fun _ hp => nomatch hp)
          (fun _ hp => nomatch hp)
          (fun _ hp => nomatch hp)
          (fun a _ _ _ hw => by
            rcases hw with hst | heq_s | herr
            · rw [← hag.sp] at hst
              exact Or.inl ((stackRange_iff_bounds hsp_ge).mp hst)
            · rw [heq_s, hstorage_eq]
              exact Or.inr (Or.inl ⟨(storageAddr, 1), List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩)
            · rw [← hag.tpidrEl0] at herr
              have hb := inRange_bounds_of_noWrap (resolved_realEa_noWrap hag.mem herr_v) herr
              exact Or.inr (Or.inl ⟨(errnoAddr, 4), List.mem_cons_of_mem _ (List.mem_singleton_self _),
                hb.1, hb.2⟩))
          (fun r hr hact off hoff hw => by
            rcases hw with hst | heq_s | herr
            · rw [← hag.sp] at hst
              exact False.elim (inRange_static_disj_activeMmap hag.mem hstack_v hstack_map hr hact hoff hst)
            · rw [hstorage_eq] at heq_s
              exact False.elim (inRange_static_disj_activeMmap hag.mem hst_v hst_map hr hact hoff
                (inRange_one_eq.mpr heq_s))
            · rw [← hag.tpidrEl0] at herr
              exact False.elim (inRange_static_disj_activeMmap hag.mem herr_v herr_map hr hact hoff herr))
          (fun p hp => by
            rcases List.mem_singleton.mp hp with rfl
            exact ⟨by dsimp only; decide, by dsimp only; decide, hx0_out⟩)
        -- Guarding `(storageAddr, 1)` preserves `Agrees` (definitionally identical fields except `guardedStatic`)
        -- and `GuardedStaticMapped`.
        have hag_final : (applyVerifySigHook ps1 storageAddr retBool).Agrees ρ sf := by
          unfold applyVerifySigHook
          exact agrees_withGuardedStatic hag0
        have hgm_final : GuardedStaticMapped (applyVerifySigHook ps1 storageAddr retBool) := by
          unfold applyVerifySigHook
          refine guardedStaticMapped_withGuardedStatic_add hgm0 hst_lim (fun a ha => ?_)
          have ha_eq : a = storageAddr := BitVec.eq_of_toNat_eq (by omega)
          subst ha_eq
          rw [applyHookReturn_mem_eq_of_nil]
          simpa only [BitVec.add_zero] using hst_map 0 (by omega)
        exact ⟨hag_final, hgm_final, hpost.keepsFrozen, hst_out⟩

/-! ## 5. Unified `PartialExecInv` Across Interleaved Chunks & Stage-1 Hooks -/

/-- Side invariant for `sha512::sha3_hwcap::STORAGE.0` threaded when guarded. -/
@[expose] def StorageGuardInv (storageAddr? : Option (BitVec 64))
    (ps : PartialFastState) (s : State) : Prop :=
  match storageAddr? with
  | none => True
  | some sa =>
    (sa, 1) ∈ ps.guardedStatic →
      s.mem.read8 sa = 0xff#8 ∨ s.mem.read8 sa = 1#8

/-- Unified concrete-state invariant threaded across interleaved partial chunks (`C*.lean`)
and verified Stage-1 Hoare hooks (`H*.lean`) inside a single `Call<k>.lean` proof. -/
@[expose] def PartialExecInv (s0 : State) (storageAddr? : Option (BitVec 64))
    (ps : PartialFastState) (s : State) : Prop :=
  (∃ ρ : Nat → BitVec 64, ps.Agrees ρ s) ∧
  GuardedStaticMapped ps ∧
  s0.mem.KeepsFrozen s.mem ∧
  StorageGuardInv storageAddr? ps s

private theorem keepsFrozen_trans {m0 m1 m2 : Memory}
    (h01 : m0.KeepsFrozen m1) (h12 : m1.KeepsFrozen m2) : m0.KeepsFrozen m2 := by
  intro a hf
  obtain ⟨hr1, hp1, hv1⟩ := h01 a hf
  have hf1 : m1.Frozen a := by
    unfold Mem.Frozen at hf ⊢
    rw [hp1]; exact hf
  obtain ⟨hr2, hp2, hv2⟩ := h12 a hf1
  exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩

theorem partialExecInv_storage_of_guardedPreserved
    {s0 s1 s2 : State} {ps1 ps2 : PartialFastState} {storageAddr? : Option (BitVec 64)}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hgs_eq : ps2.guardedStatic = ps1.guardedStatic)
    (hgp : GuardedPreserved ps1.guardedStatic s1.mem s2.mem) :
    StorageGuardInv storageAddr? ps2 s2 := by
  cases storageAddr? with
  | none => trivial
  | some sa =>
    intro hmem
    rw [hgs_eq] at hmem
    have hcell := hgp (sa, 1) hmem sa (by dsimp only; exact ⟨Nat.le_refl _, by omega⟩)
    have hread : s2.mem.read8 sa = s1.mem.read8 sa := by simp only [Mem.read8, hcell]
    rw [hread]
    exact hinv.2.2.2 hmem

/-- Advance `PartialExecInv` across a `StaticSecret::diffie_hellman` hook step. -/
theorem partialExecInv_step_dh
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs pkBs expectedOut : List (BitVec 8)}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_dh ps1 entryPc frozenRanges skBs pkBs expectedOut = true)
    (happly : applyDhHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = expectedOut)
    (hentry : pl.symAddr x25519DiffieHellmanSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (fun a => inFrozenRanges frozenRanges a = true)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl))
    (hpl : Curve25519Placement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 := by
  obtain ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ := hinv
  obtain ⟨hfrozen, hns, hctx⟩ := hcarve hkf
  have hgs_eq : ps2.guardedStatic = ps1.guardedStatic := by
    unfold applyDhHook at happly
    cases hsret : ps1.resolvePtr Reg.x8 32 with
    | none => rw [hsret] at happly; nomatch happly
    | some sr =>
      rw [hsret] at happly; injection happly with h; subst h
      rfl
  refine stepReaches_mono ?_
    (partial_hook_x25519_dh hag hgm hpre happly hspec hentry hfrozen hns hpl hctx)
  intro sf ⟨hag', hgm', hkf', hgp⟩
  exact ⟨⟨ρ, hag'⟩, hgm', keepsFrozen_trans hkf hkf',
    partialExecInv_storage_of_guardedPreserved ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ hgs_eq hgp⟩

/-- Advance `PartialExecInv` across a `PrivateKey::derive_public_key_bytes` hook step. -/
theorem partialExecInv_step_derivePk
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs expectedOut : List (BitVec 8)}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_derivePk ps1 entryPc frozenRanges skBs expectedOut = true)
    (happly : applyDerivePkHook ps1 expectedOut = some ps2)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = expectedOut)
    (hentry : pl.symAddr derivePublicKeyBytesSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (fun a => inFrozenRanges frozenRanges a = true)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)))
    (hpl : Curve25519Placement pl)
    (hplExtra : ProtocolPlacementExtra pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 := by
  obtain ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ := hinv
  obtain ⟨hfrozen, hns, hctx⟩ := hcarve hkf
  have hgs_eq : ps2.guardedStatic = ps1.guardedStatic := by
    unfold applyDerivePkHook at happly
    cases hsret : ps1.resolvePtr Reg.x8 32 with
    | none => rw [hsret] at happly; nomatch happly
    | some sr =>
      rw [hsret] at happly; injection happly with h; subst h
      rfl
  refine stepReaches_mono ?_
    (partial_hook_derive_pk hag hgm hpre happly hspec hentry hfrozen hns hpl hplExtra hctx)
  intro sf ⟨hag', hgm', hkf', hgp⟩
  exact ⟨⟨ρ, hag'⟩, hgm', keepsFrozen_trans hkf hkf',
    partialExecInv_storage_of_guardedPreserved ⟨⟨ρ, hag⟩, hgm, hkf, hst⟩ hgs_eq hgp⟩

/-- Advance `PartialExecInv` across a `PublicKey::verify_signature` hook step. -/
theorem partialExecInv_step_verifySig
    {s0 s1 : State} {ps1 ps2 : PartialFastState}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc storageAddr libcAddr auxvPtr : BitVec 64}
    {pkBs msgBs sigBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × BitVec 64)}
    {retBool needStorageConc : Bool}
    (hinv : PartialExecInv s0 (some storageAddr) ps1 s1)
    (hpre : checkHookPre_verifySig ps1 entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs needStorageConc = true)
    (happly : applyVerifySigHook ps1 storageAddr retBool = ps2)
    (hpk_len : pkBs.length = 32)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool)
    (hentry : pl.symAddr publicKeyVerifySigSym = entryPc)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hlibc_eq : pl.symAddr "__libc" = libcAddr)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (fun a => inFrozenRanges frozenRanges a = true)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl))
    (hpl : VerifySigPlacement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 (some storageAddr) ps2) s1 := by
  subst happly
  obtain ⟨⟨ρ, hag⟩, hgm, hkf, hst_in⟩ := hinv
  obtain ⟨hfrozen, hns, hctx⟩ := hcarve hkf
  refine stepReaches_mono ?_
    (partial_hook_verify_sig hag hgm hpre hpk_len hspec hentry hstorage_eq hlibc_eq
      (fun _ hmem => hst_in hmem) hfrozen hns hpl hctx)
  intro sf ⟨hag', hgm', hkf', hst_out⟩
  exact ⟨⟨ρ, hag'⟩, hgm', keepsFrozen_trans hkf hkf', fun _ => hst_out⟩

/-- Polymorphic-ELF memory transfer: any two `ElfImage`s validating the same `fs : ElfFullSpecPlaced`
(`hv1 : ElfFullValidPlaced elf1 fs`, `hv2 : ElfFullValidPlaced elf2 fs`) load to identical initial
`Arm64.Memory` under `pinputs`, allowing per-mutant `Stage1Carve` theorems (proved on the concrete
`mutantCliElfImage`) to transfer cleanly onto polymorphic `{elf : ElfImage}` in `Call<k>.lean`. -/
theorem loadMem_eq_of_elfFullValidPlaced
    {elf1 elf2 : ElfImage} {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {fs0 : FastState.FastState} {s1 : State}
    (hv1 : ElfFullSpecPlaced.ElfFullValidPlaced elf1 fs)
    (hv2 : ElfFullSpecPlaced.ElfFullValidPlaced elf2 fs)
    (hinit_h : PlacedExecCore.initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs = some fs0)
    (hload1 : elf1.loadState pinputs = .ok s1) :
    ∃ s2 : State, elf2.loadState pinputs = .ok s2 ∧ s2.mem = s1.mem := by
  have hinit1 : PlacedExecCore.initFastStateFromBasePlacedProcess elf1
      (prebuiltOfFullPlaced fs) pinputs = some fs0 := by
    rw [ElfFullSpecPlacedCore.initFastStateFromBasePlacedProcess_congr
      (e1 := elf1) (e2 := headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs
      hv1.entry_eq hv1.phdrVaddr_eq hv1.phent_eq hv1.phnum_eq hv1.brkStart_eq, hinit_h]
  have hinit2 : PlacedExecCore.initFastStateFromBasePlacedProcess elf2
      (prebuiltOfFullPlaced fs) pinputs = some fs0 := by
    rw [ElfFullSpecPlacedCore.initFastStateFromBasePlacedProcess_congr
      (e1 := elf2) (e2 := headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs
      hv2.entry_eq hv2.phdrVaddr_eq hv2.phent_eq hv2.phnum_eq hv2.brkStart_eq, hinit_h]
  obtain ⟨s1', hload1', hag1, _⟩ :=
    InitPlacedSound.initFastStateFromBasePlacedProcess_sound
      (PrebuildPlaced.prebuildElfPlaced_sound hv1.prebuild_eq) hinit1
  obtain ⟨s2, hload2, hag2, _⟩ :=
    InitPlacedSound.initFastStateFromBasePlacedProcess_sound
      (PrebuildPlaced.prebuildElfPlaced_sound hv2.prebuild_eq) hinit2
  have hs1 : s1' = s1 := Except.ok.inj (hload1'.symm.trans hload1)
  subst s1'
  refine ⟨s2, hload2, ?_⟩
  cases hm1 : s1.mem with
  | mk c1 =>
    cases hm2 : s2.mem with
    | mk c2 =>
      congr 1
      funext a
      have h1 := hag1.mem a
      have h2 := hag2.mem a
      rw [hm1] at h1; rw [hm2] at h2
      exact h2.symm.trans h1

end Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge

end
