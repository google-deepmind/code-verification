/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Defs

/-!
# Transparent `execve(2)` Stack Layout & `td->tid` Startup Contracts (`StartupCli.Defs`)

Shared `@[expose]` definitions and `AbiSpec` contracts for
[LibsignalBinary](../../../../README.md):
1. `TransparentExecveStackLayout`: transparent (`@[expose]`) `execve(2)` initial stack layout
   matching `Arm64.Process.buildInitialStack` byte-for-byte, exposing the 8-byte top-of-stack
   zero sentinel (`List.replicate 8 0#8`) and packed `argv` C-string addresses without engine edits.
2. `initTpTidSpec`, `staticInitTlsTidSpec`, `initLibcTidSpec`, `startCTidSpec`, and `startTidSpec`:
   `MuslRust` CRT startup contracts persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid`)
   alongside `tpidrOwn .discarded tp`, `ErrnoOwn`, and `LibcPostInitCtx`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.Defs

open Arm64
open Arm64.Process (ProcessInputs alignUp16 packCStringList)
open Carbon (Dfrac SepProp SepPersistent AbiSpec emp ptsTo ptsToU64 ptsToU32 tpidrOwn)
open Carbon.ObjLink (LinkPlacement BssDataAtomInit)
open Carbon.Process (platformCStringBytes execveEnvpPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (ErrnoOwn LibcPostInitCtx libcAtom sysinfoAtom
  default_stacksizeAtom main_tlsAtom builtin_tlsAtom
  initLibcRustGlobalsInit initLibcRustGlobalsPost stage2StackNeed)
open VerifiedLibraries.MuslRust.Pure (pthreadPrefixBytes builtinTlsBytes copyTlsTp8)
open LibsignalBinary.Proofs.Runtime.Defs (cstrPaddedPtsTo)

/-! ## 1. Transparent `execve(2)` Stack Geometry & `TransparentExecveStackLayout` -/

/-- Total byte length of NUL-terminated byte strings in `strs`. -/
@[expose] def cstrTotalBytes : List (List (BitVec 8)) → Nat
  | [] => 0
  | s :: ss => (s.length + 1) + cstrTotalBytes ss

/-- Concatenated NUL-terminated byte strings for `strs`. -/
@[expose] def cstrFlatBytes : List (List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | s :: ss => (s ++ [0#8]) ++ cstrFlatBytes ss

/-- Virtual addresses of each NUL-terminated string when packed sequentially from `baseAddr + off`. -/
@[expose] def cstrAddrsFrom (baseAddr : BitVec 64) (off : Nat) :
    List (List (BitVec 8)) → List (BitVec 64)
  | [] => []
  | s :: ss => (baseAddr + BitVec.ofNat 64 off) :: cstrAddrsFrom baseAddr (off + (s.length + 1)) ss

/-- Byte length of the upper string/seed/platform block `[infoBase, stackTop)` before 16B align. -/
@[expose] def transparentUpperRawLen (inputs : ProcessInputs) : Nat :=
  platformCStringBytes.length +
  inputs.argv.foldl (fun n s => n + s.length + 1) 0 +
  inputs.envp.foldl (fun n s => n + s.length + 1) 0 +
  (inputs.execfn ++ [0#8]).length + (List.replicate 8 0#8).length

/-- Total byte length `16 + alignUp16 (transparentUpperRawLen inputs)` of `[infoBase, stackTop)`. -/
@[expose] def transparentInfoLen (inputs : ProcessInputs) : Nat :=
  16 + alignUp16 (transparentUpperRawLen inputs)

/-- Natural-number start `stackTop - transparentInfoLen inputs` of the upper info block. -/
@[expose] def transparentInfoBaseNat (inputs : ProcessInputs) : Nat :=
  inputs.init.stackTop.toNat - transparentInfoLen inputs

/-- Base address of the upper info block (also the `AT_RANDOM` 16-byte buffer address). -/
@[expose] def transparentRandomAddr (inputs : ProcessInputs) : BitVec 64 :=
  BitVec.ofNat 64 (transparentInfoBaseNat inputs)

/-- Address of the `"aarch64\0"` `AT_PLATFORM` string in the initial stack frame. -/
@[expose] def transparentPlatformAddr (inputs : ProcessInputs) : BitVec 64 :=
  transparentRandomAddr inputs +
    BitVec.ofNat 64 (16 + (alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs))

/-- Base address of the packed `argv` C-strings in the initial stack frame. -/
@[expose] def transparentArgvStrBase (inputs : ProcessInputs) : BitVec 64 :=
  transparentPlatformAddr inputs + 8#64

/-- Deterministic `argv[0..argc-1]` C-string pointers placed on the initial stack. -/
@[expose] def transparentArgvAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  (packCStringList (transparentArgvStrBase inputs) inputs.argv).2.2

/-- Base address of the packed `envp` C-strings in the initial stack frame. -/
@[expose] def transparentEnvpStrBase (inputs : ProcessInputs) : BitVec 64 :=
  transparentArgvStrBase inputs +
    BitVec.ofNat 64 (packCStringList (transparentArgvStrBase inputs) inputs.argv).1

/-- Deterministic `envp[0..envc-1]` C-string pointers placed on the initial stack. -/
@[expose] def transparentEnvpAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  (packCStringList (transparentEnvpStrBase inputs) inputs.envp).2.2

/-- Deterministic `AT_EXECFN` C-string pointer placed on the initial stack. -/
@[expose] def transparentExecfnAddr (inputs : ProcessInputs) : BitVec 64 :=
  transparentEnvpStrBase inputs +
    BitVec.ofNat 64 (packCStringList (transparentEnvpStrBase inputs) inputs.envp).1

/-- Fixed 18 non-null Linux AArch64 auxiliary-vector `(tag, val)` entries emitted by `Loader`. -/
@[expose] def transparentFixedAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  [ (Arm64.Process.AuxvTag.phdr,     phdrAddr)
  , (Arm64.Process.AuxvTag.phent,    BitVec.ofNat 64 phent)
  , (Arm64.Process.AuxvTag.phnum,    BitVec.ofNat 64 phnum)
  , (Arm64.Process.AuxvTag.pagesz,   BitVec.ofNat 64 Obj.pageSize)
  , (Arm64.Process.AuxvTag.base,     0#64)
  , (Arm64.Process.AuxvTag.flags,    0#64)
  , (Arm64.Process.AuxvTag.entry,    entryAddr)
  , (Arm64.Process.AuxvTag.uid,      inputs.init.auxv.uid)
  , (Arm64.Process.AuxvTag.euid,     inputs.init.auxv.euid)
  , (Arm64.Process.AuxvTag.gid,      inputs.init.auxv.gid)
  , (Arm64.Process.AuxvTag.egid,     inputs.init.auxv.egid)
  , (Arm64.Process.AuxvTag.platform, transparentPlatformAddr inputs)
  , (Arm64.Process.AuxvTag.hwcap,    inputs.init.auxv.hwcap)
  , (Arm64.Process.AuxvTag.clktck,   100#64)
  , (Arm64.Process.AuxvTag.secure,   inputs.init.auxv.secure)
  , (Arm64.Process.AuxvTag.random,   transparentRandomAddr inputs)
  , (Arm64.Process.AuxvTag.hwcap2,   inputs.init.auxv.hwcap2)
  , (Arm64.Process.AuxvTag.execfn,   transparentExecfnAddr inputs) ]

/-- All non-null `(tag, val)` auxiliary-vector entries preceding the terminal `(AT_NULL, 0)` pair. -/
@[expose] def transparentAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  transparentFixedAuxvEntries inputs phdrAddr phent phnum entryAddr ++ inputs.init.auxv.extra

/-- Number of 64-bit words in the `[sp, infoBase)` descriptor table (always even). -/
@[expose] def transparentTableWordCount (inputs : ProcessInputs) : Nat :=
  let unpadded := 3 + inputs.argv.length + inputs.envp.length +
    2 * (19 + inputs.init.auxv.extra.length)
  if unpadded % 2 == 0 then unpadded else unpadded + 1

/-- Natural-number initial stack pointer `sp` built by `buildInitialStack`. -/
@[expose] def transparentInitialSpNat (inputs : ProcessInputs) : Nat :=
  transparentInfoBaseNat inputs - 8 * transparentTableWordCount inputs

/-- Initial 16-byte-aligned user stack pointer `sp` built by `buildInitialStack`. -/
@[expose] def transparentInitialSp (inputs : ProcessInputs) : BitVec 64 :=
  BitVec.ofNat 64 (transparentInitialSpNat inputs)

/-- Sequence of 64-bit table words at `[sp, infoBase)`. -/
@[expose] def transparentTableWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 64) :=
  let hdr := [BitVec.ofNat 64 inputs.argv.length] ++ transparentArgvAddrs inputs ++ [0#64] ++
    transparentEnvpAddrs inputs ++ [0#64]
  let auxPairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++ [(Arm64.Process.AuxvTag.null, 0#64)]
  let auxWords := auxPairs.flatMap fun (t, v) => [t, v]
  let unpadded := hdr ++ auxWords
  if unpadded.length % 2 == 0 then unpadded else unpadded ++ [0#64]

/-- Upper info-block byte payload at `[infoBase, stackTop)`. -/
@[expose] def transparentInfoBytes (inputs : ProcessInputs) : List (BitVec 8) :=
  let raw := transparentUpperRawLen inputs
  let pad := alignUp16 raw - raw
  let argvBytes := (packCStringList (transparentArgvStrBase inputs) inputs.argv).2.1
  let envpBytes := (packCStringList (transparentEnvpStrBase inputs) inputs.envp).2.1
  inputs.init.auxv.randomBytes ++ List.replicate pad 0#8 ++
    platformCStringBytes ++ argvBytes ++ envpBytes ++
    (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8

/-- Complete initialized byte payload at `[sp, stackTop)` built by `buildInitialStack`. -/
@[expose] def transparentFrameBytes (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 8) :=
  (transparentTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8) ++
    transparentInfoBytes inputs

/-- User `argv[1..argc-1]` `(argPtr, argBytes)` pairs placed on the initial stack. -/
@[expose] def transparentArgvPairs (inputs : ProcessInputs) : List (BitVec 64 × List (BitVec 8)) :=
  ((transparentArgvAddrs inputs).zip inputs.argv).drop 1

/-- Persistent `.discarded` ownership of an `argv` pointer slice paired with `(argPtr, arg)`
    7-byte-padded C-string descriptors (`cstrPaddedPtsTo`). -/
@[expose] def ArgvCstrsOwn (argvPtr : BitVec 64) :
    List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (argPtr, arg) :: rest =>
    (∃ₛ pad : List (BitVec 8),
      ptsToU64 argvPtr .discarded argPtr ∗
      cstrPaddedPtsTo argPtr .discarded arg pad) ∗
    ArgvCstrsOwn (argvPtr + 8#64) rest

instance instSepPersistentArgvCstrsOwn (argvPtr : BitVec 64)
    (pairs : List (BitVec 64 × List (BitVec 8))) :
    SepPersistent (ArgvCstrsOwn argvPtr pairs) := by
  induction pairs generalizing argvPtr with
  | nil => unfold ArgvCstrsOwn; infer_instance
  | cons p rest ih =>
    rcases p with ⟨argPtr, arg⟩
    have _ := ih (argvPtr + 8#64)
    unfold ArgvCstrsOwn
    infer_instance

/-- Transparent persistent separation-logic layout of the initial Linux AArch64 `execve(2)`
    user stack frame `[sp, stackTop)` populated by `ElfImage.loadState`. -/
@[expose] def TransparentExecveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : SepProp :=
  ⌜inputs.Valid ∧ sp = transparentInitialSp inputs⌝ ∗
    ptsTo sp .discarded (transparentFrameBytes inputs phdrAddr phent phnum entryAddr)

instance instSepPersistentTransparentExecveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    SepPersistent (TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr) := by
  unfold TransparentExecveStackLayout; infer_instance

/-! ## 2. `td->tid`-Persisting `MuslRust` Startup Contracts -/

/-- AAPCS64 contract for `__init_tp(td)` (`stackNeed := 32`) persisting
    `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid = SIM_TID`) alongside
    `tpidrOwn .discarded tp` and `ErrnoOwn`. -/
@[expose] def initTpTidSpec (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 .full tdBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun rb rb' =>
    let tp := rb.x0 + 0xc8#64
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
    ErrnoOwn ∗
    ptsTo (pl.symAddr "__libc") .full (Carbon.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

theorem initTpTidSpec_frameX16 (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) :
    (initTpTidSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem initTpTidSpec_frameX30 (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) :
    (initTpTidSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `struct __libc` byte image after `static_init_tls` writes `tls_head = mainTlsAddr` (`+0x10`),
    `tls_cnt = 1` (`+0x28`), and `(tls_size = 0x140, tls_align = 8)` (`+0x18..0x28`). -/
@[expose] def tlsLibcSetup (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  Carbon.Pure.writeSlice
    (Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr))
      0x28 (leBytes64 1#64))
    0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)

/-- `struct __libc` byte image after `static_init_tls` + `__init_tp` (`can_do_threads = 1` at `+0x0`). -/
@[expose] def tlsLibcOut (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  Carbon.Pure.writeSlice (tlsLibcSetup mainTlsAddr libcBs) 0 [1#8]

/-- AAPCS64 contract for `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`) persisting
    `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid = 1#32`). -/
@[expose] def staticInitTlsTidSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜48 ≤ auxBytes.length ∧
      rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48 ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    BssDataAtomInit main_tlsAtom pl ∗
    BssDataAtomInit builtin_tlsAtom pl ∗
    tpidrOwn .full oldTp
  post := fun rb _ =>
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full
      (tlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

theorem staticInitTlsTidSpec_frameX16 (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) :
    (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
      auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
      stackSzBs libcBs sysinfoDq sysinfoBs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem staticInitTlsTidSpec_frameX30 (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) :
    (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
      auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
      stackSzBs libcBs sysinfoDq sysinfoBs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed = 496`) over
    `TransparentExecveStackLayout`, persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32`. -/
@[expose] def initLibcTidSpec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 496
  pre := fun rb =>
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧
      rb.x1 = transparentArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48⌝ ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsInit pl ∗
    tpidrOwn .full oldTp
  post := fun _ _ =>
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsPost pl sp0 inputs

theorem initLibcTidSpec_frameX16 (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) :
    (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      phdrBytes tdataBytes oldTp).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem initLibcTidSpec_frameX30 (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) :
    (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      phdrBytes tdataBytes oldTp).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Non-returning contract for `_start_c` (`rb.x0 = sp0`, `rb.sp = sp0`) over
    `TransparentExecveStackLayout`. -/
@[expose] def startCTidSpec (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (sInit sFini : Nat) (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (stage2StackNeed sInit mainSpec.stackNeed sFini)
  pre := fun rb =>
    ⌜rb.x0 = sp0 ∧ rb.sp = sp0⌝ ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

/-- Non-returning contract for `_start` (`rb.sp = sp0`) over `TransparentExecveStackLayout`. -/
@[expose] def startTidSpec (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (sInit sFini : Nat) (initLibcSpec mainSpec : AbiSpec)
    (preInit R : SepProp) : AbiSpec where
  stackNeed := max (48 + initLibcSpec.stackNeed) (stage2StackNeed sInit mainSpec.stackNeed sFini)
  pre := fun rb =>
    ⌜rb.sp = sp0⌝ ∗
    TransparentExecveStackLayout sp0 inputs phdrAddr phent phnum entryAddr ∗ preInit ∗ R
  post := fun _ _ => ⌜False⌝

end LibsignalBinary.Proofs.Runtime.StartupCli.Defs
