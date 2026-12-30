/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookIo
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
import LibsignalBinary.Proofs.Runtime.PanicHook.EnvStr
import GeneratedLean.VDec.CliV5PhGetenvDecomp
import GeneratedLean.VDec.CliV5PhUnixGetenvDecomp

/-!
# Environment Lookup & Backtrace-Style Leaves for `panic_with_hook` (`Cli.LinkPanicHookEnv`)

ProofLib V5 (`v0.92.0`) verification of the environment-variable lookup chain used by
`std::panicking::default_hook` under an empty `environ` in [LibsignalBinary](../../../README.md):
1. `core::ffi::c_str::CStr::from_bytes_with_nul` (delegated to `Runtime.PanicHook.EnvStr`),
2. Musl `__strchrnul` (delegated to `Runtime.PanicHook.EnvStr`),
3. Musl `getenv` on `EmptyEnviron` (Tier-0 `MidProg` over `CliV5PhGetenvDecomp`),
4. `std::sys::env::unix::getenv::{{closure}}` (Tier-0 `MidProg` over `CliV5PhUnixGetenvDecomp`),
5. `std::panic::get_backtrace_style` (delegated to `Runtime.PanicHook.EnvStr`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookEnv

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  bupd_intro emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pure_intro pure_sepConj_elim_left sepConj_mono sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (
  CodeAtomLoaded GotSlotFrozen LinkPlacement RODataAtomLoaded
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk0 PanicHookChunk2 PanicHookChunk4 PanicHookChunk6
  PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraPlacement aarch64Cas1Spec aarch64Ldadd4Spec
  aarch64_cas1_relax_sym_ok aarch64_ldadd4_rel_sym_ok
)
open LibsignalBinary.Generated.PanicHook (
  aarch64_cas1_relaxAtom aarch64_ldadd4_relAtom getenvAtom strchrnulAtom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom
  rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom
  rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom
  rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom
  rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
)

/-! ## Public Separation-Logic & Register Helpers -/

theorem eq_with_x0 (r : MachineRegs) (v : BitVec 64) (h : r.x0 = v) :
    r = { r with x0 := v } := by
  cases r; cases h; rfl

theorem reaches_drop_discarded {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .discarded bs ∗ R)
    (hk : Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

theorem reaches_merge_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hbnd : bs1.length + bs2.length ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo addr .full bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) .full bs2) ∗ R)
    (hk : Reaches onExit pc (ptsTo addr .full (bs1 ++ bs2) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono_left R (by rw [AtomSep.ptsTo_append hbnd]; exact Entails.refl _)))
    hk

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches.pure_left hk)

theorem reaches_uninit_full {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (AtomSep.ptsTo_uninit_of_full addr bs))
      (AtomSep.bupd_frame_r _ _)))
    (Reaches.bupd_elim hk)

/-! ## Public Contracts -/

/-- Null-terminated `"RUST_BACKTRACE\0"` (15 bytes). -/
@[expose] def rustBacktraceCStr15 : List (BitVec 8) :=
  [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8,
   0x42#8, 0x41#8, 0x43#8, 0x4b#8, 0x54#8,
   0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8]

/-- Contract for `CStr::from_bytes_with_nul(bufPtr, 15)` writing `Ok(&CStr)` `[0, bufPtr, 15]` to `x8`. -/
@[expose] def cstrFromBytes15Spec (bufPtr outPtr : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = 15#64 ∧ rb.x8 = outPtr ∧
      bufPtr.toNat + 15 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dq rustBacktraceCStr15 ∗ ptsToUninit outPtr 24
  post := fun _ _ =>
    ptsTo bufPtr dq rustBacktraceCStr15 ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsTo (outPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 15#64)

#derive_abi_frames cstrFromBytes15Spec

/-- Contract for Musl `__strchrnul(bufPtr, '=')` on `"RUST_BACKTRACE\0" ++ [padByte]`. -/
@[expose] def strchrnulRustBtSpec (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = 61#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])
  post := fun _ rb' =>
    ⌜rb'.x0 = bufPtr + 14#64⌝ ∗
    ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])

#derive_abi_frames strchrnulRustBtSpec

/-- Empty `environ`: `__environ` holds `envpPtr`, and `[envpPtr] = NULL`. -/
@[expose] def EmptyEnviron (pl : LinkPlacement) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64) : SepProp :=
  ⌜envpPtr.toNat % 8 = 0 ∧ envpPtr.toNat + 8 ≤ 2 ^ 64 ∧
    (pl.symAddr "__environ").toNat % 8 = 0 ∧ (pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (pl.symAddr "__environ") dqPtr envpPtr ∗
  ptsToU64 envpPtr dqNull 0#64

/-- Contract for Musl `getenv(bufPtr)` returning `NULL` under `EmptyEnviron`. -/
@[expose] def getenvEmptySpec (pl : LinkPlacement) (bufPtr : BitVec 64) (dqBuf : Dfrac)
    (padByte : BitVec 8) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    EmptyEnviron pl dqPtr dqNull envpPtr
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    EmptyEnviron pl dqPtr dqNull envpPtr

#derive_abi_frames getenvEmptySpec

/-- Contract for `std::sys::env::unix::getenv::{{closure}}` returning `None` (`-1`) under `EmptyEnviron`. -/
@[expose] def unixGetenvEmptySpec (pl : LinkPlacement) (bufPtr outPtr : BitVec 64)
    (dqBuf dqLse dqPtr dqNull : Dfrac) (padByte lseFlag : BitVec 8)
    (outBs : List (BitVec 8)) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧ rb.x8 = outPtr ∧
      bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ outBs.length = 24⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    ptsTo outPtr .full outBs ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr
  post := fun _ _ =>
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr

#derive_abi_frames unixGetenvEmptySpec

/-- Contract for `std::panic::get_backtrace_style()` under `EmptyEnviron` with `SHOULD_CAPTURE = 0`,
and returning `x0 = 2#64` (`BacktraceStyle::Off` / disabled note path). -/
@[expose] def getBacktraceStyleSpec (pl : LinkPlacement) (dqLse dqPtr dqNull : Dfrac)
    (lseFlag : BitVec 8) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 592
  pre := fun _ =>
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 2#32⌝ ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 3#8 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr

#derive_abi_frames getBacktraceStyleSpec

/-! ## Private Helpers & V5 Proofs -/

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open ProofLib.Arm64.V4.Bridges (fnSpecAt_of_abiCallOk_v4)
open LibsignalBinary.Proofs.Runtime.PanicHook.EnvStr (
  cstr_from_bytes_with_nul_15_atom_ok strchrnul_rust_backtrace_atom_ok
  get_backtrace_style_atom_ok
)
open GeneratedLean.VDec.CliV5PhGetenvDecomp (
  cliPhGetenv_cc cliPhGetenv_ccTable cliPhGetenv_hints cliPhGetenv_l2
  cliPhGetenv_lowerSoundWith
)
open GeneratedLean.VDec.CliV5PhUnixGetenvDecomp (
  cliPhUnixGetenv_cc cliPhUnixGetenv_ccTable cliPhUnixGetenv_hints cliPhUnixGetenv_l2
  cliPhUnixGetenv_lowerSoundWith
)
open VerifiedLibraries.RustStd (
  aarch64_cas4_acqAtom aarch64Cas4AcqSpec aarch64_cas4_acq_sym_ok
)

private theorem ent_pure_sep {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono (pure_intro hφ) h)

private theorem ent_elim_pure_mid {φ : Prop} {P Q R : SepProp} (h : φ → (P ∗ Q ⊢ R)) :
    P ∗ ⌜φ⌝ ∗ Q ⊢ R :=
  Entails.trans (by sep_perm : P ∗ ⌜φ⌝ ∗ Q ⊢ ⌜φ⌝ ∗ (P ∗ Q)) (pure_sepConj_elim_left h)

private theorem veneers_of_ph {pl : LinkPlacement} {ctx : SepProp}
    (atom : AtomSep.ObjLink.CodeAtom) (hplPh : PanicHookPlacement pl) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (AtomSep.affine_elim _)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun _ _ _ => hplPh.no_veneers _ _)

private theorem ph_chunk0 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ PanicHookChunk0 pl :=
  Entails.trans hctx (by unfold PanicHookLoadedCtx; exact AtomSep.sepConj_elim_left _ _)

private theorem ph_chunk2 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ PanicHookChunk2 pl :=
  Entails.trans hctx (by
    unfold PanicHookLoadedCtx
    exact Entails.trans (AtomSep.sepConj_elim_right _ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)))

private theorem ph_chunk4 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ PanicHookChunk4 pl :=
  Entails.trans hctx (by
    unfold PanicHookLoadedCtx
    exact Entails.trans (AtomSep.sepConj_elim_right _ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _)
          (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)))))

private theorem ph_chunk6 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ PanicHookChunk6 pl :=
  Entails.trans hctx (by
    unfold PanicHookLoadedCtx
    exact Entails.trans (AtomSep.sepConj_elim_right _ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _)
          (Entails.trans (AtomSep.sepConj_elim_right _ _)
            (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _))))))

private theorem ph_code_cstr {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl :=
  Entails.trans (ph_chunk2 hctx) (by unfold PanicHookChunk2; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_code_strchrnul {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded strchrnulAtom pl :=
  Entails.trans (ph_chunk2 hctx) (by unfold PanicHookChunk2; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_code_getenv {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded getenvAtom pl :=
  Entails.trans (ph_chunk2 hctx) (by unfold PanicHookChunk2; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_code_cas1 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded aarch64_cas1_relaxAtom pl :=
  Entails.trans (ph_chunk2 hctx) (by unfold PanicHookChunk2; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_code_ldadd4 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded aarch64_ldadd4_relAtom pl :=
  Entails.trans (ph_chunk2 hctx) (by unfold PanicHookChunk2; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_ro267 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom pl :=
  Entails.trans (ph_chunk2 hctx) (by unfold PanicHookChunk2; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_code_unix_getenv {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom pl :=
  Entails.trans (ph_chunk0 hctx) (by unfold PanicHookChunk0; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_code_get_bt {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom pl :=
  Entails.trans (ph_chunk0 hctx) (by unfold PanicHookChunk0; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem ph_code_cas4_acq {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
  Entails.trans (ph_chunk4 hctx) (by unfold PanicHookChunk4; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

private theorem gotSlotFrozen_ptsToU64 {pl : LinkPlacement} (name : String) :
    GotSlotFrozen pl (.sym name false) ⊢
    ptsToU64 (pl.gotSlot (.sym name false)) .discarded (pl.symAddr name) := by
  dsimp only [GotSlotFrozen, ptsToU64, LinkPlacement.targetBase]
  rw [show Arm64.Obj.bytesLE 8 (pl.symAddr name) = leBytes64 (pl.symAddr name) from by
    simp [Arm64.Obj.bytesLE, leBytes64]; rfl]
  exact Entails.refl _

private theorem ph_got_environ {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ GotSlotFrozen pl (.sym "__environ" false) :=
  Entails.trans (ph_chunk6 hctx) (by unfold PanicHookChunk6; exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _))

/-! ### Section 1 & 2: Direct Delegation to V5 `Runtime.PanicHook.EnvStr` -/

theorem cstr_from_bytes_with_nul_15_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr outPtr : BitVec 64) (dq : Dfrac)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul")
      ctx (cstrFromBytes15Spec bufPtr outPtr dq) := by
  rw [hplPh.sym_ph_7]
  exact cstr_from_bytes_with_nul_15_atom_ok bufPtr outPtr dq (ph_code_cstr hctx)

theorem strchrnul_rust_backtrace_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulRustBtSpec bufPtr dq padByte) := by
  rw [hplPh.sym_ph_1]
  exact strchrnul_rust_backtrace_atom_ok bufPtr dq padByte
    (ph_code_strchrnul hctx) (veneers_of_ph strchrnulAtom hplPh)

/-! ### Section 3: Musl `getenv` on `EmptyEnviron` (V5 Tier-0 `MidProg`) -/

private def strchrnulV4Spec (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8) :
    V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜args = [.int .w64 bufPtr, .int .w64 61#64] ∧
      bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])
  post := fun _ rets =>
    ⌜rets = [.int .w64 (bufPtr + 14#64)]⌝ ∗
    ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])

private theorem fnSpecAt_strchrnul {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8)
    (hStr : AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulRustBtSpec bufPtr dq padByte)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__strchrnul")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 32 .sysv)
        (strchrnulV4Spec bufPtr dq padByte)) := by
  have hSig : callConvToCallSig? (cliPhGetenv_ccTable.lookup 1 |>.getD cliPhGetenv_cc) 32 .sysv =
      some (AtomSep.ABI.V2.CallSig.c 2 1 32 .sysv) := rfl
  exact fnSpecAt_of_abiCallOk_v4 (cc := cliPhGetenv_ccTable.lookup 1 |>.getD cliPhGetenv_cc)
    (stackNeed := 32) hSig (Nat.le_refl 32)
    (fun rb => by
      dsimp only [strchrnulRustBtSpec, strchrnulV4Spec, readCallConvArgs]
      refine pure_sepConj_elim_left fun ⟨hEq, hAl, hBnd⟩ => ?_
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _ at hEq
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
      exact ent_pure_sep ⟨hEq.1, hEq.2, hAl, hBnd⟩ (Entails.refl _))
    (fun _ rb' => by
      dsimp only [strchrnulRustBtSpec, strchrnulV4Spec, readCallConvRets]
      exact pure_sepConj_elim_left fun hr =>
        ent_pure_sep (by change [Val.int .w64 rb'.x0] = _; rw [hr]) (Entails.refl _))
    hStr

theorem getenv_empty_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dqBuf : Dfrac) (padByte : BitVec 8)
    (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "getenv") ctx
      (getenvEmptySpec pl bufPtr dqBuf padByte dqPtr dqNull envpPtr) := by
  rw [hplPh.sym_ph_0]
  let envGot := pl.gotSlot (.sym "__environ" false)
  let envAddr := pl.symAddr "__environ"
  let symAddr : SymId → BitVec 64 := fun
    | 0 => pl.symAddr "__strchrnul"
    | 1 => envGot
    | 2 => pl.symAddr "strncmp"
    | 3 => pl.atomAddr getenvAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s => if s == 0 then 32 else if s == 3 then 80 else 0
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall (Arm64EnvCtx.empty symAddr cliPhGetenv_ccTable)
      0 1 (strchrnulV4Spec bufPtr dqBuf padByte)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr cliPhGetenv_ccTable stackOf)
      (by rfl) (by rfl)
      (fnSpecAt_strchrnul bufPtr dqBuf padByte
        (strchrnul_rust_backtrace_sym_ok bufPtr dqBuf padByte hplPh hctx))
  let mf : MidFn :=
    { fn := cliPhGetenv_l2, cc := 0,
      abPred := FrameChunksAbLayout cliPhGetenv_hints.frameSize cliPhGetenv_hints.chunks }
  have hGot := ph_got_environ hctx
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 3 mf) ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym _ _ hEnv =>
      cliPhGetenv_lowerSoundWith onExit pl ctx envCtx 32 (fun d => stackOf d.sym)
        (ph_code_getenv hctx) (veneers_of_ph getenvAtom hplPh) (by decide)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          have hRes : pl.isUndefWeakTarget desc.target = false ∧ desc.flavor = .sysv ∧
              pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym := by
            simp only [cliPhGetenv_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl <;>
              exact ⟨rfl, rfl, by
                dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                  ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
                simp; try rfl⟩
          rw [hRes.2.1] at hSig
          exact ⟨hRes.1, hRes.2.2.symm ▸ hEnv desc.sym desc.ccId calleeCc sig spec hLk hSig hCall⟩)
        (hGotPairs := fun desc hMem => by
          rw [hSym]
          simp only [cliPhGetenv_hints, List.mem_singleton] at hMem
          subst hMem
          exact ⟨by
            dsimp only [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, envGot]
            simp [BitVec.add_zero], hGot⟩)
  let v4Spec : V4CallSpec SepProp :=
    ⟨0, fun args =>
        ⌜args = [.int .w64 bufPtr] ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
        EmptyEnviron pl dqPtr dqNull envpPtr,
      fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
        EmptyEnviron pl dqPtr dqNull envpPtr⟩
  have hBase := abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked (sym := 3) (ccId := 0)
    (cc := cliPhGetenv_cc) (spec := v4Spec) (by rfl) (by rfl) fun args => by
    have hGotPts : ctx ⊢ ptsToU64 envGot .discarded envAddr :=
      Entails.trans hGot (gotSlotFrozen_ptsToU64 "__environ")
    dsimp only [v4Spec, EmptyEnviron]
    refine Entails.trans (sepConj_mono_left _ hGotPts) (ent_elim_pure_mid fun ⟨hArgs, hAl, hBnd⟩ => ?_)
    subst hArgs
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜envpPtr.toNat % 8 = 0 ∧ envpPtr.toNat + 8 ≤ 2 ^ 64 ∧
        (pl.symAddr "__environ").toNat % 8 = 0 ∧ (pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hEnvAl, hEnvBnd, hSymAl, hSymBnd⟩ => ?_)
    prog_inline; intro ab _hAb
    prog_enter; prog_steps_block
    have hPackStr : ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ⊢
        (strchrnulV4Spec bufPtr dqBuf padByte).pre [.int .w64 bufPtr, .int .w64 61#64] :=
      ent_pure_sep ⟨rfl, hAl, hBnd⟩ (Entails.refl _)
    sep_apply hPackStr
    refine arm64WpProgOps_call_ext (spec := strchrnulV4Spec bufPtr dqBuf padByte)
      (by rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (Entails.refl _) fun rets1 => ?_
    dsimp only [strchrnulV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets1 = [.int .w64 (bufPtr + 14#64)]⌝ ∗ _)
      (pure_sepConj_elim_left fun hR1 => ?_)
    subst hR1
    prog_steps_block
    have hNe : (bufPtr + 14#64 == bufPtr) = false := by bv_solve
    rw [hNe]; split; · rename_i hT; cases hT
    prog_enter
    have hBufEq : rustBacktraceCStr15 ++ [padByte] =
        (rustBacktraceCStr15.take 14) ++ ([0#8] ++ [padByte]) := rfl
    have hSplit1 : ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ⊢
        ptsTo bufPtr dqBuf (rustBacktraceCStr15.take 14) ∗
        ptsTo (bufPtr + 14#64) dqBuf [0#8] ∗
        ptsTo (bufPtr + 15#64) dqBuf [padByte] := by
      rw [hBufEq, AtomSep.ptsTo_append (by simp [rustBacktraceCStr15]), AtomSep.ptsTo_append (by simp)]
      simp only [rustBacktraceCStr15, List.take, List.length]
      rw [show (bufPtr + BitVec.ofNat 64 14) + BitVec.ofNat 64 1 = bufPtr + 15#64 by bv_solve]
      exact Entails.refl _
    have hJoin1 : ptsTo bufPtr dqBuf (rustBacktraceCStr15.take 14) ∗
        ptsTo (bufPtr + 14#64) dqBuf [0#8] ∗
        ptsTo (bufPtr + 15#64) dqBuf [padByte] ⊢
        ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) := by
      rw [hBufEq, AtomSep.ptsTo_append (by simp [rustBacktraceCStr15]), AtomSep.ptsTo_append (by simp)]
      simp only [rustBacktraceCStr15, List.take, List.length]
      rw [show (bufPtr + BitVec.ofNat 64 14) + BitVec.ofNat 64 1 = bufPtr + 15#64 by bv_solve]
      exact Entails.refl _
    sep_apply hSplit1
    prog_steps_block
    sep_apply hJoin1
    split; · rename_i hT; cases hT
    prog_enter; prog_steps_block
    by_cases hEnv0 : envpPtr = 0#64
    · subst hEnv0
      rw [show (0#64 != 0#64) = false from rfl]; split; · rename_i hT; cases hT
      prog_enter; prog_steps_block; prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
          ptsToU64 (pl.symAddr "__environ") dqPtr 0#64 ∗ ptsToU64 0#64 dqNull 0#64) ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_left _ _) ?_)
      refine ent_pure_sep rfl (sepConj_mono_right _ ?_)
      exact ent_pure_sep ⟨hEnvAl, hEnvBnd, hSymAl, hSymBnd⟩ (Entails.refl _)
    · have hEnvNe : (envpPtr != 0#64) = true := by
        simp [bne_iff_ne, hEnv0]
      rw [hEnvNe]; split
      · prog_enter; prog_steps_block
        prog_enter; prog_steps_block; prog_enter; prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
            ptsToU64 (pl.symAddr "__environ") dqPtr envpPtr ∗ ptsToU64 envpPtr dqNull 0#64) ∗ _)
          (Entails.trans (AtomSep.sepConj_elim_left _ _) ?_)
        refine ent_pure_sep rfl (sepConj_mono_right _ ?_)
        exact ent_pure_sep ⟨hEnvAl, hEnvBnd, hSymAl, hSymBnd⟩ (Entails.refl _)
      · rename_i hF; exact absurd rfl hF
  refine AbiCallOk.conseq (Nat.le_refl 80) (fun rb => ?_) (fun _ rb' => ?_) hBase
  · dsimp only [getenvEmptySpec, v4Spec, V4CallSpec.toAbiSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, hAl, hBnd⟩ =>
      ent_pure_sep ⟨by change [Val.int .w64 rb.x0] = _; rw [hx0], hAl, hBnd⟩ (Entails.refl _)
  · dsimp only [getenvEmptySpec, v4Spec, V4CallSpec.toAbiSpec, readCallConvRets, cliPhGetenv_cc]
    refine pure_sepConj_elim_left fun hret => ?_
    change [Val.int .w64 rb'.x0] = _ at hret
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hret
    exact ent_pure_sep hret (Entails.refl _)

/-! ### Section 4: `std::sys::env::unix::getenv::{{closure}}` (V5 Tier-0 `MidProg`) -/

private def cas4Acq0To1V4Spec (lseAddr lockAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) :
    V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜args = [.int .w64 0#64, .int .w64 1#64, .int .w64 lockAddr] ∧ lockAddr.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 lockAddr .full 0#32
  post := fun _ rets =>
    ⌜rets = [.int .w64 0#64]⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 lockAddr .full 1#32

private def getenvEmptyV4Spec (pl : LinkPlacement) (bufPtr : BitVec 64) (dqBuf : Dfrac)
    (padByte : BitVec 8) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    ⌜args = [.int .w64 bufPtr] ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    EmptyEnviron pl dqPtr dqNull envpPtr
  post := fun _ rets =>
    ⌜rets = [.int .w64 0#64]⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    EmptyEnviron pl dqPtr dqNull envpPtr

private def ldadd4Rel1To0V4Spec (lseAddr lockAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) :
    V4CallSpec SepProp where
  cc := 4
  pre := fun args =>
    ⌜args = [.int .w64 0x00000000ffffffff#64, .int .w64 lockAddr] ∧ lockAddr.toNat % 4 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 lockAddr .full 1#32
  post := fun _ rets =>
    ⌜rets = [.int .w64 1#64]⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 lockAddr .full 0#32

private theorem fnSpecAt_cas4Acq0To1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (lockAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hCas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv)
        (cas4Acq0To1V4Spec (pl.symAddr "__aarch64_have_lse_atomics") lockAddr dqLse lseFlag)) := by
  have hSig : callConvToCallSig? (cliPhUnixGetenv_ccTable.lookup 1 |>.getD cliPhUnixGetenv_cc) 0 .sysv =
      some (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) := rfl
  have hCasB : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = 0#64 ∧ rb.x1 = 1#64 ∧ rb.x2 = lockAddr ∧ lockAddr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 lockAddr .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 lockAddr .full 1#32 } := by
    intro rb sp0 hsp hframe
    dsimp only at hframe ⊢
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = 0#64 ∧ rb.x1 = 1#64 ∧ rb.x2 = lockAddr ∧ lockAddr.toNat % 4 = 0⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hAl⟩ => ?_)
    have hC := hCas4 rb sp0 hsp hframe
    dsimp only [aarch64Cas4AcqSpec] at hC
    rw [hx0, hx1, hx2] at hC
    refine Reaches.conseq ?_ (fun _ => ?_) hC
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact sepConj_mono_left _ (AtomSep.pure_elim fun ⟨_, _, _, h⟩ => pure_intro h)
    · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact pure_sepConj_elim_left fun ⟨hr, _⟩ => ent_pure_sep hr (Entails.refl _)
  exact fnSpecAt_of_abiCallOk_v4 (cc := cliPhUnixGetenv_ccTable.lookup 1 |>.getD cliPhUnixGetenv_cc)
    (stackNeed := 0) hSig (Nat.le_refl 0)
    (fun rb => by
      dsimp only [cas4Acq0To1V4Spec, readCallConvArgs]
      refine pure_sepConj_elim_left fun ⟨hEq, hAl⟩ => ?_
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _ at hEq
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
      exact ent_pure_sep ⟨hEq.1, hEq.2.1, hEq.2.2, hAl⟩ (Entails.refl _))
    (fun _ rb' => by
      dsimp only [cas4Acq0To1V4Spec, readCallConvRets]
      exact pure_sepConj_elim_left fun hr =>
        ent_pure_sep (by change [Val.int .w64 rb'.x0] = _; rw [hr]) (Entails.refl _))
    hCasB

private theorem fnSpecAt_getenvEmpty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr : BitVec 64) (dqBuf : Dfrac)
    (padByte : BitVec 8) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64)
    (hGet : AbiCallOk onExit (pl.symAddr "getenv") ctx
      (getenvEmptySpec pl bufPtr dqBuf padByte dqPtr dqNull envpPtr)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "getenv")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 1 80 .sysv)
        (getenvEmptyV4Spec pl bufPtr dqBuf padByte dqPtr dqNull envpPtr)) := by
  have hSig : callConvToCallSig? (cliPhUnixGetenv_ccTable.lookup 2 |>.getD cliPhUnixGetenv_cc) 80 .sysv =
      some (AtomSep.ABI.V2.CallSig.c 1 1 80 .sysv) := rfl
  exact fnSpecAt_of_abiCallOk_v4 (cc := cliPhUnixGetenv_ccTable.lookup 2 |>.getD cliPhUnixGetenv_cc)
    (stackNeed := 80) hSig (Nat.le_refl 80)
    (fun rb => by
      dsimp only [getenvEmptySpec, getenvEmptyV4Spec, readCallConvArgs]
      refine pure_sepConj_elim_left fun ⟨hEq, hAl, hBnd⟩ => ?_
      change [Val.int .w64 rb.x0] = _ at hEq
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
      exact ent_pure_sep ⟨hEq, hAl, hBnd⟩ (Entails.refl _))
    (fun _ rb' => by
      dsimp only [getenvEmptySpec, getenvEmptyV4Spec, readCallConvRets]
      exact pure_sepConj_elim_left fun hr =>
        ent_pure_sep (by change [Val.int .w64 rb'.x0] = _; rw [hr]) (Entails.refl _))
    hGet

private theorem fnSpecAt_ldadd4Rel1To0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (lockAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hLd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      (aarch64Ldadd4Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_ldadd4_rel")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv)
        (ldadd4Rel1To0V4Spec (pl.symAddr "__aarch64_have_lse_atomics") lockAddr dqLse lseFlag)) := by
  have hSig : callConvToCallSig? (cliPhUnixGetenv_ccTable.lookup 4 |>.getD cliPhUnixGetenv_cc) 0 .sysv =
      some (AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv) := rfl
  have hLdB : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = 0x00000000ffffffff#64 ∧ rb.x1 = lockAddr ∧ lockAddr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 lockAddr .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0 = 1#64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 lockAddr .full 0#32 } := by
    intro rb sp0 hsp hframe
    dsimp only at hframe ⊢
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = 0x00000000ffffffff#64 ∧ rb.x1 = lockAddr ∧ lockAddr.toNat % 4 = 0⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hAl⟩ => ?_)
    have hL := hLd rb sp0 hsp hframe
    dsimp only [aarch64Ldadd4Spec] at hL
    rw [hx0, hx1] at hL
    refine Reaches.conseq ?_ (fun _ => ?_) hL
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact sepConj_mono_left _ (AtomSep.pure_elim fun ⟨_, _, h⟩ => pure_intro h)
    · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact pure_sepConj_elim_left fun ⟨hr, _⟩ => ent_pure_sep hr (Entails.refl _)
  exact fnSpecAt_of_abiCallOk_v4 (cc := cliPhUnixGetenv_ccTable.lookup 4 |>.getD cliPhUnixGetenv_cc)
    (stackNeed := 0) hSig (Nat.le_refl 0)
    (fun rb => by
      dsimp only [ldadd4Rel1To0V4Spec, readCallConvArgs]
      refine pure_sepConj_elim_left fun ⟨hEq, hAl⟩ => ?_
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _ at hEq
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
      exact ent_pure_sep ⟨hEq.1, hEq.2, hAl⟩ (Entails.refl _))
    (fun _ rb' => by
      dsimp only [ldadd4Rel1To0V4Spec, readCallConvRets]
      exact pure_sepConj_elim_left fun hr =>
        ent_pure_sep (by change [Val.int .w64 rb'.x0] = _; rw [hr]) (Entails.refl _))
    hLdB

theorem unix_getenv_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr outPtr : BitVec 64) (dqBuf dqLse dqPtr dqNull : Dfrac)
    (padByte lseFlag : BitVec 8) (outBs : List (BitVec 8)) (envpPtr : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit
      (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id)
      ctx (unixGetenvEmptySpec pl bufPtr outPtr dqBuf dqLse dqPtr dqNull padByte lseFlag outBs envpPtr) := by
  let broken := pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id
  let lockAddr := broken + 112#64
  let flagAddr := broken + 120#64
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  have hLockAl : lockAddr.toNat % 4 = 0 := by
    have h8 := hplEx.broken_pipe_align8
    have hB := hplEx.broken_pipe_bound
    dsimp only [lockAddr, broken]; bv_solve
  let symAddr : SymId → BitVec 64 := fun
    | 0 => broken
    | 1 => lockAddr
    | 2 => pl.symAddr "__aarch64_cas4_acq"
    | 3 => pl.symAddr "getenv"
    | 4 => pl.symAddr "strlen"
    | 5 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
    | 6 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
    | 7 => pl.symAddr "memcpy"
    | 8 => pl.symAddr "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock14read_contended"
    | 9 => pl.symAddr "__aarch64_ldadd4_rel"
    | 10 => pl.symAddr "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock22wake_writer_or_readers"
    | 11 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
    | 12 => pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s => if s == 3 then 80 else if s == 12 then 128 else 0
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
          (Arm64EnvCtx.empty symAddr cliPhUnixGetenv_ccTable)
          2 1 (cas4Acq0To1V4Spec lseAddr lockAddr dqLse lseFlag))
        3 2 (getenvEmptyV4Spec pl bufPtr dqBuf padByte dqPtr dqNull envpPtr))
      9 4 (ldadd4Rel1To0V4Spec lseAddr lockAddr dqLse lseFlag)
  have hCas4 := AbiCallOk.mono_ctx
    (VerifiedLibraries.RustStd.ctx_with_lseFlagGuard (ph_code_cas4_acq hctx) hlse_cpu)
    (aarch64_cas4_acq_sym_ok (onExit := onExit) (pl := pl) dqLse lseFlag 0#32 hplEx.sym_cas4_acq)
  have hGet := getenv_empty_sym_ok (onExit := onExit) bufPtr dqBuf padByte dqPtr dqNull envpPtr hplPh hctx
  have hLd4 := AbiCallOk.mono_ctx
    (VerifiedLibraries.RustStd.ctx_with_lseFlagGuard (ph_code_ldadd4 hctx) hlse_cpu)
    (aarch64_ldadd4_rel_sym_ok (onExit := onExit) (pl := pl) dqLse lseFlag 1#32 hplPh.sym_ph_4)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall
      (arm64ExtSound_withCall
        (arm64ExtSound_withCall
          (arm64ExtSound_empty symAddr cliPhUnixGetenv_ccTable stackOf)
          (by rfl) (by rfl) (fnSpecAt_cas4Acq0To1 lockAddr dqLse lseFlag hCas4))
        (by rfl) (by rfl) (fnSpecAt_getenvEmpty bufPtr dqBuf padByte dqPtr dqNull envpPtr hGet))
      (by rfl) (by rfl) (fnSpecAt_ldadd4Rel1To0 lockAddr dqLse lseFlag hLd4)
  let mf : MidFn :=
    { fn := cliPhUnixGetenv_l2, cc := 0,
      abPred := FrameChunksAbLayout cliPhUnixGetenv_hints.frameSize cliPhUnixGetenv_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 12 mf) ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym _ _ hEnv =>
      cliPhUnixGetenv_lowerSoundWith onExit pl ctx envCtx 80 (fun d => stackOf d.sym)
        (ph_code_unix_getenv hctx)
        (veneers_of_ph rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom hplPh)
        (by decide)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          have hRes : pl.isUndefWeakTarget desc.target = false ∧ desc.flavor = .sysv ∧
              pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym := by
            simp only [cliPhUnixGetenv_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, by
                dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                  ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
                simp; try rfl⟩
          rw [hRes.2.1] at hSig
          exact ⟨hRes.1, hRes.2.2.symm ▸ hEnv desc.sym desc.ccId calleeCc sig spec hLk hSig hCall⟩)
        (hDataRefs := fun desc hMem => by
          rw [hSym]
          simp only [cliPhUnixGetenv_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl <;>
            (dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, broken]; simp; rfl))
        (hSyms := fun desc hMem => by
          rw [hSym]
          simp only [cliPhUnixGetenv_hints, List.mem_singleton] at hMem
          subst hMem
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, lockAddr, broken]
          simp; rfl)
  let v4Spec : V4CallSpec SepProp :=
    ⟨0, fun args =>
        ⌜∃ a0, args = [.int .w64 outPtr, .int .w64 a0, .int .w64 bufPtr] ∧
          bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64 ∧
          outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ outBs.length = 24⌝ ∗
        ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
        ptsTo outPtr .full outBs ∗
        ptsToU8 lseAddr dqLse lseFlag ∗
        ptsToU32 lockAddr .full 0#32 ∗
        ptsToU8 flagAddr .full 0#8 ∗
        EmptyEnviron pl dqPtr dqNull envpPtr,
      fun _ rets =>
        ⌜rets = []⌝ ∗
        ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
        ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗
        ptsToU32 lockAddr .full 0#32 ∗
        ptsToU8 flagAddr .full 0#8 ∗
        EmptyEnviron pl dqPtr dqNull envpPtr⟩
  have hBase := abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked (sym := 12) (ccId := 0)
    (cc := cliPhUnixGetenv_cc) (spec := v4Spec) (by rfl) (by rfl) fun args => by
    dsimp only [v4Spec]
    refine ent_elim_pure_mid fun ⟨a0, hArgs, hBufAl, hBufBnd, hOutAl, hOutBnd, hOutLen⟩ => ?_
    subst hArgs
    prog_inline; intro ab _hAb
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have hPackCas : ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 0#32 ⊢
        (cas4Acq0To1V4Spec lseAddr lockAddr dqLse lseFlag).pre
          [.int .w64 0#64, .int .w64 1#64, .int .w64 lockAddr] :=
      ent_pure_sep ⟨rfl, hLockAl⟩ (Entails.refl _)
    sep_apply hPackCas
    refine arm64WpProgOps_call_ext (spec := cas4Acq0To1V4Spec lseAddr lockAddr dqLse lseFlag)
      (by rfl) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (Entails.refl _) fun rets1 => ?_
    dsimp only [cas4Acq0To1V4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets1 = [.int .w64 0#64]⌝ ∗ _)
      (pure_sepConj_elim_left fun hR1 => ?_)
    subst hR1
    prog_steps_block
    prog_enter; prog_steps_block
    have hPackGet : ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗ EmptyEnviron pl dqPtr dqNull envpPtr ⊢
        (getenvEmptyV4Spec pl bufPtr dqBuf padByte dqPtr dqNull envpPtr).pre [.int .w64 bufPtr] :=
      ent_pure_sep ⟨rfl, hBufAl, hBufBnd⟩ (Entails.refl _)
    sep_apply hPackGet
    refine arm64WpProgOps_call_ext (spec := getenvEmptyV4Spec pl bufPtr dqBuf padByte dqPtr dqNull envpPtr)
      (by rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (Entails.refl _) fun rets2 => ?_
    dsimp only [getenvEmptyV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets2 = [.int .w64 0#64]⌝ ∗ _)
      (pure_sepConj_elim_left fun hR2 => ?_)
    subst hR2
    prog_steps_block
    prog_enter
    have hOutSplit : ptsTo outPtr .full outBs ⊢
        ptsTo outPtr .full (outBs.take 8) ∗ ptsTo (outPtr + 8#64) .full (outBs.drop 8) := by
      conv => lhs; rw [← List.take_append_drop 8 outBs]
      rw [AtomSep.ptsTo_append (by simp [hOutLen])]
      simp [List.length_take, hOutLen]
      exact Entails.refl _
    sep_apply hOutSplit
    have hTake8 : (outBs.take 8).length = 8 := by simp [List.length_take, hOutLen]
    prog_steps_block
    have hOutJoin : ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (outPtr + 8#64) .full (outBs.drop 8) ⊢
        ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8) := by
      rw [AtomSep.ptsTo_append (by simp [leBytes64, hOutLen])]
      simp [leBytes64]
      exact Entails.refl _
    sep_apply hOutJoin
    prog_enter; prog_steps_block
    have hPackLd : ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 1#32 ⊢
        (ldadd4Rel1To0V4Spec lseAddr lockAddr dqLse lseFlag).pre
          [.int .w64 0x00000000ffffffff#64, .int .w64 lockAddr] :=
      ent_pure_sep ⟨rfl, hLockAl⟩ (Entails.refl _)
    sep_apply hPackLd
    refine arm64WpProgOps_call_ext (spec := ldadd4Rel1To0V4Spec lseAddr lockAddr dqLse lseFlag)
      (by rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (Entails.refl _) fun rets3 => ?_
    dsimp only [ldadd4Rel1To0V4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets3 = [.int .w64 1#64]⌝ ∗ _)
      (pure_sepConj_elim_left fun hR3 => ?_)
    subst hR3
    prog_steps_block
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
        ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗
        ptsToU32 lockAddr .full 0#32 ∗
        ptsToU8 flagAddr .full 0#8 ∗
        EmptyEnviron pl dqPtr dqNull envpPtr) ∗ _)
      (Entails.trans (AtomSep.sepConj_elim_left _ _) (ent_pure_sep rfl (Entails.refl _)))
  refine AbiCallOk.conseq (Nat.le_refl 128) (fun rb => ?_) (fun _ _ => ?_) hBase
  · dsimp only [unixGetenvEmptySpec, v4Spec, V4CallSpec.toAbiSpec]
    exact pure_sepConj_elim_left fun ⟨hx1, hx8, hBufAl, hBufBnd, hOutAl, hOutBnd, hOutLen⟩ =>
      ent_pure_sep ⟨rb.x0, by
        change [Val.int .w64 rb.x8, Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _
        rw [hx1, hx8], hBufAl, hBufBnd, hOutAl, hOutBnd, hOutLen⟩ (Entails.refl _)
  · dsimp only [unixGetenvEmptySpec, v4Spec, V4CallSpec.toAbiSpec]
    exact pure_sepConj_elim_left fun _ => Entails.refl _

/-! ### Section 5: `std::panic::get_backtrace_style` (Delegated to V5 `Runtime.PanicHook.EnvStr`) -/

theorem get_backtrace_style_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqLse dqPtr dqNull : Dfrac) (lseFlag : BitVec 8) (envpPtr : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_style") ctx
      (getBacktraceStyleSpec pl dqLse dqPtr dqNull lseFlag envpPtr) := by
  rw [hplPh.sym_ph_11]
  exact get_backtrace_style_atom_ok dqLse dqPtr dqNull lseFlag envpPtr
    (ph_code_get_bt hctx)
    (veneers_of_ph rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom hplPh)
    (ph_ro267 hctx)
    (fun bufPtr outPtr => cstr_from_bytes_with_nul_15_sym_ok bufPtr outPtr .full hplPh hctx)
    (fun bufPtr outPtr padByte outBs =>
      unix_getenv_empty_atom_ok bufPtr outPtr .full dqLse dqPtr dqNull padByte lseFlag outBs envpPtr
        hplPh hplEx hctx hlse_cpu)
    (AbiCallOk.mono_ctx
      (VerifiedLibraries.RustStd.ctx_with_lseFlagGuard (ph_code_cas1 hctx) hlse_cpu)
      (aarch64_cas1_relax_sym_ok dqLse lseFlag 0#8 hplPh.sym_ph_6))

end LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
