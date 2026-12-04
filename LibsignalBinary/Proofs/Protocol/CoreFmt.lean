/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `libsignal-core` & `libsignal-protocol` `Display::fmt` Contracts (`Protocol.CoreFmt`)

Proves `0-sorry` layout-independent `AbiCallOk` contracts for [LibsignalBinary](../../../README.md):
1. `P098` `InvalidSessionError::fmt` (`invalidSessionErrorFmtAtom`, ICF-shared by
   `sessionInvalidSessionErrorFmtSym` and `senderKeysInvalidSessionErrorFmtSym`),
2. `P023` `<alloc::string::String as Display>::fmt` (`coreStringFmtAtom`),
3. `P020` `<core::num::nonzero::NonZero<u8> as Display>::fmt` (`nonZeroU8FmtAtom`),
4. `P019` `<libsignal_core::address::DeviceId as Display>::fmt` (`deviceIdFmtAtom`, `deviceIdFmtSym`),
5. `P018` `<libsignal_core::address::ProtocolAddress as Display>::fmt` (`protocolAddressFmtAtom`,
   `protocolAddressFmtSym`), `rfl`-compatible with `Cli.SpqrSendFmt` (`FmtWriteChunksRel`, `cliFmtSpec`,
   and `ratchet_proto_addr_ref_fmt_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreFmt

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches CodeAtomLoaded RODataAtomLoaded regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add length_leBytes32 length_leBytes64
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepConj_assoc emp_sepConj sepConj_emp sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left
  pers_dup bupd_intro)
open Carbon.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (FmtWriteVtable formatterBytes defaultFmtFlags)
open LibsignalBinary.Generated.Protocol (str1_1_off62Atom str1_1_off10eAtom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPlacement2 ProtocolFmtAndErrRoCtx
  protocolFmtRo_to_str_off62 protocolAddressFmtSym deviceIdFmtSym sessionInvalidSessionErrorFmtSym
  senderKeysInvalidSessionErrorFmtSym coreFmtWriteSym displayStrSym displayU8Sym
  protocolAddressFmtAtom deviceIdFmtAtom nonZeroU8FmtAtom coreStringFmtAtom invalidSessionErrorFmtAtom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtocolAddressOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reaches_pure_4th reaches_forget_ptsTo)

/-! ## 1. Multi-Chunk `Display::fmt` & `core::fmt::write` Contracts (`rfl`-Aligned with `Cli.SpqrSendFmt`) -/

/-- Multi-chunk formatting transition relation (`rfl`-identical to `Cli.SpqrSendFmt.FmtWriteChunksRel`
and `Spqr.ErrorFmt.FmtWriteChunksRel`). -/
@[expose] def FmtWriteChunksRel {σ : Type} (onWrite : σ → List (BitVec 8) → σ → Bool → Prop) :
    List (List (BitVec 8)) → σ → σ → Bool → Prop
  | [], s, s', failed => s' = s ∧ failed = false
  | c :: cs, s, s', failed =>
    (failed = true ∧ onWrite s c s' true) ∨
      ∃ s_mid : σ, onWrite s c s_mid false ∧ FmtWriteChunksRel onWrite cs s_mid s' failed

theorem fmtWriteChunksRel_of_single {σ : Type} {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {bs : List (BitVec 8)} {s s' : σ} {failed : Bool} (h : onWrite s bs s' failed) :
    FmtWriteChunksRel onWrite [bs] s s' failed := by
  cases failed with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨s', h, rfl, rfl⟩

/-- Standard AAPCS64 `Display::fmt(&self @ x0, f @ x1)` contract (`rfl`-identical to
`Cli.SpqrSendFmt.cliFmtSpec` and `Spqr.ErrorFmt.spqrDisplaySpec`). -/
@[expose] def protocolFmtSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (extraPure : Prop) (argRes : SepProp)
    (argChunks : List (List (BitVec 8))) (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ extraPure⌝ ∗
    argRes ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteChunksRel vt.onWrite argChunks s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

@[simp] theorem protocolFmtSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (ep : Prop) (ar : SepProp)
    (cs : List (List (BitVec 8))) (vp fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32) (pr : BitVec 16) (s : σ) :
    (protocolFmtSpec vt sn ep ar cs vp fp dp fdq fl pr s).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem protocolFmtSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (ep : Prop) (ar : SepProp)
    (cs : List (List (BitVec 8))) (vp fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32) (pr : BitVec 16) (s : σ) :
    (protocolFmtSpec vt sn ep ar cs vp fp dp fdq fl pr s).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Unformatted `core::fmt::Arguments` callback specialization (`flags = defaultFmtFlags`, `0#16`). -/
abbrev fmtChunksArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argChunks : List (List (BitVec 8))) (valPtr fmtPtr dataPtr : BitVec 64) (s : σ) : AbiSpec :=
  protocolFmtSpec vt argStackNeed True argRes argChunks valPtr fmtPtr dataPtr .full defaultFmtFlags 0#16 s

/-- `<str as core::fmt::Display>::fmt` (`displayStrSym`, `rfl`-identical to `Spqr.ErrorFmt.displayStrUnpaddedSpec`). -/
@[expose] def displayStrUnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (strStackNeed : Nat) (strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32)
    (prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := strStackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr sdq bs ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo strPtr sdq bs ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

@[simp] theorem displayStrUnpaddedSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (sp : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32) (pr : BitVec 16) (s : σ) :
    (displayStrUnpaddedSpec vt sn sp sdq bs fp dp fdq fl pr s).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem displayStrUnpaddedSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (sp : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32) (pr : BitVec 16) (s : σ) :
    (displayStrUnpaddedSpec vt sn sp sdq bs fp dp fdq fl pr s).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<u8 as core::fmt::Display>::fmt` (`displayU8Sym`) on an unpadded `Formatter`. -/
@[expose] def displayU8UnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (u8StackNeed : Nat) (valPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 8) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32)
    (prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := u8StackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat + 1 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU8 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU8 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

@[simp] theorem displayU8UnpaddedSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (vp : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32) (pr : BitVec 16) (s : σ) :
    (displayU8UnpaddedSpec vt sn vp vdq v fp dp fdq fl pr s).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem displayU8UnpaddedSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (vp : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fp dp : BitVec 64) (fdq : Dfrac) (fl : BitVec 32) (pr : BitVec 16) (s : σ) :
    (displayU8UnpaddedSpec vt sn vp vdq v fp dp fdq fl pr s).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `core::fmt::rt` bytecode for `"{}{lit}{}"` (`[0xc0, lit.length] ++ lit ++ [0xc0, 0x00]`). -/
@[expose] def fmtTemplateArgLitArgBytes (lit : List (BitVec 8)) : List (BitVec 8) :=
  0xc0#8 :: BitVec.ofNat 8 lit.length :: (lit ++ [0xc0#8, 0x00#8])

/-- `core::fmt::write` on the single-argument bare template `"{}"` (`[0xc0#8, 0x00#8]`). -/
@[expose] def fmtWriteArg0Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argChunks : List (List (BitVec 8))) (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      templatePtr.toNat + 2 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗ ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    argRes ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗ ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    argRes ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteChunksRel vt.onWrite argChunks s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

@[simp] theorem fmtWriteArg0Spec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (ar : SepProp) (cs : List (List (BitVec 8)))
    (dp tp : BitVec 64) (tdq : Dfrac) (ap vp fn : BitVec 64) (adq : Dfrac) (s : σ) :
    (fmtWriteArg0Spec vt sn ar cs dp tp tdq ap vp fn adq s).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem fmtWriteArg0Spec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (sn : Nat) (ar : SepProp) (cs : List (List (BitVec 8)))
    (dp tp : BitVec 64) (tdq : Dfrac) (ap vp fn : BitVec 64) (adq : Dfrac) (s : σ) :
    (fmtWriteArg0Spec vt sn ar cs dp tp tdq ap vp fn adq s).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `core::fmt::write` on `"{}{lit}{}"` (`fmtTemplateArgLitArgBytes lit`). -/
@[expose] def fmtWriteArgLitArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStack0 argStack1 : Nat) (argRes0 argRes1 : SepProp)
    (lit : List (BitVec 8)) (chunks0 chunks1 : List (List (BitVec 8)))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max (Nat.max argStack0 argStack1) vt.stackNeed
  pre := fun rb =>
    let tpl := fmtTemplateArgLitArgBytes lit
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      1 ≤ lit.length ∧ lit.length < 128 ∧ templatePtr.toNat + tpl.length ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo templatePtr tdq tpl ∗
    ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
    argRes0 ∗ argRes1 ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    let tpl := fmtTemplateArgLitArgBytes lit
    let out := chunks0 ++ (lit :: chunks1)
    ptsTo templatePtr tdq tpl ∗
    ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
    argRes0 ∗ argRes1 ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteChunksRel vt.onWrite out s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

@[simp] theorem fmtWriteArgLitArgSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (s0 s1 : Nat) (r0 r1 : SepProp) (lit : List (BitVec 8))
    (c0 c1 : List (List (BitVec 8))) (dp tp : BitVec 64) (tdq : Dfrac) (ap v0 f0 v1 f1 : BitVec 64)
    (adq : Dfrac) (s : σ) :
    (fmtWriteArgLitArgSpec vt s0 s1 r0 r1 lit c0 c1 dp tp tdq ap v0 f0 v1 f1 adq s).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem fmtWriteArgLitArgSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (s0 s1 : Nat) (r0 r1 : SepProp) (lit : List (BitVec 8))
    (c0 c1 : List (List (BitVec 8))) (dp tp : BitVec 64) (tdq : Dfrac) (ap v0 f0 v1 f1 : BitVec 64)
    (adq : Dfrac) (s : σ) :
    (fmtWriteArgLitArgSpec vt s0 s1 r0 r1 lit c0 c1 dp tp tdq ap v0 f0 v1 f1 adq s).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- External `core::fmt` callee contract bundle consumed by `Protocol.CoreFmt`. -/
structure ProtocolFmtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) {σ : Type} (vt : FmtWriteVtable onExit ctx σ) where
  strStackNeed : Nat
  u8StackNeed : Nat
  display_str_ok : ∀ strPtr sdq bs fmtPtr dataPtr fdq flags prec s,
    AbiCallOk onExit (pl.symAddr displayStrSym) ctx
      (displayStrUnpaddedSpec vt strStackNeed strPtr sdq bs fmtPtr dataPtr fdq flags prec s)
  display_u8_ok : ∀ valPtr vdq v fmtPtr dataPtr fdq flags prec s,
    AbiCallOk onExit (pl.symAddr displayU8Sym) ctx
      (displayU8UnpaddedSpec vt u8StackNeed valPtr vdq v fmtPtr dataPtr fdq flags prec s)
  fmt_write_arg0_ok : ∀ {ctx1 : SepProp} [SepPersistent ctx1], (ctx1 ⊢ ctx) →
    ∀ argStackNeed argRes argChunks dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s,
      (∀ fmtPtr s0, AbiCallOk onExit fmtFn ctx1
        (fmtChunksArgSpec vt argStackNeed argRes argChunks valPtr fmtPtr dataPtr s0)) →
      AbiCallOk onExit (pl.symAddr coreFmtWriteSym) ctx1
        (fmtWriteArg0Spec vt argStackNeed argRes argChunks dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s)
  fmt_write_arg_lit_arg_ok : ∀ {ctx1 : SepProp} [SepPersistent ctx1], (ctx1 ⊢ ctx) →
    ∀ argStack0 argStack1 argRes0 argRes1 lit chunks0 chunks1
      dataPtr templatePtr tdq argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 adq s,
      (∀ fmtPtr s0, AbiCallOk onExit fmtFn0 ctx1
        (fmtChunksArgSpec vt argStack0 argRes0 chunks0 valPtr0 fmtPtr dataPtr s0)) →
      (∀ fmtPtr s1, AbiCallOk onExit fmtFn1 ctx1
        (fmtChunksArgSpec vt argStack1 argRes1 chunks1 valPtr1 fmtPtr dataPtr s1)) →
      AbiCallOk onExit (pl.symAddr coreFmtWriteSym) ctx1
        (fmtWriteArgLitArgSpec vt argStack0 argStack1 argRes0 argRes1 lit chunks0 chunks1
          dataPtr templatePtr tdq argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 adq s)

/-- Stack budget of `DeviceId::fmt` (`32` B local frame + `core::fmt::write` on `NonZero<u8>::fmt`). -/
@[expose] def deviceIdFmtStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {vt : FmtWriteVtable onExit ctx σ}
    (deps : ProtocolFmtDeps onExit pl ctx vt) : Nat :=
  32 + (112 + Nat.max (32 + deps.u8StackNeed) vt.stackNeed)

/-- Stack budget of `ProtocolAddress::fmt` (`48` B local frame + `core::fmt::write` on
`String::fmt` and `DeviceId::fmt`). -/
@[expose] def protocolAddressFmtStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {vt : FmtWriteVtable onExit ctx σ}
    (deps : ProtocolFmtDeps onExit pl ctx vt) : Nat :=
  48 + (112 + Nat.max (Nat.max deps.strStackNeed (deviceIdFmtStackNeed deps)) vt.stackNeed)

/-! ## 2. Spatial, `.rodata`, & Formatter Byte Helpers -/

private theorem formatterBytes_read0 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (Carbon.Pure.readSlice (formatterBytes d v fl w p) 0 16) 0 = d := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 0 = d; simp

private theorem formatterBytes_read8 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (Carbon.Pure.readSlice (formatterBytes d v fl w p) 0 16) 8 = v := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 8 = v; simp

attribute [local simp] formatterBytes_read0 formatterBytes_read8

private theorem lift_single_fmt_post {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) {bs : List (BitVec 8)} {dataPtr : BitVec 64} {s : σ} {w0 : BitVec 32} :
    (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜vt.onWrite s bs s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed) ⊢
    (∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜FmtWriteChunksRel vt.onWrite [bs] s s' failed ∧ w0 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed) :=
  sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hw, hr⟩ =>
    pure_sepConj_intro_left ⟨fmtWriteChunksRel_of_single hw, hr⟩ Entails.rfl

private theorem protocolFmtSpec_weaken_pure {onExit : ProcessOutcome → Prop}
    {vtCtx ctx : SepProp} [SepPersistent ctx] {σ : Type} {vt : FmtWriteVtable onExit vtCtx σ}
    {entry : BitVec 64} {stackNeed : Nat} {P : Prop} {argRes : SepProp}
    {chunks : List (List (BitVec 8))} {valPtr fmtPtr dataPtr : BitVec 64} {s : σ} (hP : P)
    (hok : AbiCallOk onExit entry ctx
      (protocolFmtSpec vt stackNeed P argRes chunks valPtr fmtPtr dataPtr .full defaultFmtFlags 0#16 s)) :
    AbiCallOk onExit entry ctx (fmtChunksArgSpec vt stackNeed argRes chunks valPtr fmtPtr dataPtr s) :=
  AbiCallOk.conseq
    (spec := protocolFmtSpec vt stackNeed P argRes chunks valPtr fmtPtr dataPtr .full defaultFmtFlags 0#16 s)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [fmtChunksArgSpec, protocolFmtSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, _⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, hP⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hok

private theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size) (by omega) hrel hlen

private theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : Carbon.ObjLink.CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hsplit : state ⊢ state ∗ ctx := by sep_rw [Entails.of_eq (pers_dup ctx)]; sep_perm)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl)) (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx := sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by rw [hlen]; omega)

private theorem ptsToU64_pair_dq (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) = ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) := by
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [show (leBytes64 v0).length = 8 by simp] at h
  exact h.symm

private theorem stack_off_toNat {sp : BitVec 64} {frame off : Nat}
    (hsp : frame ≤ sp.toNat) (hoff : off ≤ frame) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le]; · simp only [BitVec.toNat_ofNat]; omega
    · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sp.toNat - frame + off < 2 ^ 64)]

private theorem stack_base_align16 {sp : BitVec 64} {frame : Nat}
    (hal : sp.toNat % 16 = 0) (hsp : frame ≤ sp.toNat)
    (hf16 : frame % 16 = 0 := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame).toNat % 16 = 0 := by
  have h := stack_off_toNat hsp (off := 0) (by omega) hf
  simp only [BitVec.add_zero, Nat.add_zero] at h
  rw [h]; omega

private theorem stack_base_bound {sp : BitVec 64} {frame sz : Nat}
    (hsp : frame ≤ sp.toNat) (hsz : sz ≤ frame := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame).toNat + sz ≤ 2 ^ 64 := by
  have h := stack_off_toNat hsp (off := 0) (by omega) hf
  simp only [BitVec.add_zero, Nat.add_zero] at h
  have := sp.isLt; omega

/-! ## 3. `P098` `InvalidSessionError::fmt` (`invalidSessionErrorFmtAtom`, `5i`) -/

/-- `InvalidSessionError(&'static str)` (`16` B `[strPtr, bs.length]` at `selfPtr` + backing slice). -/
@[expose] def InvalidSessionErrorAt (selfPtr strPtr : BitVec 64) (rdq sdq : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
  ptsToU64 selfPtr rdq strPtr ∗ ptsToU64 (selfPtr + 8#64) rdq (BitVec.ofNat 64 bs.length) ∗ ptsTo strPtr sdq bs

theorem invalid_session_error_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (selfPtr strPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.atomAddr invalidSessionErrorFmtAtom.id) ctx
      (protocolFmtSpec vt deps.strStackNeed True
        (InvalidSessionErrorAt selfPtr strPtr rdq sdq bs) [bs] selfPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded invalidSessionErrorFmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven := hpl.no_veneers invalidSessionErrorFmtAtom.id 0x10
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [protocolFmtSpec, InvalidSessionErrorAt]
  refine reaches_pure_4th fun ⟨hx0, hx1, hfmtAl, hfmt24, _⟩ => ?_
  subst hx0 hx1
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0.toNat + 16 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp deps.strStackNeed ∗
      ((ptsToU64 rb.x0 rdq strPtr ∗ ptsToU64 (rb.x0 + 8#64) rdq (BitVec.ofNat 64 bs.length)) ∗
       ptsTo strPtr sdq bs ∗ ptsTo rb.x1 fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false))) (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hself16, hstrBd⟩ => ?_
  rw [ptsToU64_pair_dq rb.x0 rdq strPtr (BitVec.ofNat 64 bs.length)]
  sym_steps
  have hcall := deps.display_str_ok strPtr sdq bs rb.x1 dataPtr fdq flags prec s
  sym_call hcall
  rw [← ptsToU64_pair_dq rb.x0 rdq strPtr (BitVec.ofNat 64 bs.length)]
  sep_rw [lift_single_fmt_post vt]; sep_cancel

theorem session_invalid_session_error_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (selfPtr strPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.symAddr sessionInvalidSessionErrorFmtSym) ctx
      (protocolFmtSpec vt deps.strStackNeed True
        (InvalidSessionErrorAt selfPtr strPtr rdq sdq bs) [bs] selfPtr fmtPtr dataPtr fdq flags prec s) := by
  rw [hpl2.sym_sess_invalid_session_err_fmt]
  exact invalid_session_error_fmt_atom_ok vt deps selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s hpl hfmt

theorem sender_keys_invalid_session_error_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (selfPtr strPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.symAddr senderKeysInvalidSessionErrorFmtSym) ctx
      (protocolFmtSpec vt deps.strStackNeed True
        (InvalidSessionErrorAt selfPtr strPtr rdq sdq bs) [bs] selfPtr fmtPtr dataPtr fdq flags prec s) := by
  rw [hpl2.sym_sender_invalid_session_err_fmt]
  exact invalid_session_error_fmt_atom_ok vt deps selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s hpl hfmt

/-! ## 4. `P023` `<alloc::string::String as Display>::fmt` (`coreStringFmtAtom`, `5i`) -/

private theorem rustVecU8_expose_slice (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ (hdrPtr + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
          bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr dq bs ∗
        (if cap = 0 then emp
         else if dq = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
         else emp) := by
  dsimp only [RustVecU8Own]
  refine sepExists_mono fun cap => sepExists_mono fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ => ?_
  have hhdr8_16 : (hdrPtr + 8#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hbufBs : bufPtr.toNat + bs.length ≤ 2 ^ 64 := by omega
  have hpair := ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
  simp only [BitVec.add_assoc] at hpair
  refine pure_sepConj_intro_left ⟨hhdr24, hhdr8_16, hbsCap, hcap63, hbufNe, hbufCap, hbufBs⟩ ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; rw [← hpair]; sep_perm
  · simp only [hc, ↓reduceIte]; rw [← hpair]; sep_perm

private theorem rustVecU8_repack_slice (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (_hhdr8_16 : (hdrPtr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hbsCap : bs.length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufCap : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr dq bs ∗
      (if cap = 0 then emp
       else if dq = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
       else emp)) ⊢ RustVecU8Own block hdrPtr dq bs := by
  have hpair := ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
  simp only [BitVec.add_assoc] at hpair
  rw [← hpair]; dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

theorem core_string_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.atomAddr coreStringFmtAtom.id) ctx
      (protocolFmtSpec vt deps.strStackNeed True (RustVecU8Own block selfPtr dq bs) [bs]
        selfPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded coreStringFmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven := hpl.no_veneers coreStringFmtAtom.id 0x10
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [protocolFmtSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hfmtAl, hfmt24, _⟩ => ?_
  subst hx0 hx1
  sep_rw [rustVecU8_expose_slice block rb.x0 dq bs]
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hhdr24, hhdr8_16, hbsCap, hcap63, hbufNe, hbufCap, hbufBs⟩ => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp deps.strStackNeed ∗
      (ptsToU64 rb.x0 dq (BitVec.ofNat 64 cap) ∗
       ptsTo (rb.x0 + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
       ptsTo bufPtr dq bs ∗
       (if cap = 0 then emp else if dq = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
       else emp) ∗
       ptsTo rb.x1 fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false)) (by sep_perm) ?_
  sym_steps
  have hcall := deps.display_str_ok bufPtr dq bs rb.x1 dataPtr fdq flags prec s
  sym_call hcall
  sep_rw [lift_single_fmt_post vt]
  sep_rw [rustVecU8_repack_slice block rb.x0 bufPtr dq cap bs hhdr24 hhdr8_16 hbsCap hcap63 hbufNe hbufCap]
  sep_cancel

/-! ## 5. `P020` `NonZero<u8>::fmt` (`nonZeroU8FmtAtom`, `10i`) -/

theorem non_zero_u8_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (selfPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.atomAddr nonZeroU8FmtAtom.id) ctx
      (protocolFmtSpec vt (32 + deps.u8StackNeed)
        (selfPtr.toNat + 1 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32)
        (ptsToU8 selfPtr vdq v) [formatDecimalNat v.toNat]
        selfPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded nonZeroU8FmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven := hpl.no_veneers nonZeroU8FmtAtom.id 0x18
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [protocolFmtSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hfmtAl, hfmt24, hval1, hf21, hf23⟩ => ?_
  subst hx0 hx1
  sym_stack_alloc 32
  have hslot_eq : (rb.sp - 32#64 + 16#64) - 4#64 = rb.sp - 32#64 + 12#64 := by bv_omega
  have hslot_bd : (rb.sp - 32#64 + 12#64).toNat + 1 ≤ 2 ^ 64 := by
    have := stack_off_toNat hsp_bound (off := 12) (by decide)
    have := rb.sp.isLt; omega
  have hsp32_al : (rb.sp - 32#64).toNat % 16 = 0 := stack_base_align16 hsp hsp_bound
  stack_frame split (rb.sp - 32#64) [12, 1, 3, 16]
  dsimp only [ptsToU8]
  sym_steps
  have htrunc_v : BitVec.truncate 8 (BitVec.zeroExtend 64 v) = v := by revert v; decide
  simp only [hslot_eq, htrunc_v]
  have hcall := deps.display_u8_ok (rb.sp - 32#64 + 12#64) .full v rb.x1 dataPtr fdq flags prec s
  dsimp only [displayU8UnpaddedSpec, ptsToU8] at hcall
  sym_call hcall
  sym_steps
  refine reaches_forget_ptsTo (rb.sp - 32#64 + 12#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb.sp - 32#64 + 16#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  stack_frame join (rb.sp - 32#64)
  sym_stack_free
  sym_ret
  sep_rw [lift_single_fmt_post vt]
  refine Entails.trans ?_ (bupd_intro _)
  sep_cancel

/-! ## 6. `P019` `DeviceId::fmt` (`deviceIdFmtAtom`, `deviceIdFmtSym`, `15i`) -/

theorem device_id_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (selfPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.atomAddr deviceIdFmtAtom.id) ctx
      (protocolFmtSpec vt (deviceIdFmtStackNeed deps) (selfPtr.toNat + 1 ≤ 2 ^ 64)
        (ptsToU8 selfPtr vdq v) [formatDecimalNat v.toNat]
        selfPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded deviceIdFmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hro62 : ctx ⊢ RODataAtomLoaded str1_1_off62Atom pl :=
    Entails.trans hfmt (protocolFmtRo_to_str_off62 hpl2)
  have hven := hpl.no_veneers deviceIdFmtAtom.id 0x2c
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [protocolFmtSpec, deviceIdFmtStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, _hfmtAl, hfmt24, hval1⟩ => ?_
  subst hx0 hx1
  sym_stack_alloc 32
  have hsp32_al : (rb.sp - 32#64).toNat % 16 = 0 := stack_base_align16 hsp hsp_bound
  have hargs_al : (rb.sp - 32#64).toNat % 8 = 0 := by omega
  have hargs_bd : (rb.sp - 32#64).toNat + 16 ≤ 2 ^ 64 := stack_base_bound hsp_bound
  refine reaches_with_roData hcode hro62 fun hsub hcode' hroBd => ?_
  have hroBd2 : (pl.atomAddr str1_1_off62Atom.id).toNat + 2 ≤ 2 ^ 64 := hroBd
  have htpl_eq : str1_1_off62Atom.bytes = [0xc0#8, 0x00#8] := rfl
  rw [htpl_eq] at hsub hcode' ⊢
  sym_steps
  have hcb : ∀ fmtPtr0 s0,
      AbiCallOk onExit (pl.atomAddr nonZeroU8FmtAtom.id)
        (ctx ∗ ptsTo (pl.atomAddr str1_1_off62Atom.id) .discarded [0xc0#8, 0x00#8])
        (fmtChunksArgSpec vt (32 + deps.u8StackNeed) (ptsToU8 rb.x0 vdq v)
          [formatDecimalNat v.toNat] rb.x0 fmtPtr0 dataPtr s0) := fun fmtPtr0 s0 =>
    AbiCallOk.mono_ctx hsub
      (protocolFmtSpec_weaken_pure ⟨hval1, rfl, rfl⟩
        (non_zero_u8_fmt_atom_ok vt deps rb.x0 vdq v fmtPtr0 dataPtr .full defaultFmtFlags 0#16 s0 hpl hfmt))
  have hfw := deps.fmt_write_arg0_ok hsub (32 + deps.u8StackNeed) (ptsToU8 rb.x0 vdq v)
    [formatDecimalNat v.toNat] dataPtr (pl.atomAddr str1_1_off62Atom.id) .discarded
    (rb.sp - 32#64) rb.x0 (pl.atomAddr nonZeroU8FmtAtom.id) .full s hcb
  sym_call hfw
  sym_steps
  refine reaches_forget_ptsTo (rb.sp - 32#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb.sp - 32#64 + 16#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hun32 : (ptsToUninit (rb.sp - 32#64) 16 ∗ ptsToUninit (rb.sp - 32#64 + 16#64) 16) =
      ptsToUninit (rb.sp - 32#64) 32 :=
    (ptsToUninit_add (addr := rb.sp - 32#64) (m := 16) (n := 16) (by decide)).symm
  sep_rw [Entails.of_eq hun32]
  sym_stack_free; sym_ret

theorem device_id_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (selfPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.symAddr deviceIdFmtSym) ctx
      (protocolFmtSpec vt (deviceIdFmtStackNeed deps) (selfPtr.toNat + 1 ≤ 2 ^ 64)
        (ptsToU8 selfPtr vdq v) [formatDecimalNat v.toNat] selfPtr fmtPtr dataPtr fdq flags prec s) := by
  rw [hpl2.sym_device_id_fmt]
  exact device_id_fmt_atom_ok vt deps selfPtr vdq v fmtPtr dataPtr fdq flags prec s hpl hpl2 hfmt

/-! ## 7. `P018` `ProtocolAddress::fmt` (`protocolAddressFmtAtom`, `protocolAddressFmtSym`, `18i`) -/

private theorem ptsToU32_split_head (ptr : BitVec 64) (dq : Dfrac) (v : BitVec 32) (_hb : ptr.toNat + 4 ≤ 2 ^ 64) :
    ptsToU32 ptr dq v = (ptsToU8 ptr dq (v.truncate 8) ∗ ptsTo (ptr + 1#64) dq (leBytes32 v).tail) := by
  have hcons : leBytes32 v = [v.truncate 8] ++ (leBytes32 v).tail := by dsimp [leBytes32]; rfl
  have hlen : [v.truncate 8].length + (leBytes32 v).tail.length = 4 := by
    rw [← List.length_append, ← hcons, length_leBytes32]
  dsimp only [ptsToU32, ptsToU8]; conv_lhs => rw [hcons]
  rw [ptsTo_append (by omega), List.length_singleton]

private theorem protocolAddressOwn_expose (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (deviceId : BitVec 32) :
    ProtocolAddressOwn block ptr dq nameBytes deviceId ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ (ptr + 24#64).toNat + 4 ≤ 2 ^ 64 ∧
          (ptr + 24#64).toNat + 1 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq (deviceId.truncate 8) ∗
        (ptsTo (ptr + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (ptr + 28#64) dq pad) := by
  dsimp only [ProtocolAddressOwn]
  refine sepExists_mono fun pad => pure_sepConj_elim_left fun ⟨hp32, hpad4⟩ => ?_
  have hp24_4 : (ptr + 24#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have hp24_1 : (ptr + 24#64).toNat + 1 ≤ 2 ^ 64 := by omega
  rw [ptsToU32_split_head (ptr + 24#64) dq deviceId hp24_4]; simp only [BitVec.add_assoc]
  exact pure_sepConj_intro_left ⟨hp32, hp24_4, hp24_1, hpad4⟩ (by sep_perm)

private theorem protocolAddressOwn_repack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (deviceId : BitVec 32)
    (pad : List (BitVec 8)) (hp32 : ptr.toNat + 32 ≤ 2 ^ 64)
    (hp24_4 : (ptr + 24#64).toNat + 4 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq (deviceId.truncate 8) ∗
      (ptsTo (ptr + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (ptr + 28#64) dq pad)) ⊢
      ProtocolAddressOwn block ptr dq nameBytes deviceId := by
  have hsp := ptsToU32_split_head (ptr + 24#64) dq deviceId hp24_4
  simp only [BitVec.add_assoc] at hsp; dsimp only [ProtocolAddressOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hp32, hpad4⟩ ?_; rw [hsp]; sep_perm

private theorem merge_args32 (sp : BitVec 64) (v0 f0 v1 f1 : BitVec 64) :
    (ptsTo sp .full (leBytes64 v0 ++ leBytes64 f0) ∗
      ptsTo (sp + 16#64) .full (leBytes64 v1 ++ leBytes64 f1)) =
      ptsTo sp .full (leBytes64 v0 ++ leBytes64 f0 ++ (leBytes64 v1 ++ leBytes64 f1)) := by
  have h := ptsTo_append (addr := sp) (dq := .full)
    (bs1 := leBytes64 v0 ++ leBytes64 f0) (bs2 := leBytes64 v1 ++ leBytes64 f1) (by simp)
  simpa using h.symm

/-- Chunks emitted by `<ProtocolAddress as Display>::fmt`: `[name, ".", decimal(device_id)]`. -/
@[expose] def protocolAddressFmtChunks (nameBytes : List (BitVec 8))
    (deviceId : BitVec 32) : List (List (BitVec 8)) :=
  [nameBytes, [0x2e#8], formatDecimalNat (deviceId.truncate 8).toNat]

theorem protocol_address_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (block : BitVec 64 → Nat → SepProp) (addrPtr : BitVec 64) (dq : Dfrac)
    (nameBytes : List (BitVec 8)) (deviceId : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.atomAddr protocolAddressFmtAtom.id) ctx
      (protocolFmtSpec vt (protocolAddressFmtStackNeed deps) True
        (ProtocolAddressOwn block addrPtr dq nameBytes deviceId)
        (protocolAddressFmtChunks nameBytes deviceId) addrPtr fmtPtr dataPtr fdq flags prec s) := by
  have hcode : ctx ⊢ CodeAtomLoaded protocolAddressFmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hro10e : ctx ⊢ RODataAtomLoaded str1_1_off10eAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven := hpl.no_veneers protocolAddressFmtAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [protocolFmtSpec, protocolAddressFmtStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, _hfmtAl, hfmt24, _⟩ => ?_
  subst hx0 hx1
  sep_rw [protocolAddressOwn_expose block rb.x0 dq nameBytes deviceId]
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hp32, hp24_4, hp24_1, hpad4⟩ => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      StackBelow rb.sp (48 + (112 + (deps.strStackNeed.max (deviceIdFmtStackNeed deps)).max vt.stackNeed)) ∗
      (RustVecU8Own block rb.x0 dq nameBytes ∗
       ptsToU8 (rb.x0 + 24#64) dq (deviceId.truncate 8) ∗
       (ptsTo (rb.x0 + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (rb.x0 + 28#64) dq pad) ∗
       ptsTo rb.x1 fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false)) (by sep_perm) ?_
  sym_stack_alloc 48
  have hsp48_al : (rb.sp - 48#64).toNat % 16 = 0 := stack_base_align16 hsp hsp_bound
  have hargs_al : (rb.sp - 48#64).toNat % 8 = 0 := by omega
  have hargs_bd : (rb.sp - 48#64).toNat + 32 ≤ 2 ^ 64 := stack_base_bound hsp_bound
  stack_frame split (rb.sp - 48#64) [16, 16, 16]
  refine reaches_with_roData hcode hro10e fun hsub hcode' hroBd => ?_
  have hroBd5 : (pl.atomAddr str1_1_off10eAtom.id).toNat + (fmtTemplateArgLitArgBytes [0x2e#8]).length ≤ 2 ^ 64 := hroBd
  have htpl_eq : str1_1_off10eAtom.bytes = fmtTemplateArgLitArgBytes [0x2e#8] := rfl
  rw [htpl_eq] at hsub hcode' ⊢
  sym_steps
  sep_rw [Entails.of_eq (merge_args32 (rb.sp - 48#64)
    rb.x0 (pl.atomAddr coreStringFmtAtom.id) (rb.x0 + 24#64) (pl.symAddr deviceIdFmtSym))]
  have hcb0 : ∀ fmtPtr0 s0,
      AbiCallOk onExit (pl.atomAddr coreStringFmtAtom.id)
        (ctx ∗ ptsTo (pl.atomAddr str1_1_off10eAtom.id) .discarded (fmtTemplateArgLitArgBytes [0x2e#8]))
        (fmtChunksArgSpec vt deps.strStackNeed (RustVecU8Own block rb.x0 dq nameBytes)
          [nameBytes] rb.x0 fmtPtr0 dataPtr s0) := fun fmtPtr0 s0 =>
    AbiCallOk.mono_ctx hsub
      (core_string_fmt_atom_ok vt deps block rb.x0 dq nameBytes fmtPtr0 dataPtr .full defaultFmtFlags 0#16 s0 hpl hfmt)
  have hcb1 : ∀ fmtPtr1 s1,
      AbiCallOk onExit (pl.symAddr deviceIdFmtSym)
        (ctx ∗ ptsTo (pl.atomAddr str1_1_off10eAtom.id) .discarded (fmtTemplateArgLitArgBytes [0x2e#8]))
        (fmtChunksArgSpec vt (deviceIdFmtStackNeed deps)
          (ptsToU8 (rb.x0 + 24#64) dq (deviceId.truncate 8))
          [formatDecimalNat (deviceId.truncate 8).toNat] (rb.x0 + 24#64) fmtPtr1 dataPtr s1) :=
    fun fmtPtr1 s1 =>
      AbiCallOk.mono_ctx hsub
        (protocolFmtSpec_weaken_pure hp24_1
          (device_id_fmt_sym_ok vt deps (rb.x0 + 24#64) dq (deviceId.truncate 8)
            fmtPtr1 dataPtr .full defaultFmtFlags 0#16 s1 hpl hpl2 hfmt))
  have ⟨hlit1, hlit2⟩ : 1 ≤ ([0x2e#8] : List (BitVec 8)).length ∧ ([0x2e#8] : List (BitVec 8)).length < 128 := by decide
  have hfw := deps.fmt_write_arg_lit_arg_ok hsub deps.strStackNeed (deviceIdFmtStackNeed deps)
    (RustVecU8Own block rb.x0 dq nameBytes) (ptsToU8 (rb.x0 + 24#64) dq (deviceId.truncate 8))
    [0x2e#8] [nameBytes] [formatDecimalNat (deviceId.truncate 8).toNat]
    dataPtr (pl.atomAddr str1_1_off10eAtom.id) .discarded
    (rb.sp - 48#64) rb.x0 (pl.atomAddr coreStringFmtAtom.id)
    (rb.x0 + 24#64) (pl.symAddr deviceIdFmtSym) .full s hcb0 hcb1
  sym_call hfw
  sym_steps
  refine reaches_forget_ptsTo (rb.sp - 48#64) 32 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb.sp - 48#64 + 32#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hun32 : ptsToUninit (rb.sp - 48#64) 32 =
      (ptsToUninit (rb.sp - 48#64) 16 ∗ ptsToUninit (rb.sp - 48#64 + 16#64) 16) :=
    ptsToUninit_add (addr := rb.sp - 48#64) (m := 16) (n := 16) (by decide)
  sep_rw [Entails.of_eq hun32]
  stack_frame join (rb.sp - 48#64)
  sym_stack_free
  sym_ret
  refine Entails.trans (sepConj_elim_right _ _) ?_
  sep_rw [protocolAddressOwn_repack block rb.x0 dq nameBytes deviceId pad hp32 hp24_4 hpad4]
  refine Entails.trans ?_ (bupd_intro _)
  dsimp only [protocolAddressFmtChunks, List.cons_append, List.nil_append]
  sep_cancel

theorem protocol_address_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (deps : ProtocolFmtDeps onExit pl ctx vt)
    (block : BitVec 64 → Nat → SepProp) (addrPtr : BitVec 64) (dq : Dfrac)
    (nameBytes : List (BitVec 8)) (deviceId : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl) :
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolFmtSpec vt (protocolAddressFmtStackNeed deps) True
        (ProtocolAddressOwn block addrPtr dq nameBytes deviceId)
        (protocolAddressFmtChunks nameBytes deviceId) addrPtr fmtPtr dataPtr fdq flags prec s) := by
  rw [hpl2.sym_proto_addr_fmt]
  exact protocol_address_fmt_atom_ok vt deps block addrPtr dq nameBytes deviceId
    fmtPtr dataPtr fdq flags prec s hpl hpl2 hfmt

end LibsignalBinary.Proofs.Protocol.CoreFmt
