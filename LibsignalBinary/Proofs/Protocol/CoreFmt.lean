/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5CoreFmt1Decomp
import GeneratedLean.VDec.ProtoV5CoreFmt2Decomp
import GeneratedLean.VDec.ProtoV5CoreFmt3Decomp
import GeneratedLean.VDec.ProtoV5CoreFmt4Decomp
import GeneratedLean.VDec.ProtoV5CoreFmt5Decomp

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
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent
  Entails CodeAtomLoaded RODataAtomLoaded emp ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToUninit ptsTo_nil ptsTo_append length_leBytes32
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (FmtWriteVtable formatterBytes formatterBytes_focus_pair64 defaultFmtFlags)
open LibsignalBinary.Generated.Protocol (str1_1_off62Atom str1_1_off10eAtom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPlacement2 ProtocolFmtAndErrRoCtx
  protocolFmtRo_to_str_off62 protocolAddressFmtSym deviceIdFmtSym sessionInvalidSessionErrorFmtSym
  senderKeysInvalidSessionErrorFmtSym coreFmtWriteSym displayStrSym displayU8Sym
  protocolAddressFmtAtom deviceIdFmtAtom nonZeroU8FmtAtom coreStringFmtAtom invalidSessionErrorFmtAtom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtocolAddressOwn)
open ProofLib.V4 (AllocaId CallConv CallConvId CallConvTable SymId V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (Arm64AtomHints Arm64EnvCtx Arm64Loc
  aapcs64CallConv arm64AtomBridge_abiLowerSoundTermNoTpidrWith arm64V4Arch
  checkArm64Atom checkAtomNoTpidr)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  abiCallOk_of_wpProgCall_gpr arm64ExtSound_empty arm64ProgLinked_empty arm64ProgLinked_add
  fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr1 wpProgTerm_tailCall_ext_gpr1)
open GeneratedLean.VDec.ProtoV5CoreFmt1Decomp (protoCoreFmt1_ccTable protoCoreFmt1_hints protoCoreFmt1_l2
  protoCoreFmt1_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5CoreFmt2Decomp (protoCoreFmt2_ccTable protoCoreFmt2_hints protoCoreFmt2_l2
  protoCoreFmt2_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5CoreFmt3Decomp (protoCoreFmt3_ccTable protoCoreFmt3_hints protoCoreFmt3_l2
  protoCoreFmt3_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5CoreFmt4Decomp (protoCoreFmt4_ccTable protoCoreFmt4_hints protoCoreFmt4_l2
  protoCoreFmt4_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5CoreFmt5Decomp (protoCoreFmt5_hints)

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

#derive_abi_frames protocolFmtSpec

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

#derive_abi_frames displayStrUnpaddedSpec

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

#derive_abi_frames displayU8UnpaddedSpec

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

#derive_abi_frames fmtWriteArg0Spec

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

#derive_abi_frames fmtWriteArgLitArgSpec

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

/-! ## 2. Spatial, `.rodata`, & V5 Bridge Helpers -/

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

private theorem atomVeneers_of_core {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : ProtocolPlacementCore pl) (atom : AtomSep.ObjLink.CodeAtom) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers atom.id))

private theorem roData_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have hpts : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
    simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
      roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size) (by omega) hrel hlen
  refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
  refine Entails.trans (sepConj_mono (roDataAtomLoaded_bounds atom pl) hpts) ?_
  exact pure_sepConj_elim_left fun ⟨_, h48⟩ =>
    pure_sepConj_intro_left (by rw [hlen]; omega) Entails.rfl

private def regsOfGpr : List (BitVec 64) → MachineRegs
  | [x0] => { x0 }
  | [x0, x1] => { x0, x1 }
  | [x0, x1, x2] => { x0, x1, x2 }
  | [x0, x1, x2, x3] => { x0, x1, x2, x3 }
  | _ => {}

private def abiPreGpr (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private def abiPostGpr (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private theorem pure_elim_2nd {A B C : SepProp} {P : Prop} (h : P → (A ∗ B) ⊢ C) :
    (A ∗ ⌜P⌝ ∗ B) ⊢ C :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (s : String) :
    pl.resolveTarget (.sym s false) 0 = pl.symAddr s := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_ofNat]

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_ofNat]

private theorem formatterBytes_unfocus_pair64 (fmtPtr dataPtr vtablePtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) :
    (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtablePtr) ∗
      (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtablePtr) -∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vtablePtr flags width prec))) ⊢
      ptsTo fmtPtr fdq (formatterBytes dataPtr vtablePtr flags width prec) :=
  Entails.trans (by sep_perm) (AtomSep.sepImp_elim (P :=
    (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtablePtr) -∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vtablePtr flags width prec))) Entails.rfl)

private theorem roData_ctx_extract {ctx R C : SepProp} [SepPersistent ctx]
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) ⊢ C)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    (ctx ∗ R) ⊢ C := by
  have h1 : ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hro (roData_ptsTo_bounds hrel hlen)))
  refine Entails.trans (sepConj_mono_left R h1) ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine pure_elim_2nd fun hbd => ?_
  exact Entails.trans (by sep_perm) (hk hbd)

private theorem ptsToU64_pair_dq (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) = ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) := by
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [show (leBytes64 v0).length = 8 by simp] at h
  exact h.symm

private def withCallFamily {α : Type*} (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (specOf : α → V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with calls := fun s c sp => (s = sym ∧ c = cc ∧ ∃ a : α, sp = specOf a) ∨ env.calls s c sp }

private theorem withCallFamily_self {α : Type*} (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (specOf : α → V4CallSpec SepProp) (a : α) :
    (withCallFamily env sym cc specOf).calls sym cc (specOf a) :=
  Or.inl ⟨rfl, rfl, a, rfl⟩

private theorem arm64ExtSound_withCallFamily_abiCallOk_gpr {α : Type*}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    {nArgs nRets : Nat} {abiSpec : α → AbiSpec}
    {preFn : α → List (BitVec 64) → SepProp} {postFn : α → List (BitVec 64) → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : ∀ a, (abiSpec a).stackNeed ≤ stackOf sym)
    (hPre : ∀ a (rb : MachineRegs), preFn a (aapcs64GprVals nArgs rb) ⊢ (abiSpec a).pre rb)
    (hPost : ∀ a (rb rb' : MachineRegs), (abiSpec a).post rb rb' ⊢ postFn a (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : ∀ a, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec a) .sysv)
    (hA : nArgs ≤ 8 := by decide) (hR : nRets ≤ 8 := by decide) :
    Arm64ExtSound onExit ctx
      (withCallFamily ext sym ccId fun a => mkV4GprSpec ccId nArgs nRets (preFn a) (postFn a))
      stackOf .sysv := by
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, a, rfl⟩ | hOld
  · have hEq : c = aapcs64CallConv nArgs nRets 0 0 false := by
      dsimp only [withCallFamily] at hLk; rw [hCc] at hLk; exact Option.some.inj hLk.symm
    subst hEq
    have hSigEq : sig = AtomSep.ABI.V2.CallSig.c nArgs nRets (stackOf s) .sysv := by
      have := ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C nArgs nRets (stackOf s) .sysv hA hR
      rw [this] at hSig; exact Option.some.inj hSig.symm
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (hStack a) (hPre a) (hPost a) (hOk a) hA hR
  · exact hPrev s cId c sig sp hOld hLk hSig

private abbrev singleCalleeExt {α : Type*} (symAddr : SymId → BitVec 64)
    (ccTable : CallConvTable Arm64Loc) (calleeSym : SymId) (calleeNArgs : Nat)
    (calleeSpec : α → AbiSpec) : Arm64EnvCtx :=
  withCallFamily (Arm64EnvCtx.empty symAddr ccTable) calleeSym 1
    fun a => mkV4GprSpec 1 calleeNArgs 1 (abiPreGpr (calleeSpec a)) (abiPostGpr (calleeSpec a))

private theorem singleCallee_abiCallOk_gpr2 {α : Type*} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    (symAddr : SymId → BitVec 64) (ccTable : CallConvTable Arm64Loc) (stackOf : SymId → Nat)
    (entrySym calleeSym : SymId) (calleeNArgs : Nat) (fn : V4Fn)
    (abPred : (AllocaId → BitVec 64) → Prop) (spec : AbiSpec) (calleeSpec : α → AbiSpec)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by rfl)
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv calleeNArgs 1 0 0 false) := by rfl)
    (hStackEntry : stackOf entrySym ≤ spec.stackNeed := by exact Nat.le_refl _)
    (hStackCallee : ∀ a, (calleeSpec a).stackNeed ≤ stackOf calleeSym := by intro _; exact Nat.le_refl _)
    (hCalleeOk : ∀ a, AbiCallOk onExit (symAddr calleeSym) ctx (calleeSpec a) .sysv)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
        envCtx.symAddr = (singleCalleeExt symAddr ccTable calleeSym calleeNArgs calleeSpec).symAddr →
        envCtx.callsInd = (singleCalleeExt symAddr ccTable calleeSym calleeNArgs calleeSpec).callsInd →
        envCtx.callConvs = (singleCalleeExt symAddr ccTable calleeSym calleeNArgs calleeSpec).callConvs →
        (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
          (sp : V4CallSpec SepProp),
          ccTable.lookup cId = some c →
          ProofLib.Arm64.V4.callConvToCallSig? c (stackOf s) .sysv = some sig →
          envCtx.calls s cId sp →
          ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (symAddr s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
        ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit (symAddr entrySym) ctx envCtx
          (aapcs64CallConv 2 1 0 0 false) (stackOf entrySym) .sysv abPred fn)
    (hWp : ∀ x0 x1 : BitVec 64,
        (ctx ∗ abiPreGpr spec [x0, x1]) ⊢
          ProofLib.Core.V5.wpProgCall arm64V4Arch .erased
            (MidProg.add MidProg.empty entrySym { fn, cc := 0, abPred })
            (singleCalleeExt symAddr ccTable calleeSym calleeNArgs calleeSpec) { tlsBase := 0#64 }
            (fun o _ => onExit o) entrySym 0 [.int .w64 x0, .int .w64 x1]
            (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets (abiPostGpr spec [x0, x1])))
    (hA : calleeNArgs ≤ 8 := by decide)
    (hPre : ∀ rb, spec.pre rb ⊢ abiPreGpr spec (aapcs64GprVals 2 rb) := by intros; exact Entails.rfl)
    (hPost : ∀ rb rb', abiPostGpr spec (aapcs64GprVals 2 rb) (aapcs64GprVals 1 rb') ⊢ spec.post rb rb' := by intros; exact Entails.rfl)
    (hCPre : ∀ a rb, abiPreGpr (calleeSpec a) (aapcs64GprVals calleeNArgs rb) ⊢ (calleeSpec a).pre rb := by intros; exact Entails.rfl)
    (hCPost : ∀ a rb rb', (calleeSpec a).post rb rb' ⊢ abiPostGpr (calleeSpec a) (aapcs64GprVals calleeNArgs rb) (aapcs64GprVals 1 rb') := by intros; exact Entails.rfl) :
    AbiCallOk onExit (symAddr entrySym) ctx spec .sysv := by
  let ext := singleCalleeExt symAddr ccTable calleeSym calleeNArgs calleeSpec
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFamily_abiCallOk_gpr
      (arm64ExtSound_empty symAddr ccTable stackOf) hCc1 hStackCallee hCPre hCPost hCalleeOk hA
  let P := MidProg.add MidProg.empty entrySym { fn, cc := 0, abPred }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) hCc0 hLower
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := entrySym) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked hCc0 hStackEntry (abiPreGpr spec) (abiPostGpr spec) hPre hPost ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  exact hWp x0 x1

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded invalidSessionErrorFmtAtom pl :=
    atomVeneers_of_core hpl invalidSessionErrorFmtAtom
  refine singleCallee_abiCallOk_gpr2 (α := Unit)
    (fun | 0 => pl.symAddr displayStrSym | _ => pl.atomAddr invalidSessionErrorFmtAtom.id)
    protoCoreFmt2_ccTable (fun _ => deps.strStackNeed) 1 0 3 protoCoreFmt2_l2
    (ProofLib.Arm64.V4.FrameChunksAbLayout protoCoreFmt2_hints.frameSize protoCoreFmt2_hints.chunks) _
    (fun _ => displayStrUnpaddedSpec vt deps.strStackNeed strPtr sdq bs fmtPtr dataPtr fdq flags prec s)
    (hCalleeOk := fun _ => deps.display_str_ok strPtr sdq bs fmtPtr dataPtr fdq flags prec s)
    (hLower := fun envCtx _ _ _ hCalls => by
      have hLs := protoCoreFmt2_lowerSoundWith onExit pl ctx envCtx deps.strStackNeed
        (fun _ => deps.strStackNeed) hcode hven (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          simp only [protoCoreFmt2_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, by rw [resolveTarget_sym_zero]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
      rw [show protoCoreFmt2_hints.frameSize + deps.strStackNeed = deps.strStackNeed from Nat.zero_add _] at hLs
      exact hLs)
    (hWp := fun x0 x1 => by
      dsimp only [abiPreGpr, regsOfGpr, protocolFmtSpec, InvalidSessionErrorAt]
      prog_inline; intro ab _; wp_erased_enter_l2
      refine pure_elim_2nd fun ⟨hx0, hx1, hfmtAl, hfmt24, _⟩ => ?_
      subst x0 x1; rw [sepConj_assoc]
      refine pure_elim_2nd fun ⟨hself16, hstrBd⟩ => ?_
      prog_steps
      refine wpProgTerm_tailCall_ext_gpr1
        (F := ctx ∗ ptsToU64 selfPtr rdq strPtr ∗ ptsToU64 (selfPtr + 8#64) rdq (BitVec.ofNat 64 bs.length))
        (xs := [strPtr, BitVec.ofNat 64 bs.length, fmtPtr])
        (by rfl) (withCallFamily_self _ _ _ _ ()) (by rfl) (by rfl)
        (by
          dsimp only [abiPreGpr, regsOfGpr, displayStrUnpaddedSpec]
          refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hfmtAl, hfmt24, hstrBd⟩ Entails.rfl))
          sep_perm)
        ?_
      intro r0
      dsimp only [abiPostGpr, regsOfGpr, displayStrUnpaddedSpec, protocolFmtSpec, InvalidSessionErrorAt,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      sep_rw [lift_single_fmt_post vt]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself16, hstrBd⟩ Entails.rfl))
      sep_cancel)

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded coreStringFmtAtom pl :=
    atomVeneers_of_core hpl coreStringFmtAtom
  refine singleCallee_abiCallOk_gpr2 (α := BitVec 64)
    (fun | 0 => pl.symAddr displayStrSym | _ => pl.atomAddr coreStringFmtAtom.id)
    protoCoreFmt1_ccTable (fun _ => deps.strStackNeed) 1 0 3 protoCoreFmt1_l2
    (ProofLib.Arm64.V4.FrameChunksAbLayout protoCoreFmt1_hints.frameSize protoCoreFmt1_hints.chunks) _
    (fun bufPtr => displayStrUnpaddedSpec vt deps.strStackNeed bufPtr dq bs fmtPtr dataPtr fdq flags prec s)
    (hCalleeOk := fun bufPtr => deps.display_str_ok bufPtr dq bs fmtPtr dataPtr fdq flags prec s)
    (hLower := fun envCtx _ _ _ hCalls => by
      have hLs := protoCoreFmt1_lowerSoundWith onExit pl ctx envCtx deps.strStackNeed
        (fun _ => deps.strStackNeed) hcode hven (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          simp only [protoCoreFmt1_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, by rw [resolveTarget_sym_zero]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
      rw [show protoCoreFmt1_hints.frameSize + deps.strStackNeed = deps.strStackNeed from Nat.zero_add _] at hLs
      exact hLs)
    (hWp := fun x0 x1 => by
      dsimp only [abiPreGpr, regsOfGpr, protocolFmtSpec]
      prog_inline; intro ab _; wp_erased_enter_l2
      refine pure_elim_2nd fun ⟨hx0, hx1, hfmtAl, hfmt24, _⟩ => ?_
      subst x0 x1
      sep_rw [rustVecU8_expose_slice block selfPtr dq bs]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hhdr24, hhdr8_16, hbsCap, hcap63, hbufNe, hbufCap, hbufBs⟩ => ?_
      have hpair := ptsToU64_pair_dq (selfPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
      simp only [BitVec.add_assoc] at hpair; rw [← hpair]
      prog_steps
      refine wpProgTerm_tailCall_ext_gpr1
        (F := ctx ∗ ptsToU64 selfPtr dq (BitVec.ofNat 64 cap) ∗
          ptsToU64 (selfPtr + 8#64) dq bufPtr ∗ ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp else if dq = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))
        (xs := [bufPtr, BitVec.ofNat 64 bs.length, fmtPtr])
        (by rfl) (withCallFamily_self _ _ _ _ bufPtr) (by rfl) (by rfl)
        (by
          dsimp only [abiPreGpr, regsOfGpr, displayStrUnpaddedSpec]
          refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hfmtAl, hfmt24, hbufBs⟩ Entails.rfl))
          sep_perm)
        ?_
      intro r0
      dsimp only [abiPostGpr, regsOfGpr, displayStrUnpaddedSpec, protocolFmtSpec,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      sep_rw [lift_single_fmt_post vt]
      have hrep := rustVecU8_repack_slice block selfPtr bufPtr dq cap bs hhdr24 hhdr8_16 hbsCap hcap63 hbufNe hbufCap
      rw [← hpair] at hrep; sep_rw [hrep]; sep_cancel)

/-! ## 5. `P020` `NonZero<u8>::fmt` (`nonZeroU8FmtAtom`, `10i`) -/

private def nonZeroU8_ccTable : CallConvTable Arm64Loc :=
  ProofLib.Arm64.V4.arm64CallConvTableOf [(0, aapcs64CallConv 2 1 0 0 false), (1, aapcs64CallConv 2 1 0 0 false)]

private def nonZeroU8_hints : Arm64AtomHints :=
  { protoCoreFmt5_hints with
    blocks := protoCoreFmt5_hints.blocks.map fun b =>
      { b with entryLocs := [(Arm64Loc.x 1, 0), (Arm64Loc.x 0, 1)] } }

private def nonZeroU8_l1 : V4Fn :=
  { cc := 0, entry := 0, allocas := [{ size := 16, align := 16 }],
    blocks := [{
      params := [.int .w64, .int .w64],
      ops := [
        .pure (.allocaAddr 0 16) [],
        .load .w8 2,
        .pure (.zext .w8 .w64) [0],
        .pure (.const .w64 4#64) [],
        .pure (.bin .sub .w64) [3, 0],
        .pure (.const .w64 0xfffffffffffffffc#64) [],
        .pure (.bin .add .w64) [5, 0],
        .pure (.trunc .w64 .w8) [4],
        .store .w8 1 0,
        .call 0 1 [3, 8]
      ],
      term := .ret [0]
    }] }

private theorem nonZeroU8_atom_ok :
    checkArm64Atom nonZeroU8FmtAtom nonZeroU8_ccTable nonZeroU8_hints nonZeroU8_l1 = true := by
  decide +kernel

private theorem nonZeroU8_no_tpidr :
    checkAtomNoTpidr nonZeroU8FmtAtom nonZeroU8_hints = true := by
  decide +kernel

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded nonZeroU8FmtAtom pl :=
    atomVeneers_of_core hpl nonZeroU8FmtAtom
  refine singleCallee_abiCallOk_gpr2 (α := BitVec 64)
    (fun | 0 => pl.symAddr displayU8Sym | _ => pl.atomAddr nonZeroU8FmtAtom.id)
    nonZeroU8_ccTable (fun | 0 => deps.u8StackNeed | _ => 32 + deps.u8StackNeed) 1 0 2 nonZeroU8_l1
    (ProofLib.Arm64.V4.FrameChunksAbLayout nonZeroU8_hints.frameSize nonZeroU8_hints.chunks) _
    (fun valPtr => displayU8UnpaddedSpec vt deps.u8StackNeed valPtr .full v fmtPtr dataPtr fdq flags prec s)
    (hCalleeOk := fun valPtr => deps.display_u8_ok valPtr .full v fmtPtr dataPtr fdq flags prec s)
    (hLower := fun envCtx _ _ _ hCalls => by
      have hLs := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit nonZeroU8FmtAtom pl ctx
        nonZeroU8_ccTable (aapcs64CallConv 2 1 0 0 false) nonZeroU8_hints nonZeroU8_l1 envCtx
        deps.u8StackNeed (fun _ => deps.u8StackNeed) (by rfl) (fun _ h => h)
        hcode hven nonZeroU8_atom_ok nonZeroU8_no_tpidr (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          simp only [nonZeroU8_hints, protoCoreFmt5_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, by rw [resolveTarget_sym_zero]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
        (fun _ hMem => by cases hMem) (fun _ _ _ _ hMem => by cases hMem)
        (fun _ hMem => by cases hMem) (fun _ hMem => by cases hMem)
      simpa [withCallFamily, Arm64EnvCtx.empty, nonZeroU8_hints, protoCoreFmt5_hints] using hLs)
    (hWp := fun x0 x1 => by
      dsimp only [abiPreGpr, regsOfGpr, protocolFmtSpec]
      prog_inline; intro ab _
      have halloc : nonZeroU8_l1.allocas = [{ size := 16, align := 16 }] := rfl
      conv_lhs => rw [halloc, ProofLib.Core.V5.midAllocaRes_singleton]
      prog_enter
      rw [sepConj_assoc, sepConj_assoc]
      refine pure_elim_2nd fun ⟨hx0, hx1, hfmtAl, hfmt24, hval1, hf21, hf23⟩ => ?_
      subst x0 x1; rw [← sepConj_assoc]
      refine pure_elim_2nd fun hab16 => ?_
      prog_alloca_split (ab 0) into [12, 1, 3]
      have hslot_bd : (ab 0 + 12#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
      prog_steps
      refine wpProgOps_call_ext_gpr1
        (F := ctx ∗ ptsToU8 selfPtr vdq v ∗ ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 13#64) 3)
        (xs := [ab 0 + 12#64, fmtPtr])
        (by rfl) (withCallFamily_self _ _ _ _ (ab 0 + 12#64)) (by rfl) (by rfl)
        (by
          dsimp only [abiPreGpr, regsOfGpr, displayU8UnpaddedSpec, ptsToU8, ProofLib.V4.Val.encodeLE]
          refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, hslot_bd, hfmtAl, hfmt24, hf21, hf23⟩ Entails.rfl))
          sep_perm)
        ?_
      intro r0
      dsimp only [abiPostGpr, regsOfGpr, displayU8UnpaddedSpec]
      prog_steps; prog_reclaim
      dsimp only [abiPostGpr, regsOfGpr, protocolFmtSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      sep_rw [lift_single_fmt_post vt]; sep_cancel)

/-! ## 6. `P019` `DeviceId::fmt` (`deviceIdFmtAtom`, `deviceIdFmtSym`, `15i`) -/

private theorem frameChunksAb0_align8 {frameSize sz : Nat} {ab : AllocaId → BitVec 64}
    (hf : frameSize % 16 = 0) (hf64 : frameSize < 2 ^ 64)
    (h : ProofLib.Arm64.V4.FrameChunksAbLayout frameSize
      [.localAlloca 0 sz, .saved, .saved] ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases h with ⟨sp, hsp16, _, rfl⟩
  simp only [ProofLib.Arm64.V4.frameChunksAb, ProofLib.Arm64.V4.frameChunkAllocaOffAux,
    beq_self_eq_true, ↓reduceIte, Option.getD_some, ProofLib.V4.L1.intToBv64]
  have hsub : sp + BitVec.ofInt 64 (-(frameSize : Int)) = sp - BitVec.ofNat 64 frameSize := by
    simp [BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  rw [hsub, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf64]
  omega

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded deviceIdFmtAtom pl :=
    atomVeneers_of_core hpl deviceIdFmtAtom
  have hro62 : ctx ⊢ RODataAtomLoaded str1_1_off62Atom pl :=
    Entails.trans hfmt (protocolFmtRo_to_str_off62 hpl2)
  let fwStack := 112 + Nat.max (32 + deps.u8StackNeed) vt.stackNeed
  refine singleCallee_abiCallOk_gpr2 (α := { p : BitVec 64 // selfPtr.toNat + 1 ≤ 2 ^ 64 })
    (fun | 0 => pl.atomAddr nonZeroU8FmtAtom.id | 1 => pl.atomAddr str1_1_off62Atom.id
         | 2 => pl.symAddr coreFmtWriteSym | _ => pl.atomAddr deviceIdFmtAtom.id)
    protoCoreFmt3_ccTable (fun | 2 => fwStack | _ => deviceIdFmtStackNeed deps) 3 2 4 protoCoreFmt3_l2
    (ProofLib.Arm64.V4.FrameChunksAbLayout protoCoreFmt3_hints.frameSize protoCoreFmt3_hints.chunks) _
    (fun a => fmtWriteArg0Spec vt (32 + deps.u8StackNeed) (ptsToU8 selfPtr vdq v)
      [formatDecimalNat v.toNat] dataPtr (pl.atomAddr str1_1_off62Atom.id) .discarded
      a.1 selfPtr (pl.atomAddr nonZeroU8FmtAtom.id) .full s)
    (hCalleeOk := fun a => deps.fmt_write_arg0_ok Entails.rfl (32 + deps.u8StackNeed) (ptsToU8 selfPtr vdq v)
      [formatDecimalNat v.toNat] dataPtr (pl.atomAddr str1_1_off62Atom.id) .discarded
      a.1 selfPtr (pl.atomAddr nonZeroU8FmtAtom.id) .full s fun fmtPtr0 s0 =>
        protocolFmtSpec_weaken_pure ⟨a.2, rfl, rfl⟩
          (non_zero_u8_fmt_atom_ok vt deps selfPtr vdq v fmtPtr0 dataPtr .full defaultFmtFlags 0#16 s0 hpl hfmt))
    (hLower := fun envCtx hSym _ _ hCalls => by
      have hLs := protoCoreFmt3_lowerSoundWith onExit pl ctx envCtx fwStack
        (fun _ => fwStack) hcode hven (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          simp only [protoCoreFmt3_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, by rw [resolveTarget_sym_zero]; exact hCalls 2 1 calleeCc sig spec hLk hSig hCall⟩)
        (fun desc hMem => by
          simp only [protoCoreFmt3_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl <;> (rw [hSym, resolveTarget_atom_zero]; rfl))
      exact hLs)
    (hWp := fun x0 x1 => by
      dsimp only [abiPreGpr, regsOfGpr, protocolFmtSpec]
      prog_inline; intro ab hAb
      have habAl : (ab 0).toNat % 8 = 0 := frameChunksAb0_align8 (by decide) (by decide) hAb
      have halloc : protoCoreFmt3_l2.allocas = [{ size := 16, align := 16 }] := rfl
      conv_lhs => rw [halloc, ProofLib.Core.V5.midAllocaRes_singleton]
      wp_erased_enter_l2
      rw [sepConj_assoc, sepConj_assoc]
      refine pure_elim_2nd fun ⟨hx0, hx1, _hfmtAl, _hfmt24, hval1⟩ => ?_
      subst x0 x1; rw [← sepConj_assoc]
      refine pure_elim_2nd fun hab16 => ?_
      prog_alloca_split (ab 0) into [8, 8]
      refine Entails.trans (by sep_perm) (roData_ctx_extract hro62 fun hroBd => ?_)
      have hroBd2 : (pl.atomAddr str1_1_off62Atom.id).toNat + 2 ≤ 2 ^ 64 := hroBd
      have htpl_eq : str1_1_off62Atom.bytes = [0xc0#8, 0x00#8] := rfl
      rw [htpl_eq]
      sep_rw [formatterBytes_focus_pair64 fmtPtr dataPtr vt.vtablePtr fdq flags 0#16 prec]
      prog_steps
      refine wpProgOps_call_ext_gpr1
        (F := ctx ∗ ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) ∗
          (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) -∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)))
        (xs := [dataPtr, vt.vtablePtr, pl.atomAddr str1_1_off62Atom.id, ab 0])
        (by rfl) (withCallFamily_self _ _ _ _ ⟨ab 0, hval1⟩) (by rfl) (by rfl)
        (by
          dsimp only [abiPreGpr, regsOfGpr, fmtWriteArg0Spec, ProofLib.Core.V5.progArch, arm64V4Arch,
            withCallFamily, Arm64EnvCtx.empty]
          refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hroBd2, habAl, hab16⟩ Entails.rfl))
          rw [← ptsToU64_pair_dq (ab 0) .full selfPtr (pl.atomAddr nonZeroU8FmtAtom.id)]
          sep_perm)
        ?_
      intro r0
      dsimp only [abiPostGpr, regsOfGpr, fmtWriteArg0Spec]
      rw [← ptsToU64_pair_dq (ab 0) .full selfPtr (pl.atomAddr nonZeroU8FmtAtom.id)]
      prog_steps; prog_reclaim
      dsimp only [abiPostGpr, regsOfGpr, protocolFmtSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      sep_rw [formatterBytes_unfocus_pair64 fmtPtr dataPtr vt.vtablePtr fdq flags 0#16 prec]
      sep_cancel)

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded protocolAddressFmtAtom pl :=
    atomVeneers_of_core hpl protocolAddressFmtAtom
  have hro10e : ctx ⊢ RODataAtomLoaded str1_1_off10eAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  let fwStack := 112 + Nat.max (Nat.max deps.strStackNeed (deviceIdFmtStackNeed deps)) vt.stackNeed
  refine singleCallee_abiCallOk_gpr2 (α := { p : BitVec 64 // (addrPtr + 24#64).toNat + 1 ≤ 2 ^ 64 })
    (fun | 0 => pl.atomAddr coreStringFmtAtom.id | 1 => pl.symAddr deviceIdFmtSym
         | 2 => pl.atomAddr str1_1_off10eAtom.id | 3 => pl.symAddr coreFmtWriteSym
         | _ => pl.atomAddr protocolAddressFmtAtom.id)
    protoCoreFmt4_ccTable (fun | 3 => fwStack | _ => protocolAddressFmtStackNeed deps) 4 3 4 protoCoreFmt4_l2
    (ProofLib.Arm64.V4.FrameChunksAbLayout protoCoreFmt4_hints.frameSize protoCoreFmt4_hints.chunks) _
    (fun a => fmtWriteArgLitArgSpec vt deps.strStackNeed (deviceIdFmtStackNeed deps)
      (RustVecU8Own block addrPtr dq nameBytes) (ptsToU8 (addrPtr + 24#64) dq (deviceId.truncate 8))
      [0x2e#8] [nameBytes] [formatDecimalNat (deviceId.truncate 8).toNat]
      dataPtr (pl.atomAddr str1_1_off10eAtom.id) .discarded a.1
      addrPtr (pl.atomAddr coreStringFmtAtom.id) (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym) .full s)
    (hCalleeOk := fun a => deps.fmt_write_arg_lit_arg_ok Entails.rfl deps.strStackNeed (deviceIdFmtStackNeed deps)
      (RustVecU8Own block addrPtr dq nameBytes) (ptsToU8 (addrPtr + 24#64) dq (deviceId.truncate 8))
      [0x2e#8] [nameBytes] [formatDecimalNat (deviceId.truncate 8).toNat]
      dataPtr (pl.atomAddr str1_1_off10eAtom.id) .discarded a.1
      addrPtr (pl.atomAddr coreStringFmtAtom.id) (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym) .full s
      (fun fmtPtr0 s0 => core_string_fmt_atom_ok vt deps block addrPtr dq nameBytes fmtPtr0 dataPtr
        .full defaultFmtFlags 0#16 s0 hpl hfmt)
      (fun fmtPtr1 s1 => protocolFmtSpec_weaken_pure a.2
        (device_id_fmt_sym_ok vt deps (addrPtr + 24#64) dq (deviceId.truncate 8)
          fmtPtr1 dataPtr .full defaultFmtFlags 0#16 s1 hpl hpl2 hfmt)))
    (hLower := fun envCtx hSym _ _ hCalls => by
      have hLs := protoCoreFmt4_lowerSoundWith onExit pl ctx envCtx fwStack
        (fun _ => fwStack) hcode hven (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          simp only [protoCoreFmt4_hints, List.mem_singleton] at hMem; subst hMem
          exact ⟨rfl, by rw [resolveTarget_sym_zero]; exact hCalls 3 1 calleeCc sig spec hLk hSig hCall⟩)
        (fun desc hMem => by
          simp only [protoCoreFmt4_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · rw [hSym, resolveTarget_atom_zero]; rfl
          · rw [hSym, resolveTarget_sym_zero]; rfl
          · rw [hSym, resolveTarget_atom_zero]; rfl)
      exact hLs)
    (hWp := fun x0 x1 => by
      dsimp only [abiPreGpr, regsOfGpr, protocolFmtSpec]
      prog_inline; intro ab hAb
      have habAl : (ab 0).toNat % 8 = 0 := frameChunksAb0_align8 (by decide) (by decide) hAb
      have halloc : protoCoreFmt4_l2.allocas = [{ size := 32, align := 16 }] := rfl
      conv_lhs => rw [halloc, ProofLib.Core.V5.midAllocaRes_singleton]
      wp_erased_enter_l2
      rw [sepConj_assoc, sepConj_assoc]
      refine pure_elim_2nd fun ⟨hx0, hx1, _hfmtAl, _hfmt24, _⟩ => ?_
      subst x0 x1; rw [← sepConj_assoc]
      refine pure_elim_2nd fun hab32 => ?_
      prog_alloca_split (ab 0) into [8, 8, 8, 8]
      sep_rw [protocolAddressOwn_expose block addrPtr dq nameBytes deviceId]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hp32, hp24_4, hp24_1, hpad4⟩ => ?_
      refine Entails.trans (by sep_perm) (roData_ctx_extract hro10e fun hroBd => ?_)
      have hroBd5 : (pl.atomAddr str1_1_off10eAtom.id).toNat + (fmtTemplateArgLitArgBytes [0x2e#8]).length ≤ 2 ^ 64 := hroBd
      have htpl_eq : str1_1_off10eAtom.bytes = fmtTemplateArgLitArgBytes [0x2e#8] := rfl
      rw [htpl_eq]
      sep_rw [formatterBytes_focus_pair64 fmtPtr dataPtr vt.vtablePtr fdq flags 0#16 prec]
      prog_steps
      have ⟨hlit1, hlit2⟩ : 1 ≤ ([0x2e#8] : List (BitVec 8)).length ∧ ([0x2e#8] : List (BitVec 8)).length < 128 := by decide
      have h16_8 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by bv_omega
      refine wpProgOps_call_ext_gpr1
        (F := ctx ∗
          (ptsTo (addrPtr + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (addrPtr + 28#64) dq pad) ∗
          ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) ∗
          (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) -∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)))
        (xs := [dataPtr, vt.vtablePtr, pl.atomAddr str1_1_off10eAtom.id, ab 0])
        (by rfl) (withCallFamily_self _ _ _ _ ⟨ab 0, hp24_1⟩) (by rfl) (by rfl)
        (by
          dsimp only [abiPreGpr, regsOfGpr, fmtWriteArgLitArgSpec, ProofLib.Core.V5.progArch, arm64V4Arch,
            withCallFamily, Arm64EnvCtx.empty]
          refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hlit1, hlit2, hroBd5, habAl, hab32⟩ Entails.rfl))
          rw [← merge_args32 (ab 0) addrPtr (pl.atomAddr coreStringFmtAtom.id)
            (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym)]
          rw [← ptsToU64_pair_dq (ab 0) .full addrPtr (pl.atomAddr coreStringFmtAtom.id)]
          rw [← ptsToU64_pair_dq (ab 0 + 16#64) .full (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym)]
          simp only [h16_8]; sep_perm)
        ?_
      intro r0
      dsimp only [abiPostGpr, regsOfGpr, fmtWriteArgLitArgSpec]
      rw [← merge_args32 (ab 0) addrPtr (pl.atomAddr coreStringFmtAtom.id)
        (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym)]
      rw [← ptsToU64_pair_dq (ab 0) .full addrPtr (pl.atomAddr coreStringFmtAtom.id)]
      rw [← ptsToU64_pair_dq (ab 0 + 16#64) .full (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym)]
      simp only [h16_8]
      prog_steps; prog_reclaim
      dsimp only [abiPostGpr, regsOfGpr, protocolFmtSpec, protocolAddressFmtChunks, List.cons_append,
        List.nil_append, ProofLib.Arm64.V4.Bridges.matchGprList]
      sep_rw [formatterBytes_unfocus_pair64 fmtPtr dataPtr vt.vtablePtr fdq flags 0#16 prec]
      sep_rw [protocolAddressOwn_repack block addrPtr dq nameBytes deviceId pad hp32 hp24_4 hpad4]
      sep_cancel)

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
