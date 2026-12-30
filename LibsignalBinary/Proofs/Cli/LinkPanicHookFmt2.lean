/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.ABI.V2.FnSpecAt
import LibsignalBinary.Proofs.Runtime.PanicHook.Fmt

/-!
# Byte-Tracking Formatting Callback & `<u32 as Display>::fmt` (`Cli.LinkPanicHookFmt2`)

Verifies `fmtBytesArgSpec`, `div_10000_u32_magic`, and `<u32 as core::fmt::Display>::fmt`
(`u32_display_core_ok`, `u32_display_bytes_sym_ok`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp ptsTo
  ptsToU32)
open AtomSep.ObjLink (CodeAtom LinkPlacement RODataAtomLoaded roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (FmtWriteVtable defaultFmtFlags fmtArgSpec formatterBytes
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom
  rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom)
open VerifiedLibraries.RustStd.Pure (decDigitsLut)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookPlacement
  PanicHookChunk4 PanicHookChunk5)
open LibsignalBinary.Generated.Runtime (
  rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)

private abbrev u32DispAtom := rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
private abbrev lutAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

/-! ## 1. Byte-Tracking Callback Bundle & Pure Reciprocal Helpers -/

/-- Append-only `core::fmt::Arguments` callback contract on byte-stream state `List (BitVec 8)`. -/
@[expose] def fmtBytesArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (valPtr fmtPtr dataPtr : BitVec 64)
    (s : List (BitVec 8)) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed = false → s' = s ++ argBytes) ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtBytesArgSpec

/-- Any `fmtArgSpec` contract on an append-only byte-stream `FmtWriteVtable` entails `fmtBytesArgSpec`. -/
theorem fmtBytesArgSpec_of_fmtArgSpec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (valPtr fmtPtr dataPtr : BitVec 64) (s : List (BitVec 8))
    (hok : AbiCallOk onExit entry ctx
      (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit entry ctx
      (fmtBytesArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s) :=
  LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.fmtBytesArgSpec_of_fmtArgSpec vt happend
    argStackNeed argRes argBytes valPtr fmtPtr dataPtr s hok

/-- Reciprocal-multiplication identity for `u32 / 10000` (`0xd1b71759`, shift `45`). -/
theorem div_10000_u32_magic {n : Nat} (hn : n < 2 ^ 32) :
    (n * 0xd1b71759) / 2 ^ 45 = n / 10000 :=
  LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.div_10000_u32_magic hn

private theorem atomVeneers_of_ph {pl : LinkPlacement} {ctx : SepProp}
    (hplPh : PanicHookPlacement pl) (atom : CodeAtom) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel : ctx ⊢ emp)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hplPh.no_veneers atom.id))

private theorem decLut_ptsTo_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.decLutAtom.id)
      .discarded decDigitsLut := by
  have hro : ctx ⊢ RODataAtomLoaded lutAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hex := roDataAtomLoaded_extract_slice (atom := lutAtom) (pl := pl) (off := 0) (len := 200)
    (by decide) rfl (by decide +kernel)
  have hbytes : (lutAtom.bytes.drop 0).take 200 = decDigitsLut := by decide +kernel
  rw [BitVec.add_zero, hbytes] at hex
  rw [LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.decLutAtom, hplEx.alias_lanon_203]
  exact Entails.trans hro hex

/-! ## 2. Callback-Parameterized `<u32 as Display>::fmt` Machine-Code Verification -/

/-- Callback contract for `Formatter::pad_integral` invoked at the end of `<u32 as Display>::fmt`. -/
@[expose] def u32PadCallSpec (extraStack : Nat) (fmtPtr digitsPtr : BitVec 64)
    (digits : List (BitVec 8)) (fmtPre : SepProp) (fmtPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := extraStack
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗ ptsTo digitsPtr .full digits ∗ fmtPre
  post := fun _ rb' => ptsTo digitsPtr .full digits ∗ fmtPost rb'.x0

#derive_abi_frames u32PadCallSpec

/-- Generic `<u32 as Display>::fmt` contract parameterized by `Formatter` pre/post resources. -/
@[expose] def u32DisplayCoreSpec (extraStack : Nat) (valPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 32) (fmtPtr : BitVec 64) (fmtPre : SepProp)
    (fmtPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 32 + extraStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ fmtPre
  post := fun _ rb' => ptsToU32 valPtr vdq v ∗ fmtPost rb'.x0

#derive_abi_frames u32DisplayCoreSpec

/-- Generic symbol-level `AbiCallOk` for `<u32 as core::fmt::Display>::fmt`. -/
theorem u32_display_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32) (fmtPtr : BitVec 64)
    (extraStack : Nat) (fmtPre : SepProp) (fmtPost : BitVec 64 → SepProp)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (hpad : ∀ (digitsPtr : BitVec 64) (digits : List (BitVec 8)),
      digits = formatDecimalNat v.toNat → digits.length ≤ 10 →
      AbiCallOk onExit
        (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (u32PadCallSpec extraStack fmtPtr digitsPtr digits fmtPre fmtPost)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt")
      ctx (u32DisplayCoreSpec extraStack valPtr vdq v fmtPtr fmtPre fmtPost) := by
  rw [hplEx.sym_u32_display]
  exact LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.u32_display_core_atom_ok
    valPtr vdq v fmtPtr extraStack fmtPre fmtPost
    (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (atomVeneers_of_ph hplPh u32DispAtom)
    (decLut_ptsTo_of_ctx hplEx hctxPh)
    hpad

/-- Byte-tracking symbol-level `AbiCallOk` for `<u32 as core::fmt::Display>::fmt` on an append-only
`FmtWriteVtable`, emitting exact decimal ASCII bytes `Arm64.formatDecimalNat v.toNat`. -/
theorem u32_display_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32) (fmtPtr dataPtr : BitVec 64)
    (s : List (BitVec 8))
    (_hval_align : valPtr.toNat % 4 = 0)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt") ctx
      (fmtBytesArgSpec vt (32 + Nat.max 160 vt.stackNeed) (ptsToU32 valPtr vdq v)
        (formatDecimalNat v.toNat) valPtr fmtPtr dataPtr s) :=
  LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.u32_display_bytes_sym_ok
    vt happend valPtr vdq v fmtPtr dataPtr s hfmt_align hfmt_bnd
    hplEx.sym_u32_display hplPh.sym_pad_integral
    (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (atomVeneers_of_ph hplPh u32DispAtom)
    (decLut_ptsTo_of_ctx hplEx hctxPh)
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel))
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel))
    (hplPh.no_veneers _ _)

end LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2
