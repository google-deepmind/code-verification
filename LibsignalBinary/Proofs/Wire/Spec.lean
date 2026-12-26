/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.StaticTypes
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Wire.Subtle -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Uuid -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.UuidParse -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.BytesDefs
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` Wire Subsystem Specification (`LibsignalBinary.Proofs.Wire.Spec`)

Module-level placement, loaded-code, and specification contract for `GeneratedLean.WireAtoms`
(`subtle`, `prost`, `uuid`, and `bytes` in `LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Spec

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec)
open LibsignalBinary.Generated.Wire (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom
  rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom
  rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom
  rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom
  rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom
  rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
)
open LibsignalBinary.Proofs.Wire.Subtle (subtleBlackBoxU8Sym subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Wire.Prost (
  prostDecodeErrorFromSym prostRawVecGrowOneSym prostDecodeErrorPushSym
  rustNoAllocShimSym rustAllocSym rustReallocSym
  ProstCodeCtx ProstStackEntry prostStackBytes
  prostDecodeErrorFromSpec prostRawVecGrowOneSpec prostDecodeErrorPushSpec
)
open LibsignalBinary.Proofs.Wire.Uuid (
  uuidParserTryParseSym uuidTryParseSym uuidDisplayFmtSym formatterWriteStrSym
  UuidCodeCtx uuidFormatHyphenatedLower formatterWriteStrSpec uuidDisplayFmtSpec
)
open LibsignalBinary.Proofs.Wire.UuidParse (uuidParserTryParseSpec uuidTryParseSpec)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  WireBytesPlacement WireBytesLoadedCtx WireBytesContracts
)

/-- Static placement invariants for the `WireAtoms` subsystem (`subtle`, `prost`, `uuid`, `bytes`).
Every field carries a `:= by exact {}` or `:= by decide` default so downstream `{}` placement
instantiations elaborate automatically. -/
structure WirePlacement (pl : LinkPlacement) : Prop where
  bytes : WireBytesPlacement pl := by exact {}
  sym_subtle_black_box_u8 :
    pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom.id := by decide
  sym_prost_decode_error_from :
    pl.symAddr prostDecodeErrorFromSym =
      pl.atomAddr
        rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id := by
    decide
  sym_prost_raw_vec_grow_one :
    pl.symAddr prostRawVecGrowOneSym =
      pl.atomAddr
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id := by
    decide
  sym_prost_decode_error_push :
    pl.symAddr prostDecodeErrorPushSym =
      pl.atomAddr rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id := by decide
  ven_prost_from_shim :
    pl.veneerAt
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
      0x10 = none := by decide
  ven_prost_from_alloc :
    pl.veneerAt
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
      0x1c = none := by decide
  ven_prost_grow_one_ga :
    pl.veneerAt
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id
      0x0c = none := by decide
  ven_prost_ga_fg :
    pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom.id
      0x40 = none := by decide
  ven_prost_fg_realloc :
    pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x48 = none := by decide
  ven_prost_fg_shim :
    pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x58 = none := by decide
  ven_prost_fg_alloc :
    pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x64 = none := by decide
  ven_prost_push_grow :
    pl.veneerAt rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id 0x68 = none := by
    decide
  sym_uuid_parser_try_parse :
    pl.symAddr uuidParserTryParseSym =
      pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id := by decide
  sym_uuid_try_parse :
    pl.symAddr uuidTryParseSym =
      pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id := by decide
  sym_uuid_display_fmt :
    pl.symAddr uuidDisplayFmtSym =
      pl.atomAddr
        rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id := by
    decide
  ven_uuid_parser_dec94 :
    pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none := by decide
  ven_uuid_parser_dec154 :
    pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none := by decide
  ven_uuid_try_parse_18 :
    pl.veneerAt rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id 0x18 = none := by
    decide
  ven_uuid_fmt_fs20 :
    pl.veneerAt
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id
      0x20 = none := by decide
  ven_uuid_fmt_ws74 :
    pl.veneerAt
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id
      0x74 = none := by decide

/-- Persistent code, `.rodata`, and `.data.rel.ro` context required by all 30 exports of the
`WireAtoms` subsystem (`subtle`, `prost`, `uuid`, and `bytes`). -/
@[expose] def WireLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECspjb29bjjFu_7hpke_rsAtom pl ∗
  ProstCodeCtx pl ∗
  UuidCodeCtx pl ∗
  WireBytesLoadedCtx pl

instance instSepPersistentWireLoadedCtx (pl : LinkPlacement) :
    SepPersistent (WireLoadedCtx pl) := by
  unfold WireLoadedCtx
  infer_instance

theorem wireLoadedCtx_to_bytes {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ WireLoadedCtx pl) : ctx ⊢ WireBytesLoadedCtx pl :=
  Entails.trans hctx (by unfold WireLoadedCtx; sep_cancel)

/-- Complete `SatisfiesModule` bundle across all 30 exports of `GeneratedLean.WireAtoms`
(`1` `subtle`, `3` `prost`, `3` `uuid`, and `23` `bytes` exports in `LibsignalBinary`). -/
structure WireSatisfiesModule (pl : LinkPlacement) : Prop where
  placement : WirePlacement pl
  subtle_black_box_u8_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp},
      (ctx ⊢ WireLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec
  prost_decode_error_from_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (kindPtr : BitVec 64) (dq : Dfrac) (kindBytes : List (BitVec 8))
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes
          physAvail slotsAvail allocStackNeed)
  prost_raw_vec_grow_one_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (selfPtr : BitVec 64) (oldCap : Nat) (es : List ProstStackEntry)
      (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat),
      (ctx ⊢ WireLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      (∀ oldPtr : BitVec 64,
        AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
          (rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * oldCap)
            physAvail slotsAvail reallocStackNeed)) →
      AbiCallOk onExit (pl.symAddr prostRawVecGrowOneSym) ctx
        (prostRawVecGrowOneSpec heap block selfPtr oldCap es
          physAvail slotsAvail allocStackNeed reallocStackNeed)
  prost_decode_error_push_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (selfPtr : BitVec 64) (dq : Dfrac) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
      (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
      (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat),
      (ctx ⊢ WireLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      (∀ oldPtr : BitVec 64,
        AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
          (rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * cap)
            physAvail slotsAvail reallocStackNeed)) →
      AbiCallOk onExit (pl.symAddr prostDecodeErrorPushSym) ctx
        (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry
          physAvail slotsAvail allocStackNeed reallocStackNeed)
  uuid_parser_try_parse_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)),
      (ctx ⊢ WireLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx
        (uuidParserTryParseSpec sretPtr srcPtr dq bs)
  uuid_try_parse_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)),
      (ctx ⊢ WireLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr uuidTryParseSym) ctx
        (uuidTryParseSpec outPtr srcPtr dq bs)
  uuid_display_fmt_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
      (writeStackNeed : Nat)
      (fmtRecv : BitVec 64 → σ → Bool → SepProp)
      (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
      (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ),
      (ctx ⊢ WireLoadedCtx pl) →
      (∀ strPtr : BitVec 64,
        AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
          (formatterWriteStrSpec writeStackNeed fmtRecv onWrite
            fmtPtr strPtr .full (uuidFormatHyphenatedLower uuid) s)) →
      AbiCallOk onExit (pl.symAddr uuidDisplayFmtSym) ctx
        (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s)
  bytes : WireBytesContracts pl

end LibsignalBinary.Proofs.Wire.Spec
