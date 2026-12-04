/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a -- proof-setup: allow-public-import

/-!
# Static Placement & Context Projections for `CliRuntimeFmt` & `CliMlkemPkSlice` (`Cli.LinkExtExtraProjections`)

Discharges `CliRuntimeFmtPlacement`, `CliRuntimeFmtCtx`, `CliMlkemPkSlicePlacement`, and
`CliMlkemPkSliceCtx` from `LibsignalCliFullPlacement` and `LibsignalCliStaticLoaded` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtExtraProjections

open Carbon (Entails SepProp)
open Carbon.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliExtraLoaded LibsignalCliFullPlacement LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_extra
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a (CliMlkemPkSliceCtx CliMlkemPkSlicePlacement)

theorem cliRuntimeFmtPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) : CliRuntimeFmtPlacement pl :=
  ⟨hfull.extra.sym_format_inner, hfull.extra.sym_display_u8, hfull.panicHook.no_veneers⟩

theorem staticLoaded_to_cliRuntimeFmt {pl : LinkPlacement} {ctx : SepProp}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliRuntimeFmtCtx pl :=
  Entails.trans (libsignalCliStaticLoaded_to_extra hstat)
    (by unfold LibsignalCliExtraLoaded CliRuntimeFmtCtx; sep_cancel)

theorem cliMlkemPkSlicePlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) : CliMlkemPkSlicePlacement pl :=
  ⟨hfull.extra.sym_pk1, hfull.extra.sym_pk2⟩

theorem staticLoaded_to_cliMlkemPkSlice {pl : LinkPlacement} {ctx : SepProp}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliMlkemPkSliceCtx pl :=
  Entails.trans (libsignalCliStaticLoaded_to_extra hstat)
    (by unfold LibsignalCliExtraLoaded CliMlkemPkSliceCtx; sep_cancel)

end LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
