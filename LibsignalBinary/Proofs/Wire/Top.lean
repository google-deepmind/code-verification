/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.Spec
import LibsignalBinary.Proofs.Wire.Subtle
import LibsignalBinary.Proofs.Wire.Prost
import LibsignalBinary.Proofs.Wire.Uuid
import LibsignalBinary.Proofs.Wire.UuidParse
import LibsignalBinary.Proofs.Wire.Bytes

/-!
# `libsignal-cli` Wire Subsystem Proof Entrypoint (`LibsignalBinary.Proofs.Wire.Top`)

Discharges `WireSatisfiesModule pl` (`0-sorry`) across all 30 exports of `GeneratedLean.WireAtoms`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Top

open AtomSep (Entails)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Wire.Subtle (subtle_black_box_u8_sym_ok)
open LibsignalBinary.Proofs.Wire.Prost (
  ProstCodeCtx
  prost_decode_error_from_sym_ok prost_raw_vec_grow_one_sym_ok prost_decode_error_push_sym_ok
)
open LibsignalBinary.Proofs.Wire.Uuid (UuidCodeCtx uuid_display_fmt_sym_ok)
open LibsignalBinary.Proofs.Wire.UuidParse (uuid_parser_try_parse_sym_ok uuid_try_parse_sym_ok)
open LibsignalBinary.Proofs.Wire.Bytes (wire_bytes_contracts_holds)
open LibsignalBinary.Proofs.Wire.Spec (WirePlacement WireLoadedCtx WireSatisfiesModule)

/-- Complete `0-sorry` proof of `WireSatisfiesModule pl` for `GeneratedLean.WireAtoms`
(`LibsignalBinary`). -/
theorem wire_satisfies {pl : LinkPlacement} (hpl : WirePlacement pl) :
    WireSatisfiesModule pl where
  placement := hpl
  subtle_black_box_u8_ok := fun hctx =>
    subtle_black_box_u8_sym_ok hpl.sym_subtle_black_box_u8
      (Entails.trans hctx (by unfold WireLoadedCtx; sep_cancel))
  prost_decode_error_from_ok := fun heap block kindPtr dq kindBytes pa sa asn hctx hshim halloc =>
    prost_decode_error_from_sym_ok heap block kindPtr dq kindBytes pa sa asn
      hpl.sym_prost_decode_error_from
      (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
      hpl.ven_prost_from_shim hpl.ven_prost_from_alloc hshim halloc
  prost_raw_vec_grow_one_ok := fun heap block selfPtr oldCap es pa sa asn rsn hctx hshim halloc hrealloc =>
    prost_raw_vec_grow_one_sym_ok heap block selfPtr oldCap es pa sa asn rsn
      hpl.sym_prost_raw_vec_grow_one
      (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
      (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
      (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
      hpl.ven_prost_grow_one_ga hpl.ven_prost_ga_fg
      hpl.ven_prost_fg_realloc hpl.ven_prost_fg_shim hpl.ven_prost_fg_alloc
      hshim halloc hrealloc
  prost_decode_error_push_ok := fun heap block selfPtr dq boxPtr kindBytes cap es entry pa sa asn rsn
      hctx hshim halloc hrealloc =>
    prost_decode_error_push_sym_ok heap block selfPtr dq boxPtr kindBytes cap es entry pa sa asn rsn
      hpl.sym_prost_decode_error_push
      (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
      hpl.ven_prost_push_grow
      (prost_raw_vec_grow_one_sym_ok heap block boxPtr cap es pa sa asn rsn
        hpl.sym_prost_raw_vec_grow_one
        (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
        (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
        (Entails.trans hctx (by unfold WireLoadedCtx ProstCodeCtx; sep_cancel))
        hpl.ven_prost_grow_one_ga hpl.ven_prost_ga_fg
        hpl.ven_prost_fg_realloc hpl.ven_prost_fg_shim hpl.ven_prost_fg_alloc
        hshim halloc hrealloc)
  uuid_parser_try_parse_ok := fun sretPtr srcPtr dq bs hctx =>
    uuid_parser_try_parse_sym_ok sretPtr srcPtr dq bs
      hpl.sym_uuid_parser_try_parse
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      hpl.ven_uuid_parser_dec94 hpl.ven_uuid_parser_dec154
  uuid_try_parse_ok := fun outPtr srcPtr dq bs hctx =>
    uuid_try_parse_sym_ok outPtr srcPtr dq bs
      hpl.sym_uuid_try_parse hpl.sym_uuid_parser_try_parse
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      hpl.ven_uuid_try_parse_18 hpl.ven_uuid_parser_dec94 hpl.ven_uuid_parser_dec154
  uuid_display_fmt_ok := fun writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s hctx hws =>
    uuid_display_fmt_sym_ok writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s
      hpl.sym_uuid_display_fmt
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      (Entails.trans hctx (by unfold WireLoadedCtx UuidCodeCtx; sep_cancel))
      hpl.ven_uuid_fmt_fs20 hpl.ven_uuid_fmt_ws74 hws
  bytes := wire_bytes_contracts_holds hpl.bytes

end LibsignalBinary.Proofs.Wire.Top
