/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import LibsignalBinary.Proofs.Wire.BytesPromotableCow
import LibsignalBinary.Proofs.Wire.BytesSharedMut
import LibsignalBinary.Proofs.Wire.BytesReserve
import LibsignalBinary.Proofs.Wire.WireBytesVtableInternal

/-!
# `bytes` Complete Subsystem Contract Assembly (`Wire.Bytes`)

Assembles `wire_bytes_contracts_holds : WireBytesPlacement pl → WireBytesContracts pl` (`0-sorry`)
across all 23 `bytes` exports in `GeneratedLean.WireAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Bytes

open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Wire.BytesDefs (WireBytesPlacement WireBytesContracts)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  promotable_even_vtable_holds promotable_odd_vtable_holds bytes_mut_shared_vtable_holds
  bytes_abort_holds bytes_panic_advance_holds
  bytes_from_vec_empty_holds bytes_from_vec_even_holds
  bytes_from_vec_odd_holds bytes_from_vec_shared_holds
  static_to_vec_empty_holds static_to_vec_nonempty_holds
  static_to_mut_empty_holds static_to_mut_nonempty_holds
  promotable_is_unique_inline_holds promotable_is_unique_arc_holds
  promotable_odd_drop_inline_holds promotable_odd_drop_arc_dec_holds
  promotable_odd_drop_arc_last_holds
  promotable_even_drop_inline_holds promotable_even_drop_arc_dec_holds
  promotable_even_drop_arc_last_holds
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  promotable_odd_clone_arc_holds promotable_odd_clone_inline_holds
  promotable_even_clone_arc_holds promotable_even_clone_inline_holds
  promotable_odd_to_vec_inline_holds promotable_odd_to_vec_arc_unique_holds
  promotable_even_to_vec_inline_holds promotable_even_to_vec_arc_unique_holds
  promotable_odd_to_mut_inline_holds promotable_odd_to_mut_arc_unique_holds
  promotable_even_to_mut_inline_holds promotable_even_to_mut_arc_unique_holds
)
open LibsignalBinary.Proofs.Wire.BytesSharedMut (
  shared_v_is_unique_holds shared_v_drop_dec_holds shared_v_drop_last_holds
  shared_v_clone_holds
  shared_v_to_mut_unique_holds shared_v_to_mut_shared_holds
  shared_v_to_vec_unique_holds shared_v_to_vec_shared_holds
)
open LibsignalBinary.Proofs.Wire.BytesReserve (
  reserve_inner_inline_reclaim_holds reserve_inner_inline_grow_holds
  reserve_inner_arc_unique_reclaim_holds reserve_inner_arc_shared_cow_holds
)
open LibsignalBinary.Proofs.Wire.WireBytesVtableInternal (
  static_vtable_holds bytes_shared_vtable_holds
  static_clone_holds static_is_unique_holds static_drop_holds
  shared_clone_holds
  shared_to_vec_unique_holds shared_to_vec_shared_holds
  shared_to_mut_unique_holds shared_to_mut_shared_holds
  shared_is_unique_holds shared_drop_dec_holds shared_drop_last_holds
)

/-- Complete `0-sorry` proof of all 58 contract obligations in `WireBytesContracts pl`. -/
theorem wire_bytes_contracts_holds {pl : LinkPlacement}
    (hpl : WireBytesPlacement pl) : WireBytesContracts pl where
  placement := hpl
  promotable_even_vtable_ok := promotable_even_vtable_holds hpl
  promotable_odd_vtable_ok := promotable_odd_vtable_holds hpl
  bytes_mut_shared_vtable_ok := bytes_mut_shared_vtable_holds hpl
  abort_ok := fun s P hctx hp => bytes_abort_holds s P hpl hctx hp
  panic_advance_ok := fun s P hctx hp => bytes_panic_advance_holds s P hpl hctx hp
  from_vec_empty_ok := fun v b s dq hctx => bytes_from_vec_empty_holds v b s dq hpl hctx
  from_vec_even_ok := fun v b s l dq hctx => bytes_from_vec_even_holds v b s l dq hpl hctx
  from_vec_odd_ok := fun v b s l dq hctx => bytes_from_vec_odd_holds v b s l dq hpl hctx
  from_vec_shared_ok := fun h bl v b s c l dq pa sa asn hctx hsh hal =>
    bytes_from_vec_shared_holds h bl v b s c l dq pa sa asn hpl hctx hsh hal
  static_to_vec_empty_ok := fun s hctx => static_to_vec_empty_holds s hpl hctx
  static_to_vec_nonempty_ok := fun h bl src s dq bs pa sa asn hctx hsh hal hmc =>
    static_to_vec_nonempty_holds h bl src s dq bs pa sa asn hpl hctx hsh hal hmc
  static_to_mut_empty_ok := fun s hctx => static_to_mut_empty_holds s hpl hctx
  static_to_mut_nonempty_ok := fun h bl src s dq bs pa sa asn hctx hsh hal hmc =>
    static_to_mut_nonempty_holds h bl src s dq bs pa sa asn hpl hctx hsh hal hmc
  promotable_is_unique_inline_ok := fun dp dv dq hctx =>
    promotable_is_unique_inline_holds dp dv dq hpl hctx
  promotable_is_unique_arc_ok := fun dp sp rc dqd dqr hctx =>
    promotable_is_unique_arc_holds dp sp rc dqd dqr hpl hctx
  promotable_odd_drop_inline_ok := fun h bl dv sl o l pa sa fsn hctx hd =>
    promotable_odd_drop_inline_holds h bl dv sl o l pa sa fsn hpl hctx hd
  promotable_odd_drop_arc_dec_ok := fun la dql lf sp rc hctx hld =>
    promotable_odd_drop_arc_dec_holds la dql lf sp rc hpl hctx hld
  promotable_odd_drop_arc_last_ok := fun h bl la dql lf sp bp c pa sa fsn hctx hld hd1 hd2 =>
    promotable_odd_drop_arc_last_holds h bl la dql lf sp bp c pa sa fsn hpl hctx hld hd1 hd2
  promotable_even_drop_inline_ok := fun h bl dv sl o l pa sa fsn hctx hd =>
    promotable_even_drop_inline_holds h bl dv sl o l pa sa fsn hpl hctx hd
  promotable_even_drop_arc_dec_ok := fun la dql lf sp rc hctx hld =>
    promotable_even_drop_arc_dec_holds la dql lf sp rc hpl hctx hld
  promotable_even_drop_arc_last_ok := fun h bl la dql lf sp bp c pa sa fsn hctx hld hd1 hd2 =>
    promotable_even_drop_arc_last_holds h bl la dql lf sp bp c pa sa fsn hpl hctx hld hd1 hd2
  promotable_odd_clone_arc_ok := fun la dql lf dp sp p l s rc dqd hctx hld =>
    promotable_odd_clone_arc_holds la dql lf dp sp p l s rc dqd hpl hctx hld
  promotable_odd_clone_inline_ok := fun h bl la dql lf dp dv p s o l pa sa asn hctx hsh hal hcas =>
    promotable_odd_clone_inline_holds h bl la dql lf dp dv p s o l pa sa asn hpl hctx hsh hal hcas
  promotable_even_clone_arc_ok := fun la dql lf dp sp p l s rc dqd hctx hld =>
    promotable_even_clone_arc_holds la dql lf dp sp p l s rc dqd hpl hctx hld
  promotable_even_clone_inline_ok := fun h bl la dql lf dp dv p s o l pa sa asn hctx hsh hal hcas =>
    promotable_even_clone_inline_holds h bl la dql lf dp dv p s o l pa sa asn hpl hctx hsh hal hcas
  promotable_odd_to_vec_inline_ok := fun dv p s bs o l hctx hmv =>
    promotable_odd_to_vec_inline_holds dv p s bs o l hpl hctx hmv
  promotable_odd_to_vec_arc_unique_ok := fun h bl la dql lf sp bp p s bs o l pa sa fsn hctx hcas hd hmv =>
    promotable_odd_to_vec_arc_unique_holds h bl la dql lf sp bp p s bs o l pa sa fsn hpl hctx hcas hd hmv
  promotable_even_to_vec_inline_ok := fun dv p s bs o l hctx hmv =>
    promotable_even_to_vec_inline_holds dv p s bs o l hpl hctx hmv
  promotable_even_to_vec_arc_unique_ok := fun h bl la dql lf sp bp p s bs o l pa sa fsn hctx hcas hd hmv =>
    promotable_even_to_vec_arc_unique_holds h bl la dql lf sp bp p s bs o l pa sa fsn hpl hctx hcas hd hmv
  promotable_odd_to_mut_inline_ok := fun dv p s o l hctx =>
    promotable_odd_to_mut_inline_holds dv p s o l hpl hctx
  promotable_odd_to_mut_arc_unique_ok := fun h bl sp bp p s o l c pa sa fsn hctx hd =>
    promotable_odd_to_mut_arc_unique_holds h bl sp bp p s o l c pa sa fsn hpl hctx hd
  promotable_even_to_mut_inline_ok := fun dv p s o l hctx =>
    promotable_even_to_mut_inline_holds dv p s o l hpl hctx
  promotable_even_to_mut_arc_unique_ok := fun h bl sp bp p s o l c pa sa fsn hctx hd =>
    promotable_even_to_mut_arc_unique_holds h bl sp bp p s o l c pa sa fsn hpl hctx hd
  shared_v_is_unique_ok := fun dp sp rc dqd dqr hctx =>
    shared_v_is_unique_holds dp sp rc dqd dqr hpl hctx
  shared_v_drop_dec_ok := fun la dql lf sp rc hctx hld =>
    shared_v_drop_dec_holds la dql lf sp rc hpl hctx hld
  shared_v_drop_last_ok := fun h bl la dql lf sp vp vl or vc pa sa fsn hctx hld hd1 hd2 =>
    shared_v_drop_last_holds h bl la dql lf sp vp vl or vc pa sa fsn hpl hctx hld hd1 hd2
  shared_v_clone_ok := fun la dql lf dp sp p l s rc dqd hctx hld =>
    shared_v_clone_holds la dql lf dp sp p l s rc dqd hpl hctx hld
  shared_v_to_mut_unique_ok := fun sp vp p vl or s o l vc hctx =>
    shared_v_to_mut_unique_holds sp vp p vl or s o l vc hpl hctx
  shared_v_to_mut_shared_ok := fun h bl la dql lf sp p s rc dqs bs pa sa asn hctx hsh hal hmc hld =>
    shared_v_to_mut_shared_holds h bl la dql lf sp p s rc dqs bs pa sa asn hpl hctx hsh hal hmc hld
  shared_v_to_vec_unique_ok := fun h bl la dql lf sp vp p vl or s bs o l pa sa fsn hctx hld hd hmv =>
    shared_v_to_vec_unique_holds h bl la dql lf sp vp p vl or s bs o l pa sa fsn hpl hctx hld hd hmv
  shared_v_to_vec_shared_ok := fun h bl la dql lf sp p s rc dqs bs pa sa asn hctx hsh hal hmc hld =>
    shared_v_to_vec_shared_holds h bl la dql lf sp p s rc dqs bs pa sa asn hpl hctx hsh hal hmc hld
  reserve_inner_inline_reclaim_ok := fun sf op p d bs o c a hctx hmc =>
    reserve_inner_inline_reclaim_holds sf op p d bs o c a hpl hctx hmc
  reserve_inner_inline_grow_ok := fun h bl sf op d bs c a pa sa rsn hctx hre =>
    reserve_inner_inline_grow_holds h bl sf op d bs c a pa sa rsn hpl hctx hre
  reserve_inner_arc_unique_reclaim_ok := fun sf sp vp p vl or o l c a vc hctx =>
    reserve_inner_arc_unique_reclaim_holds sf sp vp p vl or o l c a vc hpl hctx
  reserve_inner_arc_shared_cow_ok := fun h bl la dql lf sf sp vc vp p vl rc dqs bs c a pa sa asn hctx hsh hal hmc hld =>
    reserve_inner_arc_shared_cow_holds h bl la dql lf sf sp vc vp p vl rc dqs bs c a pa sa asn hpl hctx hsh hal hmc hld
  static_vtable_ok := static_vtable_holds
  bytes_shared_vtable_ok := bytes_shared_vtable_holds
  static_clone_ok := fun p l s hctx => static_clone_holds p l s hctx
  static_is_unique_ok := fun hctx => static_is_unique_holds hctx
  static_drop_ok := fun hctx => static_drop_holds hctx
  shared_clone_ok := fun la dql lf dp sp p l s rc dqd hctx hld =>
    shared_clone_holds la dql lf dp sp p l s rc dqd hpl hctx hld
  shared_to_vec_unique_ok := fun h bl la dql lf sp bp p s bs o l pa sa fsn hctx hcas hd hmv =>
    shared_to_vec_unique_holds h bl la dql lf sp bp p s bs o l pa sa fsn hpl hctx hcas hd hmv
  shared_to_vec_shared_ok := fun h bl la dql lf sp p s rc dqs bs pa sa asn hctx hcas hsh hal hmc hld =>
    shared_to_vec_shared_holds h bl la dql lf sp p s rc dqs bs pa sa asn hpl hctx hcas hsh hal hmc hld
  shared_to_mut_unique_ok := fun h bl sp bp p s o l c pa sa fsn hctx hd =>
    shared_to_mut_unique_holds h bl sp bp p s o l c pa sa fsn hpl hctx hd
  shared_to_mut_shared_ok := fun h bl la dql lf sp p s rc dqs bs pa sa asn hctx hsh hal hmc hld =>
    shared_to_mut_shared_holds h bl la dql lf sp p s rc dqs bs pa sa asn hpl hctx hsh hal hmc hld
  shared_is_unique_ok := fun dp sp rc dqd dqr hctx =>
    shared_is_unique_holds dp sp rc dqd dqr hctx
  shared_drop_dec_ok := fun la dql lf sp rc hctx hld =>
    shared_drop_dec_holds la dql lf sp rc hpl hctx hld
  shared_drop_last_ok := fun h bl la dql lf sp bp c pa sa fsn hctx hld hd1 hd2 =>
    shared_drop_last_holds h bl la dql lf sp bp c pa sa fsn hpl hctx hld hd1 hd2

end LibsignalBinary.Proofs.Wire.Bytes
