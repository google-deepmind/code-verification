/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import re-exports RAMPhaseRawHaltsAt and raw phase upgraders
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import re-exports clamped/tight deserializers and shared Fig8/OuterDF query combinators
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes  -- proof-setup: allow-public-import re-exports Slices s3 and s4 per-op QueryCodeOKOnHT and ExtOKCHaltOn
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8  -- proof-setup: allow-public-import re-exports Slice s3 Fig8 phase codecs and 3-phase closers
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF  -- proof-setup: allow-public-import re-exports Slice s4 OuterDF phase codecs and 3-phase closers

/-!
# Closed Concrete `ExtOKCHaltOn` / `DesOKT` / `SerNatOKPT` & Phase Closers for Slices `s3` & `s4` (`SessionTouchedSlices34`)

**Not trusted.** Re-export facade preserving all public declarations of `SessionTouchedSlices34`
across `SessionTouchedSlices34Clamp`, `SessionTouchedSlices34QueryCodes`,
`SessionTouchedSlices34Fig8`, `SessionTouchedSlices34OuterDF`, and `SessionTouchedSlices34Sat`
(`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34

export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp (
  nw_desFOKNT_bs
  sLayPtCap_blockTouched
  sLayPt_desFOKNT_clamp
  sLayPt_desFOKNT_clamp65
  sLayPt_desFOKNT_fpSt65
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp (
  sessTag_primOKC_at_cap_HT
  sessTag_primOKC_capNat65_HT
  queryPrimOKN_post_bPost_HT
  mkSessQueryCodeOfChal_opCap_okOnHT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp (
  mkSessQueryCodeAll_opCap_okOnHT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (
  ckaSessQueryCode_opCap_okOnHT
  prngSessQueryCode_opCap_okOnHT
  fsSessQueryCode_opCap_okOnHT
  f8ChalQC35_opCap
  dfChalQC35_opCap
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (
  f8ChalQC35_opCap_primOKCHT
  f8SessQueryCode_opCap_okOnHT
  dfChalQC35_opCap_primOKCHT
  dfSessQueryCode_opCap_okOnHT
  f8SessQueryCodeAll_opCap_okHT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (
  dfSessQueryCodeAll_opCap_okHT
  sessBaseExtCodeC_extOKCHaltOn_of_qc
  ckaSessExtCodeC_extOKCHaltOn_closed
  prngSessExtCodeC_extOKCHaltOn_closed
  fsSessExtCodeC_extOKCHaltOn_closed
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (
  f8SessExtCodeC_extOKCHaltOn_closed
  dfSessExtCodeC_extOKCHaltOn_closed
  f8SessAllExtCodeC_extOKCHaltOn_closed
  dfSessAllExtCodeC_extOKCHaltOn_closed
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  desFOKNT_mono_keep
  sLayPt_desFOKNT_st65
  Fig8TSerIT
  fig8OfNSerI_t
  fig8TserProd_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  fig8TserOpt_t
  tserList_t
  fsRecvStTSer_t
  optRecvSer_t
  TSer4T
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  ofTSerI_t4
  ofNSerI_t4
  tser4Prod_t
  tser4Opt_t
  tser4UntaggedSum_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  tblLookupCode_blockTouched
  tser4TblPrefixRest_t
  fig8StTailSer_t
  fig8StSer_t
  fig8SmRTSer_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  SerNatOKPOutT
  serNatOKPT_of_nwTSer4Code
  fig8SmRSerCode_serNatOKPT_split
  fig8SmRSerCode_serNatOKPT_outBound
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  serNatHaltOutT_spec
  handlePCN_touched_where_out
  nativeRC_handle_touched_lt_out
  phaseDesCode_desOKT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  phaseDesCode_bool_desOKT
  phaseDesCode_dynInUnit_desOKT
  spk_assocSumVal_eq
  assoc5Val_eq_s34
  phaseDesAssoc5Code_desOKT65
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  fig8SmCodecCode_step_desOKT65
  fig8SmSer_unit_serNatOKPT
  fig8SmSer_bool_serNatOKPT
  shortAnsAt_le_sessWireAnsA
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  inOK_of_len_le_34
  desSerOK_nativeRC_init_34
  desSerOKG_nativeRC_handle_34
  desSerOKG_nativeRC_finish_34
  Fig8InitDesSpec
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  fig8InitDesSpec_dynInUnit
  transducer_progs_eq_of_eq
  compOps_mono_34
  fig8Slice_phases_haltStep_of_ext
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (
  dynFig8SmCodecCode_ccEq
)
namespace Fig8TSerIT
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8.Fig8TSerIT (
  detBT
)
end Fig8TSerIT

namespace TSer4T
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8.TSer4T (
  detBT
)
end TSer4T

namespace SerNatOKPOutT
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8.SerNatOKPOutT (
  toSerNatOKP
)
end SerNatOKPOutT

export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (
  rdLeftTag_blockTouched
  ndesLeftTag_blockTouched
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (
  assoc6Val_eq_s34
  phaseDesAssoc6Code_desOKT65
  fig8SmDFCodecCode_step_desOKT65
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (
  boolPhaseDesOKT
  heapSumIdx_blockTouched
  smRT_serNatOKPT_gen
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (
  smRT_serNatOKPT
  smRT_serNatOKPT_zero
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (
  outerDFSlice_phases_haltStep_of_ext
  dynFig8SmDFCodecCode_ccEq
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (
  outerDFSlice_fs_phases_haltStep_closed
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices (
  RAMPhaseRawHaltsAt
  ramPhaseRawHaltsAt_to_ramPhaseHaltsAt
  ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt
  ramPhaseRawHaltsAt_wireIso
  ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlices (
  ramPhaseRawHaltsAt_of_phaseOKG_wireIso
  nativeRC_phases_haltStep_of_raw_halts
)
end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34
