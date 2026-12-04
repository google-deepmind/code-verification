/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer  -- proof-setup: allow-public-import re-exports shared touched combinators and KSerIT serializers
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs  -- proof-setup: allow-public-import re-exports Slice s1 Spqr query codes, game codecs, and static closers
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked  -- proof-setup: allow-public-import re-exports banked coroutine target specs and Slice s1 dynamic closers
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap  -- proof-setup: allow-public-import re-exports unified sessAllPrimCap primitive answer cap

/-!
# Closed Concrete `ExtOKCHaltOn` / `DesOKT` / `SerNatOKPT` & Phase Closers (`SessionTouchedSlices`)

**Not trusted.** Re-export facade preserving all public declarations of `SessionTouchedSlices`
across `SessionTouchedSlicesKSer`, `SessionTouchedSlicesS1Codecs`, `SessionTouchedSlicesS1Banked`,
and `SessionAllPrimCap` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices

export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  detBT_straightN
  detBT_loop_sum
  assocSum_blockExitsTouched
  desFOKT_assocSum
  desFOKT_of_constZero_desFOKNT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  desOKT_of_desFOKT
  putBitK_blockTouched
  putBitK_detBT
  wrConstK_detBT
  wrConstK_blockTouched
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  wrConstSeqK_detBT
  wrNatK_blockTouched
  wrBlobK_blockTouched
  navStepsK_isSimpleAll
  navCodeK_isSimpleAll
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  navStepsK_instrsTouchedBelow
  navCodeK_instrsTouchedBelow
  KSerIT
  blockTouched_after_navK
  kserPrefixed_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  kserUnit_t
  kserBool_t
  kserNat_t
  kserBase_t
  kserProd_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  kserOpt_t
  kserSum_t
  kserListGen_t
  kserListInner_t
  kserListOuter_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  kFlatSer_t
  RAMPhaseRawHaltsAt
  ramPhaseRawHaltsAt_to_ramPhaseHaltsAt
  ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt
  ramPhaseRawHaltsAt_wireIso
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso
  ramPhaseRawHaltsAt_of_phaseOKG_wireIso
  nativeRC_phases_haltStep_of_raw_halts
)
namespace KSerIT
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer.KSerIT (
  detBT
  liftLvl
  toNSerI_t
)
end KSerIT

export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  spqrDirKSer_t
  spqrEpochLinkKSer_t
  spqrChainKSer_t
  spqrChainAddEpochDomSer_nserIT
  sessAllOpDomSer_nserIT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  sessBasePtPrfQueryCode_okOnHT_closed
  sessBasePtPrfExtCodeC_extOKCHaltOn_closed
  spkPureRestQueryCode_okOnHT_closed
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  spkPureRestExtCodeC_extOKCHaltOn_closed
  flatPtCodecCode_desOKT_of_fits
  flatPtCodecCode_serNatOKPT
  smRSerCode_serNatOKPT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  sessGameCodecCode_desOKT_flat
  sessGameCodecCode_serNatOKPT_step
  sessGameCodecCode_serNatOKPT_flat
  smQDesCode_desOKT_sharp
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  sessGameCodecCode_desOKT_step_sharp
  smRSerCode_serNatOKPT_zero
  sessGameCodecCode_serNatOKPT_step_zero
  spkPureRest_cod_le_cap
  spkPureRestExtCodeC_extOKCHaltOn_uncond
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  desSerOK_nativeRC_init
  desSerOKG_nativeRC_handle
  desSerOKG_nativeRC_finish
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  spkSess_lay_ok_s1
  spkSess_tD_ge3_s1
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (
  spkSess_q_tD_le_s1
  spkSess_bool_tD_le_s1
  queriesIn_true_s1
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked (
  Step1HaltStep
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked (
  smRBits_pair_encode
  spkSessRespCap_le_sessionGameAnsBound
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked (
  dynPatchInitOnlyRed_size_le
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked (
  sessBankedPrimCap
  sessBankedPrimCap_le_opCap
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked (
  ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso
)
export Computational.Proofs.WordRAM.Session.SessionAllPrimCap (
  sessAllPrimCap
  sessAllPrimCap_ge_1024
  sessAllPrimCap_le_bankedCap
  sessAllPrimCap_le_opCap
  sessAllPrimCap_le_spkOpCapTight
)
export Computational.Proofs.WordRAM.Session.SessionAllPrimCap (
  sessAllPrimCap_le_spkOpCap
  sessAllPrimCap_le_fsPrimAnsCap_of_fsCov
  shortAnsNonemptyAt_sessAllPrimCap
  sessPrimImpl_ans_bits_le_allCap
)
end Computational.Proofs.WordRAM.Session.SessionTouchedSlices
