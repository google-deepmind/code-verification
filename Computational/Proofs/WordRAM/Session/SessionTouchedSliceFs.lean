/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs  -- proof-setup: allow-public-import re-exports clamped/flat sLayPt deserializers and wireOtccaChalSerCode_serFOKT
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt  -- proof-setup: allow-public-import re-exports Fs QueryCodeOKOnHT, ExtOKCHaltOn, and GenOKCHT
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase  -- proof-setup: allow-public-import re-exports TSerIT, Fs CodecCode DesOKT/SerNatOKPT, and concrete phase closers

/-!
# Closed Concrete `ExtOKCHaltOn` / `DesOKT` / `SerNatOKPT` & Phase Closers for Slice `s2` (`SessionTouchedSliceFs`)

**Not trusted.** Re-export facade preserving all public declarations of `SessionTouchedSliceFs`
across `SessionTouchedSliceFsCodecs`, `SessionTouchedSliceFsExt`, and `SessionTouchedSliceFsPhase`
(`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs

export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (
  sLayPt_desFOKNT_clamp
  desFOKNT_mono_tD
  sLayPt_desFOKNT_flat
  wireBytesVec66_blockTouched
  nserProd66_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (
  wireOtccaChalNSer_t
  wireOtccaChalSerCode_serFOKT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (
  keep_fp_st_ok
  fsCovPrimCode_okHT_adv
  fsCovPrimCode_okHT_coin
  fsaeadPubQC_okOnHT
  slotOtccaQC_okOnHT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (
  saltPrfQC_okOnHT
  fsCoinQC_okOnHT
  fsaeadPubEC_extOKCHaltOn
  slotOtccaEC_extOKCHaltOn
  saltPrfEC_extOKCHaltOn
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (
  fsCoinEC_extOKCHaltOn
  wireOtccaQC_okArgOnHT
  asmCompileComp_okOn_at_HT
  RedGenOK1HT
  RedGenOK2HT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (
  dynPubRed_genHT
  dynSlotSaltRed_genHT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (
  dynLWireRed_genHT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  TSerIT
  ofNSerI_t
  tserPrefixed_t
  tserProd_t
  tserOpt_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  tserUntaggedSum_t
  tserList_t
  nwTSer_serFOKT
  serNatOKPT_of_nwTSerCode
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  flatNSer_nserIT
  fsRecvStTSer_t
  fsCrOptTSer_t
  slotRTSer_t
  fsPubRTSer_t
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  fsRatchetRTSer_t
  fsRatchetPreBitTSer_t
  phaseDesCode_desOKT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  fsSlotCC_desOKT_bool
  dynFsSlotCC_desOKT_rIn
  fsSlotCC_serNatOKPT_unit
  fsSlotCC_serNatOKPT_bool
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  fsSlotCC_serNatOKPT_R
  fsRatchetCCI
  fsRatchetCCP
  fsRatchetCCC
  fsRatchetCCR
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  fsRatchetCCO
  fsRatchetCCF
  fsRatchet2StageRC_eq
  fsRatchetCCI_serNatOKPT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  fsRatchetCCP_serNatOKPT
  fsRatchetCCC_desOKT
  fsRatchetCCC_serNatOKPT
  fsRatchetCCR_desOKT
)
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
  fsRatchetCCR_serNatOKPT
  fsRatchetCCO_serNatOKPT
  fsRatchetCCF_desOKT
  fsRatchetCCF_serNatOKPT
)
namespace TSerIT
export Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase.TSerIT (
  detBT
)
end TSerIT

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
