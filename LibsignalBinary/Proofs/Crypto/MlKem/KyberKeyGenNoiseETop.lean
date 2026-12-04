/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseECbdNtt

/-!
# Complete `eHat` Sampling & NTT Assembly (`KyberKeyGenNoiseETop`)

Composes `KyberKeyGenNoiseEKeccak` and `KyberKeyGenNoiseECbdNtt` to discharge `TrackB2Spec`
(`+0x5114 → +0x69a4`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseETop

open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackB2Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEKeccak (kg_noiseE_keccak_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseECbdNtt (kg_noiseE_cbd_ntt_ok)

/-- Composes `kg_noiseE_keccak_ok` and `kg_noiseE_cbd_ntt_ok` into `TrackB2Spec`. -/
theorem kg_trackB2_spec : TrackB2Spec := by
  constructor
  intro _onExit _pl hpl hk _sp _remCap _sigma _rb2 _R _post hsig hsp16 hsp_bnd hrem
    hrb_sp hrb_fp hrb_x19 hrb_x24 hcont
  refine kg_noiseE_keccak_ok.run hpl hk hsig hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x19 hrb_x24
    fun rbK hspK hfpK hx19K hx21K hx23K => ?_
  exact kg_noiseE_cbd_ntt_ok.run hpl hsig hsp16 hsp_bnd hspK hfpK hx19K hx21K hx23K hcont

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseETop
