/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomCore  -- proof-setup: allow-public-import barrel re-exporting #40-#46 DynFig8TightExtra certificates
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import barrel re-exporting DynFig8TightExtra and sessChalQDomWhere
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs  -- proof-setup: allow-public-import barrel re-exporting #48-#49 DynFig8TightExtra certificates
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFsAuth  -- proof-setup: allow-public-import barrel re-exporting #47 DynFig8TightExtra certificate

/-!
# Dynamic `Fig8` Tight Output & Query-Domain Barrel (`Session/Fig8DynTightOutAndQDom`)

**Not trusted.** Barrel module re-exporting `DynFig8TightExtra` and all `10 / 10` dynamic `Fig8`
tight serialized output (`sessFig8AnsCap`) and outgoing challenger `WireQDom` (`sessChalQDomWhere`)
certificates (`#40–#49`, Slice `s3` of `#22`):

* `Fig8DynTightOutAndQDomDefs`: `DynFig8TightExtra`, `sessChalQDomWhere`, tight arm bit-length
  bridges, and `DynSinglePair` transfer.
* `Fig8DynTightOutAndQDomCore`: `#40` `dynChallSim_tightExtra`, `#41` `dynPrivRedB_tightExtra`,
  `#42` `dynRedCKAAuth_tightExtra`, `#43` `dynRedCKAPriv_tightExtra`,
  `#44` `dynRedCKAPrivU_tightExtra`, `#45` `dynRedPRNGAuth_tightExtra`, and
  `#46` `dynRedPRNGPriv_tightExtra`.
* `Fig8DynTightOutAndQDomFsAuth`: `#47` `dynRedFSAuth_tightExtra`.
* `Fig8DynTightOutAndQDomFs`: `#48` `dynRedFSPriv_tightExtra`, `#49` `dynRedFSPrivCoin_tightExtra`,
  and `IdFig8TightExtra.to_elimDynRed`.

LEAVES: `#22` (`TCH-2` Session `s3`).
-/

public section
