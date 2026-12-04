/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqTagCapAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecSzChk  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM  -- proof-setup: allow-public-import

/-!
# Thin re-export barrel for Auth side dependencies (`PqTagCapAuthClosed`)

Untrusted, proofs only. Preserves transitive public imports for downstream Auth reach modules.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapAuthClosed

end Computational.Proofs.WordRAM.Form1.PqTagCapAuthClosed
