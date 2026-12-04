/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixCk -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMk -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixHm -- proof-setup: allow-public-import

/-!
# Fixed-width operator side conditions for the one-key per-query-kind PRF `Auth` reductions

**Checked by Lean.** Re-exports `prfCk1KeyKindProg_fix`, `prfMsgKeys1KeyKindProg_fix` and
`prfHmac1KeyKindProg_fix` (`allOpsE pqFixOkE = true`), proved per program in
`Auth1KeyKindPrfFix{Ck,Mk,Hm}`.
-/
