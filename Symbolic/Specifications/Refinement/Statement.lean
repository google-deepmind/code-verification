/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement.KeygenTape
public import Symbolic.Specifications.Refinement.Statement.Boot
public import Symbolic.Specifications.Refinement.Statement.Traces
public import Symbolic.Specifications.Refinement.Statement.Matching
public import Symbolic.Specifications.Refinement.Statement.Collisions
public import Symbolic.Specifications.Refinement.Statement.Security

/-!
# Directory-Opaque CLI `keygen` Refinement and Hardware-Attacker Statement

**Trusted in part.** Re-export barrel for the six submodules under
`Symbolic/Specifications/Refinement/Statement/`:
1. `KeygenTape`: exact `libsignal-cli keygen` coin-tape layout and multi-key `setupActN` / `KeygenSetup`;
2. `Boot`: directory-opaque `KeygenBoot`, OOB pinning, and bundle assembly;
3. `Traces`: post-boot CLI turns, guarded calls, `CliTracesKeygen`, inverts, and `CoinsFreshKeygen`;
4. `Matching`: ghost/bundle/wire matching and representation predicates;
5. `Collisions`: memo/MAC/reselect/Kyber collision excuses and trial terms;
6. `Security`: `MatchesEventsKeygen`, `ExplainsKeygen`, `CollisionAfterExplainedPrefixKeygen`, and `CompRefinesCliKeygen`.
-/
