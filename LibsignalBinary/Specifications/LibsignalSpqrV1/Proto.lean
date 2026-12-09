/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto.Types
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto.Wire
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto.Codecs
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto.StateCodecs

/-!
# SPQR V1: Protobuf Types and `prost` 0.14.4 Codec Barrel (`pq_ratchet.proto`)

**Checked by Lean.** Re-export barrel for the four submodules under
`LibsignalBinary/Specifications/LibsignalSpqrV1/Proto/`:
1. `Types`: `pq_ratchet.proto` enums and message structures;
2. `Wire`: `prost` 0.14.4 varint, wire-type, tag, and field combinators (`namespace Proto`);
3. `Codecs`: polynomial, chain, version-negotiation, chunk, `V1Msg`, and authenticator codecs;
4. `StateCodecs`: unchunked/chunked `V1State` / `PqRatchetState` codecs and top-level entry points.

See `Computational/docs/TRUSTED_BASE.md`.
-/
