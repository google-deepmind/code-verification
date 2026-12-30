/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import

/-!
# `libsignal-cli` `main` Local-Alloca & Descriptor Helpers (`Cli.MainExecParse4`)

Auxiliary pure/spatial buffer lemmas supporting V5 `main` `argv` collection in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse4

open Arm64 ProofLib
open AtomSep (SepProp Entails ptsTo ptsToU64 ptsToUninit)

theorem ab0_off_props {ab0 : BitVec 64} (off sz : Nat)
    (hal : ab0.toNat % 16 = 0) (hnz : ab0 ≠ 0#64) (hbnd : ab0.toNat + 1152 ≤ 2 ^ 64)
    (hpos : 1 ≤ sz) (hoff : off + sz ≤ 1152) (h8 : off % 8 = 0) :
    (ab0 + BitVec.ofNat 64 off) ≠ 0#64 ∧
    (ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
    (ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hadd : (ab0 + BitVec.ofNat 64 off).toNat = ab0.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h0 => ?_, by omega, by omega⟩
  have htn : (ab0 + BitVec.ofNat 64 off).toNat = 0 := by rw [h0]; rfl
  have hab0 : ab0.toNat = 0 := by omega
  exact hnz (BitVec.eq_of_toNat_eq hab0)

theorem split_frame_argv_collect (ab0 : BitVec 64) (h : ab0.toNat + 1152 ≤ 2 ^ 64) :
    ptsToUninit ab0 1152 =
      (ptsToUninit ab0 8 ∗
        ptsToUninit (ab0 + 8#64) 432 ∗
        ptsToUninit (ab0 + 0x1b8#64) 24 ∗
        ptsToUninit (ab0 + 0x1d0#64) 320 ∗
        ptsToUninit (ab0 + 0x310#64) 24 ∗
        ptsToUninit (ab0 + 0x328#64) 344) :=
  LibsignalBinary.Proofs.Cli.MainExecParse3.split_frame_1152 ab0 h

end LibsignalBinary.Proofs.Cli.MainExecParse4
