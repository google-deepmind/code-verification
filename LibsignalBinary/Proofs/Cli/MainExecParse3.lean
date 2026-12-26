/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.MainExecDefs

/-!
# `libsignal-cli` `main` Stack Budget & Local-Alloca Frame Helpers (`Cli.MainExecParse3`)

Defines `mainStackRem`, `spF_props`, `ptsTo_u64_to_uninit8`, and 1,152-byte local-alloca frame
split/reclaim lemmas for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse3

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Cli.MainExecDefs (mainStackNeed)

@[expose] def mainStackRem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rstk : Nat) : Nat :=
  16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + rstk

theorem spF_props {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rstk : Nat) {sp0 : BitVec 64}
    (hal : sp0.toNat % 16 = 0) (hbnd : mainStackNeed m rstk ≤ sp0.toNat) :
    (sp0 - 1248#64).toNat = sp0.toNat - 1248 ∧
    (sp0 - 1248#64).toNat % 16 = 0 ∧
    16384 ≤ (sp0 - 1248#64).toNat ∧
    (sp0 - 1248#64) ≠ 0#64 ∧
    (sp0 - 1248#64).toNat + 1152 ≤ 2 ^ 64 := by
  have h1248 : 1248#64 ≤ sp0 := by
    rw [BitVec.le_def]; change 1248 ≤ sp0.toNat; dsimp [mainStackNeed] at hbnd; omega
  have hsub : (sp0 - 1248#64).toNat = sp0.toNat - 1248 := by
    rw [BitVec.toNat_sub_of_le h1248]; rfl
  have hlt := sp0.isLt
  dsimp [mainStackNeed] at hbnd
  refine ⟨hsub, by omega, by omega, fun h0 => ?_, by omega⟩
  have hz : (sp0 - 1248#64).toNat = 0 := by rw [h0]; rfl
  omega

theorem ptsTo_u64_to_uninit8 (addr w : BitVec 64) :
    ptsTo addr .full (leBytes64 w) ⊢ |==> ptsToUninit addr 8 := by
  have hlen : (leBytes64 w).length = 8 := rfl
  rw [← hlen]
  sep_frame

theorem split_frame_1152 (spF : BitVec 64) (_h : spF.toNat + 1152 ≤ 2 ^ 64) :
    ptsToUninit spF 1152 =
      (ptsToUninit spF 8 ∗
        ptsToUninit (spF + 8#64) 432 ∗
        ptsToUninit (spF + 0x1b8#64) 24 ∗
        ptsToUninit (spF + 0x1d0#64) 320 ∗
        ptsToUninit (spF + 0x310#64) 24 ∗
        ptsToUninit (spF + 0x328#64) 344) := by
  have s1 := AtomSep.ptsToUninit_add (addr := spF) (m := 8) (n := 1144) (by decide)
  have s2 := AtomSep.ptsToUninit_add (addr := spF + 8#64) (m := 432) (n := 712) (by decide)
  have a2 : (spF + 8#64) + BitVec.ofNat 64 432 = spF + 0x1b8#64 := by rw [BitVec.add_assoc]; rfl
  have s3 := AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 24) (n := 688) (by decide)
  have a3 : (spF + 0x1b8#64) + BitVec.ofNat 64 24 = spF + 0x1d0#64 := by rw [BitVec.add_assoc]; rfl
  have s4 := AtomSep.ptsToUninit_add (addr := spF + 0x1d0#64) (m := 320) (n := 368) (by decide)
  have a4 : (spF + 0x1d0#64) + BitVec.ofNat 64 320 = spF + 0x310#64 := by rw [BitVec.add_assoc]; rfl
  have s5 := AtomSep.ptsToUninit_add (addr := spF + 0x310#64) (m := 24) (n := 344) (by decide)
  have a5 : (spF + 0x310#64) + BitVec.ofNat 64 24 = spF + 0x328#64 := by rw [BitVec.add_assoc]; rfl
  rw [s1, s2, a2, s3, a3, s4, a4, s5, a5]

theorem words3_to_uninit24_8 (addr w0 w1 w2 w3 : BitVec 64) :
    (ptsTo addr .full (leBytes64 w0) ∗
      ptsTo (addr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (addr + 24#64) .full (leBytes64 w3)) ⊢
      |==> (ptsToUninit addr 24 ∗ ptsToUninit (addr + 24#64) 8) := by
  have u24 : ptsToUninit addr 24 = (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 16) :=
    AtomSep.ptsToUninit_add (addr := addr) (m := 8) (n := 16) (by decide)
  rw [u24]
  have u0 : ptsTo addr .full (leBytes64 w0) ⊢ |==> ptsToUninit addr 8 :=
    AtomSep.ptsTo_uninit_of_full addr (leBytes64 w0)
  have u1 : ptsTo (addr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) ⊢
      |==> ptsToUninit (addr + 8#64) 16 :=
    AtomSep.ptsTo_uninit_of_full (addr + 8#64) (leBytes64 w1 ++ leBytes64 w2)
  have u2 : ptsTo (addr + 24#64) .full (leBytes64 w3) ⊢ |==> ptsToUninit (addr + 24#64) 8 :=
    AtomSep.ptsTo_uninit_of_full (addr + 24#64) (leBytes64 w3)
  sep_frame

end LibsignalBinary.Proofs.Cli.MainExecParse3
