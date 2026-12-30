/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.IPM
public import ProofLib.Arm64.V5
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Core.Auto
public meta import Lean
public meta import ProofLib.Core.Auto

/-!
# AArch64 Proof Automation Registrations (`ProofLib.Arm64.Auto`)

- **Layer / Role**: Untrusted AArch64 glue for `ProofLibCoreAuto` (`ProofLibArm64Auto`, zero extra
  axioms).
- **Purpose**:
  1. Registers `AtomSep.ptsToU{8,16,32,64,128}` as typed scalar `ptsTo` aliases so `sl_auto`,
     `v5_steps`, and `v5_call!` inspect them without manual `ipm ctx unfold [ptsToU64]`.
  2. Registers AArch64 `CallSpec` / `V4CallSpec` / `mkV4GprSpec` / `matchGprList` normalizers and
     return-elimination lemmas (`matchGprList_{0,1,2}_elim`) for `v5_call!`.
  3. Registers `RODataAtomLoaded` → `ptsTo .discarded` as an `@[sl_pers]` extraction hint.
  4. Provides `ofCallSpecRet1` for mixed GPR+SIMD callees returning a single 64-bit GPR in `x0`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Auto

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open ProofLib.Core.Auto.SL

/-- Non-consuming extraction of a relocation-free `RODataAtomLoaded` atom as a `.discarded`
    `ptsTo` slice (automatically invoked by `sl_auto`, `v5_call!`, and `v5_steps`). -/
@[sl_pers]
theorem roDataAtomLoaded_sl_pers {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  roDataAtomLoaded_noRelocs hnorel hlen

/-- Lift a mixed-ABI `CallSpec` returning a single 64-bit GPR (`x0`) into a `V4CallSpec` whose
    postcondition exposes `∃ₛ r0, ⌜rets = [.int .w64 r0]⌝` so `v5_call! ... => r0` unpacks `rets`
    automatically. -/
@[expose, sl_call_unfold]
def ofCallSpecRet1 (ccId : CallConvId) (spec : CallSpec) : V4CallSpec SepProp where
  cc := ccId
  pre := (V4CallSpec.ofCallSpec ccId spec).pre
  post := fun args rets =>
    (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0]⌝) ∗
      (V4CallSpec.ofCallSpec ccId spec).post args rets

/-- Fast `O(1)` register-projection lemmas for `CallSpec.ofAbiSpec` with `CallSig.c` (avoids
    expanding a full 64-field `MachineRegs.mk` during `v5_call!` normalization). -/
theorem regsOfVals_gprs1_x0 (v0 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 1) [v0]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs2_x0 (v0 v1 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 2) [v0, v1]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs2_x1 (v0 v1 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 2) [v0, v1]).x1 = v1.as64 := rfl
theorem regsOfVals_gprs3_x0 (v0 v1 v2 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 3) [v0, v1, v2]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs3_x1 (v0 v1 v2 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 3) [v0, v1, v2]).x1 = v1.as64 := rfl
theorem regsOfVals_gprs3_x2 (v0 v1 v2 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 3) [v0, v1, v2]).x2 = v2.as64 := rfl
theorem regsOfVals_gprs4_x0 (v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 4) [v0, v1, v2, v3]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs4_x1 (v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 4) [v0, v1, v2, v3]).x1 = v1.as64 := rfl
theorem regsOfVals_gprs4_x2 (v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 4) [v0, v1, v2, v3]).x2 = v2.as64 := rfl
theorem regsOfVals_gprs4_x3 (v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 4) [v0, v1, v2, v3]).x3 = v3.as64 := rfl
theorem regsOfVals_gprs5_x0 (v0 v1 v2 v3 v4 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 5) [v0, v1, v2, v3, v4]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs5_x1 (v0 v1 v2 v3 v4 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 5) [v0, v1, v2, v3, v4]).x1 = v1.as64 := rfl
theorem regsOfVals_gprs5_x2 (v0 v1 v2 v3 v4 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 5) [v0, v1, v2, v3, v4]).x2 = v2.as64 := rfl
theorem regsOfVals_gprs5_x3 (v0 v1 v2 v3 v4 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 5) [v0, v1, v2, v3, v4]).x3 = v3.as64 := rfl
theorem regsOfVals_gprs5_x4 (v0 v1 v2 v3 v4 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 5) [v0, v1, v2, v3, v4]).x4 = v4.as64 := rfl
theorem regsOfVals_gprs6_x0 (v0 v1 v2 v3 v4 v5 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 6) [v0, v1, v2, v3, v4, v5]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs6_x1 (v0 v1 v2 v3 v4 v5 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 6) [v0, v1, v2, v3, v4, v5]).x1 = v1.as64 := rfl
theorem regsOfVals_gprs6_x2 (v0 v1 v2 v3 v4 v5 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 6) [v0, v1, v2, v3, v4, v5]).x2 = v2.as64 := rfl
theorem regsOfVals_gprs6_x3 (v0 v1 v2 v3 v4 v5 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 6) [v0, v1, v2, v3, v4, v5]).x3 = v3.as64 := rfl
theorem regsOfVals_gprs6_x4 (v0 v1 v2 v3 v4 v5 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 6) [v0, v1, v2, v3, v4, v5]).x4 = v4.as64 := rfl
theorem regsOfVals_gprs6_x5 (v0 v1 v2 v3 v4 v5 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 6) [v0, v1, v2, v3, v4, v5]).x5 = v5.as64 := rfl
theorem regsOfVals_gprs7_x0 (v0 v1 v2 v3 v4 v5 v6 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 7) [v0, v1, v2, v3, v4, v5, v6]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs7_x1 (v0 v1 v2 v3 v4 v5 v6 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 7) [v0, v1, v2, v3, v4, v5, v6]).x1 = v1.as64 := rfl
theorem regsOfVals_gprs7_x2 (v0 v1 v2 v3 v4 v5 v6 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 7) [v0, v1, v2, v3, v4, v5, v6]).x2 = v2.as64 := rfl
theorem regsOfVals_gprs7_x3 (v0 v1 v2 v3 v4 v5 v6 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 7) [v0, v1, v2, v3, v4, v5, v6]).x3 = v3.as64 := rfl
theorem regsOfVals_gprs7_x4 (v0 v1 v2 v3 v4 v5 v6 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 7) [v0, v1, v2, v3, v4, v5, v6]).x4 = v4.as64 := rfl
theorem regsOfVals_gprs7_x5 (v0 v1 v2 v3 v4 v5 v6 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 7) [v0, v1, v2, v3, v4, v5, v6]).x5 = v5.as64 := rfl
theorem regsOfVals_gprs7_x6 (v0 v1 v2 v3 v4 v5 v6 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 7) [v0, v1, v2, v3, v4, v5, v6]).x6 = v6.as64 := rfl
theorem regsOfVals_gprs8_x0 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x0 = v0.as64 := rfl
theorem regsOfVals_gprs8_x1 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x1 = v1.as64 := rfl
theorem regsOfVals_gprs8_x2 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x2 = v2.as64 := rfl
theorem regsOfVals_gprs8_x3 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x3 = v3.as64 := rfl
theorem regsOfVals_gprs8_x4 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x4 = v4.as64 := rfl
theorem regsOfVals_gprs8_x5 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x5 = v5.as64 := rfl
theorem regsOfVals_gprs8_x6 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x6 = v6.as64 := rfl
theorem regsOfVals_gprs8_x7 (v0 v1 v2 v3 v4 v5 v6 v7 : AbiVal) :
    (CallSig.regsOfVals (RegLoc.gprs 8) [v0, v1, v2, v3, v4, v5, v6, v7]).x7 = v7.as64 := rfl

/-- Fast `O(1)` register-projection lemmas for `CallSpec.ofAbiSpec` with `CallSig.sret`. -/
theorem regsOfVals_sret0_x8 (vs : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 0) [vs]).x8 = vs.as64 := rfl
theorem regsOfVals_sret1_x8 (vs v0 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 1) [vs, v0]).x8 = vs.as64 := rfl
theorem regsOfVals_sret1_x0 (vs v0 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 1) [vs, v0]).x0 = v0.as64 := rfl
theorem regsOfVals_sret2_x8 (vs v0 v1 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 2) [vs, v0, v1]).x8 = vs.as64 := rfl
theorem regsOfVals_sret2_x0 (vs v0 v1 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 2) [vs, v0, v1]).x0 = v0.as64 := rfl
theorem regsOfVals_sret2_x1 (vs v0 v1 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 2) [vs, v0, v1]).x1 = v1.as64 := rfl
theorem regsOfVals_sret3_x8 (vs v0 v1 v2 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 3) [vs, v0, v1, v2]).x8 = vs.as64 := rfl
theorem regsOfVals_sret3_x0 (vs v0 v1 v2 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 3) [vs, v0, v1, v2]).x0 = v0.as64 := rfl
theorem regsOfVals_sret3_x1 (vs v0 v1 v2 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 3) [vs, v0, v1, v2]).x1 = v1.as64 := rfl
theorem regsOfVals_sret3_x2 (vs v0 v1 v2 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 3) [vs, v0, v1, v2]).x2 = v2.as64 := rfl
theorem regsOfVals_sret4_x8 (vs v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 4) [vs, v0, v1, v2, v3]).x8 = vs.as64 := rfl
theorem regsOfVals_sret4_x0 (vs v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 4) [vs, v0, v1, v2, v3]).x0 = v0.as64 := rfl
theorem regsOfVals_sret4_x1 (vs v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 4) [vs, v0, v1, v2, v3]).x1 = v1.as64 := rfl
theorem regsOfVals_sret4_x2 (vs v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 4) [vs, v0, v1, v2, v3]).x2 = v2.as64 := rfl
theorem regsOfVals_sret4_x3 (vs v0 v1 v2 v3 : AbiVal) :
    (CallSig.regsOfVals (.sret :: RegLoc.gprs 4) [vs, v0, v1, v2, v3]).x3 = v3.as64 := rfl

/-- Unpack 3-GPR return list `matchGprList 3 rets k` into existentials and `rets = [...]`. -/
theorem matchGprList_3_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 3 rets k ⊢
      (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64,
        ⌜rets = [.int .w64 r0, .int .w64 r1, .int .w64 r2]⌝ ∗ k [r0, r1, r2]) := by
  refine matchGprList_elim3
    (Q := fun rs => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64,
      ⌜rs = [.int .w64 r0, .int .w64 r1, .int .w64 r2]⌝ ∗ k [r0, r1, r2])
    fun x0 x1 x2 => ?_
  refine Entails.trans ?_ (sepExists_intro _ x0)
  refine Entails.trans ?_ (sepExists_intro _ x1)
  refine Entails.trans ?_ (sepExists_intro _ x2)
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Unpack 4-GPR return list `matchGprList 4 rets k` into existentials and `rets = [...]`. -/
theorem matchGprList_4_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 4 rets k ⊢
      (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
        ⌜rets = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3]⌝ ∗ k [r0, r1, r2, r3]) := by
  refine matchGprList_elim4
    (Q := fun rs => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
      ⌜rs = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3]⌝ ∗ k [r0, r1, r2, r3])
    fun x0 x1 x2 x3 => ?_
  refine Entails.trans ?_ (sepExists_intro _ x0)
  refine Entails.trans ?_ (sepExists_intro _ x1)
  refine Entails.trans ?_ (sepExists_intro _ x2)
  refine Entails.trans ?_ (sepExists_intro _ x3)
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Unpack 5-GPR return list `matchGprList 5 rets k` into existentials and `rets = [...]`. -/
theorem matchGprList_5_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 5 rets k ⊢
      (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
       ∃ₛ r4 : BitVec 64,
        ⌜rets = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4]⌝ ∗
          k [r0, r1, r2, r3, r4]) := by
  refine matchGprList_elim 5 rets k
    (fun rs => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
      ∃ₛ r4 : BitVec 64,
      ⌜rs = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4]⌝ ∗
        k [r0, r1, r2, r3, r4]) fun xs hLen => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hLen <;> try omega
  dsimp only [List.map]
  refine Entails.trans ?_ (sepExists_intro _ x0)
  refine Entails.trans ?_ (sepExists_intro _ x1)
  refine Entails.trans ?_ (sepExists_intro _ x2)
  refine Entails.trans ?_ (sepExists_intro _ x3)
  refine Entails.trans ?_ (sepExists_intro _ x4)
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Unpack 6-GPR return list `matchGprList 6 rets k` into existentials and `rets = [...]`. -/
theorem matchGprList_6_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 6 rets k ⊢
      (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
       ∃ₛ r4 : BitVec 64, ∃ₛ r5 : BitVec 64,
        ⌜rets = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3,
                 .int .w64 r4, .int .w64 r5]⌝ ∗
          k [r0, r1, r2, r3, r4, r5]) := by
  refine matchGprList_elim 6 rets k
    (fun rs => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
      ∃ₛ r4 : BitVec 64, ∃ₛ r5 : BitVec 64,
      ⌜rs = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3,
             .int .w64 r4, .int .w64 r5]⌝ ∗
        k [r0, r1, r2, r3, r4, r5]) fun xs hLen => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hLen <;> try omega
  dsimp only [List.map]
  refine Entails.trans ?_ (sepExists_intro _ x0)
  refine Entails.trans ?_ (sepExists_intro _ x1)
  refine Entails.trans ?_ (sepExists_intro _ x2)
  refine Entails.trans ?_ (sepExists_intro _ x3)
  refine Entails.trans ?_ (sepExists_intro _ x4)
  refine Entails.trans ?_ (sepExists_intro _ x5)
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Unpack 7-GPR return list `matchGprList 7 rets k` into existentials and `rets = [...]`. -/
theorem matchGprList_7_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 7 rets k ⊢
      (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
       ∃ₛ r4 : BitVec 64, ∃ₛ r5 : BitVec 64, ∃ₛ r6 : BitVec 64,
        ⌜rets = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3,
                 .int .w64 r4, .int .w64 r5, .int .w64 r6]⌝ ∗
          k [r0, r1, r2, r3, r4, r5, r6]) := by
  refine matchGprList_elim 7 rets k
    (fun rs => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
      ∃ₛ r4 : BitVec 64, ∃ₛ r5 : BitVec 64, ∃ₛ r6 : BitVec 64,
      ⌜rs = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3,
             .int .w64 r4, .int .w64 r5, .int .w64 r6]⌝ ∗
        k [r0, r1, r2, r3, r4, r5, r6]) fun xs hLen => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hLen <;> try omega
  dsimp only [List.map]
  refine Entails.trans ?_ (sepExists_intro _ x0)
  refine Entails.trans ?_ (sepExists_intro _ x1)
  refine Entails.trans ?_ (sepExists_intro _ x2)
  refine Entails.trans ?_ (sepExists_intro _ x3)
  refine Entails.trans ?_ (sepExists_intro _ x4)
  refine Entails.trans ?_ (sepExists_intro _ x5)
  refine Entails.trans ?_ (sepExists_intro _ x6)
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Unpack 8-GPR return list `matchGprList 8 rets k` into existentials and `rets = [...]`. -/
theorem matchGprList_8_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 8 rets k ⊢
      (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
       ∃ₛ r4 : BitVec 64, ∃ₛ r5 : BitVec 64, ∃ₛ r6 : BitVec 64, ∃ₛ r7 : BitVec 64,
        ⌜rets = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3,
                 .int .w64 r4, .int .w64 r5, .int .w64 r6, .int .w64 r7]⌝ ∗
          k [r0, r1, r2, r3, r4, r5, r6, r7]) := by
  refine matchGprList_elim 8 rets k
    (fun rs => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ∃ₛ r2 : BitVec 64, ∃ₛ r3 : BitVec 64,
      ∃ₛ r4 : BitVec 64, ∃ₛ r5 : BitVec 64, ∃ₛ r6 : BitVec 64, ∃ₛ r7 : BitVec 64,
      ⌜rs = [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3,
             .int .w64 r4, .int .w64 r5, .int .w64 r6, .int .w64 r7]⌝ ∗
        k [r0, r1, r2, r3, r4, r5, r6, r7]) fun xs hLen => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hLen <;> try omega
  dsimp only [List.map]
  refine Entails.trans ?_ (sepExists_intro _ x0)
  refine Entails.trans ?_ (sepExists_intro _ x1)
  refine Entails.trans ?_ (sepExists_intro _ x2)
  refine Entails.trans ?_ (sepExists_intro _ x3)
  refine Entails.trans ?_ (sepExists_intro _ x4)
  refine Entails.trans ?_ (sepExists_intro _ x5)
  refine Entails.trans ?_ (sepExists_intro _ x6)
  refine Entails.trans ?_ (sepExists_intro _ x7)
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-! ## Concrete `SepProp` `ElimBupd` Instances for `arm64V4Arch`, `progArch`, and `progArchN`

Note: raw `wpOps arm64V4Arch .erased ... (.call ...)` and `wpTerm arm64V4Arch .erased ...
(.tailCall ...)` have no outer `bupd` in `ProofLib.V4.wpOp` / `wpTerm`, so `ElimBupd` does not
hold unconditionally on raw direct calls (unlike `.callInd`, `progArch`, and `progArchN`). -/

instance instElimBupdArm64BaseWpOpsLoad (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad arm64V4Arch ext cfg ab onExit w addrVar rest env k

instance instElimBupdArm64BaseWpOpsStore (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :=
  instElimBupdWpOpsStore arm64V4Arch ext cfg ab onExit w addrVar valVar rest env k

instance instElimBupdArm64BaseWpOpsStoreAtm (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.storeAtm w ord addrVar valVar :: rest) env k) :=
  ⟨by
    dsimp only [wpOps, wpOp]
    rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]
    exact arm64V4Arch.logic.bupd_idemp _⟩

instance instElimBupdArm64BaseWpOpsCallInd (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (target : VarId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.callInd target cc argVars :: rest) env k) :=
  ⟨by
    dsimp only [wpOps, wpOp]
    rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]
    exact arm64V4Arch.logic.bupd_idemp _⟩

instance instElimBupdArm64BaseWpOpsPure (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
          (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @instElimBupdWpOpsPure SepProp arm64V4Arch ext cfg ab onExit pop argVars rest env k hRest

instance instElimBupdArm64BaseWpOpsUndef (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit rest (v :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit (.undef ty :: rest) env k) :=
  @instElimBupdWpOpsUndef SepProp arm64V4Arch ext cfg ab onExit ty rest env k hRest

instance instElimBupdArm64BaseWpTermTailCallInd (ext : Arm64EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (target : VarId) (cc : CallConvId) (argVars : List VarId) (env : List Val) :
    AtomSep.IPM.ElimBupd
      (wpTerm arm64V4Arch .erased ext blkId jump post tailPost
        (.tailCallInd target cc argVars) env) :=
  ⟨by
    dsimp only [wpTerm]
    rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]
    exact arm64V4Arch.logic.bupd_idemp _⟩

instance instElimBupdArm64BaseWpOpsNil (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (env : List Val) (k : List Val → SepProp) [hK : AtomSep.IPM.ElimBupd (k env)] :
    AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased ext cfg ab onExit [] env k) :=
  ⟨by dsimp only [wpOps]; exact hK.elim_bupd⟩

instance instElimBupdArm64BaseWpTermRet (ext : Arm64EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (retVars : List VarId) (env : List Val)
    [hPost : AtomSep.IPM.ElimBupd (post (envGetList env retVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm arm64V4Arch .erased ext blkId jump post tailPost (.ret retVars) env) :=
  @instElimBupdWpTermRet SepProp arm64V4Arch ext blkId jump post tailPost retVars env hPost

instance instElimBupdArm64BaseWpTermBr (ext : Arm64EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (tgt : BlockId) (argVars : List VarId) (env : List Val)
    [hJ : AtomSep.IPM.ElimBupd (jump tgt (envGetList env argVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm arm64V4Arch .erased ext blkId jump post tailPost (.br tgt argVars) env) :=
  @instElimBupdWpTermBr SepProp arm64V4Arch ext blkId jump post tailPost tgt argVars env hJ

instance instElimBupdArm64BaseWpTermCondBr (ext : Arm64EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (condVar : VarId) (tb : BlockId) (tArgs : List VarId) (eb : BlockId) (eArgs : List VarId)
    (env : List Val)
    [hT : AtomSep.IPM.ElimBupd (jump tb (envGetList env tArgs))]
    [hE : AtomSep.IPM.ElimBupd (jump eb (envGetList env eArgs))] :
    AtomSep.IPM.ElimBupd
      (wpTerm arm64V4Arch .erased ext blkId jump post tailPost
        (.condBr condVar tb tArgs eb eArgs) env) :=
  @instElimBupdWpTermCondBr SepProp arm64V4Arch ext blkId jump post tailPost
    condVar tb tArgs eb eArgs env hT hE

-- Note: keep `ext'`, `cfg'`, and `onExit'` separate from `progArch`/`progArchN`'s `ext`, `cfg`,
-- `onExit` because `synthInstance` runs at `.reducible` transparency where
-- `(progArch[N] ...).DivW` is not unfolded to `arm64V4Arch.DivW` inside `onExit`'s binder type.

instance instElimBupdArm64WpOpsProgCallGen (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArch arm64V4Arch .erased P ext cfg onExit).DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' cfg' ab onExit'
        (.call sym cc argVars :: rest) env k) :=
  instElimBupdWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars [] env
    (fun env' => wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext' cfg' ab onExit' rest env' k)

instance instElimBupdArm64ProgWpOpsLoadGen (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArch arm64V4Arch .erased P ext cfg onExit).DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' cfg' ab onExit'
        (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit)
    ext' cfg' ab onExit' w addrVar rest env k

instance instElimBupdArm64ProgWpOpsStoreGen (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArch arm64V4Arch .erased P ext cfg onExit).DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' cfg' ab onExit'
        (.store w addrVar valVar :: rest) env k) :=
  instElimBupdWpOpsStore (progArch arm64V4Arch .erased P ext cfg onExit)
    ext' cfg' ab onExit' w addrVar valVar rest env k

instance instElimBupdArm64ProgWpOpsNilGen (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArch arm64V4Arch .erased P ext cfg onExit).DivW) → Prop)
    (env : List Val) (k : List Val → SepProp) [hK : AtomSep.IPM.ElimBupd (k env)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' cfg' ab onExit'
        [] env k) :=
  ⟨by dsimp only [wpOps]; exact hK.elim_bupd⟩

instance instElimBupdArm64ProgWpOpsUndef (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArch arm64V4Arch .erased P ext cfg onExit).DivW) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' cfg' ab onExit'
        rest (v :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' cfg' ab onExit'
        (.undef ty :: rest) env k) :=
  @instElimBupdWpOpsUndef SepProp (progArch arm64V4Arch .erased P ext cfg onExit)
    ext' cfg' ab onExit' ty rest env k hRest

instance instElimBupdArm64ProgWpTermBr (P : MidProg) (ext ext' : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (tgt : BlockId) (argVars : List VarId) (env : List Val)
    [hJ : AtomSep.IPM.ElimBupd (jump tgt (envGetList env argVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' blkId jump post tailPost
        (.br tgt argVars) env) :=
  @instElimBupdWpTermBr SepProp (progArch arm64V4Arch .erased P ext cfg onExit)
    ext' blkId jump post tailPost tgt argVars env hJ

instance instElimBupdArm64ProgWpTermCondBr (P : MidProg) (ext ext' : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (condVar : VarId) (tb : BlockId) (tArgs : List VarId) (eb : BlockId) (eArgs : List VarId)
    (env : List Val)
    [hT : AtomSep.IPM.ElimBupd (jump tb (envGetList env tArgs))]
    [hE : AtomSep.IPM.ElimBupd (jump eb (envGetList env eArgs))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext' blkId jump post tailPost
        (.condBr condVar tb tArgs eb eArgs) env) :=
  @instElimBupdWpTermCondBr SepProp (progArch arm64V4Arch .erased P ext cfg onExit)
    ext' blkId jump post tailPost condVar tb tArgs eb eArgs env hT hE

instance instElimBupdArm64WpOpsProgCallN (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.call sym cc argVars :: rest) env k) :=
  instElimBupdWpOpsProgCallN arm64V4Arch P ext cfg ab onExit d sym cc argVars [] env
    (fun env' => wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
      ext' cfg' ab onExit' rest env' k)

instance instElimBupdArm64WpTermProgTailCallN (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (blkId : BlockId)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (d : Nat) (sym : SymId) (cc : CallConvId) (argVars : List VarId) (env : List Val) :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  instElimBupdWpTermProgTailCallN arm64V4Arch P ext cfg blkId onExit jump post tailPost
    d sym cc argVars env

instance instElimBupdArm64ProgNWpOpsLoad (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' cfg' ab onExit' w addrVar rest env k

instance instElimBupdArm64ProgNWpOpsStore (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.store w addrVar valVar :: rest) env k) :=
  instElimBupdWpOpsStore (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' cfg' ab onExit' w addrVar valVar rest env k

instance instElimBupdArm64ProgNWpOpsNil (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (env : List Val) (k : List Val → SepProp) [hK : AtomSep.IPM.ElimBupd (k env)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        [] env k) :=
  ⟨by dsimp only [wpOps]; exact hK.elim_bupd⟩

instance instElimBupdArm64ProgNWpOpsPure (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit' rest
        (evalCorePureOp (arm64V4Arch.symAddr ext') ab (arm64V4Arch.tlsBase cfg') pop
          (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.pure pop argVars :: rest) env k) :=
  @instElimBupdWpOpsPure SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' cfg' ab onExit' pop argVars rest env k hRest

instance instElimBupdArm64ProgNWpOpsUndef (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        rest (v :: env) k)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.undef ty :: rest) env k) :=
  @instElimBupdWpOpsUndef SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' cfg' ab onExit' ty rest env k hRest

instance instElimBupdArm64ProgNWpTermRet (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (retVars : List VarId) (env : List Val)
    [hPost : AtomSep.IPM.ElimBupd (post (envGetList env retVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId jump post tailPost
        (.ret retVars) env) :=
  @instElimBupdWpTermRet SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext blkId jump post tailPost retVars env hPost

instance instElimBupdArm64ProgNWpTermBr (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (tgt : BlockId) (argVars : List VarId) (env : List Val)
    [hJ : AtomSep.IPM.ElimBupd (jump tgt (envGetList env argVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId jump post tailPost
        (.br tgt argVars) env) :=
  @instElimBupdWpTermBr SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext blkId jump post tailPost tgt argVars env hJ

instance instElimBupdArm64ProgNWpTermCondBr (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp)
    (condVar : VarId) (tb : BlockId) (tArgs : List VarId) (eb : BlockId) (eArgs : List VarId)
    (env : List Val)
    [hT : AtomSep.IPM.ElimBupd (jump tb (envGetList env tArgs))]
    [hE : AtomSep.IPM.ElimBupd (jump eb (envGetList env eArgs))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId jump post tailPost
        (.condBr condVar tb tArgs eb eArgs) env) :=
  @instElimBupdWpTermCondBr SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext blkId jump post tailPost condVar tb tArgs eb eArgs env hT hE

/-- `O(1)` `symAddr` projection for `arm64V4Arch` (used inside `v5_call!` spec normalization). -/
@[sl_call_simp]
theorem arm64V4Arch_symAddr_norm (ext : Arm64EnvCtx) :
    arm64V4Arch.symAddr ext = ext.symAddr := rfl

-- Pre-index all AArch64 `regsOfVals` projection theorems into `sl_call_simp` so `v5_call!` loads
-- their `DiscrTree` in `O(1)` (imported `def`s are unfolded via `registerCallNorm` below).
attribute [sl_call_simp]
  regsOfVals_gprs1_x0
  regsOfVals_gprs2_x0 regsOfVals_gprs2_x1
  regsOfVals_gprs3_x0 regsOfVals_gprs3_x1 regsOfVals_gprs3_x2
  regsOfVals_gprs4_x0 regsOfVals_gprs4_x1 regsOfVals_gprs4_x2 regsOfVals_gprs4_x3
  regsOfVals_gprs5_x0 regsOfVals_gprs5_x1 regsOfVals_gprs5_x2 regsOfVals_gprs5_x3
  regsOfVals_gprs5_x4
  regsOfVals_gprs6_x0 regsOfVals_gprs6_x1 regsOfVals_gprs6_x2 regsOfVals_gprs6_x3
  regsOfVals_gprs6_x4 regsOfVals_gprs6_x5
  regsOfVals_gprs7_x0 regsOfVals_gprs7_x1 regsOfVals_gprs7_x2 regsOfVals_gprs7_x3
  regsOfVals_gprs7_x4 regsOfVals_gprs7_x5 regsOfVals_gprs7_x6
  regsOfVals_gprs8_x0 regsOfVals_gprs8_x1 regsOfVals_gprs8_x2 regsOfVals_gprs8_x3
  regsOfVals_gprs8_x4 regsOfVals_gprs8_x5 regsOfVals_gprs8_x6 regsOfVals_gprs8_x7
  regsOfVals_sret0_x8
  regsOfVals_sret1_x8 regsOfVals_sret1_x0
  regsOfVals_sret2_x8 regsOfVals_sret2_x0 regsOfVals_sret2_x1
  regsOfVals_sret3_x8 regsOfVals_sret3_x0 regsOfVals_sret3_x1 regsOfVals_sret3_x2
  regsOfVals_sret4_x8 regsOfVals_sret4_x0 regsOfVals_sret4_x1 regsOfVals_sret4_x2
  regsOfVals_sret4_x3

-- Register AArch64 `ptsToU*` scalar aliases and `CallSpec` / `V4CallSpec` normalizers.
run_meta do
  registerPtsToScalarAlias { constName := ``AtomSep.ptsToU8, arity := 3, widthBits := 8 }
  registerPtsToScalarAlias { constName := ``AtomSep.ptsToU16, arity := 3, widthBits := 16 }
  registerPtsToScalarAlias { constName := ``AtomSep.ptsToU32, arity := 3, widthBits := 32 }
  registerPtsToScalarAlias { constName := ``AtomSep.ptsToU64, arity := 3, widthBits := 64 }
  registerPtsToScalarAlias { constName := ``AtomSep.ptsToU128, arity := 3, widthBits := 128 }
  registerCallNorm {
    unfoldConsts := #[
      ``V4CallSpec.ofCallSpec,
      ``V4CallSpec.ofCallSpecExact,
      ``V4CallSpec.ofCallSpecSret,
      ``V4CallSpec.ofCallSpecSretFirst,
      ``V4CallSpec.ofCallSpecWithSp,
      ``V4CallSpec.ofCallSpecExactWithSp,
      ``V4CallSpec.ofCallSpecSretWithSp,
      ``V4CallSpec.ofCallSpecSretFirstWithSp,
      ``V4CallSpec.withTailAlloca,
      ``Arm64ExtCallee.ofCallSpec,
      ``Arm64ExtCallee.ofCallSpecSret,
      ``Arm64ExtCallee.ofAbiCallOk,
      ``Arm64ExtCallee.ofAbiCallOkSret,
      ``Arm64ExtCallee.ofAbiCallOkSretFirst,
      ``mkV4GprSpec,
      ``mkV4SretSpec,
      ``mkV4SretFirstSpec,
      ``valToAbiVal,
      ``abiValToValExact,
      ``AbiVal.as64,
      ``AbiVal.as128,
      ``CallSpec.a64,
      ``CallSpec.a128,
      ``CallSpec.listGetD,
      ``CallSpec.ofAbiSpec,
      ``CallSig.c,
      ``CallSig.sret,
      ``regsOfVals_gprs1_x0,
      ``regsOfVals_gprs2_x0, ``regsOfVals_gprs2_x1,
      ``regsOfVals_gprs3_x0, ``regsOfVals_gprs3_x1, ``regsOfVals_gprs3_x2,
      ``regsOfVals_gprs4_x0, ``regsOfVals_gprs4_x1, ``regsOfVals_gprs4_x2, ``regsOfVals_gprs4_x3,
      ``regsOfVals_gprs5_x0, ``regsOfVals_gprs5_x1, ``regsOfVals_gprs5_x2, ``regsOfVals_gprs5_x3,
      ``regsOfVals_gprs5_x4,
      ``regsOfVals_gprs6_x0, ``regsOfVals_gprs6_x1, ``regsOfVals_gprs6_x2, ``regsOfVals_gprs6_x3,
      ``regsOfVals_gprs6_x4, ``regsOfVals_gprs6_x5,
      ``regsOfVals_gprs7_x0, ``regsOfVals_gprs7_x1, ``regsOfVals_gprs7_x2, ``regsOfVals_gprs7_x3,
      ``regsOfVals_gprs7_x4, ``regsOfVals_gprs7_x5, ``regsOfVals_gprs7_x6,
      ``regsOfVals_gprs8_x0, ``regsOfVals_gprs8_x1, ``regsOfVals_gprs8_x2, ``regsOfVals_gprs8_x3,
      ``regsOfVals_gprs8_x4, ``regsOfVals_gprs8_x5, ``regsOfVals_gprs8_x6, ``regsOfVals_gprs8_x7,
      ``CallSpec.fn0, ``CallSpec.fn0_void, ``CallSpec.fn0_pair,
      ``CallSpec.fn1, ``CallSpec.fn1_void, ``CallSpec.fn1_pair,
      ``CallSpec.fn2, ``CallSpec.fn2_void, ``CallSpec.fn2_pair,
      ``CallSpec.fn3, ``CallSpec.fn3_void, ``CallSpec.fn3_pair,
      ``CallSpec.fn4, ``CallSpec.fn4_void, ``CallSpec.fn4_pair,
      ``CallSpec.fn5, ``CallSpec.fn5_void,
      ``CallSpec.fn6, ``CallSpec.fn6_void,
      ``CallSpec.fn7, ``CallSpec.fn7_void,
      ``CallSpec.fn8, ``CallSpec.fn8_void,
      ``CallSpec.sret0, ``CallSpec.sret1, ``CallSpec.sret2, ``CallSpec.sret3, ``CallSpec.sret4
    ]
    matchGprListName? := some ``matchGprList
    matchGprElims := #[
      (0, ``matchGprList_0_elim),
      (1, ``matchGprList_1_elim),
      (2, ``matchGprList_2_elim),
      (3, ``matchGprList_3_elim),
      (4, ``matchGprList_4_elim),
      (5, ``matchGprList_5_elim),
      (6, ``matchGprList_6_elim),
      (7, ``matchGprList_7_elim),
      (8, ``matchGprList_8_elim)
    ]
    matchGprMapEq? := some ``matchGprList_map_int64_eq
  }

end ProofLib.Arm64.Auto
