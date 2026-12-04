/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import

/-!
# Composable `iteCode` Combinators (`Templates/AutoTemplatesIte`)

Untrusted, proof-only, `std3`-axiom-clean `iteCode` `BlockAt`, `DetB`, and `SmallP` combinators
shared across `Compile/Templates/**`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.Prims (execs)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (detStraightLen)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode ite_true_det ite_false_det)

section IteHelpers

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem iteElseBlk {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o' : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (ho : o + 1 = o' := by first | rfl | (simp; try omega)) : BlockAt p o' e := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  simpa only [List.length_singleton, ho] using hb'.right.left

theorem iteThenBlk {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o' : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (ho : o + e.length + 2 = o' := by first | rfl | (simp; try omega)) :
    BlockAt p o' t := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  have ht := hb'.right.right.right
  simpa only [List.length_singleton, show o + 1 + e.length + 1 = o' by omega] using ht

theorem iteArms (oE oT : Nat) {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hE : o + 1 = oE := by omega)
    (hT : o + e.length + 2 = oT := by simp; try omega) :
    BlockAt p oE e ∧ BlockAt p oT t :=
  ⟨iteElseBlk hb hE, iteThenBlk hb hT⟩

theorem iteTrueEx (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {L tB oT lt tT : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hT : ∃ gT, DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + e.length + 2)))
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (ht : tT + 2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gT, hgT⟩ := hT
  rw [← hoT, ← hlt] at hgT
  rw [← hL]
  obtain ⟨gI, hgI⟩ := ite_true_det cnd e t o hb hgT hc hPT
  exact ⟨gI, hgI.mono' (fun _ h => h) (fun _ _ _ h => h) ht⟩

theorem iteFalseEx (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {L tB oE le tE : Nat}
    {Pre PreE Post : RAMCfg numRegs → Prop}
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : ∃ gE, DetB (spec := spec) w M p oE le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hoE : o + 1 = oE := by first | rfl | (simp; try omega))
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (ht : tE + 2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gE, hgE⟩ := hE
  rw [← hoE, ← hle] at hgE
  rw [← hL]
  obtain ⟨gI, hgI⟩ := ite_false_det cnd e t o hb hPost hgE hc hPE
  exact ⟨gI, hgI.mono' (fun _ h => h) (fun _ _ _ h => h) ht⟩

/-- Composable `iteTrueEx` with implicit code args and exact time `tT + 2` (no metavariable `tB`). -/
theorem iteTrue {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L oT lt tT : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hT : ∃ gT, DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + e.length + 2)))
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') (tT + 2) :=
  iteTrueEx cnd e t o hb hT hc hPT hoT hlt hL le_rfl

/-- Composable `iteFalseEx` with implicit code args and exact time `tE + 2` (no metavariable `tB`). -/
theorem iteFalse {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L oE le tE : Nat}
    {Pre PreE Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : ∃ gE, DetB (spec := spec) w M p oE le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hoE : o + 1 = oE := by first | rfl | (simp; try omega))
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') (tE + 2) :=
  iteFalseEx cnd e t o hb hPost hE hc hPE hoE hle hL le_rfl

/-- One-armed `iteCode cnd e [] o` taken-true (no-op `then`) branch in 2 steps. -/
theorem iteTrueNil {cnd : RAMCond numRegs} {e : List (RAMInstr numRegs)} {o L : Nat}
    {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e [] o))
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hP : ∀ c, c.pc = o → Pre c → Post (goto c (o + e.length + 2)))
    (hL : e.length + 2 = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') 2 :=
  iteTrue hb
    ⟨execs [], (detStraightLen [] (o + e.length + 2) 0 (iteThenBlk hb rfl) rfl).mono'
      (fun _ _ => trivial) (fun _ _ h _ => h) le_rfl⟩
    hc hP rfl rfl (by simpa using hL)

/-- One-armed `iteCode cnd [] t o` taken-false (no-op `else`) branch in 2 steps. -/
theorem iteFalseNil {cnd : RAMCond numRegs} {t : List (RAMInstr numRegs)} {o L : Nat}
    {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd [] t o))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hP : ∀ c, c.pc = o → Pre c → Post (goto c (o + 1)))
    (hL : 2 + t.length = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') 2 :=
  iteFalse hb hPost
    ⟨execs [], (detStraightLen [] (o + 1) 0 (iteElseBlk hb rfl) rfl).mono'
      (fun _ _ => trivial) (fun _ _ h _ => h) le_rfl⟩
    hc hP rfl rfl (by simpa using hL)

theorem smallP_iteCode {N : Nat} (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (he : SmallP N e) (ht : SmallP N t) (ho : o + (e.length + 2 + t.length) ≤ N) :
    SmallP N (iteCode cnd e t o) := by
  unfold iteCode
  refine ⟨by simp only [SmallF]; omega, smallP_append.mpr ⟨he, ?_, ht⟩⟩
  simp only [SmallF]; omega

end IteHelpers

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
