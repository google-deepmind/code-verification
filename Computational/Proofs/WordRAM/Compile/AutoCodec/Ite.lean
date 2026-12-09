/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import

/-!
# Composable `iteCode` WP Combinators (`AutoCodec/Ite`)

Untrusted, proof-only, `std3`-axiom-clean `iteCode` combinators built purely on top of
`AutoCodec/Micro` (zero upward dependencies on `Templates/` or `Touched/`):

1. **`BlockAt` & `SmallP` for `iteCode`** (§1): `iteElseBlk`, `iteThenBlk`, `iteArms`,
   `smallP_iteCode`.
2. **Tight `+1`/`+2` `iteCode` `DetB` & `DetAt` WP rules** (§2): `iteTrue1`, `iteTrue`,
   `iteFalse`, `iteTrueEx`, `iteFalseEx`, `iteTrueNil`, `iteFalseNil`, plus zero-`Mid`
   continuation rules `detAt_ite_true`, `detAt_ite_false`, `detAt_ite_true_seq`,
   `detAt_ite_false_seq`, `detAt_ite_cases`, `detAt_const_ite_cases`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCodec.Ite

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_ite_false)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (iteCode detStraightLen DetAt
  detAt_seq detAt_done detAt_const)

/-! ## §1. `iteCode` `BlockAt` & `SmallP` Extractors -/

section IteStruct

variable {p : RAMProgram numRegs}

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

theorem smallP_iteCode {N : Nat} (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (he : SmallP N e) (ht : SmallP N t) (ho : o + (e.length + 2 + t.length) ≤ N) :
    SmallP N (iteCode cnd e t o) := by
  unfold iteCode
  refine ⟨by simp only [SmallF]; omega, smallP_append.mpr ⟨he, ?_, ht⟩⟩
  simp only [SmallF]; omega

end IteStruct

/-! ## §2. Tight `+1`/`+2` `iteCode` `DetB` & `DetAt` WP Combinators -/

section IteDet

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Tight 1-step overhead `iteCode` true-branch rule (only the single taken `.branch` instruction). -/
theorem ite_true_det1 (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {oT lt tT : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop} {gT : RAMCfg numRegs → RAMCfg numRegs}
    (hT : DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c oT))
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o (e.length + 2 + lt) Pre g (fun _ c' => Post c') (tT + 1) := by
  subst hoT; subst hlt
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  have hbr : p[o]? = some (.branch cnd (o + e.length + 2)) := hb'.left.singleton
  have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + e.length + 2) hbr
    (by omega)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  have hB : CodeSpec (spec := spec) w M p o (o + (e.length + 2 + t.length))
      (fun c => c.pc = o + e.length + 2 ∧ PreT c)
      (fun _ c' => c'.pc = o + (e.length + 2 + t.length) ∧ Post c') tT
      (fun c => pure (some (gT c))) := by
    have h1 : BlockSpec (spec := spec) w M p (o + e.length + 2) t.length PreT
        (fun _ c' => Post c') tT (fun c => pure (some (gT c))) :=
      hT.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
    have h2 : CodeSpec (spec := spec) w M p (o + e.length + 2) (o + (e.length + 2 + t.length))
        (fun c => c.pc = o + e.length + 2 ∧ PreT c)
        (fun _ c' => c'.pc = o + (e.length + 2 + t.length) ∧ Post c') tT
        (fun c => pure (some (gT c))) := by
      unfold BlockSpec at h1
      simpa only [show o + e.length + 2 + t.length = o + (e.length + 2 + t.length) by omega] using h1
    exact CodeSpec.widen (lo := o) (hi := o + (e.length + 2 + t.length)) ⟨by omega, le_rfl⟩ h2
      (fun _ _ _ h => by simp only [InR]; omega)
  have hC := CodeSpec.seq' (lo := o) (hi := o + (e.length + 2 + t.length))
    ⟨le_rfl, by omega⟩ hA hB (fun c c' ⟨hpc, hP⟩ h => by
      rw [h, hc c hpc hP]; exact ⟨by simp, hPT c hpc hP⟩)
  refine ⟨fun c => gT (goto c (o + e.length + 2)), det_of ?_⟩
  refine (hC.congr_f ?_).mono (fun _ h => h) ?_ (by omega)
  · rintro c ⟨hpc, hP⟩; simp [hc c hpc hP, obind_pure_some]
  · rintro _ _ _ ⟨_, -, h⟩; exact h

theorem iteTrueEx (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {L tB oT lt tT : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hT : ∃ gT, DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + e.length + 2)))
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (ht : tT + 1 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gT, hgT⟩ := hT
  obtain ⟨gI, hgI⟩ := ite_true_det1 cnd e t o hb hgT hc (by simpa [hoT] using hPT) hoT hlt
  rw [← hL, hlt]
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
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  have hF := (det_ite_false cnd hb'.left.singleton
    (by simpa [List.length_singleton, Nat.add_assoc] using hb'.right.right.left.singleton)
    hgE hc hPE).mono' (fun _ h => h) (fun _ _ _ hq => hPost _ _ hq) ht
  rw [← hL]
  exact ⟨_, hF⟩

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
  iteTrueEx cnd e t o hb hT hc hPT hoT hlt hL (by omega)

theorem iteTrue1 {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L oT lt tT : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hT : ∃ gT, DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + e.length + 2)))
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') (tT + 1) :=
  iteTrueEx cnd e t o hb hT hc hPT hoT hlt hL le_rfl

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

/-! ### Continuation-Style WP `DetAt` Rules for `iteCode` -/

/-- Terminal `iteCode` true-branch rule on `DetAt` (`+1` step overhead). -/
theorem detAt_ite_true {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o1 L T : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = true)
    (hT : BlockAt p (o1 + e.length + 2) t →
      DetAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2)) Post (T - 1))
    (ho : o1 = o := by omega)
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT1 : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  exact iteTrueEx cnd e t o1 hb (hT (iteThenBlk hb rfl))
    (fun _ _ hsc => hsc ▸ hc) (fun _ _ hsc => hsc ▸ rfl) rfl rfl hL (by omega)

/-- Terminal `iteCode` false-branch rule on `DetAt` (`+2` step overhead, NO `hPostGoto` needed!). -/
theorem detAt_ite_false {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o1 L T : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = false)
    (hE : BlockAt p (o1 + 1) e →
      DetAt (spec := spec) w M p (o1 + 1) e.length (goto c (o1 + 1))
        (fun c1 => Post (goto c1 (o1 + (e.length + 2 + t.length)))) (T - 2))
    (ho : o1 = o := by omega)
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  have hb' : BlockAt p o1 ([RAMInstr.branch cnd (o1 + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o1 + (e.length + 2 + t.length))] ++ t))) := hb
  obtain ⟨gE, hgE⟩ := hE (iteElseBlk hb rfl)
  have hF := Computational.Proofs.WordRAM.Compile.MacroExtDet.det_ite_false
    (spec := spec) (w := w) (M := M) (p := p) (Pre := fun s => s = c) cnd hb'.left.singleton
    (by simpa [List.length_singleton, Nat.add_assoc] using hb'.right.right.left.singleton)
    hgE (fun _ _ hsc => hsc ▸ hc) (fun _ _ hsc => hsc ▸ rfl)
  rw [← hL]
  exact ⟨_, hF.mono' (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- Mid-sequence `iteCode` true-branch rule on `DetAt` (ZERO `Mid` predicate!). -/
theorem detAt_ite_true_seq {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o o1 lIte L tT T : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = true)
    (hT : BlockAt p (o1 + e.length + 2) t →
      DetAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2))
        (fun c1 => DetAt (spec := spec) w M p (o1 + lIte) (L - lIte) c1 Post (T - (tT + 1))) tT)
    (ho : o1 = o := by omega)
    (hlIte : e.length + 2 + t.length = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT1 : tT + 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  exact detAt_seq (la := lIte) (tA := tT + 1)
    (detAt_ite_true hb hc (fun hbT => by simpa only [Nat.add_sub_cancel] using hT hbT) rfl hlIte (by omega))
    hL hT1

/-- Mid-sequence `iteCode` false-branch rule on `DetAt` (ZERO `Mid`, ZERO `hPostGoto`!). -/
theorem detAt_ite_false_seq {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o o1 lIte L tE T : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = false)
    (hE : BlockAt p (o1 + 1) e →
      DetAt (spec := spec) w M p (o1 + 1) e.length (goto c (o1 + 1))
        (fun c1 => DetAt (spec := spec) w M p (o1 + lIte) (L - lIte)
          (goto c1 (o1 + lIte)) Post (T - (tE + 2))) tE)
    (ho : o1 = o := by omega)
    (hlIte : e.length + 2 + t.length = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT2 : tE + 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  exact detAt_seq (la := lIte) (tA := tE + 2)
    (detAt_ite_false hb hc (fun hbE => by
      simpa only [hlIte, Nat.add_sub_cancel] using hE hbE) rfl hlIte (by omega))
    hL hT2

/-- Mid-sequence `iteCode cnd e [] o1` true-branch skip (`+1` step, ZERO boilerplate!). -/
theorem detAt_ite_true_nil_seq {cnd : RAMCond numRegs} {e : List (RAMInstr numRegs)}
    {o o1 lIte L T : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e [] o1))
    (hc : condHolds c cnd = true)
    (hCont : DetAt (spec := spec) w M p (o1 + lIte) (L - lIte) (goto c (o1 + lIte)) Post (T - 1))
    (ho : o1 = o := by omega)
    (hlIte : e.length + 2 = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT1 : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_ite_true_seq (tT := 0) hb hc
    (fun _ => detAt_done (by simpa only [← hlIte, Nat.add_assoc] using hCont))
    ho (by simpa using hlIte) hL hT1

/-- Mid-sequence `iteCode cnd [] t o1` false-branch skip (`+2` steps, ZERO boilerplate!). -/
theorem detAt_ite_false_nil_seq {cnd : RAMCond numRegs} {t : List (RAMInstr numRegs)}
    {o o1 lIte L T : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd [] t o1))
    (hc : condHolds c cnd = false)
    (hCont : DetAt (spec := spec) w M p (o1 + lIte) (L - lIte)
      (goto (goto c (o1 + 1)) (o1 + lIte)) Post (T - 2))
    (ho : o1 = o := by omega)
    (hlIte : 2 + t.length = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_ite_false_seq (tE := 0) hb hc
    (fun _ => detAt_done hCont)
    ho (by simpa using hlIte) hL hT2

/-- Branching `iteCode` case split on `DetAt` (`P` decidable, terminal). -/
theorem detAt_ite_cases (P : Prop) [Decidable P]
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o1 L T : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + e.length + 2) t →
      DetAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2)) Post (T - 1))
    (hE : ¬ P → BlockAt p (o1 + 1) e →
      DetAt (spec := spec) w M p (o1 + 1) e.length (goto c (o1 + 1))
        (fun c1 => Post (goto c1 (o1 + (e.length + 2 + t.length)))) (T - 2))
    (ho : o1 = o := by omega)
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  by_cases hP : P
  · exact detAt_ite_true hb (hc.mpr hP) (hT hP) ho hL (by omega)
  · exact detAt_ite_false hb (Bool.eq_false_iff.mpr fun h => hP (hc.mp h)) (hE hP) ho hL hT2

/-- `[.const r K] ++ iteCode cnd e t (o + 1)` case split on `DetAt`. -/
theorem detAt_const_ite_cases (P : Prop) [Decidable P]
    (r : Fin numRegs) (K : Nat)
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L T : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (.const r K :: iteCode cnd e t (o + 1)))
    (hFit : Fits w K)
    (hc : condHolds (exec (.const r K) c) cnd = true ↔ P)
    (hT : P → BlockAt p (o + 1 + e.length + 2) t →
      DetAt (spec := spec) w M p (o + 1 + e.length + 2) t.length
        (goto (exec (.const r K) c) (o + 1 + e.length + 2)) Post (T - 2))
    (hE : ¬ P → BlockAt p (o + 2) e →
      DetAt (spec := spec) w M p (o + 2) e.length (goto (exec (.const r K) c) (o + 2))
        (fun c1 => Post (goto c1 (o + 1 + (e.length + 2 + t.length)))) (T - 3))
    (hL : 1 + (e.length + 2 + t.length) = L := by first | rfl | (simp; try omega))
    (hT3 : 3 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  have hb' : BlockAt p o ([.const r K] ++ iteCode cnd e t (o + 1)) := hb
  have hbI : BlockAt p (o + 1) (iteCode cnd e t (o + 1)) := hb'.right
  refine detAt_const r K hb'.left hFit ?_ (by omega) (by omega)
  refine detAt_ite_cases P hbI hc
    (fun hP hbT => by simpa only [show T - 1 - 1 = T - 2 by omega] using hT hP hbT)
    (fun hP hbE => by
      simpa only [show o + 1 + 1 = o + 2 by omega, show T - 1 - 2 = T - 3 by omega] using
        hE hP (by simpa only [show o + 1 + 1 = o + 2 by omega] using hbE))
    rfl (by omega) (by omega)

end IteDet

end Computational.Proofs.WordRAM.Compile.AutoCodec.Ite
