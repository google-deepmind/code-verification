/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`BlockPostTouched`, `TouchedBelow` in statements)
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.Combinators
-- proof-setup: allow-public-import (`desSerOKV_touched_where`, `ramPhaseHaltsAt_to_ramPhaseHaltsStepAt` in statements)
public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
-- proof-setup: allow-public-import (`GenCanonCF` in statements)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`CompXB`, `compileComp` in statements)
public import Computational.Proofs.WordRAM.Compile.CompCompile
-- proof-setup: allow-public-import (`WireIso` in statements)
public import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# Generic `PostTouched` & Phase-Level Memory-Footprint Automation (`Compile/Auto/PostTouched`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL reduction and phase code.

Provides:
1. **Block-level `PostTouched` combinators (`simple_blockSpec_and_postTouched`,
   `blockPostTouched_seq_const`, `blockTouched_of_postTouched`)**: packages deterministic `BlockSpec`
   and `BlockPostTouched` / `BlockTouched` jointly for straight-line `isSimpleAll` assembly blocks.
2. **Wire-transported `< B` touched-address lifting (`touched_wireIso`, `phase_haltsStepAt_of_wireIso`)**:
   transports `supportWhere (ShortAnsAt ...)` memory-footprint bounds across any `WireIso` and
   packages `RAMPhaseHaltsAt` + `< B` touched bounds into `_root_.MainSecurity.RAMPhaseHaltsStepAt`.
3. **Phase-wiring congruence & monotonicity combinators (`desSerOKG_mono_rel`,
   `desSerOK_congr_pc_prog`, `desSerOKG_congr_pc_prog`, `touched_where_congr_pc_prog`,
   `compFitsW_congr_enc`, `compXB_congr_EC`, `genCanonCF_congr_EC`)**: eliminates per-reduction
   plumbing boilerplate across `Cli`, `Pqxdh`, `Composition`, and `Session` phase closers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.PostTouched

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot
  RAMPhaseHaltsStepAt ShortAnsAt ramRunPhase)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Prims (SafeAll execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched InstrsTouchedBelow
  TouchedBelow isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.Combinators (BlockPostTouched
  simple_blockPostTouched)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)

/-! ## §1. Straight-Line Block `PostTouched` & `BlockSpec` Joint Combinators -/

section BlockLevel

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Joint deterministic `BlockSpec` and `BlockPostTouched` certificate for a straight-line
`isSimpleAll` instruction block `is`. -/
theorem simple_blockSpec_and_postTouched {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (hsafe : ∀ c, c.pc = o → Pre c → SafeAll w is c)
    (hpost : ∀ c, c.pc = o → Pre c → Post c (execs is c))
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    BlockSpec (spec := spec) w M p o is.length Pre Post is.length (fun c => pure (some (execs is c))) ∧
    BlockPostTouched (spec := spec) w M p o is.length Pre Post B := by
  refine ⟨?_, simple_blockPostTouched is hb hsimp (fun c hpc hc _ => ⟨hpost c hpc hc, htch c hpc hc⟩)⟩
  have hs := straight_spec (spec := spec) w M p is o hb
  exact
    { run := fun c hc T hT => hs.run c ⟨hc.1, hsafe c hc.1 hc.2⟩ T hT
      post := fun c hc c' hc' => by
        obtain ⟨⟨hpc', hEq⟩, ht⟩ := hs.post c ⟨hc.1, hsafe c hc.1 hc.2⟩ c' hc'
        subst hEq
        exact ⟨⟨hpc', hpost c hc.1 hc.2⟩, ht⟩ }

/-- Sequential composition of `BlockPostTouched` blocks sharing a uniform ceiling `B`. -/
theorem blockPostTouched_seq_const {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o la lb B : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop}
    (hA : BlockPostTouched (spec := spec) w M p o la PreA PostA (fun _ => B))
    (hB : BlockPostTouched (spec := spec) w M p (o + la) lb PreB PostB (fun _ => B))
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ → PreB c₁)
    (hpost : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    BlockPostTouched (spec := spec) w M p o (la + lb) PreA Post (fun _ => B) :=
  hA.seq hB (fun _ _ _ => le_rfl) (fun c c₁ hpc hc hpc₁ hp => ⟨hmid c c₁ hpc hc hpc₁ hp, le_rfl⟩)
    hpost

/-- Extract `BlockTouched` from `BlockPostTouched`. -/
theorem blockTouched_of_postTouched {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (h : BlockPostTouched (spec := spec) w M p o len Pre Post B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  h.toBlockTouched

end BlockLevel

/-! ## §2. Wire-Transported `< B` Touched Bounds & `RAMPhaseHaltsStepAt` Closer -/

section WireAndPhase

/-- Transport a phase-level `supportWhere (ShortAnsAt ...)` `< B` memory-footprint bound across
any `WireIso`. -/
theorem touched_wireIso {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → Nat) {r w B : Nat} {M : RAMMacros}
    {p : RAMProgram r} {fuel : Nat} {snap : RAMSnapshot r} {bs : List Bool}
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt S₀ (ansW ∘ e.toQ))
        (ramRunPhase (spec := S₀) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    {out : List Bool} {c_end : RAMCfg r}
    (hmem : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w M p fuel snap bs)) :
    ∀ a ∈ c_end.touched, a < B := by
  rw [ramRunPhase_transport e] at hmem
  exact hTch (supportWhere_wireIso_subset e (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
    (fun q a => (shortAnsAt_wireIso_iff e ansW q a).1) _ hmem)

/-- One-shot bridge from `RAMPhaseHaltsAt` + `WireIso`-transported `< B` touched bound into
`_root_.MainSecurity.RAMPhaseHaltsStepAt`. -/
theorem phase_haltsStepAt_of_wireIso {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) {r w T Q S B bankSize : Nat} {ansW : W.Domain → Nat}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansW)
    (hB : B ≤ bankSize)
    (hHalts : RAMPhaseHaltsAt W w RAMMacros.none p T Q S ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt S₀ (ansW ∘ e.toQ))
        (ramRunPhase (spec := S₀) w RAMMacros.none p T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt W w p T Q S ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs :=
  ramPhaseHaltsAt_to_ramPhaseHaltsStepAt W hw hNE hB hHalts (touched_wireIso e ansW hTch)

end WireAndPhase

/-! ## §3. Phase-Wiring Congruence & Monotonicity Combinators -/

section PhasePlumbing

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

/-- Postcondition weakening on `DesSerOKG` along `gsupp`. -/
theorem desSerOKG_mono_rel
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₁)
    (hImp : ∀ pair v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel₁ pair (m v) → Rel₂ pair (m v)) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := h
  refine ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS,
    fun tm htm v c' hpc hd hv => ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hsuf tm htm v c' hpc hd hv
  exact ⟨hp1, hp2, hp3, hImp _ v hv hp4⟩

theorem desSerOK_congr_pc_prog
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : ExtCodeC O I}
    {w : Nat} {M : RAMMacros} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool}
    {pc₁ pc₂ : PhaseCode} {lB tB : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (henc : enc₁ = enc₂) (hpc : pc₁ = pc₂)
    (h : DesSerOK I w M enc₁ pc₁
      (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
      lB tB snap bs t ρ m Rel) :
    DesSerOK I w M enc₂ pc₂ (compilePhase w E EC pc₂ cm) lB tB snap bs t ρ m Rel := by
  subst henc; subst hpc; exact h

theorem desSerOKG_congr_pc_prog
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : ExtCodeC O I}
    {w : Nat} {M : RAMMacros} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc₁ pc₂ : PhaseCode} {lB tB : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (henc : enc₁ = enc₂) (hpc : pc₁ = pc₂)
    (h : DesSerOKG I w M enc₁ Ans pc₁
      (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
      lB tB snap bs cm ρ m Rel) :
    DesSerOKG I w M enc₂ Ans pc₂ (compilePhase w E EC pc₂ cm) lB tB snap bs cm ρ m Rel := by
  subst henc; subst hpc; exact h

theorem touched_where_congr_pc_prog
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : ExtCodeC O I}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop} {w fuel B : Nat}
    {pc₁ pc₂ : PhaseCode} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hpc : pc₁ = pc₂)
    (h : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (compilePhase w E EC pc₂ cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hpc; exact h

theorem compFitsW_congr_enc {w : Nat} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    (henc : enc₁ = enc₂) (h : compFitsW w enc₁ A cm ρ) : compFitsW w enc₂ A cm ρ := by
  subst henc; exact h

theorem compXB_congr_EC {A : AnsPred I} {E : ExtCode O} {EC₁ EC₂ : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {X : Env Γ → Nat}
    (hEC : EC₁ = EC₂) (h : CompXB A E EC₁ cm X) : CompXB A E EC₂ cm X := by
  subst hEC; exact h

theorem genCanonCF_congr_EC
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {qBufOK : Nat → List Bool → Prop}
    {w : Nat} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC₁ EC₂ : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {F_time : Env Γ → Nat}
    (cm : Comp O I Γ t) (hEC : EC₁ = EC₂)
    (h : GenCanonCF P Q qBufOK w enc A
      (compileComp w E EC₁ cm) (compLen E EC₁ cm) (compReq E EC₁ cm) F_time cm) :
    GenCanonCF P Q qBufOK w enc A
      (compileComp w E EC₂ cm) (compLen E EC₂ cm) (compReq E EC₂ cm) F_time cm := by
  subst hEC; exact h

end PhasePlumbing

end Computational.Proofs.WordRAM.Compile.Auto.PostTouched
