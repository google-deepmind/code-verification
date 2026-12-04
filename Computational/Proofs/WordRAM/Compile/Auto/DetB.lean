/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`BlockSpec`/`BlockAt` in exported signatures)
public import Computational.Proofs.WordRAM.RamLib.Spec
-- proof-setup: allow-public-import (`BlockPostTouched` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.Combinators
-- proof-setup: allow-public-import (`SafeAll`/`execs` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched

/-!
# Composable `DetB` Word-RAM Micro-Templates (`Compile/Auto/DetB`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any register-file size `r` and oracle
spec `spec`.

Bundles deterministic functional correctness (`BlockSpec` with deterministic `f : RAMCfg r → RAMCfg r`
and exact step bound `steps`) together with memory-footprint safety (`BlockPostTouched` with
ceiling `B : RAMCfg r → Nat`) into a single composable micro-template `DetBlock`:

1. **`DetBlock`** (§1): unified deterministic block certificate (`bspec` + `touched`) with
   projections `toBlockTouched`, `mono`, and `congr_f`.
2. **Straight-line micro-combinators** (§2): `detB_empty`, `detB_simple`, `detB_const`,
   `detB_copy`, `detB_bin`, `detB_load`, `detB_store` (each proves safety, register/memory effect,
   and touched ceiling in one shot).
3. **Sequential & Uniform-Ceiling Combinators** (§3): `detB_seq`, `detB_seq_const`,
   `detB_seq3_const`, eliminating duplicated manual `seq_pt` + `BlockSpec.seq` boilerplate across
   `Compile/Touched/` and `Compile/Templates/`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.DetB

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMInstr RAMMacros RAMProgram)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Prims (SafeAll exec execs)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched InstrsTouchedBelow
  isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.Combinators (BlockPostTouched)
open Computational.Proofs.WordRAM.Compile.Auto.PostTouched (simple_blockSpec_and_postTouched)

/-! ## §1. Unified `DetBlock` Record & Structural Combinators -/

section Core

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Composable deterministic word-RAM micro-template packaging BOTH functional `BlockSpec`
(with deterministic state transformer `f` and step budget `steps`) AND memory-footprint
`BlockPostTouched` (with address ceiling `B`). -/
structure DetBlock (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (Post : RAMCfg r → RAMCfg r → Prop)
    (steps : Nat) (f : RAMCfg r → RAMCfg r) (B : RAMCfg r → Nat) : Prop where
  bspec : BlockSpec (spec := spec) w M p o len Pre Post steps (fun c => pure (some (f c)))
  touched : BlockPostTouched (spec := spec) w M p o len Pre Post B

theorem DetBlock.toBlockTouched {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len steps : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → RAMCfg r} {B : RAMCfg r → Nat}
    (h : DetBlock (spec := spec) w M p o len Pre Post steps f B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  h.touched.toBlockTouched

/-- Precondition strengthening, postcondition weakening, step loosening, and touched-ceiling
loosening for `DetBlock`. -/
theorem DetBlock.mono {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len steps₁ steps₂ : Nat}
    {Pre₁ Pre₂ : RAMCfg r → Prop} {Post₁ Post₂ : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → RAMCfg r} {B₁ B₂ : RAMCfg r → Nat}
    (h : DetBlock (spec := spec) w M p o len Pre₁ Post₁ steps₁ f B₁)
    (hPre : ∀ c, c.pc = o → Pre₂ c → Pre₁ c)
    (hPost : ∀ c c', c.pc = o → Pre₂ c → c'.pc = o + len → Post₁ c c' → Post₂ c c')
    (hSteps : steps₁ ≤ steps₂)
    (hB : ∀ c, c.pc = o → Pre₂ c → B₁ c ≤ B₂ c) :
    DetBlock (spec := spec) w M p o len Pre₂ Post₂ steps₂ f B₂ where
  bspec :=
    { run := fun c hc T hT => h.bspec.run c ⟨hc.1, hPre c hc.1 hc.2⟩ T
        ((Nat.add_le_add_left hSteps c.time).trans hT)
      post := fun c hc c' hc' => by
        obtain ⟨⟨hpc', hp1⟩, htm⟩ := h.bspec.post c ⟨hc.1, hPre c hc.1 hc.2⟩ c' hc'
        exact ⟨⟨hpc', hPost c c' hc.1 hc.2 hpc' hp1⟩, htm.trans (Nat.add_le_add_left hSteps _)⟩ }
  touched := h.touched.mono hPre hPost hB

/-- Congruence on the deterministic state transformer `f`. -/
theorem DetBlock.congr_f {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len steps : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f₁ f₂ : RAMCfg r → RAMCfg r} {B : RAMCfg r → Nat}
    (h : DetBlock (spec := spec) w M p o len Pre Post steps f₁ B)
    (hf : ∀ c, c.pc = o → Pre c → f₁ c = f₂ c) :
    DetBlock (spec := spec) w M p o len Pre Post steps f₂ B where
  bspec := h.bspec.congr_f (fun c hc => by rw [hf c hc.1 hc.2])
  touched := h.touched

/-! ## §2. Atomic Straight-Line `DetBlock` Micro-Templates -/

/-- Build a `DetBlock` directly from any straight-line `isSimpleAll` instruction list `is`. -/
theorem detB_simple {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (hsafe : ∀ c, c.pc = o → Pre c → SafeAll w is c)
    (hpost : ∀ c, c.pc = o → Pre c → Post c (execs is c))
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    DetBlock (spec := spec) w M p o is.length Pre Post is.length (execs is) B :=
  let ⟨hs, ht⟩ := simple_blockSpec_and_postTouched (spec := spec) is hb hsimp hsafe hpost htch
  ⟨hs, ht⟩

/-- Empty (0-instruction) `DetBlock` micro-template. -/
theorem detB_empty {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat} :
    DetBlock (spec := spec) w M p o 0 Pre (fun c c' => c' = c) 0 id B :=
  detB_simple (spec := spec) [] (fun _ hi => nomatch hi) rfl
    (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => trivial)

/-- Single `.const d v` micro-template (zero memory touches). -/
theorem detB_const {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (d : Fin r) (v : Nat) {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o [.const d v])
    (hFit : ∀ c, c.pc = o → Pre c → Fits w v) :
    DetBlock (spec := spec) w M p o 1 Pre (fun c c' => c' = exec (.const d v) c) 1
      (exec (.const d v)) B :=
  detB_simple (spec := spec) [.const d v] hb rfl
    (fun c hpc hP => ⟨hFit c hpc hP, trivial⟩) (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨trivial, trivial⟩)

/-- Single `.copy d s` micro-template (zero memory touches). -/
theorem detB_copy {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (d s : Fin r) {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o [.copy d s]) :
    DetBlock (spec := spec) w M p o 1 Pre (fun c c' => c' = exec (.copy d s) c) 1
      (exec (.copy d s)) B :=
  detB_simple (spec := spec) [.copy d s] hb rfl
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨trivial, trivial⟩)

/-- Single `.bin op d a b` micro-template (zero memory touches). -/
theorem detB_bin {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (op : RAMBinOp) (d a b : Fin r) {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o [.bin op d a b])
    (hFit : ∀ c, c.pc = o → Pre c → Fits w (op.eval (c.data.regs a) (c.data.regs b))) :
    DetBlock (spec := spec) w M p o 1 Pre (fun c c' => c' = exec (.bin op d a b) c) 1
      (exec (.bin op d a b)) B :=
  detB_simple (spec := spec) [.bin op d a b] hb rfl
    (fun c hpc hP => ⟨hFit c hpc hP, trivial⟩) (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨trivial, trivial⟩)

/-- Single `.load d a` micro-template (touches only address `c.data.regs a < B c`). -/
theorem detB_load {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (d a : Fin r) {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o [.load d a])
    (hAddr : ∀ c, c.pc = o → Pre c → c.data.regs a < B c) :
    DetBlock (spec := spec) w M p o 1 Pre (fun c c' => c' = exec (.load d a) c) 1
      (exec (.load d a)) B :=
  detB_simple (spec := spec) [.load d a] hb rfl
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
    (fun c hpc hP => ⟨hAddr c hpc hP, trivial⟩)

/-- Single `.store a s` micro-template (touches only address `c.data.regs a < B c`). -/
theorem detB_store {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (a s : Fin r) {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o [.store a s])
    (hAddr : ∀ c, c.pc = o → Pre c → c.data.regs a < B c) :
    DetBlock (spec := spec) w M p o 1 Pre (fun c c' => c' = exec (.store a s) c) 1
      (exec (.store a s)) B :=
  detB_simple (spec := spec) [.store a s] hb rfl
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
    (fun c hpc hP => ⟨hAddr c hpc hP, trivial⟩)

/-! ## §3. Sequential & Uniform-Ceiling Composition Combinators -/

/-- General sequential composition of two `DetBlock` micro-templates. -/
theorem detB_seq {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o la lb ta tb : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop}
    {fA fB : RAMCfg r → RAMCfg r} {BA BB B : RAMCfg r → Nat}
    (hA : DetBlock (spec := spec) w M p o la PreA PostA ta fA BA)
    (hB : DetBlock (spec := spec) w M p (o + la) lb PreB PostB tb fB BB)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hMid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c)
    (hPost : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    DetBlock (spec := spec) w M p o (la + lb) PreA Post (ta + tb) (fun c => fB (fA c)) B where
  bspec := by
    have hs1 := hA.bspec.seq hB.bspec
      (fun c c₁ hpc hP hpc₁ hpA => (hMid c c₁ hpc hP hpc₁ hpA).1)
    have hs2 : BlockSpec (spec := spec) w M p o (la + lb) PreA Post (ta + tb)
        (fun c => Computational.Proofs.WordRAM.RamLib.Run.obind (pure (some (fA c)))
          (fun c₁ => pure (some (fB c₁)))) :=
      hs1.mono (fun _ h => h)
        (by rintro c c₂ ⟨hpc, hP⟩ ⟨hpc₂, c₁, hpA, hpB⟩; exact ⟨hpc₂, hPost c c₁ c₂ hpc hP hpA hpB⟩)
        le_rfl
    exact hs2.congr_f (fun _ _ => by simp [Computational.Proofs.WordRAM.RamLib.Run.obind])
  touched := hA.touched.seq hB.touched hBA hMid hPost

/-- Sequential composition of two `DetBlock` micro-templates sharing a uniform touched ceiling `B0`. -/
theorem detB_seq_const {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o la lb ta tb B0 : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop}
    {fA fB : RAMCfg r → RAMCfg r}
    (hA : DetBlock (spec := spec) w M p o la PreA PostA ta fA (fun _ => B0))
    (hB : DetBlock (spec := spec) w M p (o + la) lb PreB PostB tb fB (fun _ => B0))
    (hMid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ → PreB c₁)
    (hPost : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    DetBlock (spec := spec) w M p o (la + lb) PreA Post (ta + tb) (fun c => fB (fA c))
      (fun _ => B0) :=
  detB_seq hA hB (fun _ _ _ => le_rfl)
    (fun c c₁ hpc hP hpc₁ hpA => ⟨hMid c c₁ hpc hP hpc₁ hpA, le_rfl⟩) hPost

/-- Three-way sequential composition with a uniform touched ceiling `B0`. -/
theorem detB_seq3_const {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o la lb lc ta tb tc B0 : Nat} {PreA PreB PreC : RAMCfg r → Prop}
    {PostA PostB PostC Post : RAMCfg r → RAMCfg r → Prop}
    {fA fB fC : RAMCfg r → RAMCfg r}
    (hA : DetBlock (spec := spec) w M p o la PreA PostA ta fA (fun _ => B0))
    (hB : DetBlock (spec := spec) w M p (o + la) lb PreB PostB tb fB (fun _ => B0))
    (hC : DetBlock (spec := spec) w M p (o + (la + lb)) lc PreC PostC tc fC (fun _ => B0))
    (hMidAB : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ → PreB c₁)
    (hMidBC : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → c₂.pc = o + (la + lb) → PostB c₁ c₂ → PreC c₂)
    (hPost : ∀ c c₁ c₂ c₃, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → PostC c₂ c₃ → Post c c₃) :
    DetBlock (spec := spec) w M p o (la + lb + lc) PreA Post (ta + tb + tc)
      (fun c => fC (fB (fA c))) (fun _ => B0) := by
  have hAB : DetBlock (spec := spec) w M p o (la + lb) PreA
      (fun c c₂ => ∃ c₁, PostA c c₁ ∧ PostB c₁ c₂) (ta + tb) (fun c => fB (fA c)) (fun _ => B0) :=
    detB_seq_const hA hB hMidAB (fun _ c₁ _ _ _ hpA hpB => ⟨c₁, hpA, hpB⟩)
  exact detB_seq_const hAB hC
    (fun c c₂ hpc hP hpc₂ ⟨c₁, hpA, hpB⟩ => hMidBC c c₁ c₂ hpc hP hpA hpc₂ hpB)
    (fun c _ c₃ hpc hP ⟨c₁, hpA, hpB⟩ hpC => hPost c c₁ _ c₃ hpc hP hpA hpB hpC)

end Core

end Computational.Proofs.WordRAM.Compile.Auto.DetB
