/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Compose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Control  -- proof-setup: allow-public-import

/-!
# Templates.Loop: deterministic counted loops with a straight-line body

Untrusted. `loopCode cnd o B` is the `RamLib.Control.loop_spec` layout
```
o              : branch (eq rD rZ) (o + |B| + 2)
o+1 .. o+|B|   : B
o+1+|B|        : jump o
```
with a straight-line body `B`. `loop_det` gives it a deterministic `BlockSpec` with model
`loopFn`, driven by an invariant `I c₀ k` (indexed by the entry configuration `c₀` and the number
`k` of remaining iterations, and depending on the data only) whose register `rD` counts `k` down
to `0` against a zero register `rZ`. The iteration count `K c₀` may depend on the entry and is
bounded by `Kmax`; time `Kmax * (|B| + 2) + 1`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Loop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time goto_data goto_queries
  condHolds)
open Computational.Proofs.WordRAM.RamLib.Control (loopModel loopModel_zero loopModel_succ
  loop_spec)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll straight_spec execs_queries)

variable {r : Nat}

/-- The loop layout: `branch (eq rD rZ)` past the loop, body `B`, `jump o`. -/
@[expose] def loopCode (rD rZ : Fin r) (o : Nat) (B : List (RAMInstr r)) : List (RAMInstr r) :=
  [.branch (.eq rD rZ) (o + B.length + 2)] ++ B ++ [.jump o]

theorem loopCode_length (rD rZ : Fin r) (o : Nat) (B : List (RAMInstr r)) :
    (loopCode rD rZ o B).length = B.length + 2 := by
  simp [loopCode]

/-- Deterministic model of `k` iterations entered at the head `o`. -/
@[expose] def loopFn (o e : Nat) (B : List (RAMInstr r)) : Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopFn o e B k (goto (execs B (goto c (o + 1))) o)

@[simp] theorem loopFn_zero (o e : Nat) (B : List (RAMInstr r)) (c : RAMCfg r) :
    loopFn o e B 0 c = goto c e := rfl

@[simp] theorem loopFn_succ (o e : Nat) (B : List (RAMInstr r)) (k : Nat) (c : RAMCfg r) :
    loopFn o e B (k + 1) c = loopFn o e B k (goto (execs B (goto c (o + 1))) o) := rfl

theorem loopFn_queries (o e : Nat) (B : List (RAMInstr r)) :
    ∀ k (c : RAMCfg r), (loopFn o e B k c).queries = c.queries
  | 0, c => rfl
  | k + 1, c => by
      rw [loopFn_succ, loopFn_queries o e B k]; simp [goto_queries, execs_queries]

section LoopSec

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem loopModel_det (o e : Nat) (B : List (RAMInstr r)) :
    ∀ k (c : RAMCfg r), loopModel (spec := spec) o e (fun c => pure (some (execs B c))) k c =
      pure (some (loopFn o e B k c))
  | 0, c => rfl
  | k + 1, c => by
      rw [loopModel_succ, obind_pure_some, loopModel_det o e B k, loopFn_succ]

theorem loopCode_at {p : RAMProgram r} {rD rZ : Fin r} {o : Nat} {B : List (RAMInstr r)}
    (hp : BlockAt p o (loopCode rD rZ o B)) :
    p[o]? = some (.branch (.eq rD rZ) (o + B.length + 2)) ∧ BlockAt p (o + 1) B ∧
      p[o + 1 + B.length]? = some (.jump o) := by
  have h1 := BlockAt.left hp
  refine ⟨?_, ?_, ?_⟩
  · have := BlockAt.left h1
    simpa using this 0 (by simp)
  · have := BlockAt.right h1
    simpa using this
  · have := BlockAt.right hp
    have h := this 0 (by simp)
    simp only [List.length_append, List.length_singleton, Nat.add_zero] at h
    rw [show o + 1 + B.length = o + (1 + B.length) by omega]
    simpa using h

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- **Deterministic counted loop.** -/
theorem loop_det {o : Nat} (rD rZ : Fin r) (B : List (RAMInstr r)) (Kmax : Nat)
    (K : RAMCfg r → Nat) (Pre : RAMCfg r → Prop) (I : RAMCfg r → Nat → RAMData r → Prop)
    (hp : BlockAt p o (loopCode rD rZ o B))
    (hK : ∀ c, Pre c → K c ≤ Kmax)
    (hent : ∀ c, Pre c → I c (K c) c.data)
    (hcnt : ∀ c k d, I c k d → d.regs rD = k ∧ d.regs rZ = 0)
    (hstep : ∀ c₀ k c, I c₀ (k + 1) c.data → SafeAll w B c ∧ I c₀ k (execs B c).data) :
    BlockSpec (spec := spec) w M p o (B.length + 2) Pre
      (fun c c' => c' = loopFn o (o + B.length + 2) B (K c) c ∧ I c 0 c'.data)
      (Kmax * (B.length + 2) + 1)
      (fun c => pure (some (loopFn o (o + B.length + 2) B (K c) c))) := by
  obtain ⟨hbr, hB, hj⟩ := loopCode_at hp
  refine ⟨fun c₀ hc₀ T hT => ?_, fun c₀ hc₀ c' hc' => ?_⟩ <;>
  · have hS := straight_spec (spec := spec) w M p B (o + 1) hB
    have hL := loop_spec (spec := spec) (w := w) (M := M) (p := p) (o := o) (lb := B.length)
      (tB := B.length) (.eq rD rZ) (fun k c => I c₀ k c.data)
      (fB := fun c => pure (some (execs B c))) hbr hj
      (fun k c pc' h => by simpa using h)
      (fun c _ h => by
        obtain ⟨h1, h2⟩ := hcnt c₀ 0 c.data h
        simp [condHolds, h1, h2])
      (fun k c _ h => by
        obtain ⟨h1, h2⟩ := hcnt c₀ (k + 1) c.data h
        simp [condHolds, h1, h2])
      (fun k => hS.mono (fun c h => ⟨h.1, (hstep c₀ k c h.2).1⟩)
        (fun c c' h h' => ⟨h'.1, by rw [h'.2]; exact (hstep c₀ k c h.2).2⟩) le_rfl) (K c₀)
    have hL' := hL.congr_f (fun c _ => loopModel_det (spec := spec) o (o + B.length + 2) B
      (K c₀) c)
    first
    | exact hL'.run c₀ ⟨hc₀.1, hent c₀ hc₀.2⟩ T (by
        have := Nat.mul_le_mul_right (B.length + 2) (hK c₀ hc₀.2); omega)
    | obtain ⟨⟨h1, h2⟩, h3⟩ := hL'.post c₀ ⟨hc₀.1, hent c₀ hc₀.2⟩ c' hc'
      have hc'' : c' = loopFn o (o + B.length + 2) B (K c₀) c₀ := by simpa using hc'
      refine ⟨⟨by rw [h1], hc'', h2⟩, ?_⟩
      have := Nat.mul_le_mul_right (B.length + 2) (hK c₀ hc₀.2); omega

end LoopSec

/-! ## Children then a deterministic finisher block -/

section BlockFin

open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FinPost seq_det pre_of_mid repr_keep
  disc_repr FramePre.mono_head)

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {p : RAMProgram numRegs}

/-- **Binary template with a block finisher.** As `Compose.ExprOK.binary`, but the finisher is any
deterministic block `gF` of length `lf` and time `tf`, given as a `BlockSpec` from the finisher's
entry facts to `FinPost` (with allocation bound `tf`). -/
theorem binaryBlock {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (b : Expr O Γ tb) (offs : Slots) (dst room : Nat) (o la lb lf tf : Nat) (tA tB : Env Γ → Nat)
    (gF : RAMCfg numRegs → RAMCfg numRegs) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (hF : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)],
      BlockSpec (spec := spec) w M p (o + la + lb) lf
        (fun c => FramePre w enc ρ offs hb dst room tf c ∧ exprFitsW w enc e ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 2))))
        (fun c c' => c' = gF c ∧ c'.queries = c.queries ∧ FinPost w enc t hb dst tf (e.eval ρ) c c')
        tf (fun c => pure (some (gF c)))) :
    ExprOK w M enc p o (la + lb + lf) e offs dst room (fun ρ => tA ρ + tB ρ + tf) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec)
  obtain ⟨gB, hB⟩ := hB ρ hb (spec := spec)
  have hA' := hA.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tf) c ∧
      exprFitsW w enc e ρ))
    (fun c h => ⟨h.1, Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ h.2.2).1⟩) (fun _ _ _ h => h) le_rfl
  have keyA : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tf) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      Mid dst room (tA ρ) c (gA c) ∧
      FramePre w enc ρ offs hb (dst + 2) (room - 2) (tB ρ + tf) (gA c) := by
    intro c hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head (pre_of_mid (dst' := dst + 2) (room' := room - 2) hP hm
      (by omega) (by omega) (by omega)) (by omega)⟩
  have key : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tf) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      FrameDiscipline w enc tb hb (dst + 2) (room - 2) (tB ρ) (gA c) (b.eval ρ) (gB (gA c)) →
      Mid dst room (tA ρ + tB ρ) c (gB (gA c)) ∧
      FramePre w enc ρ offs hb dst room tf (gB (gA c)) ∧
      Repr w enc hb ((gB (gA c)).data.regs regHp) (gB (gA c)).data.mem ta (a.eval ρ)
        ((gB (gA c)).data.mem ((gB (gA c)).data.regs regFp + (dst + 1))) ∧
      Repr w enc hb ((gB (gA c)).data.regs regHp) (gB (gA c)).data.mem tb (b.eval ρ)
        ((gB (gA c)).data.mem ((gB (gA c)).data.regs regFp + (dst + 2))) := by
    intro c hP hdA hdB
    obtain ⟨hmA, hP1⟩ := keyA c hP hdA
    have hmB := Mid.ofDisc hdB
    have hm := hmA.trans (hmB.widen (dst := dst) (room := room) (by omega) (by omega))
    obtain ⟨-, -, -, hw1, hbh1, -, -⟩ := hP1
    exact ⟨hm, Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      repr_keep (by omega) hw1 hbh1 hmB (disc_repr hdA), disc_repr hdB⟩
  have hAB := seq_det hA' hB (fun c _ hP hq => ⟨Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head (keyA c hP.1 hq.2).2 (by omega),
    (hfits ρ hP.2).2⟩)
  have hF' := hF ρ hb (spec := spec)
  rw [Nat.add_assoc] at hF'
  have hAll := seq_det hAB hF'
    (fun c _ hP hq => by
      obtain ⟨⟨_, hdA⟩, ⟨_, hdB⟩⟩ := hq
      obtain ⟨-, k2, k3, k4⟩ := key c hP.1 hdA hdB
      exact ⟨k2, hP.2, k3, k4⟩)
  refine ⟨fun c => gF (gB (gA c)), hAll.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' ⟨-, hP, hE⟩ ⟨hpc, rfl, ⟨⟨hqA, hdA⟩, ⟨hqB, hdB⟩⟩, hqF, hfin⟩
  obtain ⟨k1, -, -, -⟩ := key c hP hdA hdB
  exact ⟨hpc, rfl, by rw [hqF, hqB, hqA], hfin.discipline k1 (by omega) (by beta_reduce; omega)⟩

/-- **Ternary template with a block finisher.** Children into `dst + 1`, `dst + 2`, `dst + 3`, then
a deterministic finisher block `gF` (as in `binaryBlock`). -/
theorem ternaryBlock {Γ : List (Ty S)} {t ta tb tc : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (b : Expr O Γ tb) (d : Expr O Γ tc) (offs : Slots) (dst room : Nat) (o la lb lc lf tf : Nat)
    (tA tB tC : Env Γ → Nat) (gF : RAMCfg numRegs → RAMCfg numRegs) (hroom : 4 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hC : ExprOK w M enc p (o + la + lb) lc d offs (dst + 3) (room - 3) tC)
    (hfits : ∀ ρ, exprFitsW w enc e ρ →
      exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ ∧ exprFitsW w enc d ρ)
    (hF : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)],
      BlockSpec (spec := spec) w M p (o + la + lb + lc) lf
        (fun c => FramePre w enc ρ offs hb dst room tf c ∧ exprFitsW w enc e ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 2))) ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem tc (d.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 3))))
        (fun c c' => c' = gF c ∧ c'.queries = c.queries ∧ FinPost w enc t hb dst tf (e.eval ρ) c c')
        tf (fun c => pure (some (gF c)))) :
    ExprOK w M enc p o (la + lb + lc + lf) e offs dst room
      (fun ρ => tA ρ + tB ρ + tC ρ + tf) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec)
  obtain ⟨gB, hB⟩ := hB ρ hb (spec := spec)
  obtain ⟨gC, hC⟩ := hC ρ hb (spec := spec)
  rw [Nat.add_assoc o la lb] at hC
  have hA' := hA.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tC ρ + tf) c ∧
      exprFitsW w enc e ρ))
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ h.2.2).1⟩) (fun _ _ _ h => h) le_rfl
  have keyA : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tC ρ + tf) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      Mid dst room (tA ρ) c (gA c) ∧
      FramePre w enc ρ offs hb (dst + 2) (room - 2) (tB ρ + tC ρ + tf) (gA c) := by
    intro c hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, FramePre.mono_head (pre_of_mid (dst' := dst + 2) (room' := room - 2) hP hm
      (by omega) (by omega) (by omega)) (by omega)⟩
  have keyB : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tC ρ + tf) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      FrameDiscipline w enc tb hb (dst + 2) (room - 2) (tB ρ) (gA c) (b.eval ρ) (gB (gA c)) →
      Mid dst room (tA ρ + tB ρ) c (gB (gA c)) ∧
      FramePre w enc ρ offs hb (dst + 3) (room - 3) (tC ρ + tf) (gB (gA c)) := by
    intro c hP hdA hdB
    obtain ⟨hmA, -⟩ := keyA c hP hdA
    have hm := hmA.trans ((Mid.ofDisc hdB).widen (dst := dst) (room := room) (by omega) (by omega))
    exact ⟨hm, FramePre.mono_head (pre_of_mid (dst' := dst + 3) (room' := room - 3) hP hm
      (by omega) (by omega) (by omega)) (by omega)⟩
  have key : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + tC ρ + tf) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      FrameDiscipline w enc tb hb (dst + 2) (room - 2) (tB ρ) (gA c) (b.eval ρ) (gB (gA c)) →
      FrameDiscipline w enc tc hb (dst + 3) (room - 3) (tC ρ) (gB (gA c)) (d.eval ρ)
        (gC (gB (gA c))) →
      Mid dst room (tA ρ + tB ρ + tC ρ) c (gC (gB (gA c))) ∧
      FramePre w enc ρ offs hb dst room tf (gC (gB (gA c))) ∧
      Repr w enc hb ((gC (gB (gA c))).data.regs regHp) (gC (gB (gA c))).data.mem ta (a.eval ρ)
        ((gC (gB (gA c))).data.mem ((gC (gB (gA c))).data.regs regFp + (dst + 1))) ∧
      Repr w enc hb ((gC (gB (gA c))).data.regs regHp) (gC (gB (gA c))).data.mem tb (b.eval ρ)
        ((gC (gB (gA c))).data.mem ((gC (gB (gA c))).data.regs regFp + (dst + 2))) ∧
      Repr w enc hb ((gC (gB (gA c))).data.regs regHp) (gC (gB (gA c))).data.mem tc (d.eval ρ)
        ((gC (gB (gA c))).data.mem ((gC (gB (gA c))).data.regs regFp + (dst + 3))) := by
    intro c hP hdA hdB hdC
    obtain ⟨hmA, hP1⟩ := keyA c hP hdA
    obtain ⟨hmAB, hP2⟩ := keyB c hP hdA hdB
    have hmB := Mid.ofDisc hdB
    have hmC := Mid.ofDisc hdC
    have hm := hmAB.trans (hmC.widen (dst := dst) (room := room) (by omega) (by omega))
    obtain ⟨-, -, -, hw1, hbh1, -, -⟩ := hP1
    obtain ⟨-, -, -, hw2, hbh2, -, -⟩ := hP2
    have hmBC : Mid (dst + 2) (room - 2) (tB ρ + tC ρ) (gA c) (gC (gB (gA c))) :=
      hmB.trans (hmC.widen (dst := dst + 2) (room := room - 2) (by omega) (by omega))
    exact ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      repr_keep (by omega) hw1 hbh1 hmBC (disc_repr hdA),
      repr_keep (by omega) hw2 hbh2 hmC (disc_repr hdB), disc_repr hdC⟩
  have hAB := seq_det hA' hB (fun c _ hP hq => ⟨FramePre.mono_head (keyA c hP.1 hq.2).2
    (by omega), (hfits ρ hP.2).2.1⟩)
  have hABC := seq_det hAB hC (fun c _ hP hq => by
    obtain ⟨⟨_, hdA⟩, ⟨_, hdB⟩⟩ := hq
    exact ⟨FramePre.mono_head (keyB c hP.1 hdA hdB).2 (by omega), (hfits ρ hP.2).2.2⟩)
  have hF' := hF ρ hb (spec := spec)
  rw [Nat.add_assoc o la lb, Nat.add_assoc o (la + lb) lc] at hF'
  have hAll := seq_det hABC hF'
    (fun c _ hP hq => by
      obtain ⟨⟨⟨_, hdA⟩, ⟨_, hdB⟩⟩, ⟨_, hdC⟩⟩ := hq
      obtain ⟨-, k2, k3, k4, k5⟩ := key c hP.1 hdA hdB hdC
      exact ⟨k2, hP.2, k3, k4, k5⟩)
  refine ⟨fun c => gF (gC (gB (gA c))), hAll.mono (fun _ h => h) ?_ (by beta_reduce; omega)⟩
  rintro c c' ⟨-, hP, hE⟩ ⟨hpc, rfl, ⟨⟨⟨hqA, hdA⟩, ⟨hqB, hdB⟩⟩, ⟨hqC, hdC⟩⟩, hqF, hfin⟩
  obtain ⟨k1, -, -, -, -⟩ := key c hP hdA hdB hdC
  exact ⟨by rw [hpc], rfl, by rw [hqF, hqC, hqB, hqA],
    hfin.discipline k1 (by omega) (by beta_reduce; omega)⟩

end BlockFin

end Computational.Proofs.WordRAM.Compile.Templates.Loop
