/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.RamLib.Control  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Prims  -- proof-setup: allow-public-import

/-!
# Deterministic `BlockSpec` combinators and `writeWords` lemmas (`Shift1Det`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Shift1Det

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond wordsFor writeWords)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.RamLib.Control (loop_spec loopModel loopModel_succ)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll straight_spec)

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

abbrev DetB (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat) (Pre : RAMCfg r → Prop)
    (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop) (t : Nat) : Prop :=
  BlockSpec (spec := spec) w M p o len Pre (fun c c' => c' = g c ∧ Q c c') t (fun c => pure (some (g c)))

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem det_of {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Post : RAMCfg r → RAMCfg r → Prop}
    (h : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c)))) :
    DetB (spec := spec) w M p o len Pre g Post t where
  run := h.run
  post c hc c' hc' := by
    have : c' = g c := by simpa using hc'
    subst this; obtain ⟨⟨h1, h2⟩, h3⟩ := h.post c hc _ hc'; exact ⟨⟨h1, rfl, h2⟩, h3⟩

theorem DetB.mono' {o len t t' : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q Q' : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c) (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (ht : t ≤ t') : DetB (spec := spec) w M p o len Pre' g Q' t' :=
  h.mono (fun c hc => ⟨hc.1, hPre c hc.2⟩)
    (fun c c' hc ⟨h1, hEq, h2⟩ => by subst hEq; exact ⟨h1, rfl, hQ c hc.1 hc.2 h2⟩) ht

theorem det_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop} {gA gB : RAMCfg r → RAMCfg r}
    {QA QB : RAMCfg r → RAMCfg r → Prop}
    (hA : DetB (spec := spec) w M p o la PreA gA QA tA)
    (hB : DetB (spec := spec) w M p (o + la) lb PreB gB QB tB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c)) :
    DetB (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) :=
  ((BlockSpec.seq hA hB fun c _ hc hpre _ ⟨hEq, hq⟩ => by subst hEq; exact hmid c hc hpre hq).congr_f
    (f' := fun c => pure (some (gB (gA c)))) (fun _ _ => by simp)).mono
    (fun _ h => h) (by rintro _ _ _ ⟨h1, _, ⟨rfl, hqa⟩, rfl, hqb⟩; exact ⟨h1, rfl, hqa, hqb⟩) le_rfl

theorem det_straight (is : List (RAMInstr r)) (o : Nat) (hb : BlockAt p o is) :
    DetB (spec := spec) w M p o is.length (fun c => SafeAll w is c) (execs is) (fun _ _ => True) is.length :=
  (straight_spec (spec := spec) w M p is o hb).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl

theorem det_vac (o len t : Nat) (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop) :
    DetB (spec := spec) w M p o len (fun _ => False) g Q t where
  run _ hc := hc.2.elim
  post _ hc := hc.2.elim

@[expose] def loopG (o e : Nat) (gB : RAMCfg r → RAMCfg r) : Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopG o e gB k (goto (gB (goto c (o + 1))) o)

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem loopModel_det (o e : Nat) (gB : RAMCfg r → RAMCfg r) :
    ∀ (k : Nat) (c : RAMCfg r),
      loopModel (spec := spec) o e (fun c => pure (some (gB c))) k c = pure (some (loopG o e gB k c))
  | 0, _ => by simp [loopG]
  | k + 1, c => by rw [loopModel_succ, obind_pure_some, loopModel_det o e gB k]; rfl

theorem det_loop {o lb tB : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c') tB)
    (K : Nat) :
    DetB (spec := spec) w M p o (lb + 2) (Inv K) (loopG o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) :=
  det_of ((loop_spec (spec := spec) (w := w) (M := M) (p := p) cnd Inv hbr hj hInv hcnd0 hcndS
    (fun k => (hB k).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl) K).congr_f
    (fun c _ => loopModel_det o _ gB K c))

theorem wordsFor_mul {W : Nat} (hW : 0 < W) (n : Nat) : wordsFor W (W * n) = n := by
  unfold wordsFor; simp only [show ¬(W = 0) by omega, ite_false]
  rw [show W * n + W - 1 = (W - 1) + W * n by cases n with | zero => simp | succ n => rw [Nat.mul_succ]; omega,
    Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]; simp

theorem writeWords_in (mem : Nat → Nat) (a : Nat) (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    writeWords mem a ws (a + i) = ws[i] := by simp [writeWords, hi, List.getD_eq_getElem?_getD]

theorem writeWords_out (mem : Nat → Nat) (a : Nat) (ws : List Nat) (x : Nat)
    (hx : x < a ∨ a + ws.length ≤ x) : writeWords mem a ws x = mem x := by
  unfold writeWords; simp [show ¬(a ≤ x ∧ x < a + ws.length) by omega]

theorem writeWords_snoc (m : Nat → Nat) (a : Nat) (L : List Nat) (v : Nat) :
    Function.update (writeWords m a L) (a + L.length) v = writeWords m a (L ++ [v]) := by
  funext i; by_cases h1 : i = a + L.length
  · subst h1; simp [writeWords]
  · rw [Function.update_of_ne h1]; unfold writeWords
    by_cases h2 : a ≤ i ∧ i < a + L.length
    · simp only [h2, and_self, ite_true, List.length_append, List.length_singleton,
        show i < a + (L.length + 1) by omega, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · simp only [h2, ite_false, List.length_append, List.length_singleton]
      rw [ite_eq_right_iff.2 (fun h => absurd ⟨h.1, by omega⟩ h2)]

theorem writeWords_nil (m : Nat → Nat) (a : Nat) : writeWords m a [] = m := by funext i; simp [writeWords]

end Computational.Proofs.WordRAM.Compile.Shift1Det
