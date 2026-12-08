/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Compile.Templates.Lists
public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import

/-! # Templates.ListLoops: do-while combinators and shared list-loop helpers -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListLoops

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Run (obind_pure_some)
open RamLib.Spec (CodeSpec BlockSpec BlockAt)
open RamLib.Instr (goto goto_pc condHolds spec_branch)
open Interface (numRegs regHp regFp Slots FrameDiscipline exprFitsW)
open Spec (FramePre ExprOK)
open Prims (AgreeOn SafeAll execs)
open Compose (Mid seq_det straight_det)
open ExprCompile (Gen GenOK)
open Touched.Basic (TouchedBelow blockTouched_of_det touchedBelow_of_det ExprTouched ExprOKT GenOKT)

section DoWhile

variable {r : Nat} {α : Type}
local notation "Cfg" => RAMCfg r

@[expose] def dwFn (o e : Nat) (G : α → Cfg → Cfg) : α → List α → Cfg → Cfg
  | y, [], c => goto (G y c) e
  | y, z :: zs, c => dwFn o e G z zs (goto (G y c) o)

@[expose] def dwTime (tB : α → Nat) : α → List α → Nat
  | y, [] => tB y + 1
  | y, z :: zs => tB y + 1 + dwTime tB z zs

theorem dwTime_eq (tB : α → Nat) : ∀ (ys : List α) (y : α), dwTime tB y ys = ((y :: ys).map tB).sum + (ys.length + 1)
  | [], _ => by simp [dwTime]
  | z :: zs, y => by rw [dwTime, dwTime_eq tB zs z]; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram r}
local macro "BS" : term => `(BlockSpec (spec := spec) w M p)

theorem blockSpec_pointwise {o len t : Nat} {Pre : Cfg → Prop} {Post : Cfg → Cfg → Prop} {f : Cfg → OracleComp (unifSpec + spec) (Option Cfg)}
    (h : ∀ c₀, c₀.pc = o → Pre c₀ → BS o len (· = c₀) Post t f) : BS o len Pre Post t f where
  run c hc T hT := (h c hc.1 hc.2).run c ⟨hc.1, rfl⟩ T hT
  post c hc c' hc' := (h c hc.1 hc.2).post c ⟨hc.1, rfl⟩ c' hc'

theorem dw_det {o lb : Nat} (cnd : RAMCond r) (G : α → Cfg → Cfg) (tB : α → Nat) (Inv J : α → List α → Cfg → Prop) (Fin : Cfg → Prop)
    (hbr : p[o + lb]? = some (.branch cnd o)) (hlb : 0 < lb)
    (hB : ∀ y ys, BS o lb (Inv y ys) (fun c c' => c' = G y c ∧ J y ys c') (tB y) (fun c => pure (some (G y c))))
    (hJ0 : ∀ y c, J y [] c → condHolds c cnd = false ∧ Fin (goto c (o + (lb + 1))))
    (hJS : ∀ y z zs c, J y (z :: zs) c → condHolds c cnd = true ∧ Inv z zs (goto c o)) :
    ∀ ys y, BS o (lb + 1) (Inv y ys) (fun c c' => c' = dwFn o (o + (lb + 1)) G y ys c ∧ Fin c') (dwTime tB y ys)
      (fun c => pure (some (dwFn o (o + (lb + 1)) G y ys c))) := by
  have he : o + lb + 1 = o + (lb + 1) := by omega
  have hbrS := spec_branch (spec := spec) (w := w) (M := M) (o := o + lb) cnd o hbr (by omega)
  intro ys; induction ys with
  | nil =>
    intro y
    have h2 : BS (o + lb) 1 (J y []) (fun c c' => c' = goto c (o + (lb + 1)) ∧ Fin c') 1 (fun c => pure (some (goto c (o + (lb + 1))))) :=
      (hbrS.mono (Pre' := fun c => c.pc = o + lb ∧ J y [] c) (fun _ h => h.1)
        (by rintro c _ ⟨-, hJ⟩ rfl; obtain ⟨h0, hF⟩ := hJ0 y c hJ; simp only [h0, Bool.false_eq_true, ite_false, goto_pc, he]; exact ⟨trivial, trivial, hF⟩) le_rfl).congr_f
        (fun c ⟨_, hJ⟩ => by simp only [(hJ0 y c hJ).1, Bool.false_eq_true, ite_false, he])
    exact ((BlockSpec.seq (hB y []) h2 (fun _ _ _ _ _ h => h.2)).congr_f (fun _ _ => by simp only [obind_pure_some, dwFn])).mono
      (fun _ h => h) (by rintro _ _ _ ⟨hpc, _, ⟨rfl, -⟩, rfl, hF⟩; exact ⟨hpc, rfl, hF⟩) (by simp [dwTime])
  | cons z zs ih =>
    intro y
    have hBr : CodeSpec (spec := spec) w M p (o + lb) (o + lb + 1) (fun c => c.pc = o + lb ∧ J y (z :: zs) c)
        (fun c c' => c'.pc = o ∧ c' = goto c o ∧ Inv z zs c') 1 (fun c => pure (some (goto c o))) :=
      (hbrS.mono (Pre' := fun c => c.pc = o + lb ∧ J y (z :: zs) c) (fun _ h => h.1)
        (by rintro c _ ⟨-, hJ⟩ rfl; obtain ⟨h1, hI⟩ := hJS y z zs c hJ; simp only [h1, ite_true, goto_pc]; exact ⟨trivial, trivial, hI⟩) le_rfl).congr_f
        (fun c ⟨_, hJ⟩ => by simp only [(hJS y z zs c hJ).1, ite_true])
    have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 1)) ⟨by omega, by omega⟩ hBr (ih z) (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    exact ((CodeSpec.seq' (lo := o) (hi := o + (lb + 1)) ⟨le_rfl, by omega⟩ (hB y (z :: zs)) hC (fun _ _ _ h => ⟨h.1, h.2.2⟩)).congr_f
      (fun _ _ => by simp only [obind_pure_some, dwFn])).mono (fun _ h => h)
      (by rintro _ _ _ ⟨_, ⟨-, rfl, -⟩, _, ⟨-, rfl, -⟩, hpc, rfl, hF⟩; exact ⟨hpc, rfl, hF⟩) (by simp only [dwTime]; omega)

end DoWhile

section DetExCombinators

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : Prog}

abbrev DetEx (w : Nat) (M : RAMMacros) (p : Prog) (o len : Nat) (P : Cfg → Prop) (Q : Cfg → Cfg → Prop) (t : Nat) : Prop :=
  ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p o len P (fun c c' => c' = g c ∧ Q c c') t (fun c => pure (some (g c)))

local macro "DE" : term => `(DetEx (spec := spec) w M p)

theorem DetEx.mono {o len len' t t' : Nat} {P P' : Cfg → Prop} {Q Q' : Cfg → Cfg → Prop} (h : DE o len P Q t) (hlen : len = len')
    (hP : ∀ c, c.pc = o → P' c → P c) (hQ : ∀ c c', c.pc = o → P' c → Q c c' → Q' c c') (ht : t ≤ t') : DE o len' P' Q' t' := by
  subst hlen; obtain ⟨g, hg⟩ := h
  exact ⟨g, hg.mono (fun c ⟨hpc, hp⟩ => ⟨hpc, hP c hpc hp⟩) (fun c c' ⟨hpc, hp⟩ ⟨hpc', heq, hq⟩ => ⟨hpc', heq, hQ c c' hpc hp hq⟩) ht⟩

theorem DetEx.of_pointwise {o len t : Nat} {P : Cfg → Prop} {Q : Cfg → Cfg → Prop}
    (h : ∀ c₀, c₀.pc = o → P c₀ → DE o len (· = c₀) Q t) : DE o len P Q t := by
  classical
  let G (c : Cfg) : Cfg := if hc : c.pc = o ∧ P c then (h c hc.1 hc.2).choose c else c
  refine ⟨G, blockSpec_pointwise fun c₀ hpc₀ hP₀ => ?_⟩
  have hG : G c₀ = (h c₀ hpc₀ hP₀).choose c₀ := by simp only [G, dite_eq_left (And.intro hpc₀ hP₀)]
  exact ((h c₀ hpc₀ hP₀).choose_spec.congr_f (fun c ⟨_, hc⟩ => by subst hc; rw [hG])).mono (fun _ x => x)
    (fun c c' ⟨_, hc⟩ ⟨hpc', heq, hq⟩ => by subst hc; exact ⟨hpc', heq.trans hG.symm, hq⟩) le_rfl

theorem DetEx.seq {o l1 l2 l t1 t2 t : Nat} {P Q2 : Cfg → Prop} {Q1 R S : Cfg → Cfg → Prop}
    (h1 : DE o l1 P Q1 t1) (h2 : DE (o + l1) l2 Q2 R t2) (hl : l1 + l2 = l)
    (h12 : ∀ c c₁, c.pc = o → P c → Q1 c c₁ → Q2 c₁) (hS : ∀ c c₁ c₂, c.pc = o → P c → Q1 c c₁ → R c₁ c₂ → S c c₂) (ht : t1 + t2 ≤ t) :
    DE o l P S t := by
  subst hl; obtain ⟨g1, hg1⟩ := h1; obtain ⟨g2, hg2⟩ := h2
  exact ⟨fun c => g2 (g1 c), (seq_det hg1 hg2 (fun c hpc hP hq1 => h12 c (g1 c) hpc hP hq1)).mono
    (fun _ x => x) (fun c c₂ ⟨hpc, hP⟩ ⟨hpc', heq, hq1, hr⟩ => ⟨hpc', heq, hS c (g1 c) c₂ hpc hP hq1 (heq ▸ hr)⟩) ht⟩

theorem DetEx.straight {o l : Nat} (is : List Instr) (hblk : BlockAt p o is) (hl : is.length = l) {P : Cfg → Prop} {Q : Cfg → Cfg → Prop}
    (hsafe : ∀ c, c.pc = o → P c → SafeAll w is c) (hQ : ∀ c, c.pc = o → P c → Q c (execs is c)) : DE o l P Q l := by
  subst hl; exact ⟨execs is, (straight_det is hblk).mono (fun c ⟨hpc, hp⟩ => ⟨hpc, hsafe c hpc hp⟩) (fun c _ ⟨hpc, hp⟩ ⟨hpc', heq, _⟩ => ⟨hpc', heq, heq ▸ hQ c hpc hp⟩) le_rfl⟩

theorem DetEx.seq_pw {o l1 l2 l t1 t2 tm : Nat} {c0 : Cfg} {Q1 Q2 : Cfg → Cfg → Prop}
    (h1 : DE o l1 (· = c0) Q1 t1)
    (h2 : ∀ c1, c1.pc = o + l1 → Q1 c0 c1 → DE (o + l1) l2 (· = c1) (fun _ c' => Q2 c0 c') t2)
    (hl : l1 + l2 = l) (ht : t1 + t2 ≤ tm) : DE o l (· = c0) Q2 tm :=
  h1.seq (DetEx.of_pointwise fun c1 hpc hq => h2 c1 hpc hq) hl (fun _ _ _ hc hq => hc ▸ hq) (fun _ _ _ _ hc _ hq2 => hc ▸ hq2) ht

theorem DetEx.str_pt {o l : Nat} {c0 : Cfg} (is : List Instr) (hb : BlockAt p o is)
    (hl : is.length = l) (hs : SafeAll w is c0) : DE o l (· = c0) (fun _ c' => c' = execs is c0) l :=
  DetEx.straight is hb hl (fun _ _ hc => hc ▸ hs) (fun _ _ hc => hc ▸ rfl)

theorem DetEx.brT_pt {o len tgt : Nat} {c0 : Cfg} (cnd : RAMCond numRegs)
    (hbr : p[o]? = some (.branch cnd tgt)) (hlen : 1 ≤ len) (htgt : tgt = o + len)
    (hc : condHolds c0 cnd = true) : DE o len (· = c0) (fun _ c' => c' = goto c0 (o + len)) 1 :=
  ⟨fun c => goto c (o + len),
    (((spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := o) cnd (o + len) (htgt ▸ hbr) (by omega)).mono
      (fun _ h => h.1) (fun _ _ h h' => by subst h'; simp [h.2, hc]) le_rfl).congr_f (fun _ h => by simp [h.2, hc])).widen
      (lo := o) (hi := o + len) ⟨le_rfl, by omega⟩ (fun _ _ _ h => by subst h; rintro ⟨-, h2⟩; simp only [goto_pc] at h2; omega) |>.mono
      (fun _ h => h) (fun _ _ ⟨_, hc0⟩ h' => ⟨by subst h'; simp only [goto_pc], h', by subst hc0; exact h'⟩) le_rfl⟩

theorem DetEx.brF_pt {o tgt : Nat} {c0 : Cfg} (cnd : RAMCond numRegs)
    (hbr : p[o]? = some (.branch cnd tgt)) (hne : tgt ≠ o) (hc : condHolds c0 cnd = false) :
    DE o 1 (· = c0) (fun _ c' => c' = goto c0 (o + 1)) 1 :=
  ⟨fun c => goto c (o + 1),
    ((spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := o) cnd tgt hbr hne).mono
      (fun _ h => h.1) (fun _ _ ⟨_, hc0⟩ h' => by subst h' hc0; simp [hc]) le_rfl).congr_f (fun _ ⟨_, hc0⟩ => by subst hc0; simp [hc]) |>.mono
      (fun _ h => h) (fun _ _ ⟨_, hc0⟩ h' => ⟨by subst h'; simp only [goto_pc], h', by subst hc0; exact h'⟩) le_rfl⟩

theorem DetEx.dw_nat {o lb n : Nat} (cnd : RAMCond numRegs) (tB : Nat → Nat) (Inv J : Nat → Cfg → Prop) (Fin : Cfg → Prop)
    (hbr : p[o + lb]? = some (.branch cnd o)) (hlb : 0 < lb) (hn : 0 < n) (hB : ∀ k, k < n → DE o lb (Inv k) (fun _ c' => J k c') (tB k))
    (hJ0 : ∀ c, J (n - 1) c → condHolds c cnd = false ∧ Fin (goto c (o + (lb + 1))))
    (hJS : ∀ k, k + 1 < n → ∀ c, J k c → condHolds c cnd = true ∧ Inv (k + 1) (goto c o)) :
    DE o (lb + 1) (Inv 0) (fun _ c' => Fin c') (((List.range n).map tB).sum + n) := by
  classical
  let G (k : Nat) : Cfg → Cfg := if hk : k < n then (hB k hk).choose else id
  have hD := dw_det (spec := spec) (w := w) (M := M) (p := p) (o := o) (lb := lb) cnd G tB
    (fun k ks c => k + ks.length + 1 = n ∧ ks = List.range' (k + 1) (n - 1 - k) ∧ Inv k c)
    (fun k ks c => k + ks.length + 1 = n ∧ ks = List.range' (k + 1) (n - 1 - k) ∧ J k c) Fin hbr hlb
    (fun k ks => by
      by_cases hk : k < n
      · exact ((dite_eq_left hk : G k = (hB k hk).choose) ▸ (hB k hk).choose_spec).mono
          (fun _ ⟨hpc, _, _, hI⟩ => ⟨hpc, hI⟩) (fun _ _ ⟨_, h1, h2, _⟩ ⟨hpc', heq, hJ⟩ => ⟨hpc', heq, h1, h2, hJ⟩) le_rfl
      · exact ⟨fun _ ⟨_, h1, _⟩ _ _ => absurd (by omega) hk, fun _ ⟨_, h1, _⟩ _ _ => absurd (by omega) hk⟩)
    (fun y c ⟨h1, _, hJ⟩ => hJ0 c (by rwa [show n - 1 = y by simp at h1; omega]))
    (fun y z zs c ⟨h1, h2, hJ⟩ => by
      simp only [List.length_cons] at h1; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 - y ≠ 0)
      rw [hm, List.range'_succ] at h2; obtain ⟨rfl, rfl⟩ := List.cons.inj h2
      obtain ⟨hc, hI⟩ := hJS y (by omega) c hJ; exact ⟨hc, by simp; omega, by congr 1; omega, hI⟩) (List.range' 1 (n - 1)) 0
  have htm : dwTime tB 0 (List.range' 1 (n - 1)) = ((List.range n).map tB).sum + n := by
    rw [dwTime_eq, List.length_range', show 0 :: List.range' 1 (n - 1) = List.range n by rw [List.range_eq_range', show n = (n - 1) + 1 by omega, List.range'_succ]; rfl]; omega
  exact ⟨_, hD.mono (fun _ ⟨hpc, hI⟩ => ⟨hpc, by simp; omega, rfl, hI⟩) (fun _ _ _ h => h) htm.le⟩

end DetExCombinators

section SharedHelpers

variable {α : Type}

theorem sum_map_add_const (f : α → Nat) (k : Nat) : ∀ l : List α, (l.map (fun x => f x + k)).sum = (l.map f).sum + k * l.length
  | [] => by simp
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_add_const f k xs, Nat.mul_succ]; omega

theorem sum_map_le_linear {f g : α → Nat} {c : Nat} : ∀ (xs : List α), (∀ x ∈ xs, f x ≤ c + g x) → (xs.map f).sum ≤ c * xs.length + (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by have := h x (by simp); have := sum_map_le_linear xs (fun y hy => h y (by simp [hy])); simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

theorem sum_map_le_of_le {f g : α → Nat} : ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by have := h x (by simp); have := sum_map_le_of_le xs (fun y hy => h y (by simp [hy])); simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_take_le (f : α → Nat) : ∀ (l : List α) (k : Nat), ((l.take k).map f).sum ≤ (l.map f).sum
  | [], _ | _ :: _, 0 => by simp
  | _ :: xs, k + 1 => by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := sum_map_take_le f xs k; omega

theorem sum_range_getElem?_map (f : α → Nat) (xs : List α) : ((List.range xs.length).map (fun k => Option.elim xs[k]? 0 f)).sum = (xs.map f).sum := by
  congr 1; exact List.ext_getElem (by simp) fun i h1 _ => by simp only [List.getElem_map, List.getElem_range]; rw [List.getElem?_eq_getElem (by simpa using h1)]; rfl

theorem gen_cost_aux {B c0 K fc n : Nat} (hBc : c0 ≤ B) (hn : n ≤ K) : (B * fc + c0) * n ≤ B * (K * (fc + 1)) :=
  calc (B * fc + c0) * n ≤ (B * (fc + 1)) * K := Nat.mul_le_mul (by rw [Nat.mul_add, Nat.mul_one]; omega) hn
    _ = B * (K * (fc + 1)) := by rw [Nat.mul_comm _ K, Nat.mul_left_comm]

theorem agree_of_mid {dst room s hb : Nat} {c₀ c : RAMCfg numRegs} (h : Mid dst room s c₀ c) (hw : c₀.data.regs regFp + dst + room ≤ hb) :
    AgreeOn hb (c₀.data.regs regHp) c₀.data.mem c.data.mem := fun a _ h2 => h.2.2.2 a h2 (Or.inr (by omega))

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}
local notation "FP" => FramePre w enc
local notation "FD" => FrameDiscipline w enc
local notation "EO" => ExprOK w M enc p
local notation "ET" => ExprTouched w M enc p

theorem DetEx.expr_pt {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Γ : List (Ty S)} {t : Ty S} {o len dst room : Nat} {e : Expr O Γ t} {offs : Slots} {time : Env Γ → Nat}
    {tr : Bool} {ρ : Env Γ} {hb ceil : Nat} {c0 : RAMCfg numRegs}
    (hok : EO o len e offs dst room time ∧ (tr = true → ET o len e offs dst room time))
    (hpre : FP ρ offs hb dst room (time ρ) c0) (hfit : exprFitsW w enc e ρ) (hcl : c0.data.regs regHp + time ρ ≤ ceil) :
    DetEx (spec := spec) w M p o len (· = c0)
      (fun c c' => c'.queries = c.queries ∧ FD t hb dst room (time ρ) c (e.eval ρ) c' ∧ (tr = true → TouchedBelow ceil c c')) (time ρ) :=
  let ⟨g, hg⟩ := hok.1 ρ hb (spec := spec)
  ⟨g, hg.mono (fun _ ⟨hpc, hc⟩ => by subst hc; exact ⟨hpc, hpre, hfit⟩)
    (fun _ _ ⟨hpc, hc⟩ ⟨hpc', heq, hq, hd⟩ =>
      ⟨hpc', heq, hq, hd, fun ht => by subst hc; exact heq ▸ (touchedBelow_of_det hg (hok.2 ht ρ hb (spec := spec)) hpc ⟨hpre, hfit⟩).mono hcl⟩) le_rfl⟩

theorem toOKAndTouched {Γ : List (Ty S)} {t : Ty S} {o len dst room : Nat} {e : Expr O Γ t} {offs : Slots} {time : Env Γ → Nat} {tr : Bool}
    (hspec : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      DetEx (spec := spec) w M p o len (fun c => FP ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ)
        (fun c c' => c'.queries = c.queries ∧ FD t hb dst room (time ρ) c (e.eval ρ) c' ∧ (tr = true → TouchedBelow (c.data.regs regHp + time ρ) c c')) (time ρ)) :
    EO o len e offs dst room time ∧ (tr = true → ET o len e offs dst room time) :=
  ⟨fun ρ hb _ spec _ _ => let ⟨g, hg⟩ := hspec ρ hb spec; ⟨g, hg.mono (fun _ h => h) (by rintro _ _ _ ⟨hpc, rfl, hq', hd, -⟩; exact ⟨hpc, rfl, hq', hd⟩) le_rfl⟩,
   fun ht ρ hb _ spec _ _ => let ⟨g, hg⟩ := hspec ρ hb spec; blockTouched_of_det hg fun c hpc hpre => ((hg.post c ⟨hpc, hpre⟩ (g c) (by simp)).1.2.2.2.2 ht)⟩

@[expose] def GenOKM (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (B : Nat) (tr : Bool)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (X : Env Γ → Nat) (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧ ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ B * e.cost + X ρ) ∧
    ∀ (p : RAMProgram numRegs) offs dst room o, req ≤ room → BlockAt p o (g offs dst o) →
      ExprOK w M enc p o len e offs dst room time ∧ (tr = true → ExprTouched w M enc p o len e offs dst room time)

variable {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {X : Env Γ → Nat} {e : Expr O Γ t}
theorem GenOKM.ofOK (h : GenOK w M enc B g len req X e) : GenOKM w M enc B false g len req X e :=
  ⟨h.1, let ⟨t, hb, ok⟩ := h.2; ⟨t, hb, fun p o d r off hr hb' => ⟨ok p o d r off hr hb', fun hc => nomatch hc⟩⟩⟩
theorem GenOKM.ofOKT (h : GenOKT w M enc B g len req X e) : GenOKM w M enc B true g len req X e :=
  ⟨h.1, let ⟨t, hb, ok⟩ := h.2; ⟨t, hb, fun p o d r off hr hb' => ⟨(ok p o d r off hr hb').1, fun _ => (ok p o d r off hr hb').2⟩⟩⟩
theorem GenOKM.toOK (h : GenOKM w M enc B false g len req X e) : GenOK w M enc B g len req X e :=
  ⟨h.1, let ⟨t, hb, ok⟩ := h.2; ⟨t, hb, fun p o d r off hr hb' => (ok p o d r off hr hb').1⟩⟩
theorem GenOKM.toOKT (h : GenOKM w M enc B true g len req X e) : GenOKT w M enc B g len req X e :=
  ⟨h.1, let ⟨t, hb, ok⟩ := h.2; ⟨t, hb, fun p o d r off hr hb' => ⟨(ok p o d r off hr hb').1, (ok p o d r off hr hb').2 rfl⟩⟩⟩

end SharedHelpers
end Computational.Proofs.WordRAM.Compile.Templates.ListLoops
