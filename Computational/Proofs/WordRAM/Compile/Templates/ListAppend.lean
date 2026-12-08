/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Lists  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import

/-! # Templates.ListAppend: bounded list append `appendL K a b` -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListAppend

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Spec (BlockSpec BlockAt)
open Interface (numRegs regHp regFp Slots Repr cellPtr)
open Spec (FramePre ExprOK)
open Prims (exec execs SafeAll Safe AgreeOn Repr_transfer cellPtr_congr cellPtr_succ)
open Compose (FinPost)
open Templates.Common (OptTB ITchB IsTchB ExprOKB binaryBlockB)
open Templates.Scalar (pre_fits)
open Templates.Loop (loopCode loopCode_length loopFn slf_pipe)

@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩
@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩
@[expose] def r8 : Fin numRegs := ⟨8, by decide⟩
@[expose] def r9 : Fin numRegs := ⟨9, by decide⟩
@[expose] def r10 : Fin numRegs := ⟨10, by decide⟩
@[expose] def r11 : Fin numRegs := ⟨11, by decide⟩
@[expose] def r12 : Fin numRegs := ⟨12, by decide⟩
@[expose] def r13 : Fin numRegs := ⟨13, by decide⟩
@[expose] def r14 : Fin numRegs := ⟨14, by decide⟩
@[expose] def r15 : Fin numRegs := ⟨15, by decide⟩

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local notation "Upd" => Function.update
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "la_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, regFp, regHp, Fits, Nat.add_assoc, $ls,*])
local macro "la_tch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [IsTchB, ITchB, exec, RAMData.set, Function.update, RAMBinOp.eval,
      r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, regFp, regHp, Nat.add_assoc, $ls,*]
    try repeat' apply And.intro
    all_goals first | exact trivial | omega))
local macro "upd_ne" : tactic => `(tactic| repeat rw [Function.update_of_ne (by omega)])

theorem cellPtr_add (m : Nat → Nat) : ∀ (a b p : Nat), cellPtr m p (a + b) = cellPtr m (cellPtr m p a) b
  | 0, _, _ => by simp [cellPtr]
  | a + 1, b, p => by rw [show a + 1 + b = (a + b) + 1 by omega]; exact cellPtr_add m a b _

@[expose] def appSetup (K dst : Nat) : List Instr :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .const r11 2,
   .bin .add r3 r2 r6, .load r3 r3, .bin .add r4 r2 r11, .load r4 r4,
   .load r5 r3, .load r7 r4, .bin .add r15 r3 r6, .load r15 r15,
   .const r8 K, .bin .sub r9 r8 r5, .bin .sub r9 r8 r9,
   .bin .sub r13 r8 r9, .bin .sub r13 r13 r7, .bin .sub r13 r8 r13,
   .copy r12 regHp, .store r12 r13, .bin .add r14 r12 r6, .bin .add regHp regHp r11, .const r10 0]

@[expose] def appBody : List Instr :=
  [.bin .sub r9 r9 r6, .load r7 r15, .bin .add r8 r15 r6, .load r15 r8,
   .store regHp r7, .store r14 regHp, .bin .add r14 regHp r6, .bin .add regHp regHp r11]

@[expose] def appFin : List Instr :=
  [.bin .add r7 r4 r6, .load r7 r7, .store r14 r7, .store r2 r12]

@[expose] def appendLTail (K dst o : Nat) : List Instr :=
  appSetup K dst ++ loopCode r9 r10 (o + 23) appBody ++ appFin

theorem appendLTail_length (K dst o : Nat) : (appendLTail K dst o).length = 37 := by
  simp [appendLTail, appSetup, loopCode_length, appBody, appFin]

private theorem appSetup_exec (K dst : Nat) (c : Cfg) :
    let sc := execs (appSetup K dst) c
    mm sc = Upd (mm c) (rhp c) (K - ((K - (K - (K - mm c (mm c (rfp c + (dst + 1)))))) - mm c (mm c (rfp c + (dst + 2))))) ∧
    rfp sc = rfp c ∧ rhp sc = rhp c + 2 ∧ rg sc r2 = rfp c + dst ∧ rg sc r4 = mm c (rfp c + (dst + 2)) ∧
    rg sc r6 = 1 ∧ rg sc r10 = 0 ∧ rg sc r11 = 2 ∧ rg sc r12 = rhp c ∧
    rg sc r9 = K - (K - mm c (mm c (rfp c + (dst + 1)))) ∧ rg sc r14 = rhp c + 1 ∧ rg sc r15 = mm c (mm c (rfp c + (dst + 1)) + 1) := by
  la_ev [appSetup]

theorem appBody_exec (c : Cfg) (h6 : rg c r6 = 1) (h11 : rg c r11 = 2) :
    let bc := execs appBody c
    mm bc = Upd (Upd (mm c) (rhp c) (mm c (rg c r15))) (rg c r14) (rhp c) ∧
    rfp bc = rfp c ∧ rhp bc = rhp c + 2 ∧ rg bc r2 = rg c r2 ∧ rg bc r4 = rg c r4 ∧ rg bc r6 = 1 ∧
    rg bc r10 = rg c r10 ∧ rg bc r11 = 2 ∧ rg bc r12 = rg c r12 ∧ rg bc r9 = rg c r9 - 1 ∧
    rg bc r14 = rhp c + 1 ∧ rg bc r15 = mm c (rg c r15 + 1) := by
  simp [r6, r11] at h6 h11; la_ev [appBody, h6, h11]

theorem appBody_safe {w : Nat} (c : Cfg) (h6 : rg c r6 = 1) (h11 : rg c r11 = 2) (h9 : Fits w (rg c r9))
    (h15 : Fits w (rg c r15 + 1)) (hhp : Fits w (rhp c + 2)) : SafeAll w appBody c := by
  simp only [Fits, r9, r15, regHp] at h9 h15 hhp; simp [r6, r11] at h6 h11; la_ev [appBody, h6, h11]; omega

private def AppInv (w fp A xb H K n1 P : Nat) (m0 : Nat → Nat) (k : Nat) (d : RAMData numRegs) : Prop :=
  d.regs regFp = fp ∧ d.regs r2 = A ∧ d.regs r4 = xb ∧ d.regs r6 = 1 ∧ d.regs r10 = 0 ∧ d.regs r11 = 2 ∧ d.regs r12 = H ∧
  d.regs r9 = k ∧ k ≤ n1 ∧ n1 ≤ K ∧ A < H ∧ xb + 2 ≤ H ∧ H + 3 + 2 * n1 < 2 ^ w ∧ (∀ i, i < n1 → cellPtr m0 P i + 2 ≤ H) ∧
  d.regs regHp = H + 2 + 2 * (n1 - k) ∧ d.regs r14 = H + 1 + 2 * (n1 - k) ∧ d.regs r15 = cellPtr m0 P (n1 - k) ∧
  (∀ a, a ≤ H → d.mem a = m0 a) ∧ ∀ i, i < n1 - k → d.mem (H + 1 + 2 * i) = H + 2 + 2 * i ∧ d.mem (H + 2 + 2 * i) = m0 (cellPtr m0 P i)

private theorem app_step {w fp A xb H K n1 P m0 k} (c : Cfg) (h : AppInv w fp A xb H K n1 P m0 (k + 1) c.data) :
    SafeAll w appBody c ∧ AppInv w fp A xb H K n1 P m0 k (execs appBody c).data := by
  obtain ⟨hfp, h2, h4, h6, h10, h11, h12, h9, hk, hnK, hAH, hxb, hH, hcb, hhp, h14, h15, hm, hcells⟩ := h
  have hq := hcb _ (by omega : n1 - (k + 1) < n1)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := appBody_exec c h6 h11
  refine ⟨appBody_safe c h6 h11 (by unfold Fits; omega) (by unfold Fits; omega) (by unfold Fits; omega),
    by omega, by omega, by omega, e6, by omega, e8, by omega, by omega, by omega, hnK, hAH, hxb, hH, hcb,
    by omega, by omega, by rw [e12, h15, show n1 - k = n1 - (k + 1) + 1 by omega, cellPtr_succ, hm _ (by omega)],
    fun a ha => by rw [e1]; upd_ne; exact hm a ha, fun i hi => by
      rw [e1]; by_cases hij : i < n1 - (k + 1)
      · obtain ⟨c1, c2⟩ := hcells i hij; exact ⟨by upd_ne; exact c1, by upd_ne; exact c2⟩
      · obtain rfl : i = n1 - (k + 1) := by omega
        exact ⟨by rw [show H + 1 + 2 * (n1 - (k + 1)) = rg c r14 by omega, Function.update_self, hhp],
          by upd_ne; rw [show H + 2 + 2 * (n1 - (k + 1)) = rhp c by omega, Function.update_self, h15, hm _ (by omega)]⟩⟩

section Spec

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

private def AppPre {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ) (offs : Slots) (hb dst room K : Nat)
    (la lb : List t.denote) (X : Prop) (c : Cfg) : Prop :=
  FramePre w enc ρ offs hb dst room (10 * K + 28) c ∧ X ∧
    Repr w enc hb (rhp c) (mm c) (.list t) la (mm c (rfp c + (dst + 1))) ∧
    Repr w enc hb (rhp c) (mm c) (.list t) lb (mm c (rfp c + (dst + 2)))

private def appG (K dst o : Nat) (c : Cfg) : Cfg :=
  let sc := execs (appSetup K dst) c
  execs appFin (loopFn (o + 23) (o + 23 + 8 + 2) appBody (rg sc r9) sc)

private theorem repr_append {t : Ty S} {hb H K n1 xa xb : Nat} {m mF : Nat → Nat} {la lb : List t.denote}
    (hra : Repr w enc hb H m (.list t) la xa) (hrb : Repr w enc hb H m (.list t) lb xb) (hag : AgreeOn hb H m mF) (hK : Fits w K)
    (hn1 : n1 = min K la.length) (h0 : mF H = min K (la.length + lb.length))
    (hc : ∀ i, i < n1 → mF (H + 1 + 2 * i) = H + 2 + 2 * i ∧ mF (H + 2 + 2 * i) = m (cellPtr m (m (xa + 1)) i))
    (hl : mF (H + 1 + 2 * n1) = m (xb + 1)) : Repr w enc hb (H + 2 + 2 * n1) mF (.list t) ((la ++ lb).take K) H := by
  obtain ⟨ha0, hba, _, -, -, hacells⟩ := hra; obtain ⟨-, -, -, -, -, hbcells⟩ := hrb
  have hcp : ∀ k, k ≤ n1 → cellPtr mF (mF (H + 1)) k = mF (H + 1 + 2 * k) := fun k hk => by
    induction k with | zero => rfl | succ k ih => rw [cellPtr_succ, ih (by omega), (hc k (by omega)).1]; congr 1; omega
  refine ⟨by omega, by omega, by omega, by rw [h0, List.length_take, List.length_append],
    by simp only [Fits] at hK ⊢; rw [List.length_take]; exact lt_of_le_of_lt (Nat.min_le_left _ _) hK, fun k hk => ?_⟩
  have hkl : k < min K (la.length + lb.length) := by simpa using hk
  by_cases hk1 : k < n1
  · rw [hcp k hk1.le, (hc k hk1).1, (hc k hk1).2]; have hka : k < la.length := by omega
    exact ⟨by omega, by omega, by
      simpa [List.getElem_take, List.getElem_append_left hka] using
        Repr_transfer w enc hag (by omega : H ≤ H + 2 + 2 * n1) t _ _ (hacells k hka).2.2⟩
  · have hn1a : n1 = la.length := by omega
    obtain ⟨d, rfl⟩ : ∃ d, k = n1 + d := ⟨k - n1, by omega⟩; have hd : d < lb.length := by omega
    rw [cellPtr_add, hcp n1 le_rfl, hl, cellPtr_congr hag _ d fun j hj => ⟨(hbcells j (by omega)).1, (hbcells j (by omega)).2.1⟩]
    obtain ⟨c1, c2, c3⟩ := hbcells d hd
    exact ⟨c1, by omega, by
      rw [hag _ c1 (by omega)]
      simpa [List.getElem_take, List.getElem_append_right (by omega : la.length ≤ n1 + d), hn1a] using
        Repr_transfer w enc hag (by omega : H ≤ H + 2 + 2 * n1) t _ _ c3⟩

private theorem appendLTail_specB {tr : Bool} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ) (offs : Slots) (hb dst room K o : Nat)
    (la lb : List t.denote) (X : Prop) (hroom : 3 ≤ room) (hp : BlockAt p o (appendLTail K dst o)) :
    BlockSpec (spec := spec) w M p o 37 (AppPre (w := w) (enc := enc) (Γ := Γ) t ρ offs hb dst room K la lb X)
      (fun c c' => c' = appG K dst o c ∧ c'.queries = c.queries ∧
        FinPost w enc (.list t) hb dst (10 * K + 28) ((la ++ lb).take K) c c' ∧ OptTB tr (rhp c + (10 * K + 28)) c c')
      (10 * K + 28) (fun c => pure (some (appG K dst o c))) := by
  refine (slf_pipe (tr := tr) (spec := spec) (w := w) (M := M) (p := p) (o := o) (ls := 23) (lb := 8) (lf := 4) (Kmax := K)
    r9 r10 (appSetup K dst) appBody appFin (fun c => rg c r9)
    (AppPre (w := w) (enc := enc) t ρ offs hb dst room K la lb X)
    (fun c₀ k d => AppInv w (rfp c₀) (rg c₀ r2) (rg c₀ r4) (rg c₀ r12) K (rg c₀ r9) (rg c₀ r15) (mm c₀) k d)
    (fun c => rhp c + (10 * K + 28)) rfl rfl rfl hp
    (fun c ⟨hpre, _, ⟨_, _, hxa, _⟩, _⟩ => by
      obtain ⟨hk, hh, _, hw, hbh⟩ := pre_fits hpre
      have hk0 := hk 0 (by omega); have hk2 := hk 2 (by omega); have hhK := hh (10 * K + 28) le_rfl; have hh3 := hh 3 (by omega)
      simp only [Fits, regFp, regHp] at hk0 hk2 hhK hh3 hxa hw hbh
      have hw0 : w ≠ 0 := by rintro rfl; simp at hh3
      la_ev [appSetup]; exact ⟨by omega, by omega, hw0, by omega⟩)
    (fun c _ => by rw [(appSetup_exec K dst c).2.2.2.2.2.2.2.2.2.1]; omega)
    (fun c ⟨hpre, _, ⟨_, _, _, _, _, hacells⟩, ⟨_, _, hxb, _⟩⟩ => by
      obtain ⟨_, hh, _, hw, hbh⟩ := pre_fits hpre; obtain ⟨e1, _, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := appSetup_exec K dst c
      have hhK := hh (10 * K + 28) le_rfl; simp only [Fits] at hhK
      refine ⟨rfl, rfl, rfl, e6, e7, e8, rfl, rfl, le_rfl, by rw [e10]; omega, by rw [e4, e9]; omega, by rw [e5, e9]; omega,
        by rw [e9, e10]; omega, fun i hi => ?_, by rw [e3, e9]; omega, by rw [e11, e9]; omega,
        by rw [Nat.sub_self]; rfl, fun _ _ => rfl, fun _ hi => by omega⟩
      rw [e10] at hi
      rw [e1, e12, e9, cellPtr_congr (fun _ _ _ => by rw [Function.update_of_ne (by omega)]) _ i
        fun j hj => ⟨(hacells j (by omega)).1, (hacells j (by omega)).2.1⟩]
      exact (hacells i (by omega)).2.1)
    (fun _ _ _ h => ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.1⟩) (fun _ _ c h => app_step c h)
    (fun _ _ hI => by
      obtain ⟨-, -, h4, h6, -, -, -, -, -, -, -, hxb, hH, -⟩ := hI
      simp only [appFin, SafeAll, Safe, RAMBinOp.eval, Fits]; rw [h4, h6]; simp only [and_true]; omega)
    (fun _ c ⟨hpre, _, ⟨_, _, hxa, _⟩, ⟨_, _, hxb, _⟩⟩ => by
      obtain ⟨_, _, _, hw, hbh⟩ := pre_fits hpre
      obtain ⟨_, _, _, e4, e5, _, _, _, e9, e10, _, _⟩ := appSetup_exec K dst c
      set sc := execs (appSetup K dst) c
      refine ⟨by simp only [regFp, regHp] at hw hbh hxa hxb; la_tch [appSetup], fun k cL hIk => by
        obtain ⟨_, _, _, g6', _, _, _, _, gk', gnK', _, _, _, gcb', ghp', g14', g15', _, _⟩ := hIk
        have := gcb' _ (by omega : rg sc r9 - (k + 1) < rg sc r9)
        simp only [r6, r9, r12, r14, r15, regHp] at g6' ghp' g14' g15' this e9 e10 gnK' gk'; la_tch [appBody, g6', ghp', g14', g15'],
        fun hIL => by
          obtain ⟨_, g2', g4', g6', _, _, _, _, _, gnK', _, _, _, _, _, g14', _, _, _⟩ := hIL
          simp only [r2, r4, r6, r9, r12, r14, regFp, regHp, Nat.sub_zero] at g2' g4' g6' g14' e4 e5 e9 e10 gnK' hw hbh hxb
          la_tch [appFin, g2', g4', g6', g14']⟩)).mono (fun _ h => h) ?_ (by omega)
  rintro c _ ⟨-, hpre, _, hra, hrb⟩ ⟨hpc, rfl, hq, hI, hTB⟩; obtain ⟨_, hh, _, hw, hbh⟩ := pre_fits hpre
  have hhK := hh (10 * K + 28) le_rfl; have hK : Fits w K := by simp only [Fits] at hhK ⊢; omega
  obtain ⟨e1, e2, _, e4, e5, _, _, _, e9, e10, _, e12⟩ := appSetup_exec K dst c
  obtain ⟨g1, g2, g4, g6, -, -, g12, -, -, hnK, -, -, -, -, ghp, g14, -, gm, gcells⟩ := hI
  have ⟨_, _, hxa, hla, _, hacells⟩ := hra; have ⟨_, _, hxb, hlb, _, _⟩ := hrb
  set Sc := execs (appSetup K dst) c; set L := loopFn (o + 23) (o + 23 + 8 + 2) appBody (rg Sc r9) Sc
  set F := execs appFin L
  refine ⟨hpc, rfl, hq, ?_, hTB⟩
  have f1 : mm F = Upd (Upd (mm L) (rg L r14) (mm L (rg L r4 + 1))) (rg L r2) (rg L r12) := by
    simp [r6] at g6; la_ev [F, appFin, g6]
  have f2 : rfp F = rfp L := by la_ev [F, appFin]
  have f3 : rhp F = rhp L := by la_ev [F, appFin]
  rw [e2] at g1; rw [e4] at g2; rw [e5] at g4; rw [e9] at ghp g14 gcells g12 gm
  rw [e10, hla] at ghp g14 gcells hnK; rw [e12, e1] at gcells; rw [e1, hla, hlb] at gm
  simp only [Nat.sub_zero] at ghp g14 gcells
  have hmF : ∀ a, a ≠ rfp c + dst → a ≠ rhp c + 1 + 2 * (K - (K - la.length)) → mm F a = mm L a :=
    fun a h1 h2 => by rw [f1, g14, g2, Function.update_of_ne h1, Function.update_of_ne h2]
  have hag : AgreeOn hb (rhp c) (mm c) (mm F) := fun a _ _ => by
    rw [hmF a (by omega) (by omega), gm a (by omega), Function.update_of_ne (by omega)]
  refine ⟨by rw [f2, g1], by rw [f3, ghp]; omega, by rw [f3, ghp]; omega,
    fun a _ hne => by rw [hmF a hne (by omega), gm a (by omega), Function.update_of_ne (by omega)], ?_⟩
  rw [f3, ghp, show mm F (rfp c + dst) = rhp c by rw [f1, g2, Function.update_self, g12]]
  refine repr_append hra hrb hag hK (n1 := K - (K - la.length)) (by omega)
    (by rw [hmF _ (by omega) (by omega), gm _ le_rfl, Function.update_self]; omega) (fun i hi => ?_)
    (by rw [f1, g14, g2]; upd_ne; rw [Function.update_self, g4, gm _ (by omega), Function.update_of_ne (by omega)])
  obtain ⟨c1, c2⟩ := gcells i hi
  have hcp := fun v => cellPtr_congr (mem := mm c) (mem' := Upd (mm c) (rhp c) v)
    (fun _ _ _ => by rw [Function.update_of_ne (by omega)])
    (mm c (mm c (rfp c + (dst + 1)) + 1)) i (fun j hj => ⟨(hacells j (by omega)).1, (hacells j (by omega)).2.1⟩)
  have hci := (hacells i (by omega)).2.1
  exact ⟨by rw [hmF _ (by omega) (by omega), c1], by rw [hmF _ (by omega) (by omega), c2, hcp _, Function.update_of_ne (by omega)]⟩

theorem appendL_okB {tr : Bool} {Γ : List (Ty S)} {t : Ty S} {o lenA lenB K : Nat}
    {a b : Expr O Γ (.list t)} {offs : Slots} {dst room : Nat} {tA tB : Env Γ → Nat} (hroom : 3 ≤ room)
    (hA : ExprOKB tr w M enc p o lenA a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKB tr w M enc p (o + lenA) lenB b offs (dst + 2) (room - 2) tB)
    (hp : BlockAt p (o + lenA + lenB) (appendLTail K dst (o + lenA + lenB))) :
    ExprOKB tr w M enc p o (lenA + lenB + 37) (.appendL K a b) offs dst room (fun ρ => tA ρ + tB ρ + (10 * K + 28)) :=
  binaryBlockB (.appendL K a b) a b offs dst room o lenA lenB 37 (10 * K + 28) tA tB (appG K dst (o + lenA + lenB))
    hroom hA hB (fun _ h => ⟨h.2.1, h.2.2⟩)
    (fun ρ hb => appendLTail_specB t ρ offs hb dst room K (o + lenA + lenB) (a.eval ρ) (b.eval ρ) _ hroom hp)

theorem appendL_ok {Γ : List (Ty S)} {t : Ty S} {o lenA lenB K : Nat} {a b : Expr O Γ (.list t)}
    {offs dst room tA tB} (hroom : 3 ≤ room) (hA : ExprOK w M enc p o lenA a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + lenA) lenB b offs (dst + 2) (room - 2) tB)
    (hp : BlockAt p (o + lenA + lenB) (appendLTail K dst (o + lenA + lenB))) :
    ExprOK w M enc p o (lenA + lenB + 37) (.appendL K a b) offs dst room (fun ρ => tA ρ + tB ρ + (10 * K + 28)) :=
  (appendL_okB (tr := false) hroom (.ofOK hA) (.ofOK hB) hp).toOK

end Spec
end Computational.Proofs.WordRAM.Compile.Templates.ListAppend
