/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import

/-! # Touched-address sidecar: foundational predicate, block combinators, and DSL contracts -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Basic

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMInstr RAMBinOp
  wordsFor packBits ramStep ramInstrPreCost ramStepWithin)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Run (mem_support_obind runIn runInK InR runIn_out runIn_step runIn_eq_ite runIn_sub)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (adv goto queryCfg macroCfg)
open Interface (numRegs regHp regFp Slots Repr exprFitsW)
open Prims (exec execs Safe SafeAll ramStep_simple constR alloc loadSlot storeSlot storeOff)
open MacroExtDet (loopG)
open Compose (Mid pre_of_mid disc_repr FramePre.mono_head ExprOK.mono_time)
open Spec (FramePre ExprOK)
open Templates.Common (ExprOKB OptTB exec_tchB execs_tchB)
open ExprCompile (Gen GenOK ExtCode loopX foldrX codeUn blockAt_cast)
open InlineOps (InlineOp InlineTbl withInlineE)

local notation "Cfg" => RAMCfg
local notation "Prog" => RAMProgram
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro "AllSpec" s:ident "," body:term : term =>
  `(∀ {ι : Type} {$s : OracleSpec ι} [BitCodec ($s).Domain] [BitCodec (Σ q : ($s).Domain, ($s).Range q)], $body)

section Preorder

variable {r B B' : Nat} {c c' c₁ c₂ : Cfg r}

@[expose] def TouchedBelow (B : Nat) (c c' : Cfg r) : Prop := ∀ a ∈ c'.touched \ c.touched, a < B

@[simp] theorem TouchedBelow.refl (B : Nat) (c : Cfg r) : TouchedBelow B c c := OptTB.refl (tr := true)
theorem TouchedBelow.of_eq (h : c'.touched = c.touched) : TouchedBelow B c c' := OptTB.of_eq (tr := true) h
theorem TouchedBelow.mono (h : TouchedBelow B c c') (hB : B ≤ B') : TouchedBelow B' c c' := OptTB.mono (tr := true) h hB
theorem TouchedBelow.trans (h1 : TouchedBelow B c c₁) (h2 : TouchedBelow B c₁ c₂) : TouchedBelow B c c₂ := OptTB.trans (tr := true) h1 h2
theorem TouchedBelow.mem_lt (h : TouchedBelow B c c') (hc : ∀ a ∈ c.touched, a < B) : ∀ a ∈ c'.touched, a < B :=
  fun a ha => if h0 : a ∈ c.touched then hc a h0 else h a (Finset.mem_sdiff.2 ⟨ha, h0⟩)

@[simp] theorem TouchedBelow.goto_self (B : Nat) (c : Cfg r) (pc' : Nat) : TouchedBelow B c (goto c pc') := .of_eq rfl
@[simp] theorem TouchedBelow.goto_left {pc' : Nat} : TouchedBelow B (goto c pc') c' ↔ TouchedBelow B c c' := Iff.rfl
@[simp] theorem TouchedBelow.goto_right {pc' : Nat} : TouchedBelow B c (goto c' pc') ↔ TouchedBelow B c c' := Iff.rfl
@[simp] theorem TouchedBelow.adv_same (B : Nat) (c : Cfg r) (x : RAMData r) : TouchedBelow B c (adv c x c.touched) := .of_eq rfl

private theorem of_ico2 {a nw o ow : Nat} (hc' : c'.touched = c.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ow))
    (ha : nw = 0 ∨ a + nw ≤ B) (ho : ow = 0 ∨ o + ow ≤ B) : TouchedBelow B c c' := fun _ hx => by
  simp only [Finset.mem_sdiff, hc', Finset.mem_union, Finset.mem_Ico] at hx
  rcases hx with ⟨(h0 | h1) | h2, hn⟩
  · exact absurd h0 hn
  · rcases ha with rfl | _ <;> omega
  · rcases ho with rfl | _ <;> omega

theorem TouchedBelow.of_ico_le {a n : Nat} (hc' : c'.touched = c.touched ∪ Finset.Ico a (a + n)) (ha : a + n ≤ B) :
    TouchedBelow B c c' := of_ico2 (o := 0) (by simpa [Finset.Ico_self] using hc') (Or.inr ha) (Or.inl rfl)

theorem queryCfg_touchedBelow {ι : Type} {spec : OracleSpec ι} [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {ptr len out outLen : Fin r} {q : spec.Domain} {ans : spec.Range q}
    (hptr : wordsFor w (c.data.regs len) = 0 ∨ c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (hout : (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length = 0 ∨
      c.data.regs out + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ B) :
    TouchedBelow B c (queryCfg w c ptr len out outLen q ans) := of_ico2 rfl hptr hout

theorem macroCfg_touchedBelow {w : Nat} {M : RAMMacros} {ptr len out outLen : Fin r} {id : Nat} {bits : List Bool}
    (hptr : wordsFor w (c.data.regs len) = 0 ∨ c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (hout : (packBits w bits).length = 0 ∨ c.data.regs out + (packBits w bits).length ≤ B) :
    TouchedBelow B c (macroCfg w M c ptr len out outLen id bits) := of_ico2 rfl hptr hout

end Preorder

section PrimsTouched

variable {r B B' : Nat} {i : RAMInstr r} {is js : List (RAMInstr r)} {c : Cfg r}

@[expose] def isSimple : RAMInstr r → Bool | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ => true | _ => false
@[expose] def isSimpleAll : List (RAMInstr r) → Bool | [] => true | i :: is => isSimple i && isSimpleAll is

@[simp] theorem isSimpleAll_cons (i : RAMInstr r) (is : List (RAMInstr r)) : isSimpleAll (i :: is) = (isSimple i && isSimpleAll is) := rfl
@[simp] theorem isSimpleAll_append (is js : List (RAMInstr r)) : isSimpleAll (is ++ js) = (isSimpleAll is && isSimpleAll js) := by
  induction is with | nil => rfl | cons _ _ ih => simp [ih, Bool.and_assoc]

@[expose] def InstrTouchedBelow (B : Nat) (i : RAMInstr r) (c : Cfg r) : Prop :=
  match i with | .load _ a | .store a _ => c.data.regs a < B | _ => True
@[expose] def InstrsTouchedBelow (B : Nat) : List (RAMInstr r) → Cfg r → Prop
  | [], _ => True | i :: is, c => InstrTouchedBelow B i c ∧ InstrsTouchedBelow B is (exec i c)

@[simp] theorem instrsTouchedBelow_append (B : Nat) (is js : List (RAMInstr r)) (c : Cfg r) :
    InstrsTouchedBelow B (is ++ js) c ↔ InstrsTouchedBelow B is c ∧ InstrsTouchedBelow B js (execs is c) := by
  induction is generalizing c with | nil => simp [InstrsTouchedBelow] | cons _ _ ih => simp only [List.cons_append, InstrsTouchedBelow, ih, Prims.execs_cons, and_assoc]

theorem InstrTouchedBelow.mono (h : InstrTouchedBelow B i c) (hB : B ≤ B') : InstrTouchedBelow B' i c := by
  cases i <;> simp only [InstrTouchedBelow] at h ⊢ <;> omega
theorem InstrsTouchedBelow.mono (h : InstrsTouchedBelow B is c) (hB : B ≤ B') : InstrsTouchedBelow B' is c := by
  induction is generalizing c with | nil => trivial | cons _ _ ih => exact ⟨h.1.mono hB, ih h.2⟩

theorem exec_touchedBelow (h : InstrTouchedBelow B i c) : TouchedBelow B c (exec i c) := exec_tchB h
theorem execs_touchedBelow (h : InstrsTouchedBelow B is c) : TouchedBelow B c (execs is c) := by
  induction is generalizing c with | nil => exact .refl B c | cons _ _ ih => exact (exec_touchedBelow h.1).trans (ih h.2)

local macro "ptch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update, RAMBinOp.eval, $ls,*])

@[simp] theorem constR_instrsTouchedBelow (B : Nat) (d : Fin numRegs) (v : Nat) (c : Cfg numRegs) :
    InstrsTouchedBelow B (constR d v) c := by ptch [constR]
@[simp] theorem alloc_instrsTouchedBelow (B : Nat) (d t : Fin numRegs) (n : Nat) (c : Cfg numRegs) :
    InstrsTouchedBelow B (alloc d t n) c := by ptch [alloc]
theorem loadSlot_instrsTouchedBelow (d t : Fin numRegs) (k : Nat) {c : Cfg numRegs} (ht : t ≠ regFp) (hk : c.data.regs regFp + k < B) :
    InstrsTouchedBelow B (loadSlot d t k) c := by ptch [loadSlot, Ne.symm ht, hk]
theorem storeSlot_instrsTouchedBelow (s t : Fin numRegs) (k : Nat) {c : Cfg numRegs} (ht : t ≠ regFp) (hk : c.data.regs regFp + k < B) :
    InstrsTouchedBelow B (storeSlot s t k) c := by ptch [storeSlot, Ne.symm ht, hk]
theorem storeOff_instrsTouchedBelow (a s t : Fin numRegs) (i : Nat) {c : Cfg numRegs} (ht : t ≠ a) (hi : c.data.regs a + i < B) :
    InstrsTouchedBelow B (storeOff a s t i) c := by ptch [storeOff, Ne.symm ht, hi]

end PrimsTouched

section Region

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

theorem ramStep_simple_unsafe (w : Nat) (M : RAMMacros) (p : Prog r) (c : Cfg r) (i : RAMInstr r)
    (hp : p[c.pc]? = some i) (hsimp : isSimple i = true) (hns : ¬ Safe w i c) : ramStep (spec := spec) w M p c = pure .fault := by
  unfold ramStep; rw [hp]; cases i <;> simp_all [isSimple, Safe]

theorem runIn_simple_tail (w : Nat) (M : RAMMacros) (p : Prog r) (lo T : Nat) :
    ∀ (fin : List (RAMInstr r)) (o' : Nat) (c₁ c₂ : Cfg r), lo ≤ o' → c₁.pc = o' → BlockAt p o' fin → isSimpleAll fin = true →
      some c₂ ∈ support (runIn (spec := spec) w M p lo (o' + fin.length) T c₁) → SafeAll w fin c₁ ∧ c₂ = execs fin c₁
  | [], o', c₁, c₂, _, hpc, _, _, hc₂ => by
    rw [List.length_nil, Nat.add_zero, runIn_out w M p lo o' T c₁ (by simp [InR]; omega)] at hc₂; exact ⟨trivial, by simpa using hc₂⟩
  | i :: is, o', c₁, c₂, hlo, hpc, hb, hsimp, hc₂ => by
    simp only [isSimpleAll_cons, Bool.and_eq_true] at hsimp
    have hi : p[c₁.pc]? = some i := by rw [hpc]; simpa using hb 0 (by simp)
    have hrest : BlockAt p (o' + 1) is := fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hb (k + 1) (by simp; omega)
    rw [runIn_eq_ite, ite_eq_left (by simp only [InR, List.length_cons]; omega)] at hc₂; split_ifs at hc₂ with hT
    · unfold ramStepWithin at hc₂; rw [hi] at hc₂; dsimp only at hc₂; split_ifs at hc₂ with hpre
      · by_cases hs : Safe w i c₁
        · rw [ramStep_simple (spec := spec) w M p c₁ i hi hs, pure_bind] at hc₂; dsimp only at hc₂; split_ifs at hc₂ with hpost
          · rw [pure_bind] at hc₂; simp only [runInK, Prims.exec_time, Nat.lt_succ_self, ite_true, show o' + (i :: is).length = (o' + 1) + is.length by simp; omega] at hc₂
            obtain ⟨hr, rfl⟩ := runIn_simple_tail w M p lo T is (o' + 1) (exec i c₁) c₂ (by omega) (by simp [hpc]) hrest hsimp.2 hc₂
            exact ⟨⟨hs, hr⟩, rfl⟩
          · simp [runInK] at hc₂
        · rw [ramStep_simple_unsafe (spec := spec) w M p c₁ i hi hsimp.1 hs, pure_bind] at hc₂; simp [runInK] at hc₂
      · simp [runInK] at hc₂
    · simp at hc₂

theorem runIn_some_mono_T (w : Nat) (M : RAMMacros) (p : Prog r) (lo hi : Nat) {T T' : Nat} (hTT' : T ≤ T') :
    ∀ (c c' : Cfg r), some c' ∈ support (runIn (spec := spec) w M p lo hi T c) → some c' ∈ support (runIn (spec := spec) w M p lo hi T' c) := by
  intro c; induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'; rw [runIn_eq_ite] at hc'; split_ifs at hc' with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
        simp only [runInK] at hk; split_ifs at hk with ht
        · rw [runIn_step w M p lo hi T' c hR (by omega)]
          refine (mem_support_bind_iff _ _ _).2 ⟨.next c₁, ?_, by simp only [runInK, ite_eq_left ht]; exact ih (T - c₁.time) (by omega) c₁ rfl c' hk⟩
          unfold ramStepWithin at hs ⊢; rcases hp : p[c.pc]? with _ | instr
          · simp [hp] at hs
          · simp only [hp] at hs ⊢; split_ifs at hs with hpre
            · obtain ⟨s0, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hs
              cases s0 with
              | next c₂ =>
                dsimp only at hs1; split_ifs at hs1 with hc₂
                · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs1; cases hs1
                  rw [ite_eq_left (by omega : c.time + ramInstrPreCost w M instr c.data.regs ≤ T')]
                  exact (mem_support_bind_iff _ _ _).2 ⟨.next c₁, hs0, by dsimp only; rw [ite_eq_left (by omega)]; simp⟩
                · simp at hs1
              | halt _ _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
              | fault => simp at hs1
            · simp at hs
        · simp at hk
      | _ => simp [runInK] at hk
    · simp at hc'
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'; cases hc'; rw [runIn_out w M p lo hi T' c hR]; simp

@[expose] def RunTouched (w : Nat) (M : RAMMacros) (p : Prog r) (lo hi : Nat) (Pre : Cfg r → Prop) (B : Cfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : Cfg r), Pre c → some c' ∈ support (runIn (spec := spec) w M p lo hi T c) → TouchedBelow (B c) c c'
abbrev BlockTouched (w : Nat) (M : RAMMacros) (p : Prog r) (o len : Nat) (Pre : Cfg r → Prop) (B : Cfg r → Nat) : Prop :=
  RunTouched (spec := spec) w M p o (o + len) (fun c => c.pc = o ∧ Pre c) B
@[expose] def BlockExitsTouched (w : Nat) (M : RAMMacros) (p : Prog r) (o len : Nat) (Pre : Cfg r → Prop) (B : Cfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : Cfg r), c.pc = o → Pre c → some c' ∈ support (runIn (spec := spec) w M p o (o + len) T c) →
    c'.pc = o + len ∧ TouchedBelow (B c) c c'

section Combinators

variable {w lo hi o len t la lb tA tB : Nat} {M : RAMMacros} {p : Prog r}
  {Pre Pre' PreA PreB : Cfg r → Prop} {Post PostA PostB : Cfg r → Cfg r → Prop}
  {B B' BA BB : Cfg r → Nat} {f fA fB : Cfg r → OracleComp (unifSpec + spec) (Option (Cfg r))} {g : Cfg r → Cfg r}

local notation "RT" => RunTouched (spec := spec) w M p
local notation "BT" => BlockTouched (spec := spec) w M p
local notation "BET" => BlockExitsTouched (spec := spec) w M p
local notation "BS" => BlockSpec (spec := spec) w M p

theorem BlockExitsTouched.toBlockTouched (h : BET o len Pre B) : BT o len Pre B := fun T c c' hc hc' => (h T c c' hc.1 hc.2 hc').2
theorem BlockExitsTouched.mono (h : BET o len Pre B) (hPre : ∀ c, c.pc = o → Pre' c → Pre c) (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) :
    BET o len Pre' B' := fun T c c' hpc hc hc' => let ⟨h1, h2⟩ := h T c c' hpc (hPre c hpc hc) hc'; ⟨h1, h2.mono (hB c hpc hc)⟩
theorem RunTouched.mono (h : RT lo hi Pre B) (hPre : ∀ c, Pre' c → Pre c) (hB : ∀ c, Pre' c → B c ≤ B' c) :
    RT lo hi Pre' B' := fun T c c' hc hc' => (h T c c' (hPre c hc) hc').mono (hB c hc)
theorem BlockTouched.mono (h : BT o len Pre B) (hPre : ∀ c, c.pc = o → Pre' c → Pre c) (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) :
    BT o len Pre' B' := RunTouched.mono h (fun c hc => ⟨hc.1, hPre c hc.1 hc.2⟩) (fun c hc => hB c hc.1 hc.2)
theorem BlockTouched.vacuous (hPre : ∀ c, c.pc = o → ¬ Pre c) : BT o len Pre B := fun _ c _ hc => absurd hc.2 (hPre c hc.1)

theorem blockExitsTouched_of_blockSpec (hS : BS o len Pre Post t f)
    (hf : ∀ c c', c.pc = o → Pre c → some c' ∈ support (f c) → TouchedBelow (B c) c c') : BET o len Pre B := fun T c c' hpc hc hc' => by
  have hc'' := runIn_some_mono_T w M p o (o + len) (le_max_left T (c.time + t)) c c' hc'
  rw [hS.run c ⟨hpc, hc⟩ _ (le_max_right T (c.time + t))] at hc''; exact ⟨(hS.post c ⟨hpc, hc⟩ c' hc'').1.1, hf c c' hpc hc hc''⟩

theorem touchedBelow_of_blockSpec (hS : BS o len Pre Post t f) (hT : BT o len Pre B) {c c' : Cfg r}
    (hpc : c.pc = o) (hc : Pre c) (hc' : some c' ∈ support (f c)) : TouchedBelow (B c) c c' := by
  rw [← hS.run c ⟨hpc, hc⟩ (c.time + t) le_rfl] at hc'; exact hT (c.time + t) c c' ⟨hpc, hc⟩ hc'

theorem blockExitsTouched_of_det (hS : BS o len Pre Post t (fun c => pure (some (g c))))
    (hg : ∀ c, c.pc = o → Pre c → TouchedBelow (B c) c (g c)) : BET o len Pre B :=
  blockExitsTouched_of_blockSpec hS fun c c' hpc hc hc' => by
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'; subst hc'; exact hg c hpc hc
theorem blockTouched_of_det (hS : BS o len Pre Post t (fun c => pure (some (g c))))
    (hg : ∀ c, c.pc = o → Pre c → TouchedBelow (B c) c (g c)) : BT o len Pre B := (blockExitsTouched_of_det hS hg).toBlockTouched
theorem touchedBelow_of_det (hS : BS o len Pre Post t (fun c => pure (some (g c)))) (hT : BT o len Pre B)
    {c : Cfg r} (hpc : c.pc = o) (hc : Pre c) : TouchedBelow (B c) c (g c) := touchedBelow_of_blockSpec hS hT hpc hc (by simp)

theorem simple_blockExitsTouched (is : List (RAMInstr r)) (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) : BET o is.length Pre B := fun T c c' hpc hc hc' => by
  obtain ⟨-, rfl⟩ := runIn_simple_tail w M p o T is o c c' le_rfl hpc hb hsimp hc'; exact ⟨by simp [hpc], execs_touchedBelow (htch c hpc hc)⟩
theorem simple_blockTouched (is : List (RAMInstr r)) (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) : BT o is.length Pre B := (simple_blockExitsTouched is hb hsimp htch).toBlockTouched

theorem blockExitsTouched_seq_of_left (hSA : BS o la PreA PostA tA fA) (hTA : BT o la PreA BA)
    (hTB : BET (o + la) lb PreB BB) (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c) :
    BET o (la + lb) PreA B := fun T c c₂ hpc hc hc₂ => by
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c] at hc₂
  obtain ⟨c₁, hc₁, hc₂'⟩ := mem_support_obind hc₂
  have hc₁' := runIn_some_mono_T w M p o (o + la) (le_max_left T (c.time + tA)) c c₁ hc₁
  rw [hSA.run c ⟨hpc, hc⟩ _ (le_max_right T (c.time + tA))] at hc₁'
  obtain ⟨⟨hpc₁, hpA⟩, -⟩ := hSA.post c ⟨hpc, hc⟩ c₁ hc₁'; obtain ⟨hpreB, hBB⟩ := hmid c c₁ hpc hc hpc₁ hpA
  rw [runIn_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) T ⟨by omega, by omega⟩ c₁] at hc₂'
  obtain ⟨c₃, hc₃, hc₂''⟩ := mem_support_obind hc₂'; obtain ⟨hpc₃, t2⟩ := hTB T c₁ c₃ hpc₁ hpreB hc₃
  rw [runIn_out w M p o (o + (la + lb)) T c₃ (by simp only [InR]; omega)] at hc₂''
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₂''; subst hc₂''
  exact ⟨by omega, ((hTA T c c₁ ⟨hpc, hc⟩ hc₁).mono (hBA c hpc hc)).trans (t2.mono hBB)⟩

theorem blockTouched_seq (hSA : BS o la PreA PostA tA fA) (hTA : BT o la PreA BA)
    (hSB : BS (o + la) lb PreB PostB tB fB) (hTB : BT (o + la) lb PreB BB)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c) :
    BT o (la + lb) PreA B :=
  (blockExitsTouched_seq_of_left hSA hTA (blockExitsTouched_of_blockSpec hSB fun _ _ => touchedBelow_of_blockSpec hSB hTB) hBA hmid).toBlockTouched

end Combinators

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem loopG_touchedBelow (o e : Nat) (gB : Cfg r → Cfg r) (Inv : Nat → Cfg r → Prop) (B : Nat)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc')) (hB : ∀ k c, Inv (k + 1) c → Inv k (gB c) ∧ TouchedBelow B c (gB c)) :
    ∀ (K : Nat) (c : Cfg r), Inv K c → TouchedBelow B c (loopG o e gB K c)
  | 0, c, _ => .goto_self B c e
  | k + 1, c, hK => by
    simp only [loopG]; obtain ⟨h1, hT⟩ := hB k (goto c (o + 1)) (hInv (k + 1) c (o + 1) hK)
    exact (TouchedBelow.goto_left.1 hT).trans (TouchedBelow.goto_left.1
      (loopG_touchedBelow o e gB Inv B hInv hB k (goto (gB (goto c (o + 1))) o) (hInv k _ o h1)))

end Region

section Bounds

variable {S : Sig} {w : Nat} {enc : Enc S}

theorem framePre_win_lt_hp {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat}
    {c : Cfg numRegs} (h : FramePre w enc ρ offs hb dst room head c) {j : Nat} (hj : j < room) :
    c.data.regs regFp + (dst + j) < c.data.regs regHp := by have := h.2.2.2.1; have := h.2.2.2.2.1; omega

theorem repr_prod_bounds {hb hp x : Nat} {mem : Nat → Nat} {t u : Ty S} {v : (Ty.prod t u).denote}
    (h : Repr w enc hb hp mem (.prod t u) v x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ Repr w enc hb hp mem t v.1 (mem x) ∧ Repr w enc hb hp mem u v.2 (mem (x + 1)) := h

end Bounds

section ExprContracts

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S}
  {p : Prog numRegs} {Γ : List (Ty S)} {t : Ty S} {o len req : Nat}
  {e : Expr O Γ t} {offs : Slots} {dst room : Nat} {time time' X X' : Env Γ → Nat} {g : Gen}

@[expose] def ExprTouched (w : Nat) (M : RAMMacros) (enc : Enc S) {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (p : Prog numRegs) (o len : Nat) (e : Expr O Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat), AllSpec spec, BlockTouched (spec := spec) w M p o len
    (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ) (fun c => c.data.regs regHp + time ρ)

@[expose] def ExprOKT (w : Nat) (M : RAMMacros) (enc : Enc S) {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (p : Prog numRegs) (o len : Nat) (e : Expr O Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ExprOK w M enc p o len e offs dst room time ∧ ExprTouched w M enc p o len e offs dst room time

theorem ExprTouched.mono_time (h : ExprTouched w M enc p o len e offs dst room time) (ht : ∀ ρ, time ρ ≤ time' ρ) :
    ExprTouched w M enc p o len e offs dst room time' := fun ρ hb _ spec _ _ =>
  (h ρ hb (spec := spec)).mono (fun _ _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩) (fun _ _ _ => by have := ht ρ; omega)

theorem ExprOKT.mono_time (h : ExprOKT w M enc p o len e offs dst room time) (ht : ∀ ρ, time ρ ≤ time' ρ) :
    ExprOKT w M enc p o len e offs dst room time' := ⟨ExprOK.mono_time h.1 ht, ExprTouched.mono_time h.2 ht⟩

theorem ExprOKT.ofB (h : ExprOKB true w M enc p o len e offs dst room time) :
    ExprOKT w M enc p o len e offs dst room time :=
  ⟨fun ρ hb _ spec _ _ => let ⟨g, hg⟩ := h ρ hb (spec := spec)
    ⟨g, hg.mono (fun _ x => x) (fun _ _ _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩) le_rfl⟩,
   fun ρ hb _ spec _ _ => let ⟨g, hg⟩ := h ρ hb (spec := spec)
    blockTouched_of_det hg fun c hpc hc => (hg.post c ⟨hpc, hc⟩ (g c) (by simp)).1.2.2.2.2⟩

theorem ExprOKT.toB (h : ExprOKT w M enc p o len e offs dst room time) :
    ExprOKB true w M enc p o len e offs dst room time := fun ρ hb _ spec _ _ =>
  let ⟨g, hg⟩ := h.1 ρ hb (spec := spec)
  ⟨g, hg.mono (fun _ x => x) (fun _ _ ⟨hpc, hc⟩ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, h4, h2 ▸ touchedBelow_of_det hg (h.2 ρ hb (spec := spec)) hpc hc⟩) le_rfl⟩

@[expose] def GenTouched {O : Ops S} (w : Nat) (M : RAMMacros) (enc : Enc S) (B : Nat) {Γ : List (Ty S)} {t : Ty S}
    (g : Gen) (len req : Nat) (X : Env Γ → Nat) (e : Expr O Γ t) : Prop :=
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ B * e.cost + X ρ) ∧
    ∀ (p : Prog numRegs) (offs : Slots) (dst room o : Nat), req ≤ room → BlockAt p o (g offs dst o) → ExprTouched w M enc p o len e offs dst room time

@[expose] def GenOKT {O : Ops S} (w : Nat) (M : RAMMacros) (enc : Enc S) (B : Nat) {Γ : List (Ty S)} {t : Ty S}
    (g : Gen) (len req : Nat) (X : Env Γ → Nat) (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧ ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ B * e.cost + X ρ) ∧
    ∀ (p : Prog numRegs) (offs : Slots) (dst room o : Nat), req ≤ room → BlockAt p o (g offs dst o) → ExprOKT w M enc p o len e offs dst room time

theorem GenOKT.toGenOK (h : GenOKT w M enc B g len req X e) : GenOK w M enc B g len req X e :=
  let ⟨hl, time, hb, hok⟩ := h; ⟨hl, time, hb, fun p offs dst room o hr hblk => (hok p offs dst room o hr hblk).1⟩
theorem GenOKT.mono_X (h : GenOKT w M enc B g len req X e) (hX : ∀ ρ, X ρ ≤ X' ρ) : GenOKT w M enc B g len req X' e :=
  let ⟨hl, time, hb, hok⟩ := h; ⟨hl, time, fun ρ => by have := hb ρ; have := hX ρ; omega, hok⟩
theorem GenOKT.of_genOK (hOK : GenOK w M enc B g len req X e) (hT : GenTouched w M enc B g len req X e) : GenOKT w M enc B g len req X e :=
  let ⟨hl, t₁, hb₁, ok₁⟩ := hOK; let ⟨t₂, hb₂, ok₂⟩ := hT
  ⟨hl, fun ρ => max (t₁ ρ) (t₂ ρ), fun ρ => max_le (hb₁ ρ) (hb₂ ρ), fun p offs dst room o hr hblk =>
    ⟨ExprOK.mono_time (ok₁ p offs dst room o hr hblk) (fun _ => le_max_left _ _),
     ExprTouched.mono_time (ok₂ p offs dst room o hr hblk) (fun _ => le_max_right _ _)⟩⟩

section ExprTemplates

local notation "ET" => ExprTouched w M enc p
local notation "EOK" => ExprOK w M enc p
local notation "FP" => FramePre w enc
local macro "SR" hb:term:max dst:term:max j:term:max ch:term:max ρ:term:max c:term:max : term =>
  `(Repr w enc $hb (($c).data.regs regHp) ($c).data.mem _ (($ch).eval $ρ) (($c).data.mem (($c).data.regs regFp + ($dst + $j))))

theorem ExprTouched.unary {ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (offs : Slots) (dst room o la k : Nat)
    (tA tk : Env Γ → Nat) (hroom : 2 ≤ room) (hA : EOK o la a offs (dst + 1) (room - 1) tA) (hTA : ET o la a offs (dst + 1) (room - 1) tA)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hfin : ∀ ρ hb, AllSpec spec, BlockExitsTouched (spec := spec) w M p (o + la) k
      (fun c => FP ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧ SR hb dst 1 a ρ c) (fun c => c.data.regs regHp + tk ρ)) :
    ET o (la + k) e offs dst room (fun ρ => tA ρ + tk ρ) := fun ρ hb _ spec _ _ => by
  by_cases hE : exprFitsW w enc e ρ
  · obtain ⟨gC, hSC⟩ := hA ρ hb (spec := spec)
    have hSub : ∀ c, FP ρ offs hb dst room (tA ρ + tk ρ) c → FP ρ offs hb (dst + 1) (room - 1) (tA ρ) c := fun c hP =>
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    refine (blockExitsTouched_seq_of_left
      (hSC.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room (tA ρ + tk ρ) c ∧ exprFitsW w enc e ρ) (fun c h => ⟨h.1, hSub c h.2.1, hfits ρ hE⟩) (fun _ _ _ h => h) le_rfl)
      ((hTA ρ hb (spec := spec)).mono (Pre' := fun c => FP ρ offs hb dst room (tA ρ + tk ρ) c ∧ exprFitsW w enc e ρ) (fun c _ h => ⟨hSub c h.1, hfits ρ hE⟩) (fun _ _ _ => le_rfl))
      (hfin ρ hb (spec := spec)) (fun _ _ _ => by dsimp only; omega) ?_).toBlockTouched
    rintro c _ _ ⟨hP, hPc⟩ _ ⟨rfl, -, hd⟩; have hm := Mid.ofDisc hd; have hhp := hd.2.2.1
    exact ⟨⟨FramePre.mono_head (pre_of_mid hP (hm.widen (dst := dst) (room := room) (by omega) (by omega)) (by omega) le_rfl le_rfl) (by omega), hPc, disc_repr hd⟩, by dsimp only; omega⟩
  · exact .vacuous fun _ _ h => hE h.2

theorem genTouched_un {ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) {ga : Gen} {la ra rfin : Nat} {Xa Xfin : Env Γ → Nat}
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (k : Nat) (tk : Env Γ → Nat) (hA : GenOKT w M enc B ga la ra Xa a)
    (hrfin : 2 ≤ rfin) (hcost : ∀ ρ, B * a.cost + tk ρ ≤ B * e.cost + Xfin ρ) (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hfin : ∀ (p : Prog numRegs) offs dst room o, rfin ≤ room → BlockAt p (o + la) (fin offs dst (o + la)) → ∀ ρ hb, AllSpec spec,
      BlockExitsTouched (spec := spec) w M p (o + la) k (fun c => FP ρ offs hb dst room (tk ρ) c ∧ exprFitsW w enc e ρ ∧ SR hb dst 1 a ρ c) (fun c => c.data.regs regHp + tk ρ)) :
    GenTouched w M enc B (codeUn ga la fin) (la + k) (max rfin (ra + 1)) (fun ρ => Xa ρ + Xfin ρ) e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun ρ => tA ρ + tk ρ, fun ρ => by have := hbA ρ; have := hcost ρ; dsimp only; omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeUn] at hblk; obtain ⟨hAok, hAT⟩ := okA p offs (dst + 1) (room - 1) o (by omega) hblk.left
  exact ExprTouched.unary e a offs dst room o la k tA tk (by omega) hAok hAT hfits
    (hfin p offs dst room o (by omega) (blockAt_cast (o + la) hblk.right (by rw [hlA])))

theorem genTouched_un_simple {ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) {ga : Gen} {la ra rfin : Nat} {Xa Xfin : Env Γ → Nat}
    (fin : Slots → Nat → List (RAMInstr numRegs)) (k : Nat) (tk : Env Γ → Nat) (hA : GenOKT w M enc B ga la ra Xa a)
    (hrfin : 2 ≤ rfin) (hlen : ∀ offs dst, (fin offs dst).length = k) (hsimp : ∀ offs dst, isSimpleAll (fin offs dst) = true)
    (hcost : ∀ ρ, B * a.cost + tk ρ ≤ B * e.cost + Xfin ρ) (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (htch : ∀ offs dst room (ρ : Env Γ) (hb : Nat) (c : Cfg numRegs), rfin ≤ room → FP ρ offs hb dst room (tk ρ) c →
      exprFitsW w enc e ρ → SR hb dst 1 a ρ c → InstrsTouchedBelow (c.data.regs regHp + tk ρ) (fin offs dst) c) :
    GenTouched w M enc B (codeUn ga la (fun offs dst _ => fin offs dst)) (la + k) (max rfin (ra + 1)) (fun ρ => Xa ρ + Xfin ρ) e :=
  genTouched_un e a (fun offs dst _ => fin offs dst) k tk hA hrfin hcost hfits fun _ offs dst room _ hrf hblk ρ hb _ _ _ _ =>
    hlen offs dst ▸ simple_blockExitsTouched (fin offs dst) hblk (hsimp offs dst) fun c _ hc => htch offs dst room ρ hb c hrf hc.1 hc.2.1 hc.2.2

end ExprTemplates

@[expose] def InlineOp.OKT {O : Ops S} {o : O.Op} (w : Nat) (enc : Enc S) (B : Nat) (io : InlineOp O o) : Prop :=
  ∀ (M : RAMMacros) {Γ : List (Ty S)} (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat),
    GenOKT w M enc B ga la ra Xa a → GenOKT w M enc B (io.code ga la) (io.len la) (io.req ra) (fun ρ => Xa ρ + io.x (a.eval ρ)) (.op o a)

theorem InlineOp.OKT.of_OK {o : O.Op} {io : InlineOp O o} (hOK : io.OK w enc B)
    (hT : ∀ (M : RAMMacros) {Γ : List (Ty S)} (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat),
      GenOKT w M enc B ga la ra Xa a → GenTouched w M enc B (io.code ga la) (io.len la) (io.req ra) (fun ρ => Xa ρ + io.x (a.eval ρ)) (.op o a)) :
    InlineOp.OKT w enc B io := fun M _ a ga la ra Xa hA => GenOKT.of_genOK (hOK M a ga la ra Xa hA.toGenOK) (hT M a ga la ra Xa hA)

@[expose] def InlineTbl.OKT {O : Ops S} (w : Nat) (enc : Enc S) (B : Nat) (t : InlineTbl O) : Prop :=
  ∀ (o : O.Op) (io : InlineOp O o), t o = some io → InlineOp.OKT w enc B io

theorem InlineTbl.empty_OKT (O : Ops S) (w : Nat) (enc : Enc S) (B : Nat) : InlineTbl.OKT w enc B (fun _ => none : InlineTbl O) := fun _ _ h => by cases h
theorem InlineTbl.orElse_OKT {t₁ t₂ : InlineTbl O} (h₁ : InlineTbl.OKT w enc B t₁) (h₂ : InlineTbl.OKT w enc B t₂) :
    InlineTbl.OKT w enc B (t₁.orElse t₂) := fun o io h => by
  unfold InlineTbl.orElse at h; cases h1 : t₁ o with | some _ => rw [h1] at h; cases h; exact h₁ o _ h1 | none => rw [h1] at h; exact h₂ o io h

end ExprContracts

section ExtContracts

variable {S : Sig} {O : Ops S} (P : O.Op → Prop) (w : Nat) (M : RAMMacros) (enc : Enc S) (B : Nat)

local notation "gt" => GenOKT w M enc B

structure ExtOKOnT (E : ExtCode O) : Prop where
  findB_ok : ∀ {Γ t} K (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) gl ll rl Xl gq lq rq Xq,
    gt gl ll rl Xl l → gt gq lq rq Xq q →
    gt (E.findB K gl ll gq lq) (E.findBLen K ll lq) (E.findBReq K rl rq) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (.findB K l q)
  anyB_ok : ∀ {Γ t} K (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) gl ll rl Xl gq lq rq Xq,
    gt gl ll rl Xl l → gt gq lq rq Xq q →
    gt (E.anyB K gl ll gq lq) (E.anyBLen K ll lq) (E.anyBReq K rl rq) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (.anyB K l q)
  mapB_ok : ∀ {Γ t u} K (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u) gl ll rl Xl gf lf rf Xf,
    gt gl ll rl Xl l → gt gf lf rf Xf f →
    gt (E.mapB K gl ll gf lf) (E.mapBLen K ll lf) (E.mapBReq K rl rf) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (.mapB K l f)
  foldrB_ok : ∀ {Γ t u} K (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u)
    gl ll rl Xl gz lz rz Xz gf lf rf Xf, gt gl ll rl Xl l → gt gz lz rz Xz z → gt gf lf rf Xf f →
    gt (E.foldrB K gl ll gz lz gf lf) (E.foldrBLen K ll lz lf) (E.foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ))) (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)) (.foldrB K l z f)
  op_ok : ∀ {Γ} o (a : Expr O Γ (O.dom o)) ga la ra Xa, P o → gt ga la ra Xa a →
    gt (E.op o ga la) (E.opLen o la) (E.opReq o ra) (fun ρ => Xa ρ + E.opX o (a.eval ρ)) (.op o a)

end ExtContracts

section ExtLemmas

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S}

abbrev ExtOKT {O : Ops S} (w : Nat) (M : RAMMacros) (enc : Enc S) (B : Nat) (E : ExtCode O) : Prop :=
  ExtOKOnT (fun _ => True) w M enc B E

theorem ExtOKT.toOn {E : ExtCode O} (P : O.Op → Prop) (h : ExtOKT w M enc B E) : ExtOKOnT P w M enc B E :=
  ⟨h.findB_ok, h.anyB_ok, h.mapB_ok, h.foldrB_ok, fun o a ga la ra Xa _ ha => h.op_ok o a ga la ra Xa trivial ha⟩

theorem extOKOnT_withInlineE {P : O.Op → Prop} (E : ExtCode O) (t : InlineTbl O) (hE : ExtOKOnT P w M enc B E) (ht : InlineTbl.OKT w enc B t) :
    ExtOKOnT (fun o => t.Covers o ∨ P o) w M enc B (withInlineE E t) :=
  ⟨hE.findB_ok, hE.anyB_ok, hE.mapB_ok, hE.foldrB_ok, fun o a ga la ra Xa hP hA => by
    dsimp only [withInlineE]; cases h : t o with
    | some io => exact ht o io h M a ga la ra Xa hA | none => exact hE.op_ok o a ga la ra Xa (hP.resolve_left (not_not.mpr h)) hA⟩

theorem extOKOnT_withInlineE_covers (E : ExtCode O) (t : InlineTbl O) (hE : ExtOKOnT (fun _ => False) w M enc B E) (ht : InlineTbl.OKT w enc B t) :
    ExtOKOnT t.Covers w M enc B (withInlineE E t) :=
  let h := extOKOnT_withInlineE E t hE ht
  ⟨h.findB_ok, h.anyB_ok, h.mapB_ok, h.foldrB_ok, fun o a ga la ra Xa hc hA => h.op_ok o a ga la ra Xa (.inl hc) hA⟩

end ExtLemmas
end Computational.Proofs.WordRAM.Compile.Touched.Basic
