/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import

/-!
# Monotone-Ceiling Touched-Address Engine (`MonoPT` / `MonoInv`)

Proves `TouchedBelow (B c') c c'` where the ceiling `B c'` is evaluated at the **exit** state `c'`
rather than the entry state `c`. When `B` is monotone non-decreasing across steps/iterations (e.g.
bit-stream cursors `xS`, `xP`, bump allocator `regHp`), `while` loops require **zero** iteration
counters, **zero** termination measures, and **zero** `BitCodec`/list-indexing proofs; pairing the
resulting `MonoPT`/`MonoInv` with an existing `DetB` theorem discharges `BlockPostTouched` and
`BlockExitsTouched` in one line.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond)
open Computational.Proofs.WordRAM.RamLib.Run (runIn runInK runIn_eq_ite InR runIn_out runIn_sub
  runIn_some mem_support_obind mem_support_ramStep_of_ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrsTouchedBelow execs_touchedBelow runIn_some_mono_T runIn_simple_tail
  BlockTouched BlockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  runIn_jump_inv runIn_branch_inv condHolds_goto blockAt_iteCode_parts blockAt_while_parts
  isNoMemSimpleAll isSimpleAll_of_noMemSimpleAll noMemSimpleAll_instrsTouchedBelow
  execs_mem_of_noMemSimpleAll progPreserves execs_preserves allNoMemClosed noMemClosed_pt
  scrStraightCheck scrStraight_pt)

section BlockAtRaw

variable {r : Nat} {p : RAMProgram r}

theorem blockAt_rawIte_parts {o le lt tgt1 tgt2 : Nat} {cnd : RAMCond r}
    {e t : List (RAMInstr r)}
    (hb : BlockAt p o (.branch cnd tgt1 :: (e ++ .jump tgt2 :: t)))
    (hle : e.length = le) (ht1 : tgt1 = o + le + 2) (ht2 : tgt2 = o + (le + 2 + lt)) :
    p[o]? = some (.branch cnd (o + le + 2)) ∧
    BlockAt p (o + 1) e ∧
    p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))) ∧
    BlockAt p (o + le + 2) t := by
  subst hle; subst ht1; subst ht2
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + lt))] ++ t))) := hb
  refine ⟨hb'.left.singleton, hb'.right.left, hb'.right.right.left.singleton, ?_⟩
  simpa only [List.length_singleton, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    hb'.right.right.right

theorem blockAt_rawWhile_parts {o lb tgt : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    (hb : BlockAt p o (.branch cnd tgt :: (body ++ [.jump o])))
    (hlb : body.length = lb) (ht : tgt = o + lb + 2) :
    p[o]? = some (.branch cnd (o + lb + 2)) ∧
    BlockAt p (o + 1) body ∧
    p[o + 1 + lb]? = some (.jump o) := by
  subst hlb; subst ht
  exact blockAt_while_parts hb

end BlockAtRaw

section Core

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Exit-state ceiling postcondition + touchedness. -/
@[expose] def MonoPT (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (Post : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : RAMCfg r),
    c.pc = o → Pre c →
    some c' ∈ support (runIn (spec := spec) w M p o (o + len) T c) →
    c'.pc = o + len ∧ Post c c' ∧ TouchedBelow (B c') c c'

/-- Invariant-preserving monotone-ceiling specialization (`Inv c' ∧ B c ≤ B c'`). -/
abbrev MonoInv (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Inv : RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  MonoPT (spec := spec) w M p o len Inv (fun c c' => Inv c' ∧ B c ≤ B c') B

theorem MonoPT.len_eq {o len len' : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : MonoPT (spec := spec) w M p o len Pre Post B) (hlen : len = len') :
    MonoPT (spec := spec) w M p o len' Pre Post B := hlen ▸ h

theorem MonoPT.off_eq {o o' len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : MonoPT (spec := spec) w M p o len Pre Post B) (ho : o = o') :
    MonoPT (spec := spec) w M p o' len Pre Post B := ho ▸ h

theorem MonoPT.mono {o len : Nat} {Pre Pre' : RAMCfg r → Prop}
    {Post Post' : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : MonoPT (spec := spec) w M p o len Pre Post B)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c)
    (hPost : ∀ c c', c.pc = o → Pre' c → c'.pc = o + len → Post c c' → Post' c c')
    (hB : ∀ c c', c.pc = o → Pre' c → c'.pc = o + len → Post c c' → B c' ≤ B' c') :
    MonoPT (spec := spec) w M p o len Pre' Post' B' := by
  intro T c c' hpc hc hc'
  obtain ⟨hpc', hpst, ht⟩ := h T c c' hpc (hPre c hpc hc) hc'
  exact ⟨hpc', hPost c c' hpc hc hpc' hpst, ht.mono (hB c c' hpc hc hpc' hpst)⟩

theorem MonoPT.vacuous {o len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : ∀ c, c.pc = o → ¬ Pre c) :
    MonoPT (spec := spec) w M p o len Pre Post B :=
  fun _ c _ hpc hc _ => False.elim (h c hpc hc)

theorem MonoPT.nil (o : Nat) (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) :
    MonoPT (spec := spec) w M p o 0 Pre (fun c c' => c' = c ∧ Pre c') B := by
  intro T c c' hpc hc hc'
  rw [runIn_out w M p o (o + 0) T c (by simp only [InR]; omega)] at hc'
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
  rcases hc' with rfl
  exact ⟨by omega, ⟨rfl, hc⟩, TouchedBelow.refl (B c') c'⟩

theorem MonoInv.nil (o : Nat) (Inv : RAMCfg r → Prop) (B : RAMCfg r → Nat) :
    MonoInv (spec := spec) w M p o 0 Inv B :=
  (MonoPT.nil o Inv B).mono (fun _ _ h => h) (fun _ _ _ _ _ ⟨heq, hI⟩ => ⟨hI, heq ▸ le_rfl⟩)
    (fun _ _ _ _ _ _ => le_rfl)

theorem MonoPT.simple {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → SafeAll w is c →
      Post c (execs is c) ∧ InstrsTouchedBelow (B (execs is c)) is c) :
    MonoPT (spec := spec) w M p o is.length Pre Post B := by
  intro T c c' hpc hc hc'
  obtain ⟨hsafe, rfl⟩ := runIn_simple_tail w M p o T is o c c' le_rfl hpc hb hsimp hc'
  obtain ⟨hpst, hi⟩ := htch c hpc hc hsafe
  exact ⟨by simp [hpc], hpst, execs_touchedBelow hi⟩

theorem MonoInv.simple {o len : Nat} (is : List (RAMInstr r)) {Inv : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hsimp : isSimpleAll is = true := by decide)
    (hstep : ∀ c, c.pc = o → Inv c → SafeAll w is c →
      Inv (execs is c) ∧ B c ≤ B (execs is c) ∧ InstrsTouchedBelow (B (execs is c)) is c) :
    MonoInv (spec := spec) w M p o len Inv B := by
  subst hlen
  exact MonoPT.simple is hb hsimp fun c hpc hI hs =>
    let ⟨h1, h2, h3⟩ := hstep c hpc hI hs; ⟨⟨h1, h2⟩, h3⟩

theorem MonoInv.noMem {o len : Nat} (is : List (RAMInstr r)) {Inv : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hstep : ∀ c, Inv c → Inv (execs is c) ∧ B c ≤ B (execs is c)) :
    MonoInv (spec := spec) w M p o len Inv B :=
  MonoInv.simple is hb hlen (isSimpleAll_of_noMemSimpleAll hnm) fun c _ hI _ =>
    let ⟨h1, h2⟩ := hstep c hI
    ⟨h1, h2, noMemSimpleAll_instrsTouchedBelow (B (execs is c)) hnm c⟩

theorem MonoInv.noMemKeep {o len : Nat} (keep : Fin r → Bool) (is : List (RAMInstr r))
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves keep is = true := by decide)
    (hInv : ∀ c c', Inv c → c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → Inv c')
    (hB : ∀ c c', c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → B c ≤ B c') :
    MonoInv (spec := spec) w M p o len Inv B :=
  MonoInv.noMem is hb hlen hnm fun c hI =>
    ⟨hInv c (execs is c) hI (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves keep is c hkp),
     hB c (execs is c) (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves keep is c hkp)⟩

theorem MonoInv.noMemClosed {o len : Nat} (keep : Fin r → Bool) (code : List (RAMInstr r))
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o code) (hlen : code.length = len)
    (hnm : allNoMemClosed keep o (o + code.length) code = true)
    (hInv : ∀ c c', Inv c → c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → Inv c')
    (hB : ∀ c c', c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → B c ≤ B c') :
    MonoInv (spec := spec) w M p o len Inv B := by
  subst hlen
  intro T c c' hpc hI hc'
  obtain ⟨hpc', ⟨hm, hr⟩, ht⟩ := noMemClosed_pt (spec := spec) (w := w) (M := M) (B0 := B c')
    keep code hb hnm T c c' hpc trivial hc'
  exact ⟨hpc', ⟨hInv c c' hI hm hr, hB c c' hm hr⟩, ht⟩

theorem MonoPT.seq {o o2 la lb : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hA : MonoPT (spec := spec) w M p o la PreA PostA B)
    (hB : MonoPT (spec := spec) w M p o2 lb PreB PostB B)
    (ho2 : o + la = o2 := by omega)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o2 → PostA c c₁ → PreB c₁)
    (hmono : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → B c₁ ≤ B c₂)
    (hpost : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    MonoPT (spec := spec) w M p o (la + lb) PreA Post B := by
  subst ho2
  intro T c c₂ hpc hc hc₂
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c] at hc₂
  obtain ⟨c₁, hc₁, hc₂'⟩ := mem_support_obind hc₂
  obtain ⟨hpc₁, hpA, t1⟩ := hA T c c₁ hpc hc hc₁
  have hpreB := hmid c c₁ hpc hc hpc₁ hpA
  rw [runIn_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) T ⟨by omega, by omega⟩ c₁] at hc₂'
  obtain ⟨c₃, hc₃, hc₂''⟩ := mem_support_obind hc₂'
  obtain ⟨hpc₃, hpB, t2⟩ := hB T c₁ c₃ hpc₁ hpreB hc₃
  rw [runIn_out w M p o (o + (la + lb)) T c₃ (by simp only [InR]; omega)] at hc₂''
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₂''
  rcases hc₂'' with rfl
  exact ⟨by omega, hpost c c₁ c₂ hpc hc hpA hpB,
    (t1.mono (hmono c c₁ c₂ hpc hc hpA hpB)).trans t2⟩

theorem MonoInv.seq {o o2 la lb : Nat} {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hA : MonoInv (spec := spec) w M p o la Inv B)
    (hB : MonoInv (spec := spec) w M p o2 lb Inv B)
    (ho2 : o + la = o2 := by omega) :
    MonoInv (spec := spec) w M p o (la + lb) Inv B :=
  MonoPT.seq hA hB ho2 (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ h1 h2 => ⟨h2.1, le_trans h1.2 h2.2⟩)

theorem MonoInv.seqLen {o o2 la lb len : Nat} {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hA : MonoInv (spec := spec) w M p o la Inv B)
    (hB : MonoInv (spec := spec) w M p o2 lb Inv B)
    (ho2 : o + la = o2 := by omega) (hl : la + lb = len := by omega) :
    MonoInv (spec := spec) w M p o len Inv B :=
  (MonoInv.seq hA hB ho2).len_eq hl

theorem MonoPT.iteLe {o le lt : Nat} (cnd : RAMCond r) {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hPre_goto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hPost_goto : ∀ c c' pc₁ pc₂, Post (goto c pc₁) c' → Post c (goto c' pc₂))
    (hPost_gotoL : ∀ c c' pc₁, Post (goto c pc₁) c' → Post c c')
    (hB_goto : ∀ c pc', B c ≤ B (goto c pc'))
    (hE : MonoPT (spec := spec) w M p (o + 1) le
      (fun c => Pre c ∧ condHolds c cnd = false) Post B)
    (hT : MonoPT (spec := spec) w M p (o + le + 2) lt
      (fun c => Pre c ∧ condHolds c cnd = true) Post B) :
    MonoPT (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  intro T c c' hpc hP hc'
  have hR : InR o (o + (le + 2 + lt)) c.pc := by simp only [InR]; omega
  obtain ⟨-, -, hstep⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
  rw [hpc] at hstep
  cases hq : condHolds c cnd
  · simp only [hq, Bool.false_eq_true, ite_false] at hstep
    rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + le) T ⟨by omega, by omega⟩] at hstep
    obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
    obtain ⟨hpc₁, hpE, tE⟩ := hE T (goto c (o + 1)) c₁ rfl
      ⟨hPre_goto c (o + 1) hP, by rw [condHolds_goto, hq]⟩ hc₁
    have hR₁ : InR o (o + (le + 2 + lt)) c₁.pc := by simp only [InR]; omega
    obtain ⟨-, -, hjmp⟩ := runIn_jump_inv hR₁ (hpc₁ ▸ hj) hstep'
    rw [runIn_out w M p o (o + (le + 2 + lt)) T _ (by simp only [InR, goto]; omega)] at hjmp
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hjmp
    rcases hjmp with rfl
    exact ⟨rfl, hPost_goto c c₁ (o + 1) _ hpE,
      TouchedBelow.goto_right.2 ((TouchedBelow.goto_left.1 tE).mono (hB_goto c₁ _))⟩
  · simp only [hq, ite_true] at hstep
    rw [runIn_sub (spec := spec) w M p (a := o + le + 2) (b := (o + le + 2) + lt) T
      ⟨by omega, by omega⟩] at hstep
    obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
    obtain ⟨hpc₁, hpT, tT⟩ := hT T (goto c (o + le + 2)) c₁ rfl
      ⟨hPre_goto c _ hP, by rw [condHolds_goto, hq]⟩ hc₁
    rw [runIn_out w M p o (o + (le + 2 + lt)) T c₁ (by simp only [InR]; omega)] at hstep'
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hstep'
    rcases hstep' with rfl
    exact ⟨by omega, hPost_gotoL c c' _ hpT, TouchedBelow.goto_left.1 tT⟩

theorem MonoPT.ite {o le lt : Nat} (cnd : RAMCond r) {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hPre_goto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hPost_goto : ∀ c c' pc₁ pc₂, Post (goto c pc₁) c' → Post c (goto c' pc₂))
    (hPost_gotoL : ∀ c c' pc₁, Post (goto c pc₁) c' → Post c c')
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : MonoPT (spec := spec) w M p (o + 1) le
      (fun c => Pre c ∧ condHolds c cnd = false) Post B)
    (hT : MonoPT (spec := spec) w M p (o + le + 2) lt
      (fun c => Pre c ∧ condHolds c cnd = true) Post B) :
    MonoPT (spec := spec) w M p o (le + 2 + lt) Pre Post B :=
  MonoPT.iteLe cnd hbr hj hPre_goto hPost_goto hPost_gotoL (fun c pc' => (hB_goto c pc').symm.le) hE hT

theorem MonoPT.rawIte {o le lt tgt1 tgt2 : Nat} {cnd : RAMCond r} {e t : List (RAMInstr r)}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o (.branch cnd tgt1 :: (e ++ .jump tgt2 :: t)))
    (hle : e.length = le) (ht1 : tgt1 = o + le + 2) (ht2 : tgt2 = o + (le + 2 + lt))
    (hPre_goto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hPost_goto : ∀ c c' pc₁ pc₂, Post (goto c pc₁) c' → Post c (goto c' pc₂))
    (hPost_gotoL : ∀ c c' pc₁, Post (goto c pc₁) c' → Post c c')
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : BlockAt p (o + 1) e → MonoPT (spec := spec) w M p (o + 1) le
      (fun c => Pre c ∧ condHolds c cnd = false) Post B)
    (hT : BlockAt p (o + le + 2) t → MonoPT (spec := spec) w M p (o + le + 2) lt
      (fun c => Pre c ∧ condHolds c cnd = true) Post B) :
    MonoPT (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_rawIte_parts hb hle ht1 ht2
  exact MonoPT.ite cnd hbr hj hPre_goto hPost_goto hPost_gotoL hB_goto (hE hbE) (hT hbT)

theorem MonoInv.iteCond {o le lt : Nat} (cnd : RAMCond r) {Inv : RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : MonoPT (spec := spec) w M p (o + 1) le
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B)
    (hT : MonoPT (spec := spec) w M p (o + le + 2) lt
      (fun c => Inv c ∧ condHolds c cnd = true) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B :=
  MonoPT.ite cnd hbr hj hInv_goto
    (fun c c' pc₁ pc₂ ⟨hI, hB⟩ => ⟨hInv_goto c' pc₂ hI, by simpa only [hB_goto] using hB⟩)
    (fun c c' pc₁ ⟨hI, hB⟩ => ⟨hI, by simpa only [hB_goto] using hB⟩)
    hB_goto hE hT

theorem MonoInv.ite {o le lt : Nat} (cnd : RAMCond r) {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : MonoInv (spec := spec) w M p (o + 1) le Inv B)
    (hT : MonoInv (spec := spec) w M p (o + le + 2) lt Inv B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B :=
  MonoInv.iteCond cnd hbr hj hInv_goto hB_goto
    (hE.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
    (hT.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))

theorem MonoInv.iteCodeCond {p : RAMProgram numRegs} {o le lt : Nat}
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {Inv : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hle : e.length = le) (hlt : t.length = lt)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : BlockAt p (o + 1) e → MonoPT (spec := spec) w M p (o + 1) le
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B)
    (hT : BlockAt p (o + le + 2) t → MonoPT (spec := spec) w M p (o + le + 2) lt
      (fun c => Inv c ∧ condHolds c cnd = true) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B := by
  subst hle; subst hlt
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts hb
  exact MonoInv.iteCond cnd hbr hj hInv_goto hB_goto (hE hbE) (hT hbT)

theorem MonoInv.iteCode {p : RAMProgram numRegs} {o le lt : Nat}
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {Inv : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hle : e.length = le) (hlt : t.length = lt)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : BlockAt p (o + 1) e → MonoInv (spec := spec) w M p (o + 1) le Inv B)
    (hT : BlockAt p (o + le + 2) t → MonoInv (spec := spec) w M p (o + le + 2) lt Inv B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B := by
  subst hle; subst hlt
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts hb
  exact MonoInv.ite cnd hbr hj hInv_goto hB_goto (hE hbE) (hT hbT)

theorem MonoInv.rawIteCond {o le lt tgt1 tgt2 : Nat} {cnd : RAMCond r} {e t : List (RAMInstr r)}
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o (.branch cnd tgt1 :: (e ++ .jump tgt2 :: t)))
    (hle : e.length = le) (ht1 : tgt1 = o + le + 2) (ht2 : tgt2 = o + (le + 2 + lt))
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : BlockAt p (o + 1) e → MonoPT (spec := spec) w M p (o + 1) le
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B)
    (hT : BlockAt p (o + le + 2) t → MonoPT (spec := spec) w M p (o + le + 2) lt
      (fun c => Inv c ∧ condHolds c cnd = true) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B := by
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_rawIte_parts hb hle ht1 ht2
  exact MonoInv.iteCond cnd hbr hj hInv_goto hB_goto (hE hbE) (hT hbT)

theorem MonoInv.rawIte {o le lt tgt1 tgt2 : Nat} {cnd : RAMCond r} {e t : List (RAMInstr r)}
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o (.branch cnd tgt1 :: (e ++ .jump tgt2 :: t)))
    (hle : e.length = le) (ht1 : tgt1 = o + le + 2) (ht2 : tgt2 = o + (le + 2 + lt))
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hE : BlockAt p (o + 1) e → MonoInv (spec := spec) w M p (o + 1) le Inv B)
    (hT : BlockAt p (o + le + 2) t → MonoInv (spec := spec) w M p (o + le + 2) lt Inv B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B := by
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_rawIte_parts hb hle ht1 ht2
  exact MonoInv.ite cnd hbr hj hInv_goto hB_goto (hE hbE) (hT hbT)

/-- **Monotone-ceiling `while` loop combinator with exit condition and monotone `goto`**. -/
theorem MonoPT.whileLoopLe {o lb : Nat} (cnd : RAMCond r) {Inv : RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B c ≤ B (goto c pc'))
    (hBody : MonoPT (spec := spec) w M p (o + 1) lb
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoPT (spec := spec) w M p o (lb + 2) Inv
      (fun c c' => Inv c' ∧ B c ≤ B c' ∧ condHolds c' cnd = true) B := by
  intro T c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hpc hI hc'
    have hR : InR o (o + (lb + 2)) c.pc := by simp only [InR]; omega
    obtain ⟨_, ht1, hstep⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
    rw [hpc] at hstep
    cases hq : condHolds c cnd
    · simp only [hq, Bool.false_eq_true, ite_false] at hstep ht1
      rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := (o + 1) + lb) T ⟨by omega, by omega⟩] at hstep
      obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
      obtain ⟨hpc₁, ⟨hI₁, hB₁⟩, t1⟩ := hBody T (goto c (o + 1)) c₁ rfl
        ⟨hInv_goto c (o + 1) hI, by rw [condHolds_goto, hq]⟩ hc₁
      have htime₁ := (runIn_some w M p (o + 1) ((o + 1) + lb) T (goto c (o + 1)) c₁ hc₁).2
      have hR₁ : InR o (o + (lb + 2)) c₁.pc := by simp only [InR]; omega
      have hj' : p[c₁.pc]? = some (.jump o) := by
        rw [show c₁.pc = o + 1 + lb by omega]; exact hj
      obtain ⟨_, ht2, hjmp⟩ := runIn_jump_inv hR₁ hj' hstep'
      have hdec : T - (goto c₁ o).time < n := by
        subst h; simp only [goto] at ht1 htime₁ ht2 ⊢; omega
      obtain ⟨hpc', ⟨hI', hB₂, hcnd'⟩, t2⟩ := ih (T - (goto c₁ o).time) hdec (goto c₁ o) rfl c' rfl
        (hInv_goto c₁ o hI₁) hjmp
      have hB₁' : B c ≤ B c₁ := le_trans (hB_goto c _) hB₁
      have hB₂' : B c₁ ≤ B c' := le_trans (hB_goto c₁ _) hB₂
      exact ⟨hpc', ⟨hI', le_trans hB₁' hB₂', hcnd'⟩,
        ((TouchedBelow.goto_left.1 t1).mono hB₂').trans (TouchedBelow.goto_left.1 t2)⟩
    · simp only [hq, ite_true] at hstep
      have heq : o + lb + 2 = o + (lb + 2) := by omega
      rw [heq, runIn_out w M p o (o + (lb + 2)) T _ (by simp only [InR, goto]; omega)] at hstep
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hstep
      rcases hstep with rfl
      exact ⟨rfl, ⟨hInv_goto c _ hI, hB_goto c _, by rw [condHolds_goto, hq]⟩,
        TouchedBelow.goto_self (B (goto c _)) c _⟩

/-- **Monotone-ceiling `while` loop combinator with exit condition**: ZERO iteration counters, ZERO
termination measures, ZERO `BitCodec`/list proofs, and exposes `condHolds c' cnd = true` at exit. -/
theorem MonoPT.whileLoop {o lb : Nat} (cnd : RAMCond r) {Inv : RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hBody : MonoPT (spec := spec) w M p (o + 1) lb
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoPT (spec := spec) w M p o (lb + 2) Inv
      (fun c c' => Inv c' ∧ B c ≤ B c' ∧ condHolds c' cnd = true) B :=
  MonoPT.whileLoopLe cnd hbr hj hInv_goto (fun c pc' => (hB_goto c pc').symm.le) hBody

/-- **Monotone-ceiling `while` loop combinator**: ZERO iteration counters, ZERO termination
measures, ZERO `BitCodec`/list proofs! -/
theorem MonoInv.whileLoop {o lb : Nat} (cnd : RAMCond r) {Inv : RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hBody : MonoPT (spec := spec) w M p (o + 1) lb
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoInv (spec := spec) w M p o (lb + 2) Inv B :=
  (MonoPT.whileLoop cnd hbr hj hInv_goto hB_goto hBody).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ _ _ _ => le_rfl)

theorem MonoInv.rawWhileCond {o lb tgt : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o (.branch cnd tgt :: (body ++ [.jump o])))
    (hlb : body.length = lb) (ht : tgt = o + lb + 2)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hBody : BlockAt p (o + 1) body → MonoPT (spec := spec) w M p (o + 1) lb
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoInv (spec := spec) w M p o (lb + 2) Inv B := by
  obtain ⟨hbr, hbB, hj⟩ := blockAt_rawWhile_parts hb hlb ht
  exact MonoInv.whileLoop cnd hbr hj hInv_goto hB_goto (hBody hbB)

theorem MonoInv.rawWhile {o lb tgt : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o (.branch cnd tgt :: (body ++ [.jump o])))
    (hlb : body.length = lb) (ht : tgt = o + lb + 2)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B (goto c pc') = B c)
    (hBody : BlockAt p (o + 1) body → MonoInv (spec := spec) w M p (o + 1) lb Inv B) :
    MonoInv (spec := spec) w M p o (lb + 2) Inv B :=
  MonoInv.rawWhileCond hb hlb ht hInv_goto hB_goto fun hbB =>
    (hBody hbB).mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)

/-- Every `some c'` outcome of `runIn ... T c` satisfies `c'.time ≤ T` (given `c.time ≤ T`). -/
theorem runIn_time_le {lo hi T : Nat} :
    ∀ (c c' : RAMCfg r), some c' ∈ support (runIn (spec := spec) w M p lo hi T c) →
      c.time ≤ T → c'.time ≤ T := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc' hle
    rw [runIn_eq_ite] at hc'
    by_cases hR : InR lo hi c.pc
    · rw [ite_eq_left hR] at hc'
      by_cases hT : c.time < T
      · rw [ite_eq_left hT] at hc'
        obtain ⟨s, hs, hrun⟩ := (mem_support_bind_iff _ _ _).1 hc'
        cases s with
        | next c₁ =>
          simp only [runInK] at hrun
          split_ifs at hrun with hlt
          · exact ih (T - c₁.time) (by omega) c₁ rfl c' hrun
              (mem_support_ramStep_of_ramStepWithin w M T p c c₁ hs).2
          · simp at hrun
        | halt _ _ | fault => simp [runInK] at hrun
      · rw [ite_eq_right hT] at hc'; simp at hc'
    · rw [ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      rcases hc' with rfl; exact hle

theorem MonoInv.iteCodeLe {p : RAMProgram numRegs} {o le lt : Nat}
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {Inv : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (Templates.SpqrAssemble.iteCode cnd e t o))
    (hle : e.length = le) (hlt : t.length = lt)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B c ≤ B (goto c pc'))
    (hE : BlockAt p (o + 1) e → MonoInv (spec := spec) w M p (o + 1) le Inv B)
    (hT : BlockAt p (o + le + 2) t → MonoInv (spec := spec) w M p (o + le + 2) lt Inv B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B := by
  subst hle; subst hlt
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts hb
  exact MonoPT.iteLe cnd hbr hj hInv_goto
    (fun c c' pc₁ pc₂ ⟨hI, hB⟩ => ⟨hInv_goto c' pc₂ hI, le_trans (hB_goto c pc₁) (le_trans hB (hB_goto c' pc₂))⟩)
    (fun c c' pc₁ ⟨hI, hB⟩ => ⟨hI, le_trans (hB_goto c pc₁) hB⟩) hB_goto
    ((hE hbE).mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
    ((hT hbT).mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))

theorem MonoInv.iteCodeCondLe {p : RAMProgram numRegs} {o le lt : Nat}
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {Inv : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (Templates.SpqrAssemble.iteCode cnd e t o))
    (hle : e.length = le) (hlt : t.length = lt)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B c ≤ B (goto c pc'))
    (hE : BlockAt p (o + 1) e → MonoPT (spec := spec) w M p (o + 1) le
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B)
    (hT : BlockAt p (o + le + 2) t → MonoPT (spec := spec) w M p (o + le + 2) lt
      (fun c => Inv c ∧ condHolds c cnd = true) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoInv (spec := spec) w M p o (le + 2 + lt) Inv B := by
  subst hle; subst hlt
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts hb
  exact MonoPT.iteLe cnd hbr hj hInv_goto
    (fun c c' pc₁ pc₂ ⟨hI, hB⟩ => ⟨hInv_goto c' pc₂ hI, le_trans (hB_goto c pc₁) (le_trans hB (hB_goto c' pc₂))⟩)
    (fun c c' pc₁ ⟨hI, hB⟩ => ⟨hI, le_trans (hB_goto c pc₁) hB⟩) hB_goto (hE hbE) (hT hbT)

theorem MonoInv.rawWhileLe {o lb tgt : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o (.branch cnd tgt :: (body ++ [.jump o])))
    (hlb : body.length = lb) (ht : tgt = o + lb + 2)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B c ≤ B (goto c pc'))
    (hBody : BlockAt p (o + 1) body → MonoInv (spec := spec) w M p (o + 1) lb Inv B) :
    MonoInv (spec := spec) w M p o (lb + 2) Inv B := by
  obtain ⟨hbr, hbB, hj⟩ := blockAt_rawWhile_parts hb hlb ht
  exact (MonoPT.whileLoopLe cnd hbr hj hInv_goto hB_goto
    ((hBody hbB).mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ _ _ _ => le_rfl)

theorem MonoInv.rawWhileCondLe {o lb tgt : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    {Inv : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o (.branch cnd tgt :: (body ++ [.jump o])))
    (hlb : body.length = lb) (ht : tgt = o + lb + 2)
    (hInv_goto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hB_goto : ∀ c pc', B c ≤ B (goto c pc'))
    (hBody : BlockAt p (o + 1) body → MonoPT (spec := spec) w M p (o + 1) lb
      (fun c => Inv c ∧ condHolds c cnd = false) (fun c c' => Inv c' ∧ B c ≤ B c') B) :
    MonoInv (spec := spec) w M p o (lb + 2) Inv B := by
  obtain ⟨hbr, hbB, hj⟩ := blockAt_rawWhile_parts hb hlb ht
  exact (MonoPT.whileLoopLe cnd hbr hj hInv_goto hB_goto (hBody hbB)).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ _ _ _ => le_rfl)

/-- **Time-aware bridge from `MonoPT` + existing `DetB` → `BlockPostTouched`**: exposes
`c'.time ≤ c.time + t` so time-monotone ceilings `B(c) = B_base + K * (c.time - t0)` close without
any functional or loop invariants! -/
theorem MonoPT.toBPT_of_detB_time {o len t : Nat} {Pre PreM : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Post PostM : RAMCfg r → RAMCfg r → Prop}
    {BM B0 : RAMCfg r → Nat}
    (hg : DetB (spec := spec) w M p o len Pre g Post t)
    (hm : MonoPT (spec := spec) w M p o len PreM PostM BM)
    (hPre : ∀ c, c.pc = o → Pre c → PreM c)
    (hBound : ∀ c c', c.pc = o → Pre c → Post c c' → PostM c c' → c'.time ≤ c.time + t → BM c' ≤ B0 c) :
    BlockPostTouched (spec := spec) w M p o len Pre Post B0 := by
  intro T c c' hpc hc hc'
  have hc'' := runIn_some_mono_T w M p o (o + len) (le_max_left T (c.time + t)) c c' hc'
  rw [hg.run c ⟨hpc, hc⟩ _ (le_max_right T (c.time + t))] at hc''
  obtain ⟨⟨hpc', ⟨_, hpst⟩⟩, -⟩ := hg.post c ⟨hpc, hc⟩ c' hc''
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc''
  have hgt : some (g c) ∈ support (runIn (spec := spec) w M p o (o + len) (c.time + t) c) := by
    rw [hg.run c ⟨hpc, hc⟩ (c.time + t) le_rfl]; simp
  have htime : c'.time ≤ c.time + t :=
    hc'' ▸ runIn_time_le c (g c) hgt (Nat.le_add_right _ _)
  obtain ⟨_, hpM, htM⟩ := hm T c c' hpc (hPre c hpc hc) hc'
  exact ⟨hpc', hpst, htM.mono (hBound c c' hpc hc hpst hpM htime)⟩

/-- **Time-aware bridge from `MonoPT` + existing `DetB` → `BlockExitsTouched`**. -/
theorem MonoPT.toExitsTouched_of_detB_time {o len t : Nat} {Pre PreM : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Post PostM : RAMCfg r → RAMCfg r → Prop}
    {BM B0 : RAMCfg r → Nat}
    (hg : DetB (spec := spec) w M p o len Pre g Post t)
    (hm : MonoPT (spec := spec) w M p o len PreM PostM BM)
    (hPre : ∀ c, c.pc = o → Pre c → PreM c)
    (hBound : ∀ c c', c.pc = o → Pre c → Post c c' → PostM c c' → c'.time ≤ c.time + t → BM c' ≤ B0 c) :
    BlockExitsTouched (spec := spec) w M p o len Pre B0 :=
  (MonoPT.toBPT_of_detB_time hg hm hPre hBound).toBlockExitsTouched

/-- Lift any `BlockPostTouched` with constant bound `B0` to `MonoPT` when `B0 ≤ B c'`. -/
theorem MonoPT.of_bpt {o len B0 : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post (fun _ => B0))
    (hB : ∀ c c', c.pc = o → Pre c → c'.pc = o + len → Post c c' → B0 ≤ B c') :
    MonoPT (spec := spec) w M p o len Pre Post B := by
  intro T c c' hpc hc hc'
  obtain ⟨hpc', hp, ht⟩ := h T c c' hpc hc hc'
  exact ⟨hpc', hp, ht.mono (hB c c' hpc hc hpc' hp)⟩

/-- **Bridge from `MonoPT` + existing `DetB` → `BlockPostTouched`**. -/
theorem MonoPT.toBPT_of_detB {o len t : Nat} {Pre PreM : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Post PostM : RAMCfg r → RAMCfg r → Prop}
    {BM B0 : RAMCfg r → Nat}
    (hg : DetB (spec := spec) w M p o len Pre g Post t)
    (hm : MonoPT (spec := spec) w M p o len PreM PostM BM)
    (hPre : ∀ c, c.pc = o → Pre c → PreM c)
    (hBound : ∀ c c', c.pc = o → Pre c → Post c c' → PostM c c' → BM c' ≤ B0 c) :
    BlockPostTouched (spec := spec) w M p o len Pre Post B0 :=
  MonoPT.toBPT_of_detB_time hg hm hPre fun c c' hpc hc hp hm' _ => hBound c c' hpc hc hp hm'

/-- **Bridge from `MonoPT` + existing `DetB` → `BlockExitsTouched`**. -/
theorem MonoPT.toExitsTouched_of_detB {o len t : Nat} {Pre PreM : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Post PostM : RAMCfg r → RAMCfg r → Prop}
    {BM B0 : RAMCfg r → Nat}
    (hg : DetB (spec := spec) w M p o len Pre g Post t)
    (hm : MonoPT (spec := spec) w M p o len PreM PostM BM)
    (hPre : ∀ c, c.pc = o → Pre c → PreM c)
    (hBound : ∀ c c', c.pc = o → Pre c → Post c c' → PostM c c' → BM c' ≤ B0 c) :
    BlockExitsTouched (spec := spec) w M p o len Pre B0 :=
  (MonoPT.toBPT_of_detB hg hm hPre hBound).toBlockExitsTouched

/-- **Bridge from `MonoPT` + existing `DetB` → `BlockTouched`**. -/
theorem MonoPT.toBlockTouched_of_detB {o len t : Nat} {Pre PreM : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Post PostM : RAMCfg r → RAMCfg r → Prop}
    {BM B0 : RAMCfg r → Nat}
    (hg : DetB (spec := spec) w M p o len Pre g Post t)
    (hm : MonoPT (spec := spec) w M p o len PreM PostM BM)
    (hPre : ∀ c, c.pc = o → Pre c → PreM c)
    (hBound : ∀ c c', c.pc = o → Pre c → Post c c' → PostM c c' → BM c' ≤ B0 c) :
    BlockTouched (spec := spec) w M p o len Pre B0 :=
  (MonoPT.toBPT_of_detB hg hm hPre hBound).toBlockTouched

end Core

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono
