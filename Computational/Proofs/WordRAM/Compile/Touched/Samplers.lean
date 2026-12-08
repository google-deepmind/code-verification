/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.CompLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import

/-! # Touched-address sidecar: macro-free uniform samplers (`UnifSampRand`, `UnifSampRandAtomic`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Samplers

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface UniformSamplerTag SigCodec atomicSig AtomicBaseUnif)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll)
open Computational.Proofs.WordRAM.Compile.Compose (straight_det)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap fits_mono blockAt_app jspec_rand
  sixteen_mul_lt_two_pow sampBoolPre sampBoolSuf sampIdxZeroBlk sampIdxPosPre sampIdxPosSuf
  mem_support_sampleIndex_last)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (r6 wordsBlk wordsBlk_length randBasePre
  randBaseSuf randBaseBlk wstep wcfg wstep_regs_of_ne wstep_r4 WordsPre jspec_words pre_facts
  pre_safe UnifBaseRand unifSamplersR withUnifSampR unifSampCodeR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicCaps_budget64)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrsTouchedBelow InstrTouchedBelow execs_touchedBelow runIn_some_mono_T)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (mem_supportWhere_map
  mem_supportWhere_runInOrHalt_inl_iff none_mem_supportWhere_runIn_of_inr
  runInOrHalt_some_supportWhere_mono_T BlockExitsHaltTouchedWhere BlockHaltTouchedWhere
  simple_blockExitsHaltTouchedWhere simple_blockHaltTouchedWhere blockExitsHaltTouchedWhere_seq
  blockHaltTouchedWhere_seq PrimOKCHT)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT)

private theorem fne_of {a b : Fin numRegs} (h : Nat.beq a.val b.val = false) : a ≠ b :=
  fun e => by subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
local notation "fne" => fne_of rfl

local macro "samp_fast" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [InstrsTouchedBelow, InstrTouchedBelow, SafeAll, Safe, execs, exec, adv,
    RAMData.set, RAMBinOp.eval, Function.update_self, Function.update_of_ne, ne_eq,
    Fin.mk.injEq, Nat.reduceEqDiff, not_false_eq_true, and_self, and_true, true_and,
    r2, r3, r4, r5, r6, regFp, regHp, $ts,*])

section Blocks
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem blockExitsHaltTouchedWhere_of_jspec_total {r : Nat}
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len t : Nat} {α : Type} {Pre Pre' : RAMCfg r → Prop} {D : RAMCfg r → α → RAMCfg r → Prop}
    {F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))} {B : RAMCfg r → Nat}
    (hJ : JSpec (spec := spec) w M p o len Pre' D t F)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c ∧ none ∉ supportWhere P (F c))
    (hT : ∀ c v c', c.pc = o → Pre c → D c v c' → TouchedBelow (B c) c c') :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre B := by
  intro Td c res hpc hc hres; obtain ⟨hpre', hnn⟩ := hPre c hpc hc
  cases res with
  | inl c' =>
    have hc'' := runIn_some_mono_T w M p o (o + len) (le_max_left Td (c.time + t)) c c'
      (supportWhere_subset_support P _ ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) Td c c').1 hres))
    rw [hJ.run c hpc hpre' _ (le_max_right Td (c.time + t)), support_map] at hc''
    obtain ⟨_ | ⟨v, c''⟩, ho', he⟩ := hc''; · cases he
    simp only [Option.map_some, Option.some.injEq] at he; subst he
    obtain ⟨hpc', -, hD⟩ := hJ.post c hpc hpre' v c'' ho'
    exact ⟨fun _ h => by cases h; exact hpc', hT c v c'' hpc hc hD⟩
  | inr oc =>
    exfalso
    have hnone := none_mem_supportWhere_runIn_of_inr P w M p o (o + len) _ c
      (runInOrHalt_some_supportWhere_mono_T P w M p o (o + len) (le_max_left Td (c.time + t)) c (.inr oc) hres)
    rw [hJ.run c hpc hpre' _ (le_max_right Td (c.time + t)), mem_supportWhere_map] at hnone
    obtain ⟨_ | ⟨_, _⟩, ho', he⟩ := hnone; · exact hnn ho'
    cases he

private theorem randConstPreSuf_haltTouched (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w u : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o dst : Nat}
    (suf : List (RAMInstr numRegs)) (d : Fin numRegs) (hsimpS : isSimpleAll suf = true)
    (hdFp : d ≠ regFp) (hdHp : d ≠ regHp) (huFit : Fits w u)
    (hblk : BlockAt p o ([.const r2 u] ++ [.rand d r2] ++ suf))
    (htchS : ∀ c, c.data.regs regFp + dst < c.data.regs regHp →
      InstrsTouchedBelow (c.data.regs regHp) suf c) :
    BlockHaltTouchedWhere (spec := spec) P w M p o (1 + (1 + suf.length))
      (fun c => c.data.regs regFp + dst < c.data.regs regHp) (fun c => c.data.regs regHp) := by
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk (rfl : ([RAMInstr.const r2 u] ++ [RAMInstr.rand d r2]).length = 2)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 rfl
  have h1S := block_mono (straight_det (spec := spec) (w := w) (M := M) [.const r2 u] hb1)
    (Pre' := fun c => c.data.regs regFp + dst < c.data.regs regHp)
    (Post' := fun c c₁ => c₁ = execs [.const r2 u] c ∧ c.data.regs regFp + dst < c.data.regs regHp)
    (fun _ _ _ => ⟨huFit, trivial⟩) (fun _ _ _ h _ hq => ⟨hq.1, h⟩) le_rfl
  have jR := jspec_rand (spec := spec) (w := w) (M := M) d r2 u hb2.singleton
  have h2S := block_mono jR.toBlockSpec
    (Pre' := fun c₁ => (c₁.data.regs r2 = u ∧ Fits w u) ∧ c₁.data.regs regFp + dst < c₁.data.regs regHp)
    (Post' := fun c₁ c₂ => ∃ v : Fin (u + 1), c₂ = adv c₁ (c₁.data.set d v.val) c₁.touched)
    (fun _ _ h => h.1) (fun _ _ _ _ _ ⟨v, _, hc₂⟩ => ⟨v, hc₂⟩) le_rfl
  have h23 := blockExitsHaltTouchedWhere_seq (B := fun c₁ => c₁.data.regs regHp) h2S
    (blockExitsHaltTouchedWhere_of_jspec_total P jR
      (fun _ _ h => ⟨h.1, fun hn => by have := supportWhere_subset_support P _ hn; simp at this⟩)
      (fun c _ _ _ _ hc' => hc' ▸ TouchedBelow.adv_same _ c _)).toBlockHaltTouchedWhere
    (simple_blockExitsHaltTouchedWhere (B := fun c₂ => c₂.data.regs regHp) suf
      (by simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using hb3) hsimpS (fun c₂ _ hc₂ => htchS c₂ hc₂))
    (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ ⟨_, hfd₁⟩ _ _ ⟨_, hc₂⟩ => by
      subst hc₂
      exact ⟨by simpa only [adv, RAMData.set, Function.update_of_ne hdFp.symm, Function.update_of_ne hdHp.symm] using hfd₁,
        by simp only [adv, RAMData.set, Function.update_of_ne hdHp.symm, le_rfl]⟩)
  exact blockHaltTouchedWhere_seq h1S
    (simple_blockHaltTouchedWhere (B := fun c => c.data.regs regHp) [.const r2 u] hb1 rfl (fun _ _ _ => ⟨trivial, trivial⟩))
    h23 (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ hfd _ _ ⟨hc₁, _⟩ => hc₁ ▸ ⟨⟨⟨by samp_fast [], huFit⟩, by samp_fast []; exact hfd⟩, by samp_fast [le_rfl]⟩)

private theorem wcfg_touchedBelow : ∀ (cs ds : List Nat) (c : RAMCfg numRegs) {B : Nat},
    List.Forall₂ (· ≤ ·) ds cs → c.data.regs r6 = 1 →
    c.data.regs r4 + cs.length ≤ B → TouchedBelow B c (wcfg cs ds c)
  | [], [], c, _, _, _, _ => TouchedBelow.refl _ c
  | cap :: cs, d :: ds, c, B, List.Forall₂.cons _ hrest, h6, hB => by
    simp only [List.length_cons] at hB
    have h4B : c.data.regs r4 < B := by omega
    have t1 : TouchedBelow B c (wstep cap d c) :=
      (TouchedBelow.of_eq (c' := adv (execs [.const r3 cap] c)
        ((execs [.const r3 cap] c).data.set r5 d) (execs [.const r3 cap] c).touched) rfl).trans
        (execs_touchedBelow (by samp_fast []; exact h4B))
    exact t1.trans (wcfg_touchedBelow cs ds (wstep cap d c) (B := B) hrest
      (by rw [wstep_regs_of_ne cap d c r6 fne fne fne, h6]) (by rw [wstep_r4 cap d c h6]; omega))

private theorem randBaseBlk_haltTouched (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w n : Nat} {caps : List Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o dst : Nat}
    (hw : 1 ≤ w) (hnFit : Fits w n) (hcapsFit : ∀ y ∈ caps, Fits w y)
    (hblk : BlockAt p o (randBaseBlk n caps dst)) :
    BlockHaltTouchedWhere (spec := spec) P w M p o (5 + 4 * caps.length + 4)
      (fun c => c.data.regs regFp + dst < c.data.regs regHp ∧ Fits w (c.data.regs regHp + 1 + caps.length))
      (fun c => c.data.regs regHp + (5 + 4 * caps.length + 4)) := by
  have h1Fit : Fits w 1 := Nat.one_lt_two_pow (by omega)
  obtain ⟨hb12, hb3⟩ := blockAt_app (b₁ := randBasePre n ++ wordsBlk caps) hblk
    (by simp only [List.length_append, randBasePre, List.length_cons, List.length_nil, wordsBlk_length] :
      (randBasePre n ++ wordsBlk caps).length = 5 + 4 * caps.length)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 (rfl : (randBasePre n).length = 5)
  let Pre0 : RAMCfg numRegs → Prop := fun c => c.data.regs regFp + dst < c.data.regs regHp ∧ Fits w (c.data.regs regHp + 1 + caps.length)
  let Pre1 : RAMCfg numRegs → Prop := fun c₁ => WordsPre w caps c₁ ∧ c₁.data.regs regFp + dst < c₁.data.regs regHp ∧ c₁.data.regs r4 = c₁.data.regs regHp + 1
  have h1S := block_mono (straight_det (spec := spec) (w := w) (M := M) (randBasePre n) hb1)
    (Pre' := Pre0) (Post' := fun c c₁ => c₁ = execs (randBasePre n) c ∧ Pre0 c)
    (fun c _ hc => pre_safe n c hnFit h1Fit (fits_mono hc.2 (by omega))) (fun _ _ _ h _ hq => ⟨hq.1, h⟩) le_rfl
  have jW := jspec_words (spec := spec) (w := w) (M := M) caps (o + 5) hb2
  have h2S := block_mono jW.toBlockSpec (Pre' := Pre1)
    (Post' := fun c₁ c₂ => (∃ ds, List.Forall₂ (· ≤ ·) ds caps ∧ c₂ = wcfg caps ds c₁) ∧ Pre1 c₁)
    (fun _ _ hc => hc.1) (fun _ _ _ h _ ⟨ds, _, hds, hc₂⟩ => ⟨⟨ds, hds, hc₂⟩, h⟩) le_rfl
  have h23 := blockExitsHaltTouchedWhere_seq (B := fun c₁ => c₁.data.regs regHp + 1 + caps.length) h2S
    (blockExitsHaltTouchedWhere_of_jspec_total P jW
      (fun _ _ hc₁ => ⟨hc₁.1, fun hn => by have := supportWhere_subset_support P _ hn; simp at this⟩)
      (fun c₁ ds _ _ hc₁ ⟨hds, hc₂⟩ => hc₂ ▸ wcfg_touchedBelow caps ds c₁ hds hc₁.1.1 (by rw [hc₁.2.2]))).toBlockHaltTouchedWhere
    (simple_blockExitsHaltTouchedWhere (Pre := fun c₂ => c₂.data.regs regFp + dst < c₂.data.regs regHp)
      (B := fun c₂ => c₂.data.regs regHp) (randBaseSuf dst) (by simpa only [Nat.add_assoc] using hb3) rfl
      (fun _ _ hc₂ => by samp_fast [randBaseSuf]; exact hc₂))
    (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun c₁ _ _ hc₁ _ _ ⟨⟨ds, hds, hc₂⟩, _⟩ => by
      subst hc₂; obtain ⟨w1, w2, -⟩ := UnifSampRand.wcfg_facts caps ds c₁ hds hc₁.1.1
      exact ⟨by rw [w1, w2]; exact hc₁.2.1, by rw [w2]; omega⟩)
  have hAll := blockHaltTouchedWhere_seq (B := fun c => c.data.regs regHp + (5 + 4 * caps.length + 4))
    h1S (simple_blockHaltTouchedWhere (B := fun c => c.data.regs regHp + 1) (randBasePre n) hb1 rfl
      (fun _ _ _ => by samp_fast [randBasePre]; exact Nat.lt_succ_self _))
    h23 (fun _ _ h => h) (fun _ _ _ => by omega) (fun c _ _ hc _ _ ⟨hc₁, _⟩ => hc₁ ▸ by
      obtain ⟨p1, p2, -, p4, p5, -⟩ := pre_facts n c
      exact ⟨⟨⟨p4, by rw [p5]; exact hc.2, hcapsFit⟩, by rw [p1, p2]; exact hc.1, by rw [p5, p2]⟩, by rw [p2]; omega⟩)
  rw [show (randBasePre n).length = 5 from rfl, show (randBaseSuf dst).length = 4 from rfl] at hAll
  simpa only [Nat.add_assoc, Pre0] using hAll
end Blocks

section RandSamplers
variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
  [∀ b, SampleableType (S.den (f b))] {ι : Type} {T : OracleSpec ι} {w : Nat}

private theorem unifSampCodeR_okHT {O : Ops S} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B : Nat} {M : RAMMacros} (R : UnifBaseRand f w) (A : AnsPred I) (hw : 35 ≤ w) (hB : 6 ≤ B)
    (htB : ∀ b, 5 + 4 * (R.caps b).length + 4 ≤ B * cost b) (hI : I.smp = unifSamplersR cost R) :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := sEnc) (A := A) B (unifSampCodeR R hI) := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, encQ, decQ, qCost, smp⟩; dsimp only at hI; subst hI
  let I₀ : Iface S T := { fwdU, uCost, Tag, dom, cod, enc := encQ, dec := decQ, qCost, smp := unifSamplersR cost R }
  intro s; rcases s with _ | (_ | k) | b
  · refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_boolR R I₀ (by omega) hB)
      (fun _ => ⟨fun _ => 6, fun _ _ => by show 6 ≤ B * 1; omega, fun _ _ dst _ _ hroom hblk _ _ => ?_⟩)
    dsimp only [unifSampCodeR, UnifSampRand.unifSampCodeROf] at hroom
    exact (randConstPreSuf_haltTouched (dst := dst) P (sampBoolSuf dst) r3 rfl fne fne (Nat.one_lt_two_pow (by omega)) hblk
      (fun _ hc => by samp_fast [sampBoolSuf]; exact hc)).mono
      (fun _ _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; omega) (fun _ _ _ => by dsimp only; omega)
  · refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_index_zeroR R I₀ (by omega))
      (fun _ => ⟨fun _ => 4, fun _ _ => le_trans (by omega : 4 ≤ B * 1) (Nat.mul_le_mul_left B (Nat.succ_pos _)),
        fun _ _ dst _ _ hroom hblk _ _ => (simple_blockHaltTouchedWhere (spec := wireSpec (withUnifSampR cost R I₀))
          (P := P) (w := w) (M := M) (Pre := fun c => c.data.regs regFp + dst < c.data.regs regHp + 4)
          (B := fun c => c.data.regs regHp + 4) (sampIdxZeroBlk dst) hblk rfl
          (fun _ _ hc => by samp_fast [sampIdxZeroBlk]; exact hc)).mono
          (fun _ _ hc => by dsimp only [unifSampCodeR, UnifSampRand.unifSampCodeROf] at hroom; obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; omega) (fun _ _ _ => le_rfl)⟩)
  · refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_index_succR R I₀ k (by omega))
      (fun _ => ⟨fun _ => 5, fun _ _ => le_trans (by omega : 5 ≤ B * 1) (Nat.mul_le_mul_left B (Nat.succ_pos _)),
        fun _ _ dst _ _ hroom hblk ρ _ => ?_⟩)
    dsimp only [unifSampCodeR, UnifSampRand.unifSampCodeROf] at hroom
    by_cases hcf : compFitsW w sEnc A (Comp.sample (O := O) (I := withUnifSampR cost R I₀) (UniformSamplerTag.index (k + 1)) (.var .zero)) ρ
    · have hkFit : Fits w k := hcf.2 k (mem_support_sampleIndex_last k)
      have hmin : min k (wordCap w) = k := by unfold wordCap; unfold Fits at hkFit; omega
      exact (randConstPreSuf_haltTouched (dst := dst) P (sampIdxPosSuf dst) r2 rfl fne fne hkFit
        (by dsimp only [unifSampCodeR, UnifSampRand.unifSampCodeROf, UnifSampRand.unifSampGenR, UnifSamp.sampIdxPosBlk, sampIdxPosPre] at hblk; rwa [hmin] at hblk) (fun _ hc => by samp_fast [sampIdxPosSuf]; exact hc)).mono
        (fun _ _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; omega) (fun _ _ _ => by dsimp only; omega)
    · exact fun _ _ _ ⟨_, _, hc⟩ _ => absurd hc hcf
  · refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_baseR R I₀ hw b (htB b))
      (fun _ => ⟨fun _ => 5 + 4 * (R.caps b).length + 4, fun _ _ => htB b, fun _ _ _ _ _ hroom hblk _ _ => ?_⟩)
    dsimp only [unifSampCodeR, UnifSampRand.unifSampCodeROf] at hroom
    have hn512 := R.len_le b; have h16w := sixteen_mul_lt_two_pow hw
    exact (randBaseBlk_haltTouched P (by omega) (by unfold Fits; omega) (R.caps_fit b) hblk).mono
      (fun _ _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, hfit, -⟩, -⟩ := hc; dsimp only at hfit; exact ⟨by omega, fits_mono hfit (by omega)⟩)
      (fun _ _ _ => le_rfl)

theorem atomicSampCodeR_ok35HT' {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {qc : BitCodec (Σ g : I.Tag, (I.dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} (A : AnsPred I) (hw : 64 ≤ w)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    @SampCodeOKHT _ O _ _ I qc ac w M sEnc A P 35 (atomicSampCodeR w (by omega) hI) :=
  letI := qc; letI := ac
  unifSampCodeR_okHT P _ A (by omega) (by omega) (atomicCaps_budget64 hw) hI
end RandSamplers

end Computational.Proofs.WordRAM.Compile.Touched.Samplers
