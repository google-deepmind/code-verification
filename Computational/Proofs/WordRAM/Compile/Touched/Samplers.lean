/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.CompLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs

/-!
# Touched-address sidecar: uniform samplers (`UnifSamp`, `UnifSampRand`, `UnifSampRandAtomic`)

Untrusted, strictly additive sidecar (`Compile/Touched/Samplers.lean`).

Proves halt-aware answer-restricted touched-address contracts (`PrimOKCHT P` and `SampCodeOKHT P`
for **every** answer predicate `P`, since sampler blocks perform zero `.query` or `.halt` steps)
for:

* **Macro-backed uniform samplers** (`Compile/UnifSamp`):
  `primOKCHT_index_zero`, `primOKCHT_index_succ`, `primOKCHT_bool`, `primOKCHT_base`,
  `unifSampCode_okHT`, `atomicSampCode_okHT`, `atomicSampCode_ok35HT`, `atomicSampCode_ok35HT'`.
* **Macro-free word-by-word uniform samplers** (`Compile/UnifSampRand` & `UnifSampRandAtomic`):
  `primOKCHT_index_zeroR`, `primOKCHT_index_succR`, `primOKCHT_boolR`, `primOKCHT_baseR`,
  `unifSampCodeR_okHT`, `atomicSampCodeR_okHT`, `atomicSampCodeR_ok35HT`, `atomicSampCodeR_ok35HT'`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Samplers

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits
  wordsFor packBits)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Env Iface UniformSamplerTag unifSamplers SigCodec
  atomicSig AtomicBaseUnif atomicBaseSamplers)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_encode encode_length)
open Computational.Proofs.WordRAM.RamLib.Run (runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv macroCfg)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots ValFitsW wireSpec
  AnsPred)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll)
open Computational.Proofs.WordRAM.Compile.Compose (straight_det)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap fits_mono blockAt_app jspec_rand
  jspec_macro_samp wordsFor_zero sixteen_mul_lt_two_pow baseOutWU tBaseU baseOutWU_le_sixteen
  baseOutWU_le_tBaseU sampBoolPre sampBoolSuf sampBoolBlk sampIdxZeroBlk sampIdxPosPre
  sampIdxPosSuf sampIdxPosBlk sampBasePre sampBaseSuf sampBaseBlk mem_support_sampleIndex_last
  UnifBaseEnc UnifBaseSampImpl withUnifSamp unifSampCode atomicBaseEnc atomic_tBaseU_le_mul
  atomicSampCode)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (r6 randWordBlk wordsBlk wordsBlk_length
  randBasePre randBaseSuf randBaseBlk randBaseBlk_length' wstep wcfg wstep_regs_of_ne wstep_r4
  WordsPre jspec_words pre_facts pre_safe suf_safe UnifBaseRand unifSamplersR withUnifSampR
  unifSampCodeR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicCaps_budget atomicCaps_budget64)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrsTouchedBelow execs_touchedBelow macroCfg_touchedBelow runIn_some_mono_T)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt
  mem_supportWhere_map mem_supportWhere_runInOrHalt_inl_iff none_mem_supportWhere_runIn_of_inr
  runInOrHalt_some_supportWhere_mono_T BlockExitsHaltTouchedWhere BlockHaltTouchedWhere
  blockExitsHaltTouchedWhere_of_det simple_blockExitsHaltTouchedWhere simple_blockHaltTouchedWhere
  blockExitsHaltTouchedWhere_seq blockHaltTouchedWhere_seq CompHaltTouchedWhere PrimOKCHT)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT)

/-! ## 1. Total `JSpec` bridge (`none ∉ support (F c)` → `BlockExitsHaltTouchedWhere P`) -/

section JSpecBridge

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- **Total `JSpec` bridge**: any `JSpec` whose model `F c` avoids `none` on `supportWhere P`
cannot halt internally on `supportWhere P`, and every normal `.inl c'` exit satisfies `D c v c'`
for some `v`, immediately discharging `BlockExitsHaltTouchedWhere P`. -/
theorem blockExitsHaltTouchedWhere_of_jspec_total
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len t : Nat} {α : Type}
    {Pre Pre' : RAMCfg r → Prop} {D : RAMCfg r → α → RAMCfg r → Prop}
    {F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hJ : JSpec (spec := spec) w M p o len Pre' D t F)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c ∧ none ∉ supportWhere P (F c))
    (hT : ∀ c v c', c.pc = o → Pre c → D c v c' → TouchedBelow (B c) c c') :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre B := by
  intro Td c res hpc hc hres
  obtain ⟨hpre', hnn⟩ := hPre c hpc hc
  cases res with
  | inl c' =>
    have hc'_w := (mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) Td c c').1 hres
    have hc' := supportWhere_subset_support P _ hc'_w
    have hc'' := runIn_some_mono_T w M p o (o + len) (le_max_left Td (c.time + t)) c c' hc'
    rw [hJ.run c hpc hpre' _ (le_max_right Td (c.time + t)), support_map] at hc''
    obtain ⟨o', ho', he⟩ := hc''
    rcases o' with _ | ⟨v, c''⟩
    · cases he
    · simp only [Option.map_some, Option.some.injEq] at he
      obtain rfl : c'' = c' := he
      obtain ⟨hpc', -, hD⟩ := hJ.post c hpc hpre' v c'' ho'
      exact ⟨fun _ h => by cases h; exact hpc', hT c v c'' hpc hc hD⟩
  | inr oc =>
    exfalso
    have hres' := runInOrHalt_some_supportWhere_mono_T P w M p o (o + len)
      (le_max_left Td (c.time + t)) c (.inr oc) hres
    have hnone := none_mem_supportWhere_runIn_of_inr P w M p o (o + len) _ c hres'
    rw [hJ.run c hpc hpre' _ (le_max_right Td (c.time + t)), mem_supportWhere_map] at hnone
    obtain ⟨o', ho', he⟩ := hnone
    rcases o' with _ | ⟨_, _⟩
    · exact hnn ho'
    · cases he

/-- Single `.rand d s` instruction (`BlockExitsHaltTouchedWhere P` for every `P`): `.rand` touches
no memory addresses (`c'.touched = c.touched`). -/
theorem rand_blockExitsHaltTouchedWhere
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (d s : Fin numRegs) (u : Nat) (hrand : p[o]? = some (.rand d s)) (B : RAMCfg numRegs → Nat) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o 1
      (fun c => c.data.regs s = u ∧ Fits w u) B :=
  blockExitsHaltTouchedWhere_of_jspec_total P (jspec_rand d s u hrand)
    (fun c _ hc => ⟨hc, fun hn => by
      have := supportWhere_subset_support P _ hn
      simp at this⟩)
    (fun c v c' _ _ hc' => by subst hc'; exact TouchedBelow.adv_same _ c _)

end JSpecBridge

/-! ## 2. Block-level `BlockHaltTouchedWhere P` for the 5 sampler blocks -/

section BlockTouched

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- `sampIdxZeroBlk dst` (4 simple instructions, stores only `fp + dst`). -/
theorem sampIdxZeroBlk_haltTouched
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o dst : Nat} {B : RAMCfg numRegs → Nat}
    (hblk : BlockAt p o (sampIdxZeroBlk dst)) :
    BlockHaltTouchedWhere (spec := spec) P w M p o 4
      (fun c => c.data.regs regFp + dst < B c) B :=
  simple_blockHaltTouchedWhere (spec := spec) (P := P) (w := w) (M := M) (B := B)
    (Pre := fun c => c.data.regs regFp + dst < B c) (sampIdxZeroBlk dst) hblk rfl
    (fun c _ hc => by
      simp +decide [sampIdxZeroBlk, InstrsTouchedBelow, Basic.InstrTouchedBelow, exec,
        RAMData.set, RAMBinOp.eval, hc])

/-- `sampIdxPosBlk w k dst` (`sampIdxPosPre w k ++ [.rand r2 r2] ++ sampIdxPosSuf dst`, 5
instructions, stores only `fp + dst < c.data.regs regHp`). -/
theorem sampIdxPosBlk_haltTouched
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w k : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o dst : Nat}
    (hkFit : Fits w k) (hblk : BlockAt p o (sampIdxPosBlk w k dst)) :
    BlockHaltTouchedWhere (spec := spec) P w M p o 5
      (fun c => c.data.regs regFp + dst < c.data.regs regHp)
      (fun c => c.data.regs regHp) := by
  have hmin : min k (wordCap w) = k := by
    unfold wordCap; unfold Fits at hkFit; omega
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk
    (by rfl : (sampIdxPosPre w k ++ [RAMInstr.rand r2 r2]).length = 2)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 (by rfl : (sampIdxPosPre w k).length = 1)
  have hrand : p[o + 1]? = some (.rand r2 r2) := hb2.singleton
  have h1S := block_mono (straight_det (spec := spec) (w := w) (M := M) (sampIdxPosPre w k) hb1)
    (Pre' := fun c => c.data.regs regFp + dst < c.data.regs regHp)
    (Post' := fun c c₁ => c₁ = execs (sampIdxPosPre w k) c ∧
      c.data.regs regFp + dst < c.data.regs regHp)
    (fun _ _ _ => by simp +decide [sampIdxPosPre, hmin, SafeAll, Safe, hkFit])
    (fun _ _ _ h _ hq => ⟨hq.1, h⟩) le_rfl
  have h1T : BlockHaltTouchedWhere (spec := spec) P w M p o 1
      (fun c => c.data.regs regFp + dst < c.data.regs regHp)
      (fun c => c.data.regs regHp) :=
    simple_blockHaltTouchedWhere (B := fun c => c.data.regs regHp) (sampIdxPosPre w k) hb1 rfl
      (fun _ _ _ => by simp +decide [sampIdxPosPre, InstrsTouchedBelow, Basic.InstrTouchedBelow])
  have h2S := block_mono (jspec_rand (spec := spec) (w := w) (M := M) r2 r2 k hrand).toBlockSpec
    (Pre' := fun c₁ => (c₁.data.regs r2 = k ∧ Fits w k) ∧
      c₁.data.regs regFp + dst < c₁.data.regs regHp)
    (Post' := fun c₁ c₂ => ∃ v : Fin (k + 1), c₂ = adv c₁ (c₁.data.set r2 v.val) c₁.touched)
    (fun _ _ h => h.1) (fun _ _ _ _ _ ⟨v, _, hc₂⟩ => ⟨v, hc₂⟩) le_rfl
  have h2T := (rand_blockExitsHaltTouchedWhere (spec := spec) P (w := w) (M := M) r2 r2 k hrand
    (fun c₁ => c₁.data.regs regHp)).toBlockHaltTouchedWhere.mono
    (Pre₂ := fun c₁ => (c₁.data.regs r2 = k ∧ Fits w k) ∧
      c₁.data.regs regFp + dst < c₁.data.regs regHp)
    (fun _ _ h => h.1) (fun _ _ _ => le_rfl)
  have h3T : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + 1 + 1) 3
      (fun c₂ => c₂.data.regs regFp + dst < c₂.data.regs regHp)
      (fun c₂ => c₂.data.regs regHp) :=
    simple_blockExitsHaltTouchedWhere (B := fun c₂ => c₂.data.regs regHp) (sampIdxPosSuf dst)
      (by simpa [Nat.add_assoc] using hb3) rfl
      (fun c₂ _ hc₂ => by
        simp +decide [sampIdxPosSuf, InstrsTouchedBelow, Basic.InstrTouchedBelow, exec,
          RAMData.set, RAMBinOp.eval, hc₂])
  have h23 : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + 1) (1 + 3)
      (fun c₁ => (c₁.data.regs r2 = k ∧ Fits w k) ∧
        c₁.data.regs regFp + dst < c₁.data.regs regHp)
      (fun c₁ => c₁.data.regs regHp) :=
    blockExitsHaltTouchedWhere_seq h2S h2T h3T
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c₁ c₂ _ ⟨_, hfd₁⟩ _ _ ⟨_, hc₂⟩ => by
        subst hc₂
        exact ⟨by simpa +decide [adv, RAMData.set, regFp, regHp, r2] using hfd₁,
          by simp +decide [adv, RAMData.set, regHp, r2]⟩)
  exact blockHaltTouchedWhere_seq h1S h1T h23 (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ hfd _ _ ⟨hc₁, _⟩ => by
      subst hc₁
      refine ⟨⟨⟨?_, hkFit⟩, ?_⟩, ?_⟩
      · simp +decide [sampIdxPosPre, hmin, execs, exec, RAMData.set]
      · simpa +decide [sampIdxPosPre, execs, exec, RAMData.set, regFp, regHp, r2] using hfd
      · simp +decide [sampIdxPosPre, execs, exec, RAMData.set, regHp, r2])

/-- `sampBoolBlk dst` (`sampBoolPre ++ [.rand r3 r2] ++ sampBoolSuf dst`, 6 instructions, stores
only `fp + dst < c.data.regs regHp`). -/
theorem sampBoolBlk_haltTouched
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o dst : Nat}
    (hw : 1 ≤ w) (hblk : BlockAt p o (sampBoolBlk dst)) :
    BlockHaltTouchedWhere (spec := spec) P w M p o 6
      (fun c => c.data.regs regFp + dst < c.data.regs regHp)
      (fun c => c.data.regs regHp) := by
  have h1Fit : Fits w 1 := Nat.one_lt_two_pow (by omega)
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk
    (by rfl : (sampBoolPre ++ [RAMInstr.rand r3 r2]).length = 2)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 (by rfl : sampBoolPre.length = 1)
  have hrand : p[o + 1]? = some (.rand r3 r2) := hb2.singleton
  have h1S := block_mono (straight_det (spec := spec) (w := w) (M := M) sampBoolPre hb1)
    (Pre' := fun c => c.data.regs regFp + dst < c.data.regs regHp)
    (Post' := fun c c₁ => c₁ = execs sampBoolPre c ∧
      c.data.regs regFp + dst < c.data.regs regHp)
    (fun _ _ _ => by simp +decide [sampBoolPre, SafeAll, Safe, h1Fit])
    (fun _ _ _ h _ hq => ⟨hq.1, h⟩) le_rfl
  have h1T : BlockHaltTouchedWhere (spec := spec) P w M p o 1
      (fun c => c.data.regs regFp + dst < c.data.regs regHp)
      (fun c => c.data.regs regHp) :=
    simple_blockHaltTouchedWhere (B := fun c => c.data.regs regHp) sampBoolPre hb1 rfl
      (fun _ _ _ => by simp +decide [sampBoolPre, InstrsTouchedBelow, Basic.InstrTouchedBelow])
  have h2S := block_mono (jspec_rand (spec := spec) (w := w) (M := M) r3 r2 1 hrand).toBlockSpec
    (Pre' := fun c₁ => (c₁.data.regs r2 = 1 ∧ Fits w 1) ∧
      c₁.data.regs regFp + dst < c₁.data.regs regHp)
    (Post' := fun c₁ c₂ => ∃ v : Fin 2, c₂ = adv c₁ (c₁.data.set r3 v.val) c₁.touched)
    (fun _ _ h => h.1) (fun _ _ _ _ _ ⟨v, _, hc₂⟩ => ⟨v, hc₂⟩) le_rfl
  have h2T := (rand_blockExitsHaltTouchedWhere (spec := spec) P (w := w) (M := M) r3 r2 1 hrand
    (fun c₁ => c₁.data.regs regHp)).toBlockHaltTouchedWhere.mono
    (Pre₂ := fun c₁ => (c₁.data.regs r2 = 1 ∧ Fits w 1) ∧
      c₁.data.regs regFp + dst < c₁.data.regs regHp)
    (fun _ _ h => h.1) (fun _ _ _ => le_rfl)
  have h3T : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + 1 + 1) 4
      (fun c₂ => c₂.data.regs regFp + dst < c₂.data.regs regHp)
      (fun c₂ => c₂.data.regs regHp) :=
    simple_blockExitsHaltTouchedWhere (B := fun c₂ => c₂.data.regs regHp) (sampBoolSuf dst)
      (by simpa [Nat.add_assoc] using hb3) rfl
      (fun c₂ _ hc₂ => by
        simp +decide [sampBoolSuf, InstrsTouchedBelow, Basic.InstrTouchedBelow, exec,
          RAMData.set, RAMBinOp.eval, hc₂])
  have h23 : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + 1) (1 + 4)
      (fun c₁ => (c₁.data.regs r2 = 1 ∧ Fits w 1) ∧
        c₁.data.regs regFp + dst < c₁.data.regs regHp)
      (fun c₁ => c₁.data.regs regHp) :=
    blockExitsHaltTouchedWhere_seq h2S h2T h3T
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c₁ c₂ _ ⟨_, hfd₁⟩ _ _ ⟨_, hc₂⟩ => by
        subst hc₂
        exact ⟨by simpa +decide [adv, RAMData.set, regFp, regHp, r3] using hfd₁,
          by simp +decide [adv, RAMData.set, regHp, r3]⟩)
  exact blockHaltTouchedWhere_seq h1S h1T h23 (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ hfd _ _ ⟨hc₁, _⟩ => by
      subst hc₁
      refine ⟨⟨⟨?_, h1Fit⟩, ?_⟩, ?_⟩
      · simp +decide [sampBoolPre, execs, exec, RAMData.set]
      · simpa +decide [sampBoolPre, execs, exec, RAMData.set, regFp, regHp, r2] using hfd
      · simp +decide [sampBoolPre, execs, exec, RAMData.set, regHp, r2])

/-- One word step `wstep cap d c` touches only `c.data.regs r4`. -/
theorem wstep_touchedBelow {B : Nat} (cap d : Nat) {c : RAMCfg numRegs}
    (h4 : c.data.regs r4 < B) :
    TouchedBelow B c (wstep cap d c) := by
  unfold wstep
  refine (TouchedBelow.of_eq (c' := adv (execs [.const r3 cap] c)
    ((execs [.const r3 cap] c).data.set r5 d)
    (execs [.const r3 cap] c).touched) rfl).trans ?_
  refine execs_touchedBelow ?_
  simp +decide [InstrsTouchedBelow, Basic.InstrTouchedBelow, adv, exec, RAMData.set, h4]

/-- Unrolled word loop `wcfg cs ds c` touches only `[c.data.regs r4, c.data.regs r4 + cs.length)`. -/
theorem wcfg_touchedBelow : ∀ (cs ds : List Nat) (c : RAMCfg numRegs) {B : Nat},
    List.Forall₂ (· ≤ ·) ds cs → c.data.regs r6 = 1 →
    c.data.regs r4 + cs.length ≤ B →
    TouchedBelow B c (wcfg cs ds c)
  | [], [], c, _, _, _, _ => TouchedBelow.refl _ c
  | cap :: cs, d :: ds, c, B, List.Forall₂.cons _ hrest, h6, hB => by
      simp only [List.length_cons] at hB
      have t1 := wstep_touchedBelow (B := B) cap d (c := c) (by omega)
      have e4 := wstep_regs_of_ne cap d c r6 (by decide) (by decide) (by decide)
      have e5 := wstep_r4 cap d c h6
      have t2 := wcfg_touchedBelow cs ds (wstep cap d c) (B := B) hrest (by rw [e4, h6])
        (by rw [e5]; omega)
      exact t1.trans t2

/-- Macro-free `randBaseBlk n caps dst` (`randBasePre n ++ wordsBlk caps ++ randBaseSuf dst`,
`5 + 4 * caps.length + 4` instructions): stores `hp`, `[hp + 1, hp + 1 + caps.length)`, and
`fp + dst`, all strictly below `hp + (5 + 4 * caps.length + 4)`. -/
theorem randBaseBlk_haltTouched
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w n : Nat} {caps : List Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o dst : Nat}
    (hw : 1 ≤ w) (hnFit : Fits w n) (hcapsFit : ∀ y ∈ caps, Fits w y)
    (hblk : BlockAt p o (randBaseBlk n caps dst)) :
    BlockHaltTouchedWhere (spec := spec) P w M p o (5 + 4 * caps.length + 4)
      (fun c => c.data.regs regFp + dst < c.data.regs regHp ∧
        Fits w (c.data.regs regHp + 1 + caps.length))
      (fun c => c.data.regs regHp + (5 + 4 * caps.length + 4)) := by
  have h1Fit : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have hblk' : BlockAt p o ((randBasePre n ++ wordsBlk caps) ++ randBaseSuf dst) := hblk
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk'
    (by rw [List.length_append, wordsBlk_length]; rfl :
      (randBasePre n ++ wordsBlk caps).length = 5 + 4 * caps.length)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 (rfl : (randBasePre n).length = 5)
  let Pre0 : RAMCfg numRegs → Prop := fun c =>
    c.data.regs regFp + dst < c.data.regs regHp ∧ Fits w (c.data.regs regHp + 1 + caps.length)
  have h1S := block_mono (straight_det (spec := spec) (w := w) (M := M) (randBasePre n) hb1)
    (Pre' := Pre0) (Post' := fun c c₁ => c₁ = execs (randBasePre n) c ∧ Pre0 c)
    (fun c _ hc => pre_safe n c hnFit h1Fit (fits_mono hc.2 (by omega)))
    (fun _ _ _ h _ hq => ⟨hq.1, h⟩) le_rfl
  have h1T : BlockHaltTouchedWhere (spec := spec) P w M p o 5 Pre0
      (fun c => c.data.regs regHp + 1) :=
    simple_blockHaltTouchedWhere (B := fun c => c.data.regs regHp + 1) (randBasePre n) hb1 rfl
      (fun c _ _ => by
        simp +decide [randBasePre, InstrsTouchedBelow, Basic.InstrTouchedBelow, exec,
          RAMData.set])
  let Pre1 : RAMCfg numRegs → Prop := fun c₁ =>
    WordsPre w caps c₁ ∧ c₁.data.regs regFp + dst < c₁.data.regs regHp ∧
    c₁.data.regs r4 = c₁.data.regs regHp + 1
  have jW := jspec_words (spec := spec) (w := w) (M := M) caps (o + 5) hb2
  have h2S := block_mono jW.toBlockSpec
    (Pre' := Pre1)
    (Post' := fun c₁ c₂ => (∃ ds, List.Forall₂ (· ≤ ·) ds caps ∧ c₂ = wcfg caps ds c₁) ∧ Pre1 c₁)
    (fun _ _ hc => hc.1)
    (fun _ _ _ h _ ⟨ds, _, hds, hc₂⟩ => ⟨⟨ds, hds, hc₂⟩, h⟩) le_rfl
  have h2T : BlockHaltTouchedWhere (spec := spec) P w M p (o + 5) (4 * caps.length) Pre1
      (fun c₁ => c₁.data.regs regHp + 1 + caps.length) :=
    (blockExitsHaltTouchedWhere_of_jspec_total P jW
      (fun c₁ _ hc₁ => ⟨hc₁.1, fun hn => by
        have := supportWhere_subset_support P _ hn
        simp at this⟩)
      (fun c₁ ds c₂ _ hc₁ ⟨hds, hc₂⟩ => by
        subst hc₂
        exact wcfg_touchedBelow caps ds c₁ hds hc₁.1.1 (by rw [hc₁.2.2]))).toBlockHaltTouchedWhere
  have h3T : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + 5 + 4 * caps.length) 4
      (fun c₂ => c₂.data.regs regFp + dst < c₂.data.regs regHp)
      (fun c₂ => c₂.data.regs regHp) :=
    simple_blockExitsHaltTouchedWhere (B := fun c₂ => c₂.data.regs regHp) (randBaseSuf dst)
      (by simpa [Nat.add_assoc] using hb3) rfl
      (fun c₂ _ hc₂ => by
        simp +decide [randBaseSuf, InstrsTouchedBelow, Basic.InstrTouchedBelow, exec,
          RAMData.set, RAMBinOp.eval, hc₂])
  have h23 : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + 5)
      (4 * caps.length + 4) Pre1
      (fun c₁ => c₁.data.regs regHp + 1 + caps.length) :=
    blockExitsHaltTouchedWhere_seq h2S h2T h3T
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c₁ c₂ _ hc₁ _ _ ⟨⟨ds, hds, hc₂⟩, _⟩ => by
        subst hc₂
        obtain ⟨w1, w2, -⟩ := UnifSampRand.wcfg_facts caps ds c₁ hds hc₁.1.1
        exact ⟨by rw [w1, w2]; exact hc₁.2.1, by rw [w2]; omega⟩)
  have hAll := blockHaltTouchedWhere_seq
    (B := fun c => c.data.regs regHp + (5 + 4 * caps.length + 4))
    h1S h1T h23 (fun _ _ h => h) (fun _ _ _ => by omega)
    (fun c c₁ _ hc _ _ ⟨hc₁, _⟩ => by
      subst hc₁
      obtain ⟨p1, p2, -, p4, p5, -⟩ := pre_facts n c
      refine ⟨⟨⟨p4, by rw [p5]; exact hc.2, hcapsFit⟩, by rw [p1, p2]; exact hc.1,
        by rw [p5, p2]⟩, by rw [p2]; omega⟩)
  have hpreL : (randBasePre n).length = 5 := rfl
  rw [hpreL] at hAll
  simpa only [Nat.add_assoc, Pre0] using hAll

end BlockTouched

/-! ## 3. `PrimOKCHT` and `SampCodeOKHT` for `UnifSamp` (macro-backed) -/

section MacroSamplers

variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
  [∀ b, SampleableType (S.den (f b))] {ι : Type} {T : OracleSpec ι}

/-- `PrimOKCHT P` for `.index 0` (any `P`). -/
theorem primOKCHT_index_zero {O : Ops S} (I : Iface S T)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSamp f cost I)).Domain,
      (wireSpec (withUnifSamp f cost I)).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (hB : 4 ≤ B) :
    PrimOKCHT (O := O) (I := withUnifSamp f cost I) P w M sEnc A
      (fun _ dst _ => sampIdxZeroBlk dst) 4 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.index 0) (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost (UniformSamplerTag.index 0)) := by
  refine PrimOKCHT.of_primOKC (UnifSamp.primOKC_index_zero I hB) (fun Δ => ⟨fun _ => 4, ?_, ?_⟩)
  · intro _ _
    show 4 ≤ B * (_root_.ReductionDsl.bits 0 + 1)
    calc 4 ≤ B * 1 := by omega
      _ ≤ B * (_root_.ReductionDsl.bits 0 + 1) := Nat.mul_le_mul_left B (by omega)
  intro p offs dst room o hroom hblk ρ hb
  exact (sampIdxZeroBlk_haltTouched P hblk).mono
    (fun c _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; dsimp only; omega)
    (fun _ _ _ => le_rfl)

/-- `PrimOKCHT P` for `.index (k + 1)` (any `P`). -/
theorem primOKCHT_index_succ {O : Ops S} (I : Iface S T) (k : Nat)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSamp f cost I)).Domain,
      (wireSpec (withUnifSamp f cost I)).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (hB : 5 ≤ B) :
    PrimOKCHT (O := O) (I := withUnifSamp f cost I) P w M sEnc A
      (fun _ dst _ => sampIdxPosBlk w k dst) 5 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.index (k + 1))
        (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost (UniformSamplerTag.index (k + 1))) := by
  refine PrimOKCHT.of_primOKC (UnifSamp.primOKC_index_succ I k hB) (fun Δ => ⟨fun _ => 5, ?_, ?_⟩)
  · intro _ _
    show 5 ≤ B * (_root_.ReductionDsl.bits (k + 1) + 1)
    calc 5 ≤ B * 1 := by omega
      _ ≤ B * (_root_.ReductionDsl.bits (k + 1) + 1) := Nat.mul_le_mul_left B (by omega)
  intro p offs dst room o hroom hblk ρ hb
  let cm : Comp O (withUnifSamp f cost I) (Ty.unit :: Δ) .nat :=
    Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.index (k + 1)) (.var .zero)
  by_cases hcf : compFitsW w sEnc A cm ρ
  · have hkFit : Fits w k := hcf.2 k (mem_support_sampleIndex_last k)
    exact (sampIdxPosBlk_haltTouched P hkFit hblk).mono
      (fun c _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; omega)
      (fun _ _ _ => by dsimp only; omega)
  · intro Td c res ⟨_, _, hc⟩ _
    exact absurd hc hcf

/-- `PrimOKCHT P` for `.bool` (any `P`). -/
theorem primOKCHT_bool {O : Ops S} (I : Iface S T)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSamp f cost I)).Domain,
      (wireSpec (withUnifSamp f cost I)).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (hw : 1 ≤ w) (hB : 6 ≤ B) :
    PrimOKCHT (O := O) (I := withUnifSamp f cost I) P w M sEnc A
      (fun _ dst _ => sampBoolBlk dst) 6 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) UniformSamplerTag.bool (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost UniformSamplerTag.bool) := by
  refine PrimOKCHT.of_primOKC (UnifSamp.primOKC_bool I hw hB)
    (fun Δ => ⟨fun _ => 6, fun _ _ => by show 6 ≤ B * 1; omega, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  exact (sampBoolBlk_haltTouched P hw hblk).mono
    (fun c _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; omega)
    (fun _ _ _ => by dsimp only; omega)

/-- `PrimOKCHT P` for `.base b` (`sampBaseBlk`, any `P`). -/
theorem primOKCHT_base {O : Ops S} (I : Iface S T)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSamp f cost I)).Domain,
      (wireSpec (withUnifSamp f cost I)).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (E : UnifBaseEnc f)
    (impl : UnifBaseSampImpl f cost w M) (hw : 35 ≤ w) (b : Bs)
    (htB : tBaseU w (E.bitLen b) (cost b) ≤ B * cost b) :
    PrimOKCHT (O := O) (I := withUnifSamp f cost I) P w M sEnc A
      (fun _ dst _ => sampBaseBlk w (impl.id b) dst) 9 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.base b) (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost (UniformSamplerTag.base b)) := by
  refine PrimOKCHT.of_primOKC (UnifSamp.primOKC_base I E impl hw b htB)
    (fun Δ => ⟨fun _ => tBaseU w (E.bitLen b) (cost b), fun _ _ => htB, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  have hw0 : 0 < w := by omega
  have hmax : max w 1 = w := Nat.max_eq_left (by omega)
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have h16w : 16 * w < 2 ^ w := sixteen_mul_lt_two_pow hw
  have hout16 : baseOutWU w (E.bitLen b) ≤ 16 := baseOutWU_le_sixteen hw (E.len_le b)
  have houtT : baseOutWU w (E.bitLen b) ≤ tBaseU w (E.bitLen b) (cost b) :=
    baseOutWU_le_tBaseU w _ _
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk
    (by rfl : (sampBasePre ++ [RAMInstr.macro (impl.id b) r2 r3 r2 r4]).length = 3)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 (by rfl : sampBasePre.length = 2)
  have hmac : p[o + 2]? = some (.macro (impl.id b) r2 r3 r2 r4) := hb2.singleton
  let encF (y : S.den (f b)) : List Bool :=
    @BitCodec.encode _ ((Ty.base (S := S) (f b)).wordCodec w) y
  have hpackLen_y : ∀ y : S.den (f b),
      (packBits w (encF y)).length = baseOutWU w (E.bitLen b) := by
    intro y
    have hyWF : (Ty.base (S := S) (f b)).WFits (max w 1) y := by
      rw [hmax]; change Fits w (sEnc (f b) y).length; rw [E.len_eq]
      have := E.len_le b; unfold Fits; omega
    have hp := packBits_encode w (Ty.base (S := S) (f b)) y hyWF
    rw [hmax] at hp
    rw [hp]
    change ((sEnc (f b) y).length :: packBits w (sEnc (f b) y)).length = _
    rw [List.length_cons, packBits_length hw0, E.len_eq]
    simp only [baseOutWU]; omega
  have hencLen_y : ∀ y : S.den (f b),
      (encF y).length = baseOutWU w (E.bitLen b) * w := by
    intro y
    have hl := encode_length w (Ty.base (S := S) (f b)) y
    have hwLen : ((Ty.base (S := S) (f b)).wordEnc w y).length = baseOutWU w (E.bitLen b) := by
      change ((sEnc (f b) y).length :: packBits w (sEnc (f b) y)).length = _
      rw [List.length_cons, packBits_length hw0, E.len_eq]
      simp only [baseOutWU]; omega
    simpa only [hmax, hwLen] using hl
  let cm : Comp O (withUnifSamp f cost I) (Ty.unit :: Δ) (.base (f b)) :=
    Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.base b) (.var .zero)
  let Pre0 : RAMCfg numRegs → Prop := fun c =>
    FramePre w sEnc ρ offs hb dst room (tBaseU w (E.bitLen b) (cost b)) c ∧
      compFitsW w sEnc A cm ρ
  let Pre1 : RAMCfg numRegs → Prop := fun c₁ => ∃ c, Pre0 c ∧ c₁ = execs sampBasePre c
  let tMac := 1 + cost b + baseOutWU w (E.bitLen b)
  have h1S := block_mono (straight_det (spec := wireSpec (withUnifSamp f cost I)) (w := w)
    (M := M) sampBasePre hb1)
    (Pre' := Pre0) (Post' := fun c c₁ => c₁ = execs sampBasePre c ∧ Pre0 c)
    (fun _ _ _ => by simp +decide [sampBasePre, SafeAll, Safe, h0Fit])
    (fun _ _ _ h _ hq => ⟨hq.1, h⟩) le_rfl
  have h1T : BlockHaltTouchedWhere (spec := wireSpec (withUnifSamp f cost I)) P w M p o 2 Pre0
      (fun c => c.data.regs regHp + tBaseU w (E.bitLen b) (cost b)) :=
    simple_blockHaltTouchedWhere (B := fun c => c.data.regs regHp + tBaseU w (E.bitLen b) (cost b))
      sampBasePre hb1 rfl
      (fun _ _ _ => by simp +decide [sampBasePre, InstrsTouchedBelow, Basic.InstrTouchedBelow])
  have j2 := jspec_macro_samp (spec := wireSpec (withUnifSamp f cost I)) (w := w) (M := M)
    (impl.id b) tMac (by simp only [tMac]; omega)
    ($ᵗ (S.den (f b))) encF hmac (impl.run b)
    (Pre := Pre1) (fun c₁ ⟨c, hpre0, hc₁⟩ => by
      subst hc₁
      obtain ⟨⟨-, -, -, _, _, hfit, -⟩, -⟩ := hpre0
      have hr2 : (execs sampBasePre c).data.regs r2 = c.data.regs regHp := by
        simp +decide [sampBasePre, execs, exec, RAMData.set]
      have hr3 : (execs sampBasePre c).data.regs r3 = 0 := by
        simp +decide [sampBasePre, execs, exec, RAMData.set]
      refine ⟨hr3, by rw [hr2]; exact fits_mono hfit (by omega), fun y _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rw [hencLen_y y]
        unfold Fits
        exact lt_of_le_of_lt (Nat.mul_le_mul_right w hout16) h16w
      · rw [hr2, hpackLen_y y]
        exact fits_mono hfit (by omega)
      · rw [hpackLen_y y]
        have := impl.cost_le b
        simp only [tMac]; omega)
  have h2S := j2.toBlockSpec
  have h2T : BlockHaltTouchedWhere (spec := wireSpec (withUnifSamp f cost I)) P w M p (o + 2) 1
      Pre1 (fun c₁ => c₁.data.regs r2 + baseOutWU w (E.bitLen b)) :=
    (blockExitsHaltTouchedWhere_of_jspec_total P j2
      (fun c₁ _ hc₁ => ⟨hc₁, fun hn => by
        have := supportWhere_subset_support P _ hn
        simp at this⟩)
      (fun c₁ y c₂ _ ⟨c, _, hc₁⟩ ⟨_, hc₂⟩ => by
        subst hc₁; subst hc₂
        refine macroCfg_touchedBelow (Or.inl ?_) (Or.inr ?_)
        · have hr3 : (execs sampBasePre c).data.regs r3 = 0 := by
            simp +decide [sampBasePre, execs, exec, RAMData.set]
          rw [hr3]; exact wordsFor_zero w
        · rw [hpackLen_y y])).toBlockHaltTouchedWhere
  have h3T : BlockExitsHaltTouchedWhere (spec := wireSpec (withUnifSamp f cost I)) P w M p
      (o + 2 + 1) 6 (fun c₂ => c₂.data.regs regFp + dst < c₂.data.regs r2)
      (fun c₂ => c₂.data.regs r2) :=
    simple_blockExitsHaltTouchedWhere (B := fun c₂ => c₂.data.regs r2) (sampBaseSuf w dst)
      (by simpa [Nat.add_assoc] using hb3) rfl
      (fun c₂ _ hc₂ => by
        simp +decide [sampBaseSuf, InstrsTouchedBelow, Basic.InstrTouchedBelow, exec,
          RAMData.set, RAMBinOp.eval, hc₂])
  have h23 : BlockExitsHaltTouchedWhere (spec := wireSpec (withUnifSamp f cost I)) P w M p
      (o + 2) (1 + 6) Pre1 (fun c₁ => c₁.data.regs r2 + baseOutWU w (E.bitLen b)) :=
    blockExitsHaltTouchedWhere_seq h2S h2T h3T (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c₁ c₂ _ ⟨c, hpre0, hc₁⟩ _ _ ⟨y, _, _, hc₂⟩ => by
        subst hc₁; subst hc₂
        obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hpre0
        have hlt : c.data.regs regFp + dst < c.data.regs regHp := by omega
        refine ⟨?_, ?_⟩
        · simpa +decide [sampBasePre, macroCfg, execs, exec, RAMData.set, regFp, regHp, r2, r4]
            using hlt
        · simp +decide [sampBasePre, macroCfg, execs, exec, RAMData.set, r2, r4])
  exact blockHaltTouchedWhere_seq h1S h1T h23 (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ hpre0 _ _ ⟨hc₁, _⟩ => by
      subst hc₁
      refine ⟨⟨c, hpre0, rfl⟩, ?_⟩
      have : baseOutWU w (E.bitLen b) ≤ tBaseU w (E.bitLen b) (cost b) := houtT
      have hr2 : (execs sampBasePre c).data.regs r2 = c.data.regs regHp := by
        simp +decide [sampBasePre, execs, exec, RAMData.set]
      dsimp only; rw [hr2]; omega)

/-- **Generic `SampCodeOKHT P`** for `unifSampCode` (holds for **every** answer predicate `P`). -/
theorem unifSampCode_okHT {O : Ops S} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} (E : UnifBaseEnc f) (impl : UnifBaseSampImpl f cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hB : 6 ≤ B)
    (htB : ∀ b, tBaseU w (E.bitLen b) (cost b) ≤ B * cost b)
    (hI : I.smp = unifSamplers (S := S) f cost) :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := sEnc) (A := A) B
      (unifSampCode w impl.id hI) := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, encQ, decQ, qCost, smp⟩
  dsimp only at hI; subst hI
  let I₀ : Iface S T :=
    { fwdU := fwdU, uCost := uCost, Tag := Tag, dom := dom, cod := cod,
      enc := encQ, dec := decQ, qCost := qCost, smp := unifSamplers (S := S) f cost }
  intro s
  rcases s with _ | (_ | k) | b
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCode, UnifSamp.unifSampCodeOf,
      UnifSamp.unifSampGen, UnifSamp.unifSampLen, UnifSamp.unifSampReq]
    simpa using primOKCHT_bool (O := O) (f := f) (cost := cost) I₀ P (w := w) (B := B) (M := M)
      (A := A) (by omega) hB
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCode, UnifSamp.unifSampCodeOf,
      UnifSamp.unifSampGen, UnifSamp.unifSampLen, UnifSamp.unifSampReq]
    simpa using primOKCHT_index_zero (O := O) (f := f) (cost := cost) I₀ P (w := w) (B := B)
      (M := M) (A := A) (by omega)
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCode, UnifSamp.unifSampCodeOf,
      UnifSamp.unifSampGen, UnifSamp.unifSampLen, UnifSamp.unifSampReq]
    simpa using primOKCHT_index_succ (O := O) (f := f) (cost := cost) I₀ k P (w := w) (B := B)
      (M := M) (A := A) (by omega)
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCode, UnifSamp.unifSampCodeOf,
      UnifSamp.unifSampGen, UnifSamp.unifSampLen, UnifSamp.unifSampReq]
    simpa using primOKCHT_base (O := O) I₀ P (w := w) (B := B) (M := M) (A := A) E impl hw b
      (htB b)

end MacroSamplers

/-! ## 4. `PrimOKCHT` and `SampCodeOKHT` for `UnifSampRand` (macro-free) -/

section RandSamplers

variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
  [∀ b, SampleableType (S.den (f b))] {ι : Type} {T : OracleSpec ι} {w : Nat}

/-- `PrimOKCHT P` for `.index 0` on `withUnifSampR`. -/
theorem primOKCHT_index_zeroR {O : Ops S} (R : UnifBaseRand f w) (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote),
      (wireSpec (withUnifSampR cost R I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSampR cost R I)).Domain,
      (wireSpec (withUnifSampR cost R I)).Range q → Prop)
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hB : 4 ≤ B) :
    PrimOKCHT (O := O) (I := withUnifSampR cost R I) P w M sEnc A
      (fun _ dst _ => sampIdxZeroBlk dst) 4 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.index 0) (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost (UniformSamplerTag.index 0)) := by
  refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_index_zeroR R I hB)
    (fun Δ => ⟨fun _ => 4, ?_, ?_⟩)
  · intro _ _
    show 4 ≤ B * (_root_.ReductionDsl.bits 0 + 1)
    calc 4 ≤ B * 1 := by omega
      _ ≤ B * (_root_.ReductionDsl.bits 0 + 1) := Nat.mul_le_mul_left B (by omega)
  intro p offs dst room o hroom hblk ρ hb
  exact (sampIdxZeroBlk_haltTouched P hblk).mono
    (fun c _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; dsimp only; omega)
    (fun _ _ _ => le_rfl)

/-- `PrimOKCHT P` for `.index (k + 1)` on `withUnifSampR`. -/
theorem primOKCHT_index_succR {O : Ops S} (R : UnifBaseRand f w) (I : Iface S T) (k : Nat)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote),
      (wireSpec (withUnifSampR cost R I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSampR cost R I)).Domain,
      (wireSpec (withUnifSampR cost R I)).Range q → Prop)
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hB : 5 ≤ B) :
    PrimOKCHT (O := O) (I := withUnifSampR cost R I) P w M sEnc A
      (fun _ dst _ => sampIdxPosBlk w k dst) 5 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.index (k + 1))
        (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost (UniformSamplerTag.index (k + 1))) := by
  refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_index_succR R I k hB)
    (fun Δ => ⟨fun _ => 5, ?_, ?_⟩)
  · intro _ _
    show 5 ≤ B * (_root_.ReductionDsl.bits (k + 1) + 1)
    calc 5 ≤ B * 1 := by omega
      _ ≤ B * (_root_.ReductionDsl.bits (k + 1) + 1) := Nat.mul_le_mul_left B (by omega)
  intro p offs dst room o hroom hblk ρ hb
  let cm : Comp O (withUnifSampR cost R I) (Ty.unit :: Δ) .nat :=
    Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.index (k + 1)) (.var .zero)
  by_cases hcf : compFitsW w sEnc A cm ρ
  · have hkFit : Fits w k := hcf.2 k (mem_support_sampleIndex_last k)
    exact (sampIdxPosBlk_haltTouched P hkFit hblk).mono
      (fun c _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; omega)
      (fun _ _ _ => by dsimp only; omega)
  · intro Td c res ⟨_, _, hc⟩ _
    exact absurd hc hcf

/-- `PrimOKCHT P` for `.bool` on `withUnifSampR`. -/
theorem primOKCHT_boolR {O : Ops S} (R : UnifBaseRand f w) (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote),
      (wireSpec (withUnifSampR cost R I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSampR cost R I)).Domain,
      (wireSpec (withUnifSampR cost R I)).Range q → Prop)
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hw : 1 ≤ w) (hB : 6 ≤ B) :
    PrimOKCHT (O := O) (I := withUnifSampR cost R I) P w M sEnc A
      (fun _ dst _ => sampBoolBlk dst) 6 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) UniformSamplerTag.bool (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost UniformSamplerTag.bool) := by
  refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_boolR R I hw hB)
    (fun Δ => ⟨fun _ => 6, fun _ _ => by show 6 ≤ B * 1; omega, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  exact (sampBoolBlk_haltTouched P hw hblk).mono
    (fun c _ hc => by obtain ⟨⟨-, -, -, hwin, hbh, -⟩, -⟩ := hc; omega)
    (fun _ _ _ => by dsimp only; omega)

/-- `PrimOKCHT P` for `.base b`, macro-free (`randBaseBlk`). -/
theorem primOKCHT_baseR {O : Ops S} (R : UnifBaseRand f w) (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote),
      (wireSpec (withUnifSampR cost R I)).Range q)]
    (P : ∀ q : (wireSpec (withUnifSampR cost R I)).Domain,
      (wireSpec (withUnifSampR cost R I)).Range q → Prop)
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hw : 35 ≤ w) (b : Bs)
    (htB : 5 + 4 * (R.caps b).length + 4 ≤ B * cost b) :
    PrimOKCHT (O := O) (I := withUnifSampR cost R I) P w M sEnc A
      (fun _ dst _ => randBaseBlk (R.bitLen b) (R.caps b) dst) (5 + 4 * (R.caps b).length + 4) 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.base b) (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost (UniformSamplerTag.base b)) := by
  refine PrimOKCHT.of_primOKC (UnifSampRand.primOKC_baseR R I hw b htB)
    (fun Δ => ⟨fun _ => 5 + 4 * (R.caps b).length + 4, fun _ _ => htB, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  have hn512 : R.bitLen b ≤ 512 := R.len_le b
  have h16w : 16 * w < 2 ^ w := sixteen_mul_lt_two_pow hw
  have hnFit : Fits w (R.bitLen b) := by unfold Fits; omega
  exact (randBaseBlk_haltTouched P (by omega) hnFit (R.caps_fit b) hblk).mono
    (fun c _ hc => by
      obtain ⟨⟨-, -, -, hwin, hbh, hfit, -⟩, -⟩ := hc
      dsimp only at hfit
      exact ⟨by omega, fits_mono hfit (by omega)⟩)
    (fun _ _ _ => le_rfl)

/-- **Macro-free `SampCodeOKHT P`** for `unifSampCodeR` under **any** macro table `M` and **any**
answer predicate `P`. -/
theorem unifSampCodeR_okHT {O : Ops S} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B : Nat} {M : RAMMacros} (R : UnifBaseRand f w) (A : AnsPred I) (hw : 35 ≤ w) (hB : 6 ≤ B)
    (htB : ∀ b, 5 + 4 * (R.caps b).length + 4 ≤ B * cost b)
    (hI : I.smp = unifSamplersR cost R) :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := sEnc) (A := A) B
      (unifSampCodeR R hI) := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, encQ, decQ, qCost, smp⟩
  dsimp only at hI; subst hI
  let I₀ : Iface S T :=
    { fwdU := fwdU, uCost := uCost, Tag := Tag, dom := dom, cod := cod,
      enc := encQ, dec := decQ, qCost := qCost, smp := unifSamplersR cost R }
  intro s
  rcases s with _ | (_ | k) | b
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCodeR, UnifSampRand.unifSampCodeROf,
      UnifSampRand.unifSampGenR, UnifSampRand.unifSampLenR]
    simpa using primOKCHT_boolR (O := O) (cost := cost) R I₀ P (B := B) (M := M) (A := A)
      (by omega) hB
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCodeR, UnifSampRand.unifSampCodeROf,
      UnifSampRand.unifSampGenR, UnifSampRand.unifSampLenR]
    simpa using primOKCHT_index_zeroR (O := O) (cost := cost) R I₀ P (B := B) (M := M) (A := A)
      (by omega)
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCodeR, UnifSampRand.unifSampCodeROf,
      UnifSampRand.unifSampGenR, UnifSampRand.unifSampLenR]
    simpa using primOKCHT_index_succR (O := O) (cost := cost) R I₀ k P (B := B) (M := M) (A := A)
      (by omega)
  · dsimp only [SampCodeOKHT, CompLoops.SampOKHT, unifSampCodeR, UnifSampRand.unifSampCodeROf,
      UnifSampRand.unifSampGenR, UnifSampRand.unifSampLenR]
    simpa using primOKCHT_baseR (O := O) (cost := cost) R I₀ P (B := B) (M := M) (A := A) hw b
      (htB b)

end RandSamplers

/-! ## 5. Atomic instantiations (`atomicSampCode` & `atomicSampCodeR`) -/

section AtomicInstantiations

variable {ℓ : Nat} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}

/-- `SampCodeOKHT P` for `atomicSampCode` (`35 ≤ w`, `19 ≤ B`, any `P`). -/
theorem atomicSampCode_okHT {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros}
    (impl : UnifBaseSampImpl (S := atomicSig ℓ Pt) AtomicBaseUnif.sort AtomicBaseUnif.cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hB : 19 ≤ B)
    (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := sEnc) (A := A) B
      (atomicSampCode w impl.id hI) :=
  unifSampCode_okHT P (atomicBaseEnc ℓ Pt) impl A hw (by omega)
    (fun b => atomic_tBaseU_le_mul hw hB b) hI

/-- `SampCodeOKHT P` for `atomicSampCode` at `B = 35` (`35 ≤ w`, any `P`). -/
theorem atomicSampCode_ok35HT {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros}
    (impl : UnifBaseSampImpl (S := atomicSig ℓ Pt) AtomicBaseUnif.sort AtomicBaseUnif.cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := sEnc) (A := A) 35
      (atomicSampCode w impl.id hI) :=
  atomicSampCode_okHT P impl A hw (by omega) hI

/-- Implicit-codec variant of `atomicSampCode_ok35HT`. -/
theorem atomicSampCode_ok35HT' {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {qc : BitCodec (Σ g : I.Tag, (I.dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros}
    (impl : UnifBaseSampImpl (S := atomicSig ℓ Pt) AtomicBaseUnif.sort AtomicBaseUnif.cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) :
    @SampCodeOKHT _ O _ _ I qc ac P w M sEnc A 35 (atomicSampCode w impl.id hI) :=
  letI := qc; letI := ac; atomicSampCode_ok35HT P impl A hw hI

/-- Macro-free `SampCodeOKHT P` for `atomicSampCodeR` (`35 ≤ w`, `41 ≤ B`, any `M`, any `P`). -/
theorem atomicSampCodeR_okHT {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} (A : AnsPred I) (hw : 35 ≤ w) (hB : 41 ≤ B)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := sEnc) (A := A) B
      (atomicSampCodeR w (by omega) hI) :=
  unifSampCodeR_okHT P _ A hw (by omega) (atomicCaps_budget hw hB) hI

/-- Macro-free `SampCodeOKHT P` for `atomicSampCodeR` at `B = 35` (`64 ≤ w`, any `M`, any `P`). -/
theorem atomicSampCodeR_ok35HT {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} (A : AnsPred I) (hw : 64 ≤ w)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := sEnc) (A := A) 35
      (atomicSampCodeR w (by omega) hI) :=
  unifSampCodeR_okHT P _ A (by omega) (by omega) (atomicCaps_budget64 hw) hI

/-- Implicit-codec variant of `atomicSampCodeR_ok35HT` (drop-in replacement for
`UnifSampRandAtomic.atomicSampCodeR_ok35'` in `PqSampR.pq_genTMingR`). -/
theorem atomicSampCodeR_ok35HT' {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {qc : BitCodec (Σ g : I.Tag, (I.dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} (A : AnsPred I) (hw : 64 ≤ w)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    @SampCodeOKHT _ O _ _ I qc ac P w M sEnc A 35 (atomicSampCodeR w (by omega) hI) :=
  letI := qc; letI := ac; atomicSampCodeR_ok35HT P A hw hI

end AtomicInstantiations

end Computational.Proofs.WordRAM.Compile.Touched.Samplers
