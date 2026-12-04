/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Compile.UnifSamp  -- proof-setup: allow-public-import

/-!
# Macro-free base samplers (lane L1d): word-sized `rand` draws (`UnifSampRand`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.UnifSampRand

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits
  wordsFor unpackWords writeWords wordBits ramLiftCoins)
open _root_.ReductionDsl (Sig Ty Ops Comp Samplers Iface UniformSamplerTag sampleIndex unifSamplers SigCodec)
open Computational.Proofs.WordRAM.RamLib.Run (obind)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp wireSpec wireCoins AnsPred guardRun)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll unpackWords_congr)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK SampW SampL SampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap fits_mono blockAt_app jspec_straight
  jspec_pre1_rand_suf primOKC_index_zero_of primOKC_index_succ_of primOKC_bool_of
  wireEvalA_sample guardRun_wireCoins mem_gsupp_sample support_simulateQ_wireCoins
  sixteen_mul_lt_two_pow sampBoolBlk sampBoolPre sampBoolSuf sampIdxZeroBlk sampIdxPosBlk
  sampIdxPosPre sampIdxPosSuf sampleIndex_zero_eq)

@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩

/-! ## 1. Word-by-word draws -/

@[expose] def drawDigits : List Nat → ProbComp (List Nat)
  | [] => pure []
  | c :: cs => do let u ← ($[0..c] : ProbComp (Fin (c + 1))); let ds ← drawDigits cs; pure (u.val :: ds)

theorem forall₂_of_mem_support_drawDigits :
    ∀ (cs ds : List Nat), ds ∈ support (drawDigits cs) → List.Forall₂ (· ≤ ·) ds cs
  | [], _, h => by simp only [drawDigits, support_pure, Set.mem_singleton_iff] at h; subst h; exact .nil
  | _ :: cs, _, h => by
      simp only [drawDigits, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
      obtain ⟨u, -, ds', hds', rfl⟩ := h
      exact .cons (Nat.le_of_lt_succ u.isLt) (forall₂_of_mem_support_drawDigits cs ds' hds')

/-! ## 2. Code -/

@[expose] def randWordBlk (cap : Nat) : List (RAMInstr numRegs) :=
  [.const r3 cap, .rand r5 r3, .store r4 r5, .bin .add r4 r4 r6]

@[expose] def wordsBlk : List Nat → List (RAMInstr numRegs)
  | [] => []
  | c :: cs => randWordBlk c ++ wordsBlk cs

theorem wordsBlk_length : ∀ cs : List Nat, (wordsBlk cs).length = 4 * cs.length
  | [] => rfl
  | _ :: cs => by simp only [wordsBlk, List.length_append, wordsBlk_length cs, randWordBlk, List.length_cons, List.length_nil]; omega

@[expose] def randBasePre (n : Nat) : List (RAMInstr numRegs) :=
  [.copy r2 regHp, .const r3 n, .store r2 r3, .const r6 1, .bin .add r4 r2 r6]

@[expose] def randBaseSuf (dst : Nat) : List (RAMInstr numRegs) :=
  [.copy regHp r4, .const r3 dst, .bin .add r3 regFp r3, .store r3 r2]

@[expose] def randBaseBlk (n : Nat) (caps : List Nat) (dst : Nat) : List (RAMInstr numRegs) :=
  randBasePre n ++ wordsBlk caps ++ randBaseSuf dst

theorem randBaseBlk_length (n : Nat) (caps : List Nat) (dst : Nat) :
    (randBaseBlk n caps dst).length = 9 + 4 * caps.length := by
  simp only [randBaseBlk, List.length_append, wordsBlk_length, randBasePre, randBaseSuf, List.length_cons, List.length_nil]; omega

/-! ## 3. Configurations of the word loop -/

@[expose] def wstep (cap d : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs [.store r4 r5, .bin .add r4 r4 r6]
    (adv (execs [.const r3 cap] c) ((execs [.const r3 cap] c).data.set r5 d) (execs [.const r3 cap] c).touched)

@[expose] def wcfg : List Nat → List Nat → RAMCfg numRegs → RAMCfg numRegs
  | c :: cs, d :: ds, x => wcfg cs ds (wstep c d x)
  | _, _, x => x

theorem wstep_regs_of_ne (cap d : Nat) (c : RAMCfg numRegs) (i : Fin numRegs)
    (h3 : i ≠ r3) (h4 : i ≠ r4) (h5 : i ≠ r5) : (wstep cap d c).data.regs i = c.data.regs i := by
  simp [wstep, execs, exec, adv, RAMData.set, Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5]

theorem wstep_r4 (cap d : Nat) (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1) :
    (wstep cap d c).data.regs r4 = c.data.regs r4 + 1 := by
  simp +decide [wstep, execs, exec, adv, RAMData.set, RAMBinOp.eval, h6]

theorem wstep_mem (cap d : Nat) (c : RAMCfg numRegs) :
    (wstep cap d c).data.mem = Function.update c.data.mem (c.data.regs r4) d := by
  simp +decide [wstep, execs, exec, adv, RAMData.set]

theorem writeWords_cons (mem : Nat → Nat) (a d : Nat) (ds : List Nat) :
    writeWords mem a (d :: ds) = writeWords (Function.update mem a d) (a + 1) ds := by
  funext i; simp only [writeWords, List.length_cons]
  by_cases hia : i = a
  · subst hia; simp
  · by_cases h1 : a + 1 ≤ i ∧ i < a + 1 + ds.length
    · rw [ite_eq_left (⟨by omega, by omega⟩ : a ≤ i ∧ i < a + (ds.length + 1)), ite_eq_left h1, show i - a = (i - (a + 1)) + 1 by omega]; rfl
    · rw [ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega), Function.update_of_ne hia]

theorem wcfg_facts : ∀ (cs ds : List Nat) (c : RAMCfg numRegs), List.Forall₂ (· ≤ ·) ds cs →
    c.data.regs r6 = 1 →
    (wcfg cs ds c).data.regs regFp = c.data.regs regFp ∧ (wcfg cs ds c).data.regs regHp = c.data.regs regHp ∧
    (wcfg cs ds c).data.regs r2 = c.data.regs r2 ∧ (wcfg cs ds c).data.regs r6 = c.data.regs r6 ∧
    (wcfg cs ds c).data.regs r4 = c.data.regs r4 + cs.length ∧
    (wcfg cs ds c).data.mem = writeWords c.data.mem (c.data.regs r4) ds
  | [], [], _, _, _ => ⟨rfl, rfl, rfl, rfl, by simp [wcfg], by funext i; simp [wcfg, writeWords]⟩
  | cap :: cs, d :: ds, c, .cons _ hrest, h6 => by
      have e1 := wstep_regs_of_ne cap d c regFp (by decide) (by decide) (by decide)
      have e2 := wstep_regs_of_ne cap d c regHp (by decide) (by decide) (by decide)
      have e3 := wstep_regs_of_ne cap d c r2 (by decide) (by decide) (by decide)
      have e4 := wstep_regs_of_ne cap d c r6 (by decide) (by decide) (by decide)
      have e5 := wstep_r4 cap d c h6
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := wcfg_facts cs ds (wstep cap d c) hrest (e4.trans h6)
      exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, by rw [wcfg, f5, e5, List.length_cons]; omega,
        by rw [wcfg, f6, wstep_mem, e5, writeWords_cons]⟩

/-! ## 4. `JSpec` of the word loop -/

section WordsSpec

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem JSpec.mapV {o len t : Nat} {α β : Type} {Pre : RAMCfg numRegs → Prop}
    {D : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {F : RAMCfg numRegs → OracleComp (unifSpec + spec) (Option (α × RAMCfg numRegs))}
    (g : α → β) (h : JSpec (spec := spec) w M p o len Pre D t F) :
    JSpec (spec := spec) w M p o len Pre (fun c v c' => ∃ a, v = g a ∧ D c a c') t
      (fun c => Option.map (Prod.map g id) <$> F c) where
  run c hpc hc T hT := by rw [h.run c hpc hc T hT, Functor.map_map]; congr 1; funext x; rcases x with _ | ⟨_, _⟩ <;> rfl
  post c hpc hc v c' hv := by
    rw [support_map] at hv; obtain ⟨_ | ⟨a, c''⟩, ho', he⟩ := hv
    · cases he
    · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; obtain ⟨h1, h2, h3⟩ := h.post c hpc hc a c'' ho'; exact ⟨h1, h2, a, rfl, h3⟩

@[expose] def WordsPre (w : Nat) (cs : List Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs r6 = 1 ∧ Fits w (c.data.regs r4 + cs.length) ∧ ∀ y ∈ cs, Fits w y

theorem jspec_word (cap : Nat) (o : Nat) (hblk : BlockAt p o (randWordBlk cap)) :
    JSpec (spec := spec) w M p o 4 (fun c => c.data.regs r6 = 1 ∧ Fits w (c.data.regs r4 + 1) ∧ Fits w cap)
      (fun c d c' => d ≤ cap ∧ c' = wstep cap d c) 4
      (fun c => (fun u : Fin (cap + 1) => some (u.val, wstep cap u.val c)) <$>
        simulateQ (ramLiftCoins spec) ($[0..cap] : ProbComp (Fin (cap + 1)))) :=
  (jspec_pre1_rand_suf (spec := spec) (w := w) (M := M) [.const r3 cap] [.store r4 r5, .bin .add r4 r4 r6] r5 r3 cap Fin.val
    (Pre := fun c => c.data.regs r6 = 1 ∧ Fits w (c.data.regs r4 + 1) ∧ Fits w cap) rfl hblk
    (fun _ h => by simp +decide [SafeAll, Safe, h.2.2])
    (fun _ h => ⟨by simp +decide [execs, exec, RAMData.set], h.2.2⟩)
    (fun _ _ ⟨h6, h4, _⟩ => by simp +decide [adv, SafeAll, Safe, exec, execs, RAMData.set, RAMBinOp.eval, h6, h4])).mono
    (fun _ h => h) (fun _ _ _ _ ⟨u, hv, hc'⟩ => hv ▸ hc' ▸ ⟨Nat.le_of_lt_succ u.isLt, rfl⟩) le_rfl

theorem jspec_words : ∀ (cs : List Nat) (o : Nat), BlockAt p o (wordsBlk cs) →
    JSpec (spec := spec) w M p o (4 * cs.length) (WordsPre w cs)
      (fun c ds c' => List.Forall₂ (· ≤ ·) ds cs ∧ c' = wcfg cs ds c) (4 * cs.length)
      (fun c => (fun ds => some (ds, wcfg cs ds c)) <$> simulateQ (ramLiftCoins spec) (drawDigits cs))
  | [], o, hblk =>
      ((jspec_straight (spec := spec) (w := w) (M := M) [] o hblk ([] : List Nat)).congr_F
        (fun _ _ _ => by simp [drawDigits, wcfg])).mono (fun _ _ => trivial)
        (fun _ _ _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨.nil, rfl⟩) le_rfl
  | cap :: cs, o, hblk => by
      obtain ⟨hb1, hb2⟩ := blockAt_app hblk (rfl : (randWordBlk cap).length = 4)
      have jB := JSpec.bind
        ((jspec_word (spec := spec) (w := w) (M := M) cap o hb1).mono (Pre' := WordsPre w (cap :: cs))
          (fun _ h => ⟨h.1, fits_mono h.2.1 (by simp only [List.length_cons]; omega), h.2.2 cap List.mem_cons_self⟩) (fun _ _ _ _ h => h) le_rfl)
        (fun d : Nat => JSpec.mapV (spec := spec) (w := w) (M := M) (List.cons d) (jspec_words cs (o + 4) hb2))
        (fun c d _ _ ⟨h6, h4, hfit⟩ _ ⟨_, hc₁⟩ => by
          subst hc₁
          refine ⟨(wstep_regs_of_ne cap d c r6 (by decide) (by decide) (by decide)).trans h6, ?_, fun y hy => hfit y (List.mem_cons_of_mem _ hy)⟩
          rw [wstep_r4 cap d c h6]; simp only [List.length_cons] at h4; rwa [Nat.add_assoc, Nat.add_comm 1])
      rw [show 4 + 4 * cs.length = 4 * (cap :: cs).length by simp; omega] at jB
      exact (jB.congr_F (fun _ _ _ => by simp [drawDigits, wcfg, obind, map_eq_bind_pure_comp, bind_assoc, Prod.map])).mono
        (fun _ h => h) (fun _ _ _ _ ⟨_, _, _, ⟨hd, hc₁⟩, _, _, hv, hds, hc'⟩ => by subst hc₁; subst hv; subst hc'; exact ⟨.cons hd hds, rfl⟩) le_rfl

end WordsSpec

/-! ## 5. Reading back the drawn words -/

theorem unpackWords_writeWords_self (w : Nat) (mem : Nat → Nat) (a n : Nat) (ds : List Nat)
    (hlen : ds.length = wordsFor w n) :
    unpackWords w (writeWords mem a ds) a n = (ds.flatMap (wordBits w)).take n := by
  unfold unpackWords; congr 1
  have hmap : (List.range (wordsFor w n)).map (fun i => writeWords mem a ds (a + i)) = ds :=
    List.ext_getElem (by simp [hlen]) fun i _ h2 => by rw [List.getElem_map, List.getElem_range]; exact writeWords_in mem a ds i h2
  conv_rhs => rw [← hmap]
  rw [List.flatMap_map]

/-! ## 6. The base-sampler contract and re-implemented samplers -/

section RandContract

variable {S : Sig} [SigCodec S] {Bs : Type}

structure UnifBaseRand (f : Bs → S.Base) (w : Nat) where
  bitLen : Bs → Nat
  len_eq : ∀ b (y : S.den (f b)), (sEnc (f b) y).length = bitLen b
  len_le : ∀ b, bitLen b ≤ 512
  caps : Bs → List Nat
  caps_len : ∀ b, (caps b).length = wordsFor w (bitLen b)
  caps_fit : ∀ b, ∀ c ∈ caps b, Fits w c
  dec : (b : Bs) → List Nat → S.den (f b)
  enc_dec : ∀ b ds, List.Forall₂ (· ≤ ·) ds (caps b) → sEnc (f b) (dec b ds) = (ds.flatMap (wordBits w)).take (bitLen b)

variable {f : Bs → S.Base} (cost : Bs → Nat) [∀ b, SampleableType (S.den (f b))] {w : Nat}

@[reducible, expose] def unifSampR (R : UnifBaseRand f w) :
    (s : UniformSamplerTag Bs) → ProbComp ((unifSamplers (S := S) f cost).sTy s).denote
  | .bool => $ᵗ Bool | .index N => sampleIndex N | .base b => R.dec b <$> drawDigits (R.caps b)

@[reducible, expose] def unifSamplersR (R : UnifBaseRand f w) : Samplers S :=
  { unifSamplers (S := S) f cost with samp := fun s _ => unifSampR cost R s }

abbrev withUnifSampR (R : UnifBaseRand f w) {ι : Type} {T : OracleSpec ι} (I : Iface S T) : Iface S T :=
  { I with smp := unifSamplersR cost R }

end RandContract

/-! ## 7. Configuration facts of the header and trailer -/

theorem pre_facts (n : Nat) (c : RAMCfg numRegs) :
    (execs (randBasePre n) c).data.regs regFp = c.data.regs regFp ∧ (execs (randBasePre n) c).data.regs regHp = c.data.regs regHp ∧
    (execs (randBasePre n) c).data.regs r2 = c.data.regs regHp ∧ (execs (randBasePre n) c).data.regs r6 = 1 ∧
    (execs (randBasePre n) c).data.regs r4 = c.data.regs regHp + 1 ∧
    (execs (randBasePre n) c).data.mem = Function.update c.data.mem (c.data.regs regHp) n := by
  simp +decide [randBasePre, execs, exec, RAMData.set, RAMBinOp.eval]

theorem pre_safe {w : Nat} (n : Nat) (c : RAMCfg numRegs) (hn : Fits w n) (h1 : Fits w 1)
    (hhp : Fits w (c.data.regs regHp + 1)) : SafeAll w (randBasePre n) c := by
  simp +decide [randBasePre, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, hn, h1, hhp]

theorem suf_facts (dst : Nat) (c : RAMCfg numRegs) :
    (execs (randBaseSuf dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (randBaseSuf dst) c).data.regs regHp = c.data.regs r4 ∧
    (execs (randBaseSuf dst) c).data.mem = Function.update c.data.mem (c.data.regs regFp + dst) (c.data.regs r2) := by
  simp +decide [randBaseSuf, execs, exec, RAMData.set, RAMBinOp.eval]

theorem suf_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (hd : Fits w dst)
    (hfd : Fits w (c.data.regs regFp + dst)) : SafeAll w (randBaseSuf dst) c := by
  simp +decide [randBaseSuf, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, hd, hfd]

theorem randBaseBlk_length' (n : Nat) (caps : List Nat) (dst : Nat) :
    (randBaseBlk n caps dst).length = 5 + 4 * caps.length + 4 := by rw [randBaseBlk_length]; omega

theorem smallP_wordsBlk {N : Nat} : ∀ (cs : List Nat), (∀ c ∈ cs, c ≤ N) → SmallP N (wordsBlk cs)
  | [], _ => trivial
  | c :: cs, h => smallP_append.2 ⟨by simp only [randWordBlk, SmallP, SmallF, and_true]; exact h c List.mem_cons_self,
      smallP_wordsBlk cs (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-! ## 8. Per-tag `PrimOKC` proofs over `withUnifSampR` -/

section PrimProofsR

variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
  [∀ b, SampleableType (S.den (f b))] {ι : Type} {T : OracleSpec ι}

theorem primOKC_index_zeroR {O : Ops S} {w : Nat} (R : UnifBaseRand f w) (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote), (wireSpec (withUnifSampR cost R I)).Range q)]
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hB : 4 ≤ B) :
    PrimOKC (O := O) (I := withUnifSampR cost R I) w M sEnc A (fun _ dst _ => sampIdxZeroBlk dst) 4 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.index 0) (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost (UniformSamplerTag.index 0)) :=
  primOKC_index_zero_of (fun s _ => unifSampR cost R s) I hB sampleIndex_zero_eq

theorem primOKC_index_succR {O : Ops S} {w : Nat} (R : UnifBaseRand f w) (I : Iface S T) (k : Nat)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote), (wireSpec (withUnifSampR cost R I)).Range q)]
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hB : 5 ≤ B) :
    PrimOKC (O := O) (I := withUnifSampR cost R I) w M sEnc A (fun _ dst _ => sampIdxPosBlk w k dst) 5 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.index (k + 1)) (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost (UniformSamplerTag.index (k + 1))) :=
  primOKC_index_succ_of (fun s _ => unifSampR cost R s) I k hB rfl

theorem primOKC_boolR {O : Ops S} {w : Nat} (R : UnifBaseRand f w) (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote), (wireSpec (withUnifSampR cost R I)).Range q)]
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hw : 1 ≤ w) (hB : 6 ≤ B) :
    PrimOKC (O := O) (I := withUnifSampR cost R I) w M sEnc A (fun _ dst _ => sampBoolBlk dst) 6 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) UniformSamplerTag.bool (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost UniformSamplerTag.bool) :=
  primOKC_bool_of (fun s _ => unifSampR cost R s) I hw hB rfl

theorem primOKC_baseR {O : Ops S} {w : Nat} (R : UnifBaseRand f w) (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampR cost R I).Tag, ((withUnifSampR cost R I).dom g).denote), (wireSpec (withUnifSampR cost R I)).Range q)]
    {B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampR cost R I)} (hw : 35 ≤ w) (b : Bs)
    (htB : 5 + 4 * (R.caps b).length + 4 ≤ B * cost b) :
    PrimOKC (O := O) (I := withUnifSampR cost R I) w M sEnc A
      (fun _ dst _ => randBaseBlk (R.bitLen b) (R.caps b) dst) (5 + 4 * (R.caps b).length + 4) 1
      (fun _ => Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.base b) (.var .zero))
      (fun _ => B * (withUnifSampR cost R I).smp.sCost (UniformSamplerTag.base b)) := by
  refine ⟨fun _ dst _ => randBaseBlk_length' _ _ dst, fun Δ => ⟨fun _ => 5 + 4 * (R.caps b).length + 4, fun _ _ => htB, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  have hn512 := R.len_le b; have h16w := sixteen_mul_lt_two_pow hw
  have hnFit : Fits w (R.bitLen b) := by unfold Fits; omega
  have h1Fit : Fits w 1 := Nat.one_lt_two_pow (by omega)
  obtain ⟨hb12, hb3⟩ := blockAt_app (b₁ := randBasePre (R.bitLen b) ++ wordsBlk (R.caps b)) hblk (by rw [List.length_append, wordsBlk_length])
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 (rfl : (randBasePre (R.bitLen b)).length = 5)
  let cm : Comp O (withUnifSampR cost R I) (Ty.unit :: Δ) (.base (f b)) := Comp.sample (I := withUnifSampR cost R I) (UniformSamplerTag.base b) (.var .zero)
  let Pre0 : RAMCfg numRegs → Prop := fun c => FramePre w sEnc ρ offs hb dst room (5 + 4 * (R.caps b).length + 4) c ∧ compFitsW w sEnc A cm ρ
  let stepCfg (c : RAMCfg numRegs) (ds : List Nat) : RAMCfg numRegs := execs (randBaseSuf dst) (wcfg (R.caps b) ds (execs (randBasePre (R.bitLen b)) c))
  let F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec (withUnifSampR cost R I)) (Option (S.den (f b) × RAMCfg numRegs)) :=
    fun c => (fun ds => some (R.dec b ds, stepCfg c ds)) <$> simulateQ (wireCoins (withUnifSampR cost R I)) (drawDigits (R.caps b))
  have hcoins : ramLiftCoins (wireSpec (withUnifSampR cost R I)) = wireCoins (withUnifSampR cost R I) := rfl
  refine ⟨F, fun _ => by dsimp only [F]; rw [guardRun_wireCoins, wireEvalA_sample]; dsimp only [withUnifSampR, unifSamplersR, unifSampR]; rw [simulateQ_map]; simp [Functor.map_map], ?_⟩
  have j12 := JSpec.bind
    ((jspec_straight (spec := wireSpec (withUnifSampR cost R I)) (w := w) (M := M) (randBasePre (R.bitLen b)) o hb1 ()).mono
      (Pre' := Pre0) (fun c ⟨⟨_, _, _, _, _, hfit, _⟩, _⟩ => pre_safe _ c hnFit h1Fit (fits_mono hfit (by omega))) (fun _ _ _ _ h => h) le_rfl)
    (fun _ => jspec_words (spec := wireSpec (withUnifSampR cost R I)) (w := w) (M := M) (R.caps b) (o + 5) hb2)
    (fun c _ _ _ ⟨⟨_, _, _, _, _, hfit, _⟩, _⟩ _ ⟨_, hc₁⟩ => by
      subst hc₁; obtain ⟨_, _, _, p4, p5, _⟩ := pre_facts (R.bitLen b) c; exact ⟨p4, p5 ▸ fits_mono hfit (by omega), R.caps_fit b⟩)
  have j123 := JSpec.bind j12
    (fun ds => jspec_straight (spec := wireSpec (withUnifSampR cost R I)) (randBaseSuf dst) (o + (5 + 4 * (R.caps b).length)) hb3 (R.dec b ds))
    (fun c ds _ _ ⟨⟨_, _, _, hwin, hbh, hfit, _⟩, _⟩ _ ⟨_, _, _, ⟨_, hc₀⟩, _, hds, hc₂⟩ => by
      subst hc₀; subst hc₂; obtain ⟨p1, _, _, p4, _, _⟩ := pre_facts (R.bitLen b) c; obtain ⟨w1, _⟩ := wcfg_facts (R.caps b) ds _ hds p4
      exact suf_safe dst _ (fits_mono hfit (by omega)) (by rw [w1, p1]; exact fits_mono hfit (by omega)))
  refine (j123.congr_F (fun _ _ _ => by simp [F, stepCfg, obind, hcoins, map_eq_bind_pure_comp, bind_assoc])).mono
    (fun _ h => h) (fun c v c' ⟨⟨_, _, hb0, hwin, hbh, hfit, _⟩, _⟩ ⟨ds, _, _, ⟨_, _, _, ⟨_, hc₀⟩, hsupp, hds, hc₁⟩, _, hv, hc'⟩ => ?_) le_rfl
  subst hc₀; subst hc₁; subst hv; subst hc'
  have hdsS : ds ∈ support (drawDigits (R.caps b)) := by
    rw [support_map] at hsupp; obtain ⟨ds', hds', he⟩ := hsupp; simp only [Option.some.injEq, Prod.mk.injEq] at he
    rw [hcoins, support_simulateQ_wireCoins] at hds'; rwa [← he.1]
  have hlen : ds.length = wordsFor w (R.bitLen b) := hds.length_eq.trans (R.caps_len b)
  obtain ⟨p1, _, p3, p4, p5, p6⟩ := pre_facts (R.bitLen b) c
  obtain ⟨w1, _, w3, _, w5, w6⟩ := wcfg_facts (R.caps b) ds _ hds p4
  obtain ⟨s1, s2, s3⟩ := suf_facts dst (wcfg (R.caps b) ds (execs (randBasePre (R.bitLen b)) c))
  have hFp' : (execs (randBaseSuf dst) (wcfg (R.caps b) ds (execs (randBasePre (R.bitLen b)) c))).data.regs regFp = c.data.regs regFp := by rw [s1, w1, p1]
  have hHp' : (execs (randBaseSuf dst) (wcfg (R.caps b) ds (execs (randBasePre (R.bitLen b)) c))).data.regs regHp = c.data.regs regHp + 1 + (R.caps b).length := by rw [s2, w5, p5]
  have hMem' : (execs (randBaseSuf dst) (wcfg (R.caps b) ds (execs (randBasePre (R.bitLen b)) c))).data.mem =
      Function.update (writeWords (Function.update c.data.mem (c.data.regs regHp) (R.bitLen b)) (c.data.regs regHp + 1) ds) (c.data.regs regFp + dst) (c.data.regs regHp) := by
    rw [s3, w6, w1, w3, p6, p5, p1, p3]
  have hlt : c.data.regs regFp + dst < c.data.regs regHp := by omega
  have hk := R.caps_len b
  refine ⟨⟨hFp', by rw [hHp']; omega, by rw [hHp']; beta_reduce; omega, ?_,
    fun a _ _ => by rw [hMem', Function.update_of_ne (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), Function.update_of_ne (by omega)]⟩,
    mem_gsupp_sample _ A (.base b) (.var .zero) ρ (by show R.dec b ds ∈ support (R.dec b <$> drawDigits (R.caps b)); rw [support_map]; exact ⟨ds, hdsS, rfl⟩)⟩
  rw [hHp', hMem', Function.update_self]
  exact ⟨by omega, by rw [R.len_eq]; exact hnFit,
    by rw [Function.update_of_ne (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), Function.update_self, R.len_eq], hbh, by rw [R.len_eq]; omega,
    by rw [R.len_eq, unpackWords_congr w (c.data.regs regHp + 1) (R.bitLen b)
        (mem := writeWords (Function.update c.data.mem (c.data.regs regHp) (R.bitLen b)) (c.data.regs regHp + 1) ds)
        (fun _ _ => Function.update_of_ne (by omega) _ _), unpackWords_writeWords_self _ _ _ _ _ hlen, R.enc_dec b ds hds]⟩

end PrimProofsR

/-! ## 9. Code and assembled `SampCodeOK` -/

section CodeR

variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
  [∀ b, SampleableType (S.den (f b))] {ι : Type} {T : OracleSpec ι} {w : Nat}

@[expose] def unifSampGenR (R : UnifBaseRand f w) : UniformSamplerTag Bs → Gen
  | .bool => fun _ dst _ => sampBoolBlk dst
  | .index 0 => fun _ dst _ => sampIdxZeroBlk dst
  | .index (k + 1) => fun _ dst _ => sampIdxPosBlk w k dst
  | .base b => fun _ dst _ => randBaseBlk (R.bitLen b) (R.caps b) dst

@[expose] def unifSampLenR (R : UnifBaseRand f w) : UniformSamplerTag Bs → Nat
  | .bool => 6 | .index 0 => 4 | .index (_ + 1) => 5 | .base b => 5 + 4 * (R.caps b).length + 4

@[expose] def unifSampCodeROf (cost : Bs → Nat) (R : UnifBaseRand f w) (I : Iface S T) :
    SampCode (withUnifSampR cost R I) where
  gS := unifSampGenR R; lS := unifSampLenR R; rS := fun _ => 1; XS := fun _ _ => 0

@[expose] def unifSampCodeR {I : Iface S T} (R : UnifBaseRand f w) (hI : I.smp = unifSamplersR cost R) : SampCode I :=
  Eq.ndrec (motive := fun s => SampCode { I with smp := s }) (unifSampCodeROf cost R I) hI.symm

@[simp] theorem unifSampCodeR_XS {I : Iface S T} (R : UnifBaseRand f w) (hI : I.smp = unifSamplersR cost R)
    (s : I.smp.Samp) (x : (I.smp.sDom s).denote) : (unifSampCodeR R hI).XS s x = 0 := by
  cases I; dsimp only at hI; subst hI; rfl

theorem unifSampCodeR_ok {O : Ops S} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B : Nat} {M : RAMMacros} (R : UnifBaseRand f w) (A : AnsPred I) (hw : 35 ≤ w) (hB : 6 ≤ B)
    (htB : ∀ b, 5 + 4 * (R.caps b).length + 4 ≤ B * cost b) (hI : I.smp = unifSamplersR cost R) :
    SampCodeOK (O := O) w M sEnc A B (unifSampCodeR R hI) := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, encQ, decQ, qCost, smp⟩; dsimp only at hI; subst hI
  let I₀ : Iface S T := ⟨fwdU, uCost, Tag, dom, cod, encQ, decQ, qCost, unifSamplersR cost R⟩
  rintro (_ | (_ | k) | b) <;>
    dsimp only [SampCodeOK, CompGen.SampOK, unifSampCodeR, unifSampCodeROf, unifSampGenR, unifSampLenR]
  · simpa using primOKC_boolR (O := O) (cost := cost) R I₀ (B := B) (M := M) (A := A) (by omega) hB
  · simpa using primOKC_index_zeroR (O := O) (cost := cost) R I₀ (B := B) (M := M) (A := A) (by omega)
  · simpa using primOKC_index_succR (O := O) (cost := cost) R I₀ k (B := B) (M := M) (A := A) (by omega)
  · simpa using primOKC_baseR (O := O) (cost := cost) R I₀ (B := B) (M := M) (A := A) hw b (htB b)

theorem unifSampCodeR_W {I : Iface S T} {N : Nat} (R : UnifBaseRand f w) (hN1 : 1 ≤ N)
    (hcap : wordCap w ≤ N) (hn : ∀ b, R.bitLen b ≤ N) (hI : I.smp = unifSamplersR cost R) :
    SampW N (unifSampCodeR R hI) := by
  cases I; dsimp only at hI; subst hI
  refine ⟨fun s _ dst _ _ hd _ => ?_⟩
  have hdN : dst ≤ N := by dsimp only [unifSampCodeR, unifSampCodeROf] at hd; omega
  rcases s with _ | (_ | k) | b
  · exact ⟨rfl, by simp only [unifSampCodeR, unifSampCodeROf, unifSampGenR, sampBoolBlk, sampBoolPre, sampBoolSuf, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; exact ⟨hN1, hdN⟩⟩
  · exact ⟨rfl, by simp only [unifSampCodeR, unifSampCodeROf, unifSampGenR, sampIdxZeroBlk, SmallP, SmallF, and_true]; exact ⟨Nat.zero_le N, hdN⟩⟩
  · exact ⟨rfl, by simp only [unifSampCodeR, unifSampCodeROf, unifSampGenR, sampIdxPosBlk, sampIdxPosPre, sampIdxPosSuf, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; exact ⟨le_trans (Nat.min_le_right k _) hcap, hdN⟩⟩
  · refine ⟨randBaseBlk_length' _ _ _, ?_⟩
    dsimp only [unifSampCodeR, unifSampCodeROf, unifSampGenR]; rw [randBaseBlk, smallP_append, smallP_append]
    exact ⟨⟨by simp only [randBasePre, SmallP, SmallF, true_and, and_true]; exact ⟨hn b, hN1⟩,
      smallP_wordsBlk _ fun c hc => by have := R.caps_fit b c hc; unfold Fits at this; unfold wordCap at hcap; omega⟩,
      by simp only [randBaseSuf, SmallP, SmallF, true_and, and_true]; exact hdN⟩

theorem unifSampCodeR_L {I : Iface S T} {C : Nat} (R : UnifBaseRand f w) (hC : 12 ≤ C)
    (hCb : ∀ b, 4 * (R.caps b).length + 15 ≤ C) (hI : I.smp = unifSamplersR cost R) :
    SampL C (unifSampCodeR R hI) := by
  cases I; dsimp only at hI; subst hI
  refine ⟨fun s => ?_⟩
  rcases s with _ | (_ | _) | b
  · show 6 + 6 ≤ C; omega
  · show 4 + 6 ≤ C; omega
  · show 5 + 6 ≤ C; omega
  · show 5 + 4 * (R.caps b).length + 4 + 6 ≤ C; have := hCb b; omega

theorem unifSampCodeR_R {I : Iface S T} {C : Nat} (R : UnifBaseRand f w) (hC : 3 ≤ C)
    (hI : I.smp = unifSamplersR cost R) : SampR C (unifSampCodeR R hI) := by
  cases I; dsimp only at hI; subst hI; exact ⟨fun _ => by dsimp only [unifSampCodeR, unifSampCodeROf]; omega⟩

end CodeR

end Computational.Proofs.WordRAM.Compile.UnifSampRand
