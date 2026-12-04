/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Words  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# Uniform sampler code (`UnifSamp`): `SampCode` / `SampCodeOK` for `unifSamplers` and `atomicBaseSamplers`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.UnifSamp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits
  wordsFor packBits unpackWords writeWords ramInstrPreCost ramStepWithin ramLiftCoins)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Env Iface UniformSamplerTag sampleIndex
  unifSamplers opSampMacros bits SigCodec atomicSig AtomicBaseUnif atomicBaseSamplers)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_encode encode_length)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind runInK runIn_step runIn_out)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc adv_time macroCfg macroOK macroRun
  ramStep_rand ramStep_macro)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp
  ValFitsW wireSpec wireCoins wireEval AnsPred ansGuard guardRun wireEvalA gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll straight_spec unpackWords_congr)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.QueryG (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK SampR)

/-! ## 1. Word-width arithmetic -/

@[expose] def wordCap (w : Nat) : Nat := 2 ^ w - 1

theorem wordCap_ge_two_pow_35 {w : Nat} (hw35 : 35 ≤ w) : 2 ^ 35 - 1 ≤ wordCap w := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hw35; unfold wordCap; omega

theorem fits_pos {w n : Nat} (h : Fits w n) (hn : 0 < n) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [Fits] at h; omega
  · exact hw

theorem fits_mono {w a b : Nat} (hb : Fits w b) (hab : a ≤ b) : Fits w a := Nat.lt_of_le_of_lt hab hb

theorem sixteen_mul_lt_two_pow {w : Nat} (hw : 35 ≤ w) : 16 * w < 2 ^ w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 35 + k := ⟨w - 35, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    have : 16 ≤ 2 ^ (35 + k) := le_trans (by norm_num : 16 ≤ 2 ^ 35) (Nat.pow_le_pow_right (by omega) (by omega))
    omega

private theorem wordsFor_le_of {w n k : Nat} (hw : 0 < w) (h : n + w - 1 < (k + 1) * w) : wordsFor w n ≤ k := by
  unfold wordsFor; rw [ite_eq_right_iff.2 (by omega)]; have := (Nat.div_lt_iff_lt_mul hw).2 h; omega

theorem wordsFor_256_le {w : Nat} (hw : 35 ≤ w) : wordsFor w 256 ≤ 8 := wordsFor_le_of (by omega) (by omega)
theorem wordsFor_512_le {w : Nat} (hw : 35 ≤ w) : wordsFor w 512 ≤ 15 := wordsFor_le_of (by omega) (by omega)
theorem wordsFor_mono (w : Nat) {a b : Nat} (hab : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor; split; exact le_rfl; exact Nat.div_le_div_right (by omega)
theorem wordsFor_128_le {w : Nat} (hw : 35 ≤ w) : wordsFor w 128 ≤ 4 := wordsFor_le_of (by omega) (by omega)

@[expose] def baseOutWU (w n : Nat) : Nat := 1 + wordsFor w n
@[expose] def tBaseU (w n c : Nat) : Nat := 9 + c + baseOutWU w n

theorem baseOutWU_le_sixteen {w n : Nat} (hw : 35 ≤ w) (hn : n ≤ 512) : baseOutWU w n ≤ 16 := by
  have := wordsFor_mono w hn; have := wordsFor_512_le hw; unfold baseOutWU; omega

theorem baseOutWU_le_tBaseU (w n c : Nat) : baseOutWU w n ≤ tBaseU w n c := by unfold tBaseU; omega

/-! ## 2. Concrete sampler blocks -/

@[expose] def sampBoolPre : List (RAMInstr numRegs) := [.const r2 1]
@[expose] def sampBoolSuf (dst : Nat) : List (RAMInstr numRegs) :=
  [.bin .sub r2 r2 r3, .const r4 dst, .bin .add r4 regFp r4, .store r4 r2]
@[expose] def sampBoolBlk (dst : Nat) : List (RAMInstr numRegs) := sampBoolPre ++ [.rand r3 r2] ++ sampBoolSuf dst
@[expose] def sampIdxZeroBlk (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 0, .const r4 dst, .bin .add r4 regFp r4, .store r4 r2]
@[expose] def sampIdxPosPre (w k : Nat) : List (RAMInstr numRegs) := [.const r2 (min k (wordCap w))]
@[expose] def sampIdxPosSuf (dst : Nat) : List (RAMInstr numRegs) := [.const r4 dst, .bin .add r4 regFp r4, .store r4 r2]
@[expose] def sampIdxPosBlk (w k dst : Nat) : List (RAMInstr numRegs) := sampIdxPosPre w k ++ [.rand r2 r2] ++ sampIdxPosSuf dst
@[expose] def sampBasePre : List (RAMInstr numRegs) := [.copy r2 regHp, .const r3 0]
@[expose] def sampBaseSuf (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const r3 w, .bin .div r4 r4 r3, .bin .add regHp r2 r4, .const r3 dst, .bin .add r3 regFp r3, .store r3 r2]
@[expose] def sampBaseBlk (w id dst : Nat) : List (RAMInstr numRegs) := sampBasePre ++ [.macro id r2 r3 r2 r4] ++ sampBaseSuf w dst

/-! ## 3. Guard/coin helpers and single-step `JSpec` primitives -/

section SimHelpers

theorem ansGuard_wireCoins {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (A : AnsPred I)
    {α : Type} (p : ProbComp α) :
    (simulateQ (ansGuard I A) (simulateQ (wireCoins I) p)).run = some <$> simulateQ (wireCoins I) p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih => simp [wireCoins, ansGuard, ih]

theorem guardRun_wireCoins {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (A : AnsPred I)
    {α β : Type} (g : α → Option β) (p : ProbComp α) :
    guardRun I A (g <$> simulateQ (wireCoins I) p) = g <$> simulateQ (wireCoins I) p := by
  rw [← simulateQ_map, guardRun, ansGuard_wireCoins]; simp [simulateQ_map]

theorem wireEvalA_sample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ) :
    wireEvalA I A (Comp.sample s e) ρ = some <$> simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ)) :=
  ansGuard_wireCoins I A _

theorem support_simulateQ_wireCoins {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {α : Type} (p : ProbComp α) : support (simulateQ (wireCoins I) p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih => simp [wireCoins, ih]

theorem mem_gsupp_sample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    (ρ : Env Γ) {v : (I.smp.sTy s).denote} (hv : v ∈ support (I.smp.samp s (e.eval ρ))) :
    v ∈ gsupp I A (wireEval (Comp.sample s e) ρ) := by
  change some v ∈ support (wireEvalA I A (Comp.sample s e) ρ)
  rw [wireEvalA_sample, support_map]; exact ⟨v, by rwa [support_simulateQ_wireCoins], rfl⟩

theorem blockAt_app {r : Nat} {p : RAMProgram r} {o n : Nat} {b₁ b₂ : List (RAMInstr r)}
    (h : BlockAt p o (b₁ ++ b₂)) (hn : b₁.length = n) : BlockAt p o b₁ ∧ BlockAt p (o + n) b₂ :=
  ⟨h.left, hn ▸ h.right⟩

theorem jspec_straight {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (is : List (RAMInstr numRegs)) (o : Nat) (hblk : BlockAt p o is)
    {α : Type} (v : α) :
    JSpec (spec := spec) w M p o is.length (SafeAll w is) (fun c v' c' => v' = v ∧ c' = execs is c) is.length
      (fun c => pure (some (v, execs is c))) :=
  (JSpec.ofDet (P := fun _ _ => True) v (execs is)
    ((straight_spec (spec := spec) w M p is o hblk).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl)).mono
    (fun _ h => h) (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl

theorem jspec_rand {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {o : Nat} (d s : Fin numRegs) (u : Nat) (h : p[o]? = some (.rand d s)) :
    JSpec (spec := spec) w M p o 1 (fun c => c.data.regs s = u ∧ Fits w u)
      (fun c (v : Fin (u + 1)) c' => c' = adv c (c.data.set d v.val) c.touched) 1
      (fun c => (fun v : Fin (u + 1) => some (v, adv c (c.data.set d v.val) c.touched)) <$>
        (query (spec := unifSpec + spec) (.inl u) : OracleComp (unifSpec + spec) (Fin (u + 1)))) where
  run c hpc hc T hT := by
    obtain ⟨hu, hfit⟩ := hc
    rw [runIn_step w M p o (o + 1) T c (by simp only [InR]; omega) (by omega)]
    unfold ramStepWithin; rw [show p[c.pc]? = some (.rand d s) from hpc ▸ h]; dsimp only
    rw [ite_eq_left (by simp [ramInstrPreCost]; omega), ramStep_rand w M p c d s (hpc ▸ h) (hu ▸ hfit)]
    cases hu; simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp, pure_bind]
    refine bind_congr fun v => ?_
    simp only [adv_time, show c.time + 1 ≤ T by omega, ite_true, pure_bind, runInK, lt_add_one]
    exact runIn_out w M p o (o + 1) T _ (by simp only [InR, adv_pc, hpc]; omega)
  post c hpc _ v c' hv := by
    rw [support_map] at hv; obtain ⟨u', -, he⟩ := hv; injection he with he'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    exact ⟨by simp [hpc], by simp only [adv_time]; omega, rfl⟩

theorem wordsFor_zero (w : Nat) : wordsFor w 0 = 0 := by
  unfold wordsFor; split
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

theorem support_simulateQ_ramLiftCoins {ι : Type} (spec : OracleSpec ι) {α : Type} (p : ProbComp α) :
    support (simulateQ (ramLiftCoins spec) p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih => simp [ramLiftCoins, ih]

theorem jspec_macro_samp {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {o : Nat} (id tMac : Nat) (ht1 : 1 ≤ tMac)
    {α : Type} (samp : ProbComp α) (encF : α → List Bool)
    (h : p[o]? = some (.macro id r2 r3 r2 r4)) (hM : M.run id [] = (fun y => some (encF y)) <$> samp)
    {Pre : RAMCfg numRegs → Prop}
    (hPre : ∀ c, Pre c → c.data.regs r3 = 0 ∧ Fits w (c.data.regs r2) ∧
      ∀ y ∈ support samp, macroOK w c r2 (encF y) ∧ 1 + M.cost id + (packBits w (encF y)).length ≤ tMac) :
    JSpec (spec := spec) w M p o 1 Pre
      (fun c y c' => y ∈ support samp ∧ c' = macroCfg w M c r2 r3 r2 r4 id (encF y)) tMac
      (fun c => (fun y => some (y, macroCfg w M c r2 r3 r2 r4 id (encF y))) <$>
        simulateQ (ramLiftCoins spec) samp) where
  run c hpc hc T hT := by
    obtain ⟨hr3, hr2, hok⟩ := hPre c hc
    have hwf0 : wordsFor w (c.data.regs r3) = 0 := hr3 ▸ wordsFor_zero w
    have hmrun : macroRun (spec := spec) w M c r2 r3 id = (fun y => some (encF y)) <$> simulateQ (ramLiftCoins spec) samp := by
      simp only [macroRun, show unpackWords w c.data.mem (c.data.regs r2) (c.data.regs r3) = [] by unfold unpackWords; rw [hr3]; rfl, hM, simulateQ_map]
    obtain ⟨y₀, hy₀⟩ := OracleComp.support_nonempty samp
    have hpT : c.time + ramInstrPreCost w M (.macro id r2 r3 r2 r4) c.data.regs ≤ T := by have := (hok y₀ hy₀).2; simp [ramInstrPreCost, hwf0]; omega
    have hpc_mac : p[c.pc]? = some (.macro id r2 r3 r2 r4) := by rwa [hpc]
    rw [runIn_step w M p o (o + 1) T c (by simp only [InR]; omega) (by omega)]
    unfold ramStepWithin; rw [hpc_mac]; dsimp only
    rw [ite_eq_left hpT, ramStep_macro w M c r2 r3 r2 r4 p id hpc_mac, ite_eq_left (by rw [hwf0, Nat.add_zero]; exact hr2), hmrun]
    simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp, pure_bind]
    refine bind_congr_of_forall_mem_support _ fun y hy => ?_
    obtain ⟨hmok, htime⟩ := hok y (by rwa [support_simulateQ_ramLiftCoins] at hy)
    rw [ite_eq_left hmok, pure_bind]; dsimp only
    rw [ite_eq_left (by simp only [macroCfg, hwf0]; omega), pure_bind]; simp only [runInK]
    rw [ite_eq_left (by simp only [macroCfg]; omega)]
    exact runIn_out w M p o (o + 1) T _ (by simp only [macroCfg, hpc, InR]; omega)
  post c hpc hc y c' hy := by
    obtain ⟨hr3, -, hok⟩ := hPre c hc; rw [support_map] at hy; obtain ⟨y', hy', he⟩ := hy
    injection he with he'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    have hys : y' ∈ support samp := by rwa [support_simulateQ_ramLiftCoins] at hy'
    have htime := (hok y' hys).2; have hwf0 : wordsFor w (c.data.regs r3) = 0 := hr3 ▸ wordsFor_zero w
    exact ⟨by simp [macroCfg, hpc], by simp only [macroCfg, hwf0]; omega, hys, rfl⟩

end SimHelpers

section IndexHelpers

theorem bool_fin2_word (u : Fin 2) : 1 - u.val = if (FinEnum.equiv (α := Bool)).symm u then 1 else 0 := by fin_cases u <;> decide
theorem uniformSample_fin_succ (k : Nat) : ($ᵗ (Fin (k + 1)) : ProbComp (Fin (k + 1))) = $[0..k] := rfl
theorem selectElem_bool_eq : ($ᵗ Bool : ProbComp Bool) = (fun u : Fin 2 => (FinEnum.equiv (α := Bool)).symm u) <$> $[0..1] := rfl
theorem sampleIndex_zero_eq : sampleIndex 0 = pure 0 := rfl
theorem sampleIndex_succ_eq (k : Nat) : sampleIndex (k + 1) = (fun u : Fin (k + 1) => u.val) <$> $[0..k] := by
  simp [sampleIndex, uniformSample_fin_succ, map_eq_bind_pure_comp]
theorem mem_support_sampleIndex_last (k : Nat) : k ∈ support (sampleIndex (k + 1)) := by
  rw [sampleIndex_succ_eq, support_map]; exact ⟨⟨k, Nat.lt_succ_self k⟩, by simp, rfl⟩

end IndexHelpers

/-! ## 2. Base-sort and macro-table contracts -/

section Contracts

variable {S : Sig} [SigCodec S] {Bs : Type} (f : Bs → S.Base) (cost : Bs → Nat)
  [∀ b, SampleableType (S.den (f b))]

structure UnifBaseEnc where
  bitLen : Bs → Nat
  len_eq : ∀ b (y : S.den (f b)), (sEnc (f b) y).length = bitLen b
  len_le : ∀ b, bitLen b ≤ 512

structure UnifBaseSampImpl (w : Nat) (M : RAMMacros) where
  id : Bs → Nat
  cost_le : ∀ b, M.cost (id b) ≤ cost b
  run : ∀ b, M.run (id b) [] = (fun y => some (@BitCodec.encode _ ((Ty.base (S := S) (f b)).wordCodec w) y)) <$> ($ᵗ (S.den (f b)))

variable {f cost}

@[expose] def UnifBaseSampImpl.ofOpSampMacros (w : Nat) (O : Ops S) (id : Bs → Nat)
    (enc : O.Op ⊕ (unifSamplers (S := S) f cost).Samp → Nat)
    (dec : Nat → Option (O.Op ⊕ (unifSamplers (S := S) f cost).Samp))
    (hdec : ∀ b, dec (id b) = some (.inr (.base b))) :
    UnifBaseSampImpl f cost w (opSampMacros w O (unifSamplers (S := S) f cost) enc dec) where
  id := id
  cost_le b := by dsimp only [opSampMacros, _root_.MainSecurity.RAMMacros.ofTable]; rw [hdec b]; exact le_rfl
  run b := by dsimp only [opSampMacros, _root_.MainSecurity.RAMMacros.ofTable]; rw [hdec b]; rfl

end Contracts

/-! ## 3. Generic sampler generator and `SampCode` -/

section Code

variable {Bs : Type}

@[expose] def unifSampGen (w : Nat) (id : Bs → Nat) : UniformSamplerTag Bs → Gen
  | .bool => fun _ dst _ => sampBoolBlk dst
  | .index 0 => fun _ dst _ => sampIdxZeroBlk dst
  | .index (k + 1) => fun _ dst _ => sampIdxPosBlk w k dst
  | .base b => fun _ dst _ => sampBaseBlk w (id b) dst

@[expose] def unifSampLen : UniformSamplerTag Bs → Nat
  | .bool => 6 | .index 0 => 4 | .index (_ + 1) => 5 | .base _ => 9

@[expose] def unifSampReq : UniformSamplerTag Bs → Nat := fun _ => 1

variable {S : Sig} {ι : Type} {T : OracleSpec ι}

@[expose] def unifSampCodeOf (f : Bs → S.Base) (cost : Bs → Nat) [∀ b, SampleableType (S.den (f b))]
    (I : Iface S T) (w : Nat) (id : Bs → Nat) : SampCode { I with smp := unifSamplers (S := S) f cost } where
  gS := unifSampGen w id; lS := unifSampLen; rS := unifSampReq; XS := fun _ _ => 0

@[expose] def unifSampCode {f : Bs → S.Base} {cost : Bs → Nat} [∀ b, SampleableType (S.den (f b))]
    {I : Iface S T} (w : Nat) (id : Bs → Nat) (hI : I.smp = unifSamplers (S := S) f cost) : SampCode I :=
  Eq.ndrec (motive := fun s => SampCode { I with smp := s }) (unifSampCodeOf f cost I w id) hI.symm

@[simp] theorem unifSampCode_XS {f : Bs → S.Base} {cost : Bs → Nat} [∀ b, SampleableType (S.den (f b))]
    {I : Iface S T} (w : Nat) (id : Bs → Nat) (hI : I.smp = unifSamplers (S := S) f cost)
    (s : I.smp.Samp) (x : (I.smp.sDom s).denote) : (unifSampCode w id hI).XS s x = 0 := by
  cases I; dsimp only at hI; subst hI; rfl

theorem unifSampCode_R {f : Bs → S.Base} {cost : Bs → Nat} [∀ b, SampleableType (S.den (f b))]
    {I : Iface S T} {C w : Nat} {id : Bs → Nat} (hC : 3 ≤ C)
    (hI : I.smp = unifSamplers (S := S) f cost) : SampR C (unifSampCode w id hI) := by
  cases I; dsimp only at hI; subst hI; exact ⟨fun _ => by dsimp only [unifSampCode, unifSampCodeOf, unifSampReq]; omega⟩

end Code

/-! ## 4. `atomicBaseSamplers` instantiation -/

section Atomic

variable {ℓ : Nat} {Pt : Type} {ι : Type} {T : OracleSpec ι}

@[expose] def atomicBitLen : AtomicBaseUnif → Nat | .bv128 => 128 | .bv256 => 256 | .bv512 => 512

theorem atomicBitLen_le (b : AtomicBaseUnif) : atomicBitLen b ≤ 512 := by cases b <;> decide

@[expose] def atomicBaseEnc (ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    UnifBaseEnc (S := atomicSig ℓ Pt) AtomicBaseUnif.sort where
  bitLen := atomicBitLen
  len_eq b y := by cases b <;> exact encode_bitVec_length y
  len_le := atomicBitLen_le

theorem atomic_tBaseU_le {w : Nat} (hw : 35 ≤ w) (b : AtomicBaseUnif) :
    tBaseU w (atomicBitLen b) b.cost ≤ 19 * b.cost := by
  have := wordsFor_128_le hw; have := wordsFor_256_le hw; have := wordsFor_512_le hw
  cases b <;> (simp only [tBaseU, baseOutWU, atomicBitLen, AtomicBaseUnif.cost]; omega)

theorem atomic_tBaseU_le_mul {w B : Nat} (hw : 35 ≤ w) (hB : 19 ≤ B) (b : AtomicBaseUnif) :
    tBaseU w (atomicBitLen b) b.cost ≤ B * b.cost := le_trans (atomic_tBaseU_le hw b) (Nat.mul_le_mul_right _ hB)

@[expose] def atomicSampCode {I : Iface (atomicSig ℓ Pt) T} (w : Nat) (id : AtomicBaseUnif → Nat)
    (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) : SampCode I := unifSampCode w id hI

@[simp] theorem atomicSampCode_XS {I : Iface (atomicSig ℓ Pt) T} (w : Nat) (id : AtomicBaseUnif → Nat)
    (hI : I.smp = atomicBaseSamplers ℓ Pt) (s : I.smp.Samp) (x : (I.smp.sDom s).denote) :
    (atomicSampCode w id hI).XS s x = 0 := unifSampCode_XS w id hI s x

theorem atomicSampCode_R {I : Iface (atomicSig ℓ Pt) T} {C w : Nat} {id : AtomicBaseUnif → Nat}
    (hC : 3 ≤ C) (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) : SampR C (atomicSampCode w id hI) :=
  unifSampCode_R hC hI

end Atomic

/-! ## 5. Per-tag `PrimOKC` proofs -/

section PrimProofs

variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
  [∀ b, SampleableType (S.den (f b))] {ι : Type} {T : OracleSpec ι}

abbrev withUnifSamp (f : Bs → S.Base) (cost : Bs → Nat) [∀ b, SampleableType (S.den (f b))]
    (I : Iface S T) : Iface S T := { I with smp := unifSamplers (S := S) f cost }

abbrev withUnifSampFn (f : Bs → S.Base) (cost : Bs → Nat) [∀ b, SampleableType (S.den (f b))]
    (sampFn : (s : UniformSamplerTag Bs) → Unit → ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T) : Iface S T := { I with smp := { unifSamplers (S := S) f cost with samp := sampFn } }

theorem jspec_pre1_rand_suf {ι' : Type} {spec : OracleSpec ι'} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {o : Nat} {α : Type}
    (pre suf : List (RAMInstr numRegs)) (d s : Fin numRegs) (u : Nat)
    (val : Fin (u + 1) → α) {Pre : RAMCfg numRegs → Prop}
    (hpreLen : pre.length = 1) (hblk : BlockAt p o (pre ++ [.rand d s] ++ suf))
    (hSafePre : ∀ c, Pre c → SafeAll w pre c)
    (hRand : ∀ c, Pre c → (execs pre c).data.regs s = u ∧ Fits w u)
    (hSafeSuf : ∀ c (v : Fin (u + 1)), Pre c →
      SafeAll w suf (adv (execs pre c) ((execs pre c).data.set d v.val) (execs pre c).touched)) :
    JSpec (spec := spec) w M p o (1 + 1 + suf.length) Pre
      (fun c a c' => ∃ v : Fin (u + 1), a = val v ∧
        c' = execs suf (adv (execs pre c) ((execs pre c).data.set d v.val) (execs pre c).touched))
      (1 + 1 + suf.length)
      (fun c => (fun v : Fin (u + 1) => some (val v,
          execs suf (adv (execs pre c) ((execs pre c).data.set d v.val) (execs pre c).touched))) <$>
        simulateQ (ramLiftCoins spec) ($[0..u] : ProbComp (Fin (u + 1)))) := by
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk (by simp [hpreLen] : (pre ++ [RAMInstr.rand d s]).length = 2)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 hpreLen
  have j12 := JSpec.bind ((hpreLen ▸ jspec_straight (spec := spec) (w := w) (M := M) pre o hb1 ()).mono
      hSafePre (fun _ _ _ _ h => h) le_rfl)
    (fun _ => jspec_rand (spec := spec) (w := w) (M := M) d s u hb2.singleton)
    (fun c _ _ _ hc _ ⟨_, hc₁⟩ => hc₁ ▸ hRand c hc)
  have j123 := JSpec.bind j12 (fun v => jspec_straight (spec := spec) suf (o + (1 + 1)) (by simpa [Nat.add_assoc] using hb3) (val v))
    (fun c v _ _ hc _ ⟨_, _, _, ⟨_, hc₁⟩, _, hc₂⟩ => by subst hc₁; subst hc₂; exact hSafeSuf c v hc)
  refine (j123.congr_F (fun _ _ _ => by simp [obind, ramLiftCoins, ProbComp.uniformFin_def, map_eq_bind_pure_comp, bind_assoc])).mono
    (fun _ h => h) (fun _ _ _ _ ⟨v, _, _, ⟨_, _, _, ⟨_, hc₁⟩, _, hc₂⟩, _, ha, hc'⟩ => by subst hc₁; subst hc₂; exact ⟨v, ha, hc'⟩) le_rfl

theorem primOKC_index_zero_of {O : Ops S}
    (sampFn : (s : UniformSamplerTag Bs) → Unit → ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote),
      (wireSpec (withUnifSampFn f cost sampFn I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampFn f cost sampFn I)}
    (hB : 4 ≤ B) (hs : sampFn (.index 0) () = pure 0) :
    PrimOKC (O := O) (I := withUnifSampFn f cost sampFn I) w M sEnc A
      (fun _ dst _ => sampIdxZeroBlk dst) 4 1
      (fun _ => Comp.sample (I := withUnifSampFn f cost sampFn I) (UniformSamplerTag.index 0) (.var .zero))
      (fun _ => B * (withUnifSampFn f cost sampFn I).smp.sCost (UniformSamplerTag.index 0)) := by
  refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => 4, fun _ _ =>
    le_trans (show 4 ≤ B * 1 by omega) (Nat.mul_le_mul_left B (by show 1 ≤ bits 0 + 1; omega)), ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  refine ⟨fun c => pure (some (0, execs (sampIdxZeroBlk dst) c)), fun _ => by simp [wireEvalA_sample, hs],
    (jspec_straight (spec := wireSpec (withUnifSampFn f cost sampFn I)) (sampIdxZeroBlk dst) o hblk (0 : Nat)).mono
      (fun c ⟨⟨_, _, _, hwin, hhb, hfit, _⟩, _⟩ => by
        have h0 : Fits w 0 := Nat.two_pow_pos w
        simp +decide [sampIdxZeroBlk, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, h0,
          fits_mono hfit (by omega : dst ≤ _), fits_mono hfit (by omega : c.data.regs regFp + dst ≤ _)])
      (fun c v c' _ ⟨hv, hc'⟩ => by
        subst hv; subst hc'; have h0 : Fits w 0 := Nat.two_pow_pos w
        exact ⟨⟨by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval, Interface.Repr, h0],
          fun a _ ha => by simp +decide [sampIdxZeroBlk, execs, exec, RAMData.set, RAMBinOp.eval, Function.update_of_ne (show a ≠ c.data.regs regFp + dst by omega)]⟩,
          mem_gsupp_sample (withUnifSampFn f cost sampFn I) A (.index 0) (.var .zero) ρ (by simp [hs])⟩) le_rfl⟩

theorem primOKC_index_zero {O : Ops S} (I : Iface S T)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (hB : 4 ≤ B) :
    PrimOKC (O := O) (I := withUnifSamp f cost I) w M sEnc A
      (fun _ dst _ => sampIdxZeroBlk dst) 4 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.index 0) (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost (UniformSamplerTag.index 0)) :=
  primOKC_index_zero_of (unifSamplers (S := S) f cost).samp I hB sampleIndex_zero_eq

theorem primOKC_index_succ_of {O : Ops S}
    (sampFn : (s : UniformSamplerTag Bs) → Unit → ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T) (k : Nat)
    [BitCodec (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote),
      (wireSpec (withUnifSampFn f cost sampFn I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampFn f cost sampFn I)}
    (hB : 5 ≤ B) (hs : sampFn (.index (k + 1)) () = sampleIndex (k + 1)) :
    PrimOKC (O := O) (I := withUnifSampFn f cost sampFn I) w M sEnc A
      (fun _ dst _ => sampIdxPosBlk w k dst) 5 1
      (fun _ => Comp.sample (I := withUnifSampFn f cost sampFn I) (UniformSamplerTag.index (k + 1)) (.var .zero))
      (fun _ => B * (withUnifSampFn f cost sampFn I).smp.sCost (UniformSamplerTag.index (k + 1))) := by
  refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => 5, fun _ _ =>
    le_trans (show 5 ≤ B * 1 by omega) (Nat.mul_le_mul_left B (by show 1 ≤ bits (k + 1) + 1; omega)), ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  let cm : Comp O (withUnifSampFn f cost sampFn I) (Ty.unit :: Δ) .nat :=
    Comp.sample (I := withUnifSampFn f cost sampFn I) (UniformSamplerTag.index (k + 1)) (.var .zero)
  by_cases hcf : compFitsW w sEnc A cm ρ
  · have hkFit : Fits w k := hcf.2 k (by change k ∈ support (sampFn (.index (k + 1)) ()); rw [hs]; exact mem_support_sampleIndex_last k)
    have hmin : min k (wordCap w) = k := by unfold wordCap; unfold Fits at hkFit; omega
    have j := jspec_pre1_rand_suf (spec := wireSpec (withUnifSampFn f cost sampFn I)) (w := w)
      (M := M) (sampIdxPosPre w k) (sampIdxPosSuf dst) r2 r2 k Fin.val
      (Pre := fun c => FramePre w sEnc ρ offs hb dst room 5 c ∧ compFitsW w sEnc A cm ρ) rfl hblk
      (fun _ _ => by simp +decide [sampIdxPosPre, hmin, SafeAll, Safe, hkFit])
      (fun _ _ => ⟨by simp +decide [sampIdxPosPre, hmin, execs, exec, RAMData.set], hkFit⟩)
      (fun c _ ⟨⟨_, _, _, hwin, hhb, hfit, _⟩, _⟩ => by
        simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
          fits_mono hfit (by omega : dst ≤ _), fits_mono hfit (by omega : c.data.regs regFp + dst ≤ _)])
    refine ⟨_, fun _ => by
      rw [show ramLiftCoins (wireSpec (withUnifSampFn f cost sampFn I)) = wireCoins _ from rfl,
        guardRun_wireCoins, wireEvalA_sample]
      change _ = some <$> simulateQ (wireCoins _) (sampFn (.index (k + 1)) ()); rw [hs, sampleIndex_succ_eq, simulateQ_map]; simp [Functor.map_map],
      j.mono (fun _ h => h) (fun c v c' _ ⟨u, hv, hc'⟩ => by
        subst hv; subst hc'
        exact ⟨⟨by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
          by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval, Interface.Repr, fits_mono hkFit (Nat.le_of_lt_succ u.isLt)],
          fun a _ ha => by simp +decide [sampIdxPosPre, sampIdxPosSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval, Function.update_of_ne (show a ≠ c.data.regs regFp + dst by omega)]⟩,
          mem_gsupp_sample _ A (.index (k + 1)) (.var .zero) ρ
            (by change u.val ∈ support (sampFn (.index (k + 1)) ()); rw [hs, sampleIndex_succ_eq, support_map]; exact ⟨u, by simp, rfl⟩)⟩) le_rfl⟩
  · exact ⟨fun c => (fun v => some (v, c)) <$> simulateQ (wireCoins (withUnifSampFn f cost sampFn I)) (sampleIndex (k + 1)),
      fun _ => by rw [guardRun_wireCoins, wireEvalA_sample]; change _ = some <$> simulateQ _ (sampFn (.index (k + 1)) ()); rw [hs]; simp [Functor.map_map],
      JSpec.vacuous (fun _ hc => hcf hc.2)⟩

theorem primOKC_index_succ {O : Ops S} (I : Iface S T) (k : Nat)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (hB : 5 ≤ B) :
    PrimOKC (O := O) (I := withUnifSamp f cost I) w M sEnc A
      (fun _ dst _ => sampIdxPosBlk w k dst) 5 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.index (k + 1)) (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost (UniformSamplerTag.index (k + 1))) :=
  primOKC_index_succ_of (unifSamplers (S := S) f cost).samp I k hB rfl

theorem primOKC_bool_of {O : Ops S}
    (sampFn : (s : UniformSamplerTag Bs) → Unit → ProbComp ((unifSamplers (S := S) f cost).sTy s).denote)
    (I : Iface S T)
    [BitCodec (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSampFn f cost sampFn I).Tag, ((withUnifSampFn f cost sampFn I).dom g).denote),
      (wireSpec (withUnifSampFn f cost sampFn I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSampFn f cost sampFn I)}
    (hw : 1 ≤ w) (hB : 6 ≤ B) (hs : sampFn .bool () = $ᵗ Bool) :
    PrimOKC (O := O) (I := withUnifSampFn f cost sampFn I) w M sEnc A
      (fun _ dst _ => sampBoolBlk dst) 6 1
      (fun _ => Comp.sample (I := withUnifSampFn f cost sampFn I) UniformSamplerTag.bool (.var .zero))
      (fun _ => B * (withUnifSampFn f cost sampFn I).smp.sCost UniformSamplerTag.bool) := by
  refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => 6, fun _ _ => by show 6 ≤ B * 1; omega, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  let cm : Comp O (withUnifSampFn f cost sampFn I) (Ty.unit :: Δ) .bool :=
    Comp.sample (I := withUnifSampFn f cost sampFn I) UniformSamplerTag.bool (.var .zero)
  have h1Fit : Fits w 1 := Nat.one_lt_two_pow (by omega)
  let bOf (u : Fin 2) : Bool := (FinEnum.equiv (α := Bool)).symm u
  have j := jspec_pre1_rand_suf (spec := wireSpec (withUnifSampFn f cost sampFn I)) (w := w)
    (M := M) sampBoolPre (sampBoolSuf dst) r3 r2 1 bOf
    (Pre := fun c => FramePre w sEnc ρ offs hb dst room 6 c ∧ compFitsW w sEnc A cm ρ) rfl hblk
    (fun _ _ => by simp +decide [sampBoolPre, SafeAll, Safe, h1Fit])
    (fun _ _ => ⟨by simp +decide [sampBoolPre, execs, exec, RAMData.set], h1Fit⟩)
    (fun c u ⟨⟨_, _, _, hwin, hhb, hfit, _⟩, _⟩ => by
      simp +decide [sampBoolPre, sampBoolSuf, adv, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
        fits_mono h1Fit (by omega : 1 - u.val ≤ 1), fits_mono hfit (by omega : dst ≤ _), fits_mono hfit (by omega : c.data.regs regFp + dst ≤ _)])
  refine ⟨_, fun _ => by
    rw [show ramLiftCoins (wireSpec (withUnifSampFn f cost sampFn I)) = wireCoins _ from rfl, guardRun_wireCoins, wireEvalA_sample]
    change _ = some <$> simulateQ (wireCoins _) (sampFn .bool ()); rw [hs, selectElem_bool_eq, simulateQ_map]; simp [bOf, Functor.map_map],
    j.mono (fun _ h => h) (fun c v c' _ ⟨u, hv, hc'⟩ => by
      subst hv; subst hc'
      exact ⟨⟨by simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        by simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        by simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        by dsimp only [Interface.Repr, bOf]; rw [← bool_fin2_word u]; simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval],
        fun a _ ha => by simp +decide [sampBoolPre, sampBoolSuf, adv, execs, exec, RAMData.set, RAMBinOp.eval, Function.update_of_ne (show a ≠ c.data.regs regFp + dst by omega)]⟩,
        mem_gsupp_sample _ A .bool (.var .zero) ρ (by change bOf u ∈ support (sampFn .bool ()); rw [hs]; exact mem_support_uniformSample _)⟩) le_rfl⟩

theorem primOKC_bool {O : Ops S} (I : Iface S T)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (hw : 1 ≤ w) (hB : 6 ≤ B) :
    PrimOKC (O := O) (I := withUnifSamp f cost I) w M sEnc A
      (fun _ dst _ => sampBoolBlk dst) 6 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) UniformSamplerTag.bool (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost UniformSamplerTag.bool) :=
  primOKC_bool_of (unifSamplers (S := S) f cost).samp I hw hB rfl

theorem primOKC_base {O : Ops S} (I : Iface S T)
    [BitCodec (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (withUnifSamp f cost I).Tag, ((withUnifSamp f cost I).dom g).denote),
      (wireSpec (withUnifSamp f cost I)).Range q)]
    {w B : Nat} {M : RAMMacros} {A : AnsPred (withUnifSamp f cost I)} (E : UnifBaseEnc f)
    (impl : UnifBaseSampImpl f cost w M) (hw : 35 ≤ w) (b : Bs)
    (htB : tBaseU w (E.bitLen b) (cost b) ≤ B * cost b) :
    PrimOKC (O := O) (I := withUnifSamp f cost I) w M sEnc A
      (fun _ dst _ => sampBaseBlk w (impl.id b) dst) 9 1
      (fun _ => Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.base b) (.var .zero))
      (fun _ => B * (withUnifSamp f cost I).smp.sCost (UniformSamplerTag.base b)) := by
  refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => tBaseU w (E.bitLen b) (cost b), fun _ _ => htB, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  let cm : Comp O (withUnifSamp f cost I) (Ty.unit :: Δ) (.base (f b)) :=
    Comp.sample (I := withUnifSamp f cost I) (UniformSamplerTag.base b) (.var .zero)
  have hw0 : 0 < w := by omega
  have hmax : max w 1 = w := Nat.max_eq_left (by omega)
  have h16w := sixteen_mul_lt_two_pow hw; have hbl := E.len_le b
  have hout16 := baseOutWU_le_sixteen hw hbl; have houtT := baseOutWU_le_tBaseU w (E.bitLen b) (cost b)
  obtain ⟨hb12, hb3⟩ := blockAt_app hblk (rfl : (sampBasePre ++ [RAMInstr.macro (impl.id b) r2 r3 r2 r4]).length = 3)
  obtain ⟨hb1, hb2⟩ := blockAt_app hb12 (rfl : sampBasePre.length = 2)
  let encF (y : S.den (f b)) : List Bool := @BitCodec.encode _ ((Ty.base (S := S) (f b)).wordCodec w) y
  have hpack_y : ∀ y : S.den (f b), packBits w (encF y) = (sEnc (f b) y).length :: packBits w (sEnc (f b) y) := fun y => by
    have hp := packBits_encode w (Ty.base (S := S) (f b)) y (by rw [hmax]; show Fits w (sEnc (f b) y).length; rw [E.len_eq]; unfold Fits; omega)
    rwa [hmax] at hp
  have hpackLen_y : ∀ y : S.den (f b), (packBits w (encF y)).length = baseOutWU w (E.bitLen b) := fun y => by
    rw [hpack_y y, List.length_cons, packBits_length hw0, E.len_eq]; simp only [baseOutWU]; omega
  have hencLen_y : ∀ y : S.den (f b), (encF y).length = baseOutWU w (E.bitLen b) * w := fun y => by
    have hwLen : ((Ty.base (S := S) (f b)).wordEnc w y).length = baseOutWU w (E.bitLen b) := by
      change ((sEnc (f b) y).length :: packBits w (sEnc (f b) y)).length = _
      rw [List.length_cons, packBits_length hw0, E.len_eq]; simp only [baseOutWU]; omega
    simpa only [hmax, hwLen] using encode_length w (Ty.base (S := S) (f b)) y
  let tMac := 1 + cost b + baseOutWU w (E.bitLen b)
  let Pre0 : RAMCfg numRegs → Prop := fun c => FramePre w sEnc ρ offs hb dst room (tBaseU w (E.bitLen b) (cost b)) c ∧ compFitsW w sEnc A cm ρ
  let stepCfg (c : RAMCfg numRegs) (y : S.den (f b)) : RAMCfg numRegs :=
    execs (sampBaseSuf w dst) (macroCfg w M (execs sampBasePre c) r2 r3 r2 r4 (impl.id b) (encF y))
  let F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec (withUnifSamp f cost I)) (Option (S.den (f b) × RAMCfg numRegs)) :=
    fun c => (fun y => some (y, stepCfg c y)) <$> simulateQ (wireCoins (withUnifSamp f cost I)) ($ᵗ (S.den (f b)))
  refine ⟨F, fun _ => by dsimp only [F]; rw [guardRun_wireCoins, wireEvalA_sample]; dsimp only [unifSamplers]; simp [Functor.map_map], ?_⟩
  have h0Fit : Fits w 0 := Nat.two_pow_pos w; have hwFit : Fits w w := Nat.lt_two_pow_self
  have j12 := JSpec.bind
    ((jspec_straight (spec := wireSpec (withUnifSamp f cost I)) (w := w) (M := M) sampBasePre o hb1 ()).mono
      (Pre' := Pre0) (fun _ _ => by simp +decide [sampBasePre, SafeAll, Safe, h0Fit]) (fun _ _ _ _ h => h) le_rfl)
    (fun _ => jspec_macro_samp (spec := wireSpec (withUnifSamp f cost I)) (w := w) (M := M) (impl.id b) tMac (by omega)
      ($ᵗ (S.den (f b))) encF hb2.singleton (impl.run b) (Pre := fun c₁ => ∃ c, Pre0 c ∧ c₁ = execs sampBasePre c)
      (fun c₁ ⟨c, ⟨⟨_, _, _, _, _, hfit, _⟩, _⟩, hc₁⟩ => by
        subst hc₁
        have hr2 : (execs sampBasePre c).data.regs r2 = c.data.regs regHp := by simp +decide [sampBasePre, execs, exec, RAMData.set]
        refine ⟨by simp +decide [sampBasePre, execs, exec, RAMData.set], hr2 ▸ fits_mono hfit (by omega), fun y _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
        · rw [hencLen_y y]; exact lt_of_le_of_lt (Nat.mul_le_mul_right w hout16) h16w
        · rw [hr2, hpackLen_y y]; exact fits_mono hfit (by omega)
        · rw [hpackLen_y y]; have := impl.cost_le b; omega))
    (fun c _ _ _ hpre0 _ ⟨_, hc₁⟩ => ⟨c, hpre0, hc₁⟩)
  have j123 := JSpec.bind j12 (fun y => jspec_straight (spec := wireSpec (withUnifSamp f cost I)) (sampBaseSuf w dst)
      (o + (2 + 1)) (by simpa [sampBasePre, Nat.add_assoc] using hb3) y)
    (fun c y _ _ ⟨⟨_, _, _, hwin, hbh, hfit, _⟩, _⟩ _ ⟨_, _, _, ⟨_, hc₁⟩, _, _, hc₂⟩ => by
      subst hc₁; subst hc₂
      have hdiv : (encF y).length / w = baseOutWU w (E.bitLen b) := by rw [hencLen_y y]; exact Nat.mul_div_cancel _ hw0
      simp +decide [sampBasePre, sampBaseSuf, macroCfg, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
        hwFit, hdiv, fits_mono hfit (by omega : baseOutWU w (E.bitLen b) ≤ _),
        fits_mono hfit (by omega : c.data.regs regHp + baseOutWU w (E.bitLen b) ≤ _),
        fits_mono hfit (by omega : dst ≤ _), fits_mono hfit (by omega : c.data.regs regFp + dst ≤ _)])
  refine (j123.congr_F (fun _ _ _ => by
    simp [F, stepCfg, obind, show ramLiftCoins (wireSpec (withUnifSamp f cost I)) = wireCoins _ from rfl, map_eq_bind_pure_comp, bind_assoc])).mono
    (fun _ h => h) (fun c v c' ⟨⟨_, _, hb0, hwin, hbh, hfit, _⟩, _⟩ ⟨y, _, _, ⟨_, _, _, ⟨_, hc₁⟩, _, hyS, hc₂⟩, _, hv, hc'⟩ => ?_)
    (by dsimp only [sampBasePre, sampBaseSuf, List.length_cons, List.length_nil, tMac, tBaseU]; omega)
  subst hc₁; subst hc₂; subst v; subst hc'
  have hdiv : (encF y).length / w = baseOutWU w (E.bitLen b) := by rw [hencLen_y y]; exact Nat.mul_div_cancel _ hw0
  let hp₀ := c.data.regs regHp; let fp₀ := c.data.regs regFp; let bs := sEnc (f b) y; let wsOut := bs.length :: packBits w bs
  have hc'Fp : (stepCfg c y).data.regs regFp = fp₀ := by simp +decide [stepCfg, sampBasePre, sampBaseSuf, macroCfg, execs, exec, RAMData.set, RAMBinOp.eval, hdiv, fp₀]
  have hc'Hp : (stepCfg c y).data.regs regHp = hp₀ + baseOutWU w (E.bitLen b) := by simp +decide [stepCfg, sampBasePre, sampBaseSuf, macroCfg, execs, exec, RAMData.set, RAMBinOp.eval, hdiv, hp₀]
  have hc'Mem : (stepCfg c y).data.mem = Function.update (writeWords c.data.mem hp₀ wsOut) (fp₀ + dst) hp₀ := by
    simp +decide [stepCfg, sampBasePre, sampBaseSuf, macroCfg, execs, exec, RAMData.set, RAMBinOp.eval, hdiv, hpack_y y, hp₀, fp₀, wsOut, bs]
  refine ⟨⟨hc'Fp, by rw [hc'Hp]; omega, by dsimp only; rw [hc'Hp]; omega, ?_,
    fun a ha _ => by rw [hc'Mem, Function.update_of_ne (by omega)]; exact writeWords_out c.data.mem hp₀ wsOut a (Or.inl ha)⟩,
    mem_gsupp_sample _ A (.base b) (.var .zero) ρ hyS⟩
  rw [hc'Hp, hc'Mem, Function.update_self]
  refine ⟨by omega, by rw [E.len_eq]; unfold Fits; omega,
    by rw [Function.update_of_ne (by omega)]; have hw0' := writeWords_in c.data.mem hp₀ wsOut 0 (by simp [wsOut]); simpa [wsOut, bs] using hw0',
    hbh, by rw [E.len_eq]; simp only [baseOutWU]; omega, ?_⟩
  rw [unpackWords_congr w (hp₀ + 1) bs.length (mem := writeWords c.data.mem (hp₀ + 1) (packBits w bs)) (fun j hj => by
    rw [Function.update_of_ne (by omega)]
    have hw1 := writeWords_in c.data.mem hp₀ wsOut (j + 1) (by simp only [wsOut, List.length_cons, packBits_length hw0]; omega)
    have hw2 := writeWords_in c.data.mem (hp₀ + 1) (packBits w bs) j (by rwa [packBits_length hw0])
    rw [show hp₀ + 1 + j = hp₀ + (j + 1) by omega, hw1, show hp₀ + (j + 1) = hp₀ + 1 + j by omega, hw2]; rfl)]
  exact unpackWords_writeWords_packBits hw0 c.data.mem (hp₀ + 1) bs

end PrimProofs

/-! ## 6. Assembled `SampCodeOK` -/

section AssembleSamp

theorem unifSampCode_ok {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} {cost : Bs → Nat}
    [∀ b, SampleableType (S.den (f b))] {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w B : Nat} {M : RAMMacros} (E : UnifBaseEnc f) (impl : UnifBaseSampImpl f cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hB : 6 ≤ B)
    (htB : ∀ b, tBaseU w (E.bitLen b) (cost b) ≤ B * cost b)
    (hI : I.smp = unifSamplers (S := S) f cost) :
    SampCodeOK (O := O) w M sEnc A B (unifSampCode w impl.id hI) := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, encQ, decQ, qCost, smp⟩; dsimp only at hI; subst hI
  let I₀ : Iface S T := ⟨fwdU, uCost, Tag, dom, cod, encQ, decQ, qCost, unifSamplers (S := S) f cost⟩
  rintro (_ | (_ | k) | b) <;>
    dsimp only [SampCodeOK, CompGen.SampOK, unifSampCode, unifSampCodeOf, unifSampGen, unifSampLen, unifSampReq]
  · simpa using primOKC_bool (O := O) (f := f) (cost := cost) I₀ (w := w) (B := B) (M := M) (A := A) (by omega) hB
  · simpa using primOKC_index_zero (O := O) (f := f) (cost := cost) I₀ (w := w) (B := B) (M := M) (A := A) (by omega)
  · simpa using primOKC_index_succ (O := O) (f := f) (cost := cost) I₀ k (w := w) (B := B) (M := M) (A := A) (by omega)
  · simpa using primOKC_base (O := O) I₀ (w := w) (B := B) (M := M) (A := A) E impl hw b (htB b)

variable {ℓ : Nat} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}

theorem atomicSampCode_ok {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w B : Nat} {M : RAMMacros}
    (impl : UnifBaseSampImpl (S := atomicSig ℓ Pt) AtomicBaseUnif.sort AtomicBaseUnif.cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hB : 19 ≤ B)
    (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) :
    SampCodeOK (O := O) w M sEnc A B (atomicSampCode w impl.id hI) :=
  unifSampCode_ok (atomicBaseEnc ℓ Pt) impl A hw (by omega) (fun b => atomic_tBaseU_le_mul hw hB b) hI

theorem atomicSampCode_ok35 {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros}
    (impl : UnifBaseSampImpl (S := atomicSig ℓ Pt) AtomicBaseUnif.sort AtomicBaseUnif.cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) :
    SampCodeOK (O := O) w M sEnc A 35 (atomicSampCode w impl.id hI) :=
  atomicSampCode_ok impl A hw (by omega) hI

theorem atomicSampCode_ok35' {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {qc : BitCodec (Σ g : I.Tag, (I.dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)}
    {w : Nat} {M : RAMMacros}
    (impl : UnifBaseSampImpl (S := atomicSig ℓ Pt) AtomicBaseUnif.sort AtomicBaseUnif.cost w M)
    (A : AnsPred I) (hw : 35 ≤ w) (hI : I.smp = atomicBaseSamplers ℓ Pt := by rfl) :
    @SampCodeOK _ O _ _ I qc ac w M sEnc A 35 (atomicSampCode w impl.id hI) :=
  letI := qc; letI := ac; atomicSampCode_ok35 impl A hw hI

end AssembleSamp

end Computational.Proofs.WordRAM.Compile.UnifSamp
