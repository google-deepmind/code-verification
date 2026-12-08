/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import rChain, foldSub, linkRegs, RAMProgram appear in public signatures
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall

/-!
# Register-Banked Single-Relocation Phase Unit (`relocCallUnit2`)

Proof-only variant of `TransducerCompose.relocCallUnit` in which `.load`/`.store` add a dedicated
bank-base register `bankReg` (instead of materialising `bankBase` with a `.const`), so every
relocated memory access costs `2` steps rather than `3`. All body-placement, dispatch-return,
step-classification, `ProgAllowed`, and instruction-bit lemmas instantiate the shared generic
engines in `TransducerCompose` and `AutoLinkNativeRelocCall`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.RelocCallUnit2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot ShortAnsAt natFieldBits ramInstrBits ramProgramBits ramRunHaltsAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_length_le
  natFieldBits_le_of_lt_pow ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (exec_bin exec_load exec_store fR
  fR_injective isProtectedCapReg linkRegs not_isProtectedCapReg_fR regOutLen regRetIdx regTmp1
  regZero sysReg_ne_fR)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispFuel
  advHaltSitesAux advQuerySitesAux binTreeAux_progAllowed mapCond progAllowed_append)
open Computational.Proofs.WordRAM.Link.TransducerCompose (RelocCallStepGen advHaltSitesAux_len_le
  advQuerySitesAux_len_le compileCallBodyAux_progAllowed_gen compileCallBodyAux_progAt_gen
  compileCallHStubsAux compileCallHStubsAux_length compileCallHStubsAux_progAllowed
  compileCallQStubsAux compileCallQStubsAux_length compileCallQStubsAux_progAllowed
  relocCallDisp_exec_gen relocCall_step_classify_gen)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (InstrSmallC ProgSmallC immCapC rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain)

section RelocCallUnit2

/-- Per-instruction inline body length in `relocCallUnit2`: `2` for `.load`/`.store`, `1` otherwise. -/
@[expose] def callInstrLen2 {r₀ : ℕ} : RAMInstr r₀ → ℕ
  | .load _ _ | .store _ _ => 2
  | _ => 1

theorem callInstrLen2_le_two {r₀ : ℕ} (instr : RAMInstr r₀) : callInstrLen2 instr ≤ 2 := by
  cases instr <;> simp [callInstrLen2]

@[expose] def callOff2 {r₀ : ℕ} (p : RAMProgram r₀) (t : ℕ) : ℕ :=
  ((p.take t).map callInstrLen2).sum

@[simp] theorem callOff2_zero {r₀ : ℕ} (p : RAMProgram r₀) : callOff2 p 0 = 0 := by
  simp [callOff2]

theorem callOff2_succ {r₀ : ℕ} (p : RAMProgram r₀) {i : ℕ} (hi : i < p.length) :
    callOff2 p (i + 1) = callOff2 p i + callInstrLen2 p[i] := by
  unfold callOff2
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

theorem callOff2_le_sum {r₀ : ℕ} (p : RAMProgram r₀) (t : ℕ) :
    callOff2 p t ≤ (p.map callInstrLen2).sum := by
  unfold callOff2
  conv_rhs => rw [← List.take_append_drop t p, List.map_append, List.sum_append]
  omega

theorem sum_callInstrLen2_le {r₀ : ℕ} :
    ∀ (xs : List (RAMInstr r₀)), (xs.map callInstrLen2).sum ≤ 2 * xs.length
  | [] => by simp
  | instr :: rest => by
      have h1 := callInstrLen2_le_two instr
      have h2 := sum_callInstrLen2_le rest
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Inline instruction translation in `relocCallUnit2`, addressing the bank through `bankReg`. -/
@[expose] def compileCallInstr2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) : RAMProgram (linkRegs r_R r_A) :=
  let regOf : Fin r₀ → Fin (linkRegs r_R r_A) := fun i => fR (emb i)
  let safeT : ℕ → ℕ := fun t => if t < p.length then basePC + callOff2 p t else faultPC
  match instr with
  | .const d v => [.const (regOf d) v]
  | .copy d s => [.copy (regOf d) (regOf s)]
  | .bin op d j₁ j₂ => [.bin op (regOf d) (regOf j₁) (regOf j₂)]
  | .load d a =>
      [ .bin .add regTmp1 (regOf a) bankReg,
        .load (regOf d) regTmp1 ]
  | .store a s =>
      [ .bin .add regTmp1 (regOf a) bankReg,
        .store regTmp1 (regOf s) ]
  | .jump t => [.jump (safeT t)]
  | .branch cnd t => [.branch (mapCond regOf cnd) (safeT t)]
  | .rand d s => [.rand (regOf d) (regOf s)]
  | .macro _ _ _ _ _ => [.jump faultPC]
  | .query _ _ _ _ => [.jump (qStubsBase + 11 * qOrd)]
  | .halt _ _ => [.jump (hStubsBase + 5 * hOrd)]

@[simp] theorem compileCallInstr2_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) :
    (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p
        qOrd hOrd instr).length = callInstrLen2 instr := by
  cases instr <;> rfl

/-- Compile `xs` inline (bank via `bankReg`), routing `.query` and `.halt` to parameterized stubs. -/
@[expose] def compileCallBodyAux2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ℕ → ℕ → List (RAMInstr r₀) → RAMProgram (linkRegs r_R r_A)
  | _, _, [] => [.jump faultPC]
  | qOrd, hOrd, instr :: rest =>
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      compileCallInstr2 emb bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd instr ++
        compileCallBodyAux2 emb bankReg basePC qStubsBase hStubsBase faultPC p qOrd' hOrd' rest

@[simp] theorem compileCallBodyAux2_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p
          qOrd hOrd xs).length = (xs.map callInstrLen2).sum + 1
  | _, _, [] => rfl
  | qOrd, hOrd, instr :: rest => by
      simp [compileCallBodyAux2, compileCallBodyAux2_length _ _ _ _ _ _ _ _ _ rest, Nat.add_assoc]

theorem compileCallBodyAux2_progAt {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p₀ : RAMProgram r₀)
    {p : RAMProgram (linkRegs r_R r_A)} :
    ∀ (off pc qOrd hOrd : ℕ) (xs : List (RAMInstr r₀))
      (_hP : ProgAt p off
        (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀
          qOrd hOrd xs))
      (i : ℕ) (hi : i < xs.length),
      let curOff := off + ((xs.take i).map callInstrLen2).sum
      match xs[i] with
      | .query ptr len outR outLen =>
          ∃ (k : ℕ) (hk : k < (advQuerySitesAux pc xs).length),
            ProgAt p curOff [.jump (qStubsBase + 11 * (qOrd + k))] ∧
            (advQuerySitesAux pc xs)[k] = (pc + i, ptr, len, outR, outLen)
      | .halt ptr len =>
          ∃ (m : ℕ) (hm : m < (advHaltSitesAux pc xs).length),
            ProgAt p curOff [.jump (hStubsBase + 5 * (hOrd + m))] ∧
            (advHaltSitesAux pc xs)[m] = (pc + i, ptr, len)
      | instr =>
          ProgAt p curOff
            (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              0 0 instr) :=
  compileCallBodyAux_progAt_gen callInstrLen2
    (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀)
    (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀)
    qStubsBase hStubsBase
    (compileCallInstr2_length emb bankReg basePC qStubsBase hStubsBase faultPC p₀)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun q h instr hNQ hNH => by cases instr <;> first | rfl | exact absurd rfl (hNQ _ _ _ _) | exact absurd rfl (hNH _ _))

/-- Return-dispatch leaves for `relocCallUnit2`: leaf `k` sets `fR (emb outLen_k) := regOutLen`
and jumps to `basePC + callOff2 p (pc_k + 1)`. -/
@[expose] def callDispLeaves2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R) (basePC : ℕ)
    (p : RAMProgram r₀) (qSites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)) :
    List (Fin (linkRegs r_R r_A) × ℕ) :=
  qSites.map fun (pc, _, _, _, outLen) => (fR (emb outLen), basePC + callOff2 p (pc + 1))

/-- Entry PC of `relocCallUnit2`'s `binTreeAux` return dispatcher. -/
@[expose] def relocCallDispPC2 {r₀ : ℕ} (basePC : ℕ) (p : RAMProgram r₀) : ℕ :=
  basePC + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
    5 * (advHaltSitesAux 0 p).length

/-- Complete single-relocation bank-embedded phase unit placed at `basePC`:
relocates `p` to `[bankBase, bankBase + bankSize)` over register slice `fR ∘ emb`, routing `.query`
sites to `qCallPC` (returning via `relocCallDispPC2 basePC p`) and `.halt` sites to `exitPC`, with
`0` inline `.query` or `.halt` instructions (`≤ 252 * ramProgramBits p` bits). -/
@[expose] def relocCallUnit2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    RAMProgram (linkRegs r_R r_A) :=
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves2 (r_A := r_A) emb basePC p qSites
  (((compileCallBodyAux2 emb bankReg basePC qStubsBase hStubsBase faultPC p 0 0 p ++
      compileCallQStubsAux emb bankBase bankSize qCallPC qStubsBase 0 qSites) ++
    compileCallHStubsAux emb bankBase exitPC hStubsBase hSites) ++
    binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves)

theorem relocCallUnit2_length_le {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length ≤
      2 * p.length + 17 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length + 2 := by
  dsimp only [relocCallUnit2]
  simp only [List.length_append, compileCallBodyAux2_length, compileCallQStubsAux_length,
    compileCallHStubsAux_length]
  have hSum := sum_callInstrLen2_le p
  have hbt := binTreeAux_length_le (r := linkRegs r_R r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length) 0 (relocCallDispPC2 basePC p)
    (callDispLeaves2 emb basePC p (advQuerySitesAux 0 p))
  have hLenL : (callDispLeaves2 (r_A := r_A) emb basePC p (advQuerySitesAux 0 p)).length =
      (advQuerySitesAux 0 p).length := by simp [callDispLeaves2]
  rw [hLenL] at hbt
  change _ + _ + _ + (binTreeAux regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length) 0 (relocCallDispPC2 basePC p)
    (callDispLeaves2 emb basePC p (advQuerySitesAux 0 p))).length ≤ _
  omega

theorem relocCallUnit2_length_le_linear {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length ≤
      24 * p.length + 2 := by
  have h1 := relocCallUnit2_length_le (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC
    exitPC faultPC p
  have h2 := advQuerySitesAux_len_le 0 p
  have h3 := advHaltSitesAux_len_le 0 p
  omega

theorem relocCallDisp2_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    {k pc_k : ℕ} {ptr len outR outLen : Fin r₀}
    (hk : k < (advQuerySitesAux 0 p₀).length)
    (hSite : (advQuerySitesAux 0 p₀)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p₀).length)
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = relocCallDispPC2 basePC p₀)
    (hRet : c.data.regs regRetIdx = k)
    (hTime : c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + callOff2 p₀ (pc_k + 1) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ∧
      c'.data.regs (fR (emb outLen)) = c.data.regs regOutLen ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hProg
  have hDispOff : basePC +
      (((compileCallBodyAux2 (r_A := r_A) emb bankReg basePC
            (basePC + (p₀.map callInstrLen2).sum + 1)
            (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p₀).length)
            faultPC p₀ 0 0 p₀ ++
          compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC
            (basePC + (p₀.map callInstrLen2).sum + 1) 0 (advQuerySitesAux 0 p₀)) ++
        compileCallHStubsAux (r_A := r_A) emb bankBase exitPC
          (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p₀).length)
          (advHaltSitesAux 0 p₀))).length = relocCallDispPC2 basePC p₀ := by
    simp [relocCallDispPC2]; omega
  exact relocCallDisp_exec_gen emb (callOff2 p₀) basePC (relocCallDispPC2 basePC p₀) p₀
    (by simpa only [hDispOff, relocCallDispPC2, callDispLeaves2] using hTree0)
    hk hSite hFitsN c hpc hRet hTime

/-- Single-step classification of `relocCallUnit2` against `ramRunHaltsAt` on `p₀`. -/
abbrev RelocCallStepOutcome2 {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (w T₀ Q₀ Sp₀ : ℕ) (ansBudget₀ : G.Domain → ℕ)
    (bankBase bankSize maxTime_L basePC qCallPC exitPC : ℕ)
    (p₀ : RAMProgram r₀) (p : RAMProgram (linkRegs r_R r_A))
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (fuel : ℕ) (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop :=
  RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
    basePC qCallPC exitPC (callOff2 p₀) 2 p₀ p post₀ fuel c₀ c_L

/-- **Universal single-step classifier for `relocCallUnit2` (`relocCall2_step_classify`)**:
steps `c₀` and `c_L` in lockstep across `[bankBase, bankBase + bankSize)`. -/
theorem relocCall2_step_classify {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R) (hInj : Function.Injective emb)
    {w T₀ Q₀ Sp₀ : ℕ} {ansBudget₀ : G.Domain → ℕ}
    {bankReg : Fin (linkRegs r_R r_A)}
    {bankBase bankSize maxTime_L basePC qCallPC exitPC faultPC : ℕ}
    {p₀ : RAMProgram r₀} {p : RAMProgram (linkRegs r_R r_A)}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs r_R r_A)}
    (hw : 0 < w)
    (hFitAll : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hHalts : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
      post₀ (fuel + 1) c₀)
    (hpcL : c_L.pc = basePC + callOff2 p₀ c₀.pc)
    (hZero : c_L.data.regs regZero = 0)
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i)
    (hMem : ∀ a < bankSize, c_L.data.mem (bankBase + a) = c₀.data.mem a)
    (hBankReg : c_L.data.regs bankReg = bankBase) :
    RelocCallStepOutcome2 G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
      basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L := by
  have hInjFR : Function.Injective (fun i : Fin r₀ => fR (r_A := r_A) (emb i)) :=
    fR_injective.comp hInj
  obtain ⟨hP012, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hPHStubs0⟩ := ProgAt.split_append hP012
  obtain ⟨hPBody, hPQStubs0⟩ := ProgAt.split_append hP01
  let qStubsBase := basePC + (p₀.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * (advQuerySitesAux 0 p₀).length
  have hpc_lt := TransducerLink2.pc_lt_length_of_ramRunHaltsAt G hHalts
  have hCallSucc := callOff2_succ p₀ hpc_lt
  exact relocCall_step_classify_gen G W emb hInj (qStubsBase := qStubsBase) (hStubsBase := hStubsBase)
    (faultPC := faultPC) callInstrLen2 2 (by decide)
    (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀)
    hw hFitAll hBankFit hBankSzFit hHalts
    (fun ins hNL hNS => by
      cases ins <;> first | rfl | exact absurd rfl (hNL _ _) | exact absurd rfl (hNS _ _))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by
      have hB := compileCallBodyAux2_progAt (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase
        faultPC p₀ basePC 0 0 0 p₀ hPBody c₀.pc hpc_lt
      cases hI : p₀[c₀.pc] <;> simpa [hI] using hB)
    (by simpa [qStubsBase, Nat.add_assoc] using hPQStubs0)
    (by simpa [hStubsBase, qStubsBase, Nat.add_assoc] using hPHStubs0)
    hpcL hZero hRegs hMem
    (fun d a hI hB hAddrLt hFitAddr hTL => by
      let addr := c₀.data.regs a
      have hp1 : p[c_L.pc]? = some (.bin .add regTmp1 (fR (emb a)) bankReg) :=
        hB 0 (by simp [compileCallInstr2])
      have hp2 : p[c_L.pc + 1]? = some (.load (fR (emb d)) regTmp1) :=
        hB 1 (by simp [compileCallInstr2])
      let c₂ := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (bankBase + addr))
        (c_L.time + 1) c_L.queries c_L.touched
      let c₃ := RAMCfg.mk (c_L.pc + 2) (c₂.data.set (fR (emb d)) (c₀.data.mem addr))
        (c₂.time + 1) c₂.queries (insert (bankBase + addr) c₂.touched)
      have e1 : ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c₂ :=
        exec_bin c_L hp1 (by simp [RAMBinOp.eval, hRegs a, hBankReg, addr, Nat.add_comm])
          hFitAddr (by omega)
      have e2 : ramExec (spec := W) w p maxTime_L c₂ = ramExec (spec := W) w p maxTime_L c₃ :=
        exec_load c₂ hp2 (by simp [c₂, RAMData.set])
          (by simpa [c₂, RAMData.set] using hMem addr hAddrLt) (by dsimp [c₂]; omega)
      refine ⟨c₃, e1.trans e2,
        by dsimp [c₃]; rw [hpcL, ← callOff2, hCallSucc, hI]; dsimp [callOff2, callInstrLen2]; omega,
        fun i => by
          by_cases hi : i = d
          · subst hi; simp [c₃, RAMData.set, addr]
          · simp [c₃, c₂, RAMData.set, Function.update_of_ne hi, Function.update_of_ne (hInjFR.ne hi),
              Function.update_of_ne (sysReg_ne_fR 16 (by decide) (emb i)).symm, hRegs i],
        fun rg hnT1 hrg => by
          simp [c₃, c₂, RAMData.set, Function.update_of_ne (hrg d), Function.update_of_ne hnT1],
        hMem, fun _ _ => rfl, by dsimp [c₃, c₂]; omega, rfl, fun x hx => by
          simp only [c₃, c₂, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl hx⟩)
    (fun a s hI hB hAddrLt hFitAddr hTL => by
      let addr := c₀.data.regs a
      let val := c₀.data.regs s
      have hp1 : p[c_L.pc]? = some (.bin .add regTmp1 (fR (emb a)) bankReg) :=
        hB 0 (by simp [compileCallInstr2])
      have hp2 : p[c_L.pc + 1]? = some (.store regTmp1 (fR (emb s))) :=
        hB 1 (by simp [compileCallInstr2])
      let c₂ := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (bankBase + addr))
        (c_L.time + 1) c_L.queries c_L.touched
      let c₃ := RAMCfg.mk (c_L.pc + 2)
        ⟨c₂.data.regs, Function.update c_L.data.mem (bankBase + addr) val⟩
        (c₂.time + 1) c₂.queries (insert (bankBase + addr) c₂.touched)
      have e1 : ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c₂ :=
        exec_bin c_L hp1 (by simp [RAMBinOp.eval, hRegs a, hBankReg, addr, Nat.add_comm])
          hFitAddr (by omega)
      have e2 : ramExec (spec := W) w p maxTime_L c₂ = ramExec (spec := W) w p maxTime_L c₃ :=
        exec_store c₂ hp2 (by simp [c₂, RAMData.set])
          (by simp [c₂, RAMData.set,
            Function.update_of_ne (sysReg_ne_fR 16 (by decide) (emb s)).symm, hRegs s, val])
          (by dsimp [c₂]; omega)
      refine ⟨c₃, e1.trans e2,
        by dsimp [c₃]; rw [hpcL, ← callOff2, hCallSucc, hI]; dsimp [callOff2, callInstrLen2]; omega,
        fun i => by
          simp [c₃, c₂, RAMData.set,
            Function.update_of_ne (sysReg_ne_fR 16 (by decide) (emb i)).symm, hRegs i],
        fun rg hnT1 _ => by simp [c₃, c₂, RAMData.set, Function.update_of_ne hnT1],
        fun x hx => by
          by_cases hxa : x = addr
          · subst hxa; simp [c₃, val, addr]
          · dsimp only [addr] at hxa
            simp [c₃, addr, Function.update_of_ne hxa,
              Function.update_of_ne (by omega : bankBase + x ≠ bankBase + c₀.data.regs a), hMem x hx],
        fun x hx => by simp [c₃, Function.update_of_ne (by omega : x ≠ bankBase + addr)],
        by dsimp [c₃, c₂]; omega, rfl, fun x hx => by
          simp only [c₃, c₂, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl hx⟩)

/-- **`ProgAllowed` certificate for `relocCallUnit2`:** contains zero `.query`s, writes no protected
cap register, and jumps only to `≥ basePC` or `{qCallPC, exitPC, faultPC}`. -/
theorem relocCallUnit2_progAllowed {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {tgtOK : ℕ → Prop}
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀) := by
  have hEmb : ∀ i, (!isProtectedCapReg (fR (r_A := r_A) (emb i))) = true := fun _ => by
    simp [not_isProtectedCapReg_fR]
  dsimp only [relocCallUnit2]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · let qB := basePC + (p₀.map callInstrLen2).sum + 1
    let hB := qB + 11 * (advQuerySitesAux 0 p₀).length
    refine compileCallBodyAux_progAllowed_gen (regOK := fun rg => !isProtectedCapReg rg)
      (compileCallInstr2 (r_A := r_A) emb bankReg basePC qB hB faultPC p₀)
      (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qB hB faultPC p₀)
      faultPC (fun _ _ => rfl) (fun _ _ _ _ => rfl) hFault (fun q h ins => ?_) 0 0 p₀
    cases ins with
    | const d _ | copy d _ | bin _ d _ _ | rand d _ => simp [compileCallInstr2, InstrAllowed, hEmb d]
    | load d _ =>
        simp [compileCallInstr2, InstrAllowed, hEmb d,
          show (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true from rfl]
    | store _ _ =>
        simp [compileCallInstr2, InstrAllowed,
          show (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true from rfl]
    | «macro» _ _ _ _ _ => simp [compileCallInstr2, InstrAllowed, hFault]
    | jump t | branch _ t =>
        have hT : tgtOK (if t < p₀.length then basePC + callOff2 p₀ t else faultPC) := by
          split_ifs <;> [exact hGe _ (by omega); exact hFault]
        simp [compileCallInstr2, InstrAllowed, hT]
    | query _ _ _ _ => simp [compileCallInstr2, InstrAllowed, hGe (qB + 11 * q) (by dsimp [qB]; omega)]
    | halt _ _ => simp [compileCallInstr2, InstrAllowed, hGe (hB + 5 * h) (by dsimp [hB, qB]; omega)]
  · exact compileCallQStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase bankSize qCallPC rfl rfl rfl rfl rfl hQCall _ 0 _ fun t ht => hGe t (by omega)
  · exact compileCallHStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase exitPC rfl rfl hExit _ _ fun t ht => hGe t (by omega)
  · refine binTreeAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      regRetIdx regTmp1 regOutLen rfl _ 0 _ _ ?_ fun t ht => hGe t (by omega)
    intro x hx; dsimp only [callDispLeaves2] at hx
    obtain ⟨⟨_, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨hEmb outLen, hGe _ (by dsimp only; omega)⟩

private def binTreeLen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | _, 1 => 2
  | 0, _ + 2 => 1
  | fuel + 1, n + 2 =>
      let m := (n + 2) / 2
      2 + binTreeLen fuel ((n + 2) - m) + binTreeLen fuel m

private theorem binTreeAux_length_eq {r : ℕ} (regRet regTmp regVal : Fin r) :
    ∀ (fuel idxBase basePC : ℕ) (ls : List (Fin r × ℕ)),
      (binTreeAux regRet regTmp regVal fuel idxBase basePC ls).length = binTreeLen fuel ls.length
  | 0, _, _, ls => by rcases ls with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩ <;> rfl
  | fuel + 1, idxBase, basePC, [] => rfl
  | fuel + 1, idxBase, basePC, [(_, _)] => rfl
  | fuel + 1, idxBase, basePC, (a, b) :: l₂ :: rest => by
      have hD : (List.drop ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length =
          rest.length + 2 - (rest.length + 2) / 2 := by simp
      have hT : (List.take ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length =
          (rest.length + 2) / 2 := by rw [List.length_take_of_le (by simp; omega)]
      dsimp only [binTreeAux, binTreeLen]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [binTreeAux_length_eq, binTreeAux_length_eq]
      change 0 + 1 + 1 +
        binTreeLen fuel (List.drop ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length +
        binTreeLen fuel (List.take ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length = _
      rw [hD, hT]; change 2 + _ + _ = 2 + _ + _; rfl

/-- `binTreeAux` length depends only on `fuel` and `leaves.length` (independent of `idxBase`,
`basePC`, and leaf contents). -/
theorem binTreeAux_length_of_eq_len {r : ℕ} (regRet regTmp regVal : Fin r)
    (fuel idx₁ base₁ idx₂ base₂ : ℕ) (ls₁ ls₂ : List (Fin r × ℕ))
    (hLen : ls₁.length = ls₂.length) :
    (binTreeAux regRet regTmp regVal fuel idx₁ base₁ ls₁).length =
      (binTreeAux regRet regTmp regVal fuel idx₂ base₂ ls₂).length := by
  rw [binTreeAux_length_eq, binTreeAux_length_eq, hLen]

/-- `relocCallUnit2` length is completely independent of `bankBase`, `bankSize`, `basePC`, `qCallPC`,
`exitPC`, and `faultPC`. -/
theorem relocCallUnit2_length_eq_zero {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      (relocCallUnit2 (r_A := r_A) emb bankReg 0 0 0 0 0 0 p).length := by
  dsimp only [relocCallUnit2]
  simp only [List.length_append, compileCallBodyAux2_length, compileCallQStubsAux_length,
    compileCallHStubsAux_length]
  have hBT := binTreeAux_length_of_eq_len (r := linkRegs r_R r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length)
    0 (basePC + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length)
    0 (0 + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length)
    (callDispLeaves2 emb basePC p (advQuerySitesAux 0 p))
    (callDispLeaves2 emb 0 p (advQuerySitesAux 0 p)) (by simp [callDispLeaves2])
  omega

/-- **`< immCapC` (`2 ^ 192`) instruction-bit bound for `relocCallUnit2`:**
holds for all PCs `< 2 ^ 192` (covering both `w = 64` and `w = 192` even when `D_A ≥ 2 ^ 64`). -/
theorem relocCallUnit2_instrSum_le_len_immCapC {r₀ r_A : ℕ} (emb : Fin r₀ → Fin rChain)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hBankReg : RegSmall bankReg = true)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC
      faultPC p).length < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      ramProgramBits p + 10000 * p.length + 1000 := by
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * (advQuerySitesAux 0 p).length
  have hBodyLe : basePC + (p.map callInstrLen2).sum < immCapC := by
    simp only [relocCallUnit2, List.length_append, compileCallBodyAux2_length] at hEnd; omega
  have hSafeT : ∀ t, (if t < p.length then basePC + callOff2 p t else faultPC) < immCapC := fun t => by
    split_ifs with ht
    · have := callOff2_le_sum p t; omega
    · exact hFl
  refine AutoLinkNativeRelocCall.relocCallUnit_instrSum_gen emb bankBase bankSize basePC qCallPC
    exitPC faultPC p callInstrLen2
    (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p)
    (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p)
    (callDispLeaves2 (r_A := r_A) emb basePC p (advQuerySitesAux 0 p)) _
    hBank hBankSz hEnd hQC hEx hFl rfl (compileCallBodyAux2_length _ _ _ _ _ _ _ _ _ _)
    (fun _ _ => rfl) (fun _ _ instr rest => by cases instr <;> rfl)
    (fun qOrd hOrd instr hQ hH => by
      cases instr with
      | const d v =>
          have hR := regSmall_fR_chain (r_A := r_A) (emb d)
          simp only [RegSmall, decide_eq_true_eq] at hR
          have hd : natFieldBits (fR (r_A := r_A) (emb d)).val ≤ 26 :=
            le_trans (natFieldBits_le_of_lt_pow hR) (by decide)
          simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      | branch cnd t =>
          refine le_trans (ramInstrBits_sum_le_of_progSmallC ?_) ?_
          · cases cnd <;>
              simp [ProgSmallC, compileCallInstr2, mapCond, InstrSmallC, regSmall_fR_chain, hSafeT t]
          · rw [compileCallInstr2_length]; dsimp only [callInstrLen2]; omega
      | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _ | «macro» _ _ _ _ _ | query _ _ _ _ | halt _ _ =>
          refine le_trans (ramInstrBits_sum_le_of_progSmallC ?_) ?_
          · simp [ProgSmallC, compileCallInstr2, InstrSmallC, regSmall_sys, regSmall_fR_chain,
              hBankReg, hFl, hSafeT, qStubsBase, hStubsBase, hQ, hH]
          · rw [compileCallInstr2_length]; dsimp only [callInstrLen2]; omega)
    (by simp [callDispLeaves2])
    (fun l hl => by
      obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hl
      exact ⟨regSmall_fR_chain _, by dsimp only; have := callOff2_le_sum p (pc + 1); omega⟩)

end RelocCallUnit2

end Computational.Proofs.WordRAM.Link.RelocCallUnit2
