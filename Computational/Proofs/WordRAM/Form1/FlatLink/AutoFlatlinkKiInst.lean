/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import reg_ne_of_val / fR_val / sysReg_val / capReg_val appear in public helper signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiPrimEnv, KiSavedAbove, CoupPureQB4, kiFold appear in public helper signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, GlobalStateInv, sFuel1/sFuel2/sMode/sBit/sSave*, embStage, bankSz, rChain appear in public helper signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import IsSavedBelow, IsSavedMemBelow, upGQSlot appear in public helper signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import sBank appears in public helper signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import regHubCaller appears in public helper signatures
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# Shared Stage-`j` KeyInd Instantiation Helpers (`AutoFlatlinkKiInst`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Factorizes stage-`j` register value/disjointness lemmas (`sFuel1`, `sFuel2`, `sMode`, `sBit`,
`sBank`, `sSave*`, `embStage`, `regHubCaller`), `GlobalStateInv` frame/data constructors,
`KiSavedAbove`/`IsSavedBelow` register-separation shortcuts, and `KiStepGameHyp` / `KiExitHyp`
abbreviations shared across `FlatCliModelInst{Adapt,KindCore,Kind,Inst}` and `FlatKeyIndCore`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA)
open _root_.MainSecurity (BitCodec RAMCfg RAMData RAMProgram ShortAnsAt decodeOrDefault restrictAnsAt
  specAnsAt unpackWords wordsFor)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode capReg capReg_ne_fR capReg_ne_sys
  fR fR_injective linkRegs regALen regAPtr regOne regOutLen regOutPtr regW regZero sysReg
  sysReg_ne_fR)
open Computational.Proofs.WordRAM.Link.TransducerCompose (regHubCaller)
open Computational.Proofs.WordRAM.Link.BankedChainExec (GlobalStateInv bankSz embStage hrChain
  isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work rChain sBit sFuel1 sFuel2 sMode sSaveOut sSavePh
  sSaveQLen sSaveRet slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedBelow_ne_high_fR upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiPrimEnv
  KiSavedAbove)

/-! ## §1. Stage-`j` Register Value Lemmas & Disjointness Shortcuts -/

theorem sFuel1_val {r_A : ℕ} (j : Fin 8) :
    (sFuel1 (r_A := r_A) j).val = 22 + (16 + 12 * j.val) := by simp [sFuel1, fR_val]

theorem sFuel2_val {r_A : ℕ} (j : Fin 8) :
    (sFuel2 (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 1) := by simp [sFuel2, fR_val]

theorem sMode_val {r_A : ℕ} (j : Fin 8) :
    (sMode (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 2) := by simp [sMode, fR_val]

theorem sSaveOut_val {r_A : ℕ} (j : Fin 8) :
    (sSaveOut (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 3) := by simp [sSaveOut, fR_val]

theorem sSaveRet_val {r_A : ℕ} (j : Fin 8) :
    (sSaveRet (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 4) := by simp [sSaveRet, fR_val]

theorem sSavePh_val {r_A : ℕ} (j : Fin 8) :
    (sSavePh (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 5) := by simp [sSavePh, fR_val]

theorem sSaveQLen_val {r_A : ℕ} (j : Fin 8) :
    (sSaveQLen (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 6) := by simp [sSaveQLen, fR_val]

theorem sBit_val {r_A : ℕ} (j : Fin 8) :
    (sBit (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 7) := by simp [sBit, fR_val]

theorem sBank_val {r_A : ℕ} (j : Fin 8) :
    (sBank (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 8) := by simp [sBank, fR_val]

theorem embStage_val {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (i : Fin r₀) :
    (embStage j hr₀ i).val = 128 + 256 * j.val + i.val := rfl

theorem embStage_fR_val {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (i : Fin r₀) :
    (fR (r_A := r_A) (embStage j hr₀ i)).val = 22 + (128 + 256 * j.val + i.val) := by
  simp [embStage, fR_val]

theorem ki_regHubCaller_val {r_A : ℕ} :
    (regHubCaller (r_R := rChain) (r_A := r_A) hrChain).val = 22 := by
  simp [regHubCaller, fR_val]

theorem ki_capReg_ne_sys {r_A : ℕ} (cls : Fin 4) {k : ℕ} (hk : k < 22) (h : k < 6 ∨ 10 ≤ k) :
    (capReg cls : Fin (linkRegs rChain r_A)) ≠ sysReg k hk :=
  reg_ne_of_val (by simp only [capReg_val, sysReg_val]; omega)

theorem ki_savedAbove_ne_sys {r_A d : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove d rg) {k : ℕ} (hk : k < 22)
    (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ (k < 6 ∨ 10 ≤ k)) : rg ≠ sysReg k hk :=
  isSavedAbove_ne_sys_work hS.1 hk ⟨h.1, h.2.1, h.2.2.1⟩ ⟨by omega, by omega, by omega, by omega⟩

theorem ki_savedAbove_ne_ctrl {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove (j.val + 1) rg) (i : Fin rChain) (hi : i.val < 16 + 12 * (j.val + 1)) :
    rg ≠ fR i :=
  isSavedAbove_ne_low_fR hS.1 i hi

theorem ki_savedBelow_ne_ctrl {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow j.val rg) (i : Fin rChain) (h1 : 16 + 12 * j.val ≤ i.val) (h2 : i.val < 128) :
    rg ≠ fR i :=
  isSavedBelow_ne_high_fR hB i h1 h2

theorem ki_savedAbove_ne_sFuel1 {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sFuel1 j := isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega)
theorem ki_savedAbove_ne_sFuel2 {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sFuel2 j := isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega)
theorem ki_savedAbove_ne_sMode {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sMode j := isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega)
theorem ki_savedAbove_ne_sSavePh {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sSavePh j := isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega)
theorem ki_savedAbove_ne_sBit {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sBit j := isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega)
theorem ki_savedAbove_ne_sBank {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sBank j := isSavedAbove_ne_low_fR hS.1 _ (by dsimp; omega)
theorem ki_savedAbove_ne_hubCaller {r_A d : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (hS : KiSavedAbove d rg) : rg ≠ regHubCaller hrChain := isSavedAbove_ne_low_fR hS.1 _ (by dsimp [regHubCaller]; omega)

theorem ki_savedBelow_ne_sFuel1 {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow j.val rg) : rg ≠ sFuel1 j := isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega)
theorem ki_savedBelow_ne_sFuel2 {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow j.val rg) : rg ≠ sFuel2 j := isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega)
theorem ki_savedBelow_ne_sMode {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow j.val rg) : rg ≠ sMode j := isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega)
theorem ki_savedBelow_ne_sSavePh {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow j.val rg) : rg ≠ sSavePh j := isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega)
theorem ki_savedBelow_ne_sBank {r_A : ℕ} {j : Fin 8} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow j.val rg) : rg ≠ sBank j := isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega)
theorem ki_savedBelow_ne_hubCaller {r_A d : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (hB : IsSavedBelow d rg) : rg ≠ regHubCaller hrChain := by
  rcases hB with ⟨k, rfl⟩ | ⟨i, hI, rfl⟩
  · exact reg_ne_of_val (by have _ : rChain = 2176 := rfl; simp only [fA_val, ki_regHubCaller_val]; omega)
  · exact reg_ne_of_val (by simp only [fR_val, ki_regHubCaller_val]; rcases hI with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)

/-! ## §2. `GlobalStateInv` Constructors -/

theorem ki_mkGInv_frame {r_A w : ℕ} {P : Fin (linkRegs rChain r_A) → Prop}
    {c c' : RAMCfg (linkRegs rChain r_A)}
    (hG : GlobalStateInv w c)
    (hFr : ∀ rg, P rg → c'.data.regs rg = c.data.regs rg)
    (hZ : P regZero) (hO : P regOne) (hW : P regW)
    (hCap : ∀ cls : Fin 4, P (capReg cls))
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨(hFr regZero hZ).trans hG.hZero, (hFr regOne hO).trans hG.hOne, (hFr regW hW).trans hG.hW,
   hMem, hTc, fun cls => by rw [hFr (capReg cls) (hCap cls)]; exact hG.hCapsFit cls⟩

theorem ki_mkGInv_data {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    (hG : GlobalStateInv w c) (hData : c'.data = c.data)
    (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨by rw [hData]; exact hG.hZero, by rw [hData]; exact hG.hOne, by rw [hData]; exact hG.hW,
   by rw [hData]; exact hG.hMemFits, hTc, fun cls => by rw [hData]; exact hG.hCapsFit cls⟩

theorem ki_mkGInv_set_fR {r_A w : ℕ} {c : RAMCfg (linkRegs rChain r_A)} {pc' t' q' : ℕ}
    {tc' : Finset ℕ} (hG : GlobalStateInv w c) (i : Fin rChain) (v : ℕ)
    (hTc : ∀ a ∈ tc', a < 15 * bankSz w) :
    GlobalStateInv w ⟨pc', c.data.set (fR i) v, t', q', tc'⟩ :=
  ⟨by simp [RAMData.set, Function.update_of_ne (sysReg_ne_fR 0 (by decide) i), hG.hZero],
   by simp [RAMData.set, Function.update_of_ne (sysReg_ne_fR 1 (by decide) i), hG.hOne],
   by simp [RAMData.set, Function.update_of_ne (sysReg_ne_fR 2 (by decide) i), hG.hW],
   hG.hMemFits, hTc,
   fun cls => by simp [RAMData.set, Function.update_of_ne (capReg_ne_fR cls i)]; exact hG.hCapsFit cls⟩

/-! ## §3. Shared `KiInnerSub` Step/Exit Hypothesis Abbreviations -/

/-- Exact `hStepGame` hypothesis shape for a `KiInnerSub` at depth `d` and return PC `retPC`. -/
abbrev KiStepGameHyp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {σ_ext β PausedCtx : Type}
    {r_A : ℕ} (w slotWords maxTime qUpPC retPC : ℕ)
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop) (d : ℕ)
    (p : RAMProgram (linkRegs rChain r_A))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (pausedInv : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      ℕ → PausedCtx → RAMCfg (linkRegs rChain r_A) → Prop)
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)) : Prop :=
  ∀ (gq : G.Domain)
    (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool)
    (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (ctx : PausedCtx)
    (c_up : RAMCfg (linkRegs rChain r_A))
    (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
    qPred gq → (BitCodec.encode gq).length ≤ n_G →
    GlobalStateInv w c_up → parentInv st c_up → pausedInv gq cont bRem ctx c_up →
    (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) →
    c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords d →
    c_up.data.regs regOutLen = (BitCodec.encode gq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords d) (BitCodec.encode gq).length =
      BitCodec.encode gq →
    c_up.time + bRem + parentReserve st ≤ maxTime →
    (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
       (ansBits : List Bool) (st' : σ_ext) (caps' : Fin 4 → ℕ)
       (cRet : RAMCfg (linkRegs rChain r_A)),
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG gq →
      GlobalStateInv w cRet → parentInv st' cRet →
      (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
      cRet.pc = retPC →
      cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + d) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * d) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow d rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords d addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime cRet))
        (K_after ans st')) →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_up))
      (stepGame gq cont st K_after)

/-- Casts the return PC in a `KiStepGameHyp` along `retPC₁ = retPC₂`. -/
theorem ki_stepGame_pc_cast {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {σ_ext β PausedCtx : Type}
    {r_A w slotWords maxTime qUpPC retPC₁ retPC₂ : ℕ}
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {d : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    {Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop}
    {parentReserve : σ_ext → ℕ}
    {parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop}
    {pausedInv : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      ℕ → PausedCtx → RAMCfg (linkRegs rChain r_A) → Prop}
    {stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
    (hEq : retPC₁ = retPC₂)
    (h : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime qUpPC retPC₁
      ansG n_G qPred d p Rel_final parentReserve parentInv pausedInv stepGame) :
    KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime qUpPC retPC₂
      ansG n_G qPred d p Rel_final parentReserve parentInv pausedInv stepGame := by
  subst hEq; exact h

/-- Exact `hExit` hypothesis shape for a `KiInnerSub` at depth `d` and done PC `hDonePC`. -/
abbrev KiExitHyp {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {σ_ext β : Type} {r_A : ℕ} (w maxTime hDonePC d : ℕ)
    (p : RAMProgram (linkRegs rChain r_A))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) : Prop :=
  ∀ (b : Bool) (st : σ_ext) (caps : Fin 4 → ℕ) (c_done : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c_done → parentInv st c_done →
    (∀ cls : Fin 4, c_done.data.regs (capReg cls) = caps cls) →
    c_done.pc = hDonePC →
    MainSecurity.Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
      x < (4 + d) * bankSz w) →
    decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_done))
      (K_halt b st)

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst
