/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import

/-!
# Reusable Banked-Chain Geometry, `GlobalStateInv`, & Register Tactics (`AutoLinkNativeBanked`)

Untrusted proof-automation module for `BankedChainStep`, `BankedChainStages`, and
`BankedChainLinkers`. Provides:
1. `chain_ne` / `chain_upd` tactics extending `ram_ne` / `ram_upd` with `BankedChainExec` registers.
2. `BankGeom` slot/stage-bank bounds (`stageBank_end`, `slotBase_ge`, `slotBase_end`, `slotBase_disj`).
3. `memFits_writeWords*`, `globalStateInv_of_*`, and `writeWords_stageBank_eq` helpers eliminating
   repeated 35-line `GlobalStateInv` and bank-memory reconstruction blocks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked

open _root_.MainSecurity (Fits RAMCfg RAMData packBits wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (StreamAppendRegs capReg fA fR linkRegs
  packBits_length packBits_mem_lt regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2
  regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero sysReg writeWords_bank_eq writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerCompose (regHubCaller regHubSaveOut regHubWrap)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv IsSavedAbove
  IsSavedMemAbove bankSz embStage isSavedAbove_ne_sys_work rChain regAdvSaveOut regAdvSaveQLen
  regAdvSaveRet regChainInLen sBit sFuel1 sFuel2 sMode sSaveOut sSavePh sSaveQLen sSaveRet slotBase
  stageBank)

/-! ## 1. Chain Register Disequality & Update Tactics -/

/-- Discharge register disequalities `r₁ ≠ r₂` (or `False` with a `Fin _` equality hypothesis) in
`Fin (linkRegs rChain r_A)` by delegating to `ram_ne [...]` with chain/hub register definitions. -/
macro "chain_ne" : tactic =>
  `(tactic| ram_ne [
    BankedChainExec.rChain, BankedChainExec.regAdvSaveOut, BankedChainExec.regAdvSaveRet,
    BankedChainExec.regAdvSaveQLen, BankedChainExec.regChainInLen,
    BankedChainExec.sFuel1, BankedChainExec.sFuel2, BankedChainExec.sMode,
    BankedChainExec.sSaveOut, BankedChainExec.sSaveRet, BankedChainExec.sSavePh,
    BankedChainExec.sSaveQLen, BankedChainExec.sBit, BankedChainExec.embStage,
    TransducerCompose.regHubCaller, TransducerCompose.regHubWrap,
    TransducerCompose.regHubSaveOut])

/-- Reduce register lookups through `straightData` / `RAMData.set` chains in `linkRegs rChain r_A`
by delegating to `ram_upd [...]` with chain/hub register definitions. -/
macro "chain_upd" : tactic =>
  `(tactic| ram_upd [
    BankedChainExec.rChain, BankedChainExec.regAdvSaveOut, BankedChainExec.regAdvSaveRet,
    BankedChainExec.regAdvSaveQLen, BankedChainExec.regChainInLen,
    BankedChainExec.sFuel1, BankedChainExec.sFuel2, BankedChainExec.sMode,
    BankedChainExec.sSaveOut, BankedChainExec.sSaveRet, BankedChainExec.sSavePh,
    BankedChainExec.sSaveQLen, BankedChainExec.sBit, BankedChainExec.embStage,
    TransducerCompose.regHubCaller, TransducerCompose.regHubWrap,
    TransducerCompose.regHubSaveOut])

/-- Prove `r ∉ [r₁, ..., rₖ]` in `Fin (linkRegs rChain r_A)` by delegating to `ram_not_mem [...]`
with chain/hub register definitions. -/
macro "chain_not_mem" : tactic =>
  `(tactic| ram_not_mem [
    BankedChainExec.rChain, BankedChainExec.regAdvSaveOut, BankedChainExec.regAdvSaveRet,
    BankedChainExec.regAdvSaveQLen, BankedChainExec.regChainInLen,
    BankedChainExec.sFuel1, BankedChainExec.sFuel2, BankedChainExec.sMode,
    BankedChainExec.sSaveOut, BankedChainExec.sSaveRet, BankedChainExec.sSavePh,
    BankedChainExec.sSaveQLen, BankedChainExec.sBit, BankedChainExec.embStage,
    TransducerCompose.regHubCaller, TransducerCompose.regHubWrap,
    TransducerCompose.regHubSaveOut])

/-! ## 2. `BankGeom` Address & Fit Helpers -/

theorem bankSz_pos (w : ℕ) : 0 < bankSz w := Nat.two_pow_pos (w - 4)

theorem stageBank_end {w : ℕ} (j : Fin 8) : stageBank w j + bankSz w ≤ 12 * bankSz w := by
  have hj := j.isLt
  unfold stageBank
  have h : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  exact h

theorem stageBank_fits {w slotWords : ℕ} (G : BankGeom w slotWords) (j : Fin 8) :
    Fits w (stageBank w j) := by
  have := G.pow_eq; have := stageBank_end (w := w) j; have := bankSz_pos w
  unfold Fits; omega

theorem stageBank_add_fits {w slotWords k : ℕ} (G : BankGeom w slotWords) (j : Fin 8)
    (hk : k ≤ bankSz w) : Fits w (stageBank w j + k) := by
  have := G.pow_eq; have := stageBank_end (w := w) j; have := bankSz_pos w
  unfold Fits; omega

theorem slotBase_ge (w slotWords s : ℕ) : 14 * bankSz w ≤ slotBase w slotWords s := by
  unfold slotBase; omega

theorem slotBase_end {w slotWords s : ℕ} (G : BankGeom w slotWords) (hs : s + 1 ≤ 32) :
    slotBase w slotWords s + slotWords ≤ 15 * bankSz w := by
  have hSF := G.hSlot_fit
  unfold slotBase
  have h : (s + 1) * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem slotBase_fits {w slotWords s : ℕ} (G : BankGeom w slotWords) (hs : s + 1 ≤ 32) :
    Fits w (slotBase w slotWords s) := by
  have := G.pow_eq; have := slotBase_end G hs; have := bankSz_pos w
  unfold Fits; omega

theorem slotBase_add_fits {w slotWords s k : ℕ} (G : BankGeom w slotWords) (hs : s + 1 ≤ 32)
    (hk : k ≤ slotWords) : Fits w (slotBase w slotWords s + k) := by
  have := G.pow_eq; have := slotBase_end G hs; have := bankSz_pos w
  unfold Fits; omega

theorem slotBase_disj {w slotWords s₁ s₂ : ℕ} (h : s₁ + 1 ≤ s₂) :
    slotBase w slotWords s₁ + slotWords ≤ slotBase w slotWords s₂ := by
  unfold slotBase
  have hm : (s₁ + 1) * slotWords ≤ s₂ * slotWords := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-! ## 3. Memory-Fit, `writeWords`, & `GlobalStateInv` Preservation Helpers -/

theorem memFits_writeWords {w base : ℕ} {m : ℕ → ℕ} {ws : List ℕ}
    (hm : ∀ a, m a < 2 ^ w) (hws : ∀ v ∈ ws, v < 2 ^ w) :
    ∀ a, writeWords m base ws a < 2 ^ w := by
  intro a
  by_cases ha : base ≤ a ∧ a < base + ws.length
  · have hk : a - base < ws.length := by omega
    rw [show a = base + (a - base) by omega, writeWords_in _ _ _ _ hk]
    exact hws _ (List.getElem_mem hk)
  · rw [writeWords_out _ _ _ _ (by omega)]
    exact hm a

theorem memFits_writeWords_packBits {w base : ℕ} {m : ℕ → ℕ} {bs : List Bool}
    (hm : ∀ a, m a < 2 ^ w) :
    ∀ a, writeWords m base (packBits w bs) a < 2 ^ w :=
  memFits_writeWords hm fun _ hv => packBits_mem_lt bs hv

theorem memFits_writeWords_len_packBits {w base : ℕ} {m : ℕ → ℕ} {bs : List Bool}
    (hm : ∀ a, m a < 2 ^ w) (hLen : Fits w bs.length) :
    ∀ a, writeWords m base (bs.length :: packBits w bs) a < 2 ^ w :=
  memFits_writeWords hm fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hLen
    · exact packBits_mem_lt bs hv

theorem writeWords_stageBank_eq {w : ℕ} (j : Fin 8)
    {m0 m : ℕ → ℕ} {ws : List ℕ}
    (hBank : ∀ k < bankSz w, m (stageBank w j + k) = m0 (stageBank w j + k))
    (hLen : ws.length ≤ bankSz w) :
    (∀ u < bankSz w,
      writeWords m (stageBank w j) ws (stageBank w j + u) =
        writeWords (fun k => m0 (stageBank w j + k)) 0 ws u) ∧
    (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
      writeWords m (stageBank w j) ws addr = m addr) := by
  have hPos : 0 < bankSz w := bankSz_pos w
  have h := writeWords_bank_eq (bankBase := stageBank w j) (bankSize := bankSz w) (outR := 0)
    (mem_R := fun k => m0 (stageBank w j + k)) (mem_L := m) (ws := ws)
    hBank (fun x hx => by simp only [Finset.mem_Ico] at hx; omega)
  simpa [hPos] using h

theorem globalStateInv_of_regs_mem {r_A w : ℕ}
    {c c' : RAMCfg (linkRegs rChain r_A)} (hG : GlobalStateInv w c)
    (hZ : c'.data.regs regZero = 0)
    (hO : c'.data.regs regOne = 1)
    (hW : c'.data.regs regW = w)
    (hCaps : ∀ cls : Fin 4, c'.data.regs (capReg cls) = c.data.regs (capReg cls))
    (hMem : ∀ a, c'.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨hZ, hO, hW, hMem, hTc, fun cls => by rw [hCaps cls]; exact hG.hCapsFit cls⟩

theorem globalStateInv_of_frame {r_A w : ℕ}
    {c c' : RAMCfg (linkRegs rChain r_A)} (hG : GlobalStateInv w c)
    {written : List (Fin (linkRegs rChain r_A))}
    (hFrame : ∀ rg, rg ∉ written → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ written) (hO : regOne ∉ written) (hW : regW ∉ written)
    (hCaps : ∀ cls : Fin 4, capReg cls ∉ written)
    (hMem : ∀ a, c'.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  globalStateInv_of_regs_mem hG
    ((hFrame _ hZ).trans hG.hZero)
    ((hFrame _ hO).trans hG.hOne)
    ((hFrame _ hW).trans hG.hW)
    (fun cls => hFrame _ (hCaps cls))
    hMem hTc

theorem globalStateInv_of_mem_eq {r_A w : ℕ}
    {c c' : RAMCfg (linkRegs rChain r_A)} (hG : GlobalStateInv w c)
    {written : List (Fin (linkRegs rChain r_A))}
    (hFrame : ∀ rg, rg ∉ written → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ written) (hO : regOne ∉ written) (hW : regW ∉ written)
    (hCaps : ∀ cls : Fin 4, capReg cls ∉ written)
    (hMem : c'.data.mem = c.data.mem)
    (hTc : c'.touched ⊆ c.touched) :
    GlobalStateInv w c' :=
  globalStateInv_of_frame hG hFrame hZ hO hW hCaps
    (fun a => by rw [hMem]; exact hG.hMemFits a)
    (fun a ha => hG.hTouched a (hTc ha))

theorem sar_aptr_alen_optr_srcb (r_A : ℕ) :
    StreamAppendRegs (r := linkRegs rChain r_A)
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 := by
  refine ⟨by simp [List.nodup_cons, sysReg, Fin.ext_iff], ?_⟩
  intro x hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with h | h | h | h | h <;> chain_ne

theorem isSavedAbove_ne_of_val {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (hS : IsSavedAbove primCls depth rg)
    (h1 : 3 ≤ rg.val) (h2 : rg.val < 22) (h69 : rg.val < 6 ∨ 10 ≤ rg.val) : False :=
  isSavedAbove_ne_sys_work hS (k := rg.val) h2 (by omega) (by omega) (Fin.ext rfl)

/-- Close `False` when `hS : IsSavedAbove primCls depth rg` for any work system register `rg`. -/
macro "chain_saved_work" hS:term : tactic =>
  `(tactic| (
    refine AutoLinkNativeBanked.isSavedAbove_ne_of_val $hS ?_ ?_ ?_ <;>
      (ram_simp_fin; omega)))

theorem isSavedMemAbove_not_stageBank {w slotWords a : ℕ} (j : Fin 8)
    (h : IsSavedMemAbove w slotWords (j.val + 1) a) :
    a < stageBank w j ∨ stageBank w j + bankSz w ≤ a := by
  have hj := j.isLt
  have h12 : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hEq : stageBank w j + bankSz w = (4 + (j.val + 1)) * bankSz w := by
    unfold stageBank; ring
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inr (by omega)
  · have := slotBase_ge w slotWords 1; exact Or.inr (by omega)
  · have := slotBase_ge w slotWords (4 + 3 * (j.val + 1)); exact Or.inr (by omega)

theorem isSavedMemAbove_not_slot {w slotWords depth s a : ℕ}
    (h : IsSavedMemAbove w slotWords depth a) (hsLo : 2 ≤ s) (hsHi : s + 1 ≤ 4 + 3 * depth) :
    a < slotBase w slotWords s ∨ slotBase w slotWords s + slotWords ≤ a := by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · have := slotBase_ge w slotWords s; exact Or.inl (by omega)
  · have := slotBase_disj (w := w) (slotWords := slotWords) (s₁ := 1) (s₂ := s) (by omega)
    have h12 : slotBase w slotWords 2 ≤ slotBase w slotWords s := by
      unfold slotBase; have := Nat.mul_le_mul_right slotWords hsLo; omega
    exact Or.inl (by omega)
  · have := slotBase_disj (w := w) (slotWords := slotWords) (s₁ := s) (s₂ := 4 + 3 * depth) hsHi
    exact Or.inr (by omega)

theorem writeWords_zero_congr {m₁ m₂ : ℕ → ℕ} {ws : List ℕ} {u : ℕ} (h : m₁ u = m₂ u) :
    writeWords m₁ 0 ws u = writeWords m₂ 0 ws u := by
  by_cases hu : u < ws.length
  · rw [show u = 0 + u from (Nat.zero_add u).symm, writeWords_in _ 0 ws u hu,
      writeWords_in _ 0 ws u hu]
  · rw [writeWords_out _ 0 ws u (by omega), writeWords_out _ 0 ws u (by omega), h]

theorem outBank_bound_of_ico {bankBase bankSize outR len : ℕ}
    (hIco : ∀ x ∈ Finset.Ico outR (outR + len), x < bankSize) :
    (if outR < bankSize then outR + bankBase else bankBase) + len ≤ bankBase + bankSize := by
  by_cases hOLt : outR < bankSize
  · simp only [hOLt, ↓reduceIte]
    by_cases hZ : len = 0
    · omega
    · have := hIco (outR + len - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
  · simp only [hOLt, ↓reduceIte]
    by_cases hZ : len = 0
    · omega
    · exact False.elim (hOLt (hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)))

theorem globalStateInv_of_single_fR {r_A w : ℕ}
    {c c' : RAMCfg (linkRegs rChain r_A)} (hG : GlobalStateInv w c)
    {i : Fin rChain} {v : ℕ}
    (hRegs : c'.data.regs = Function.update c.data.regs (fR i) v)
    (hMem : c'.data.mem = c.data.mem)
    (hTc : c'.touched ⊆ c.touched) :
    GlobalStateInv w c' :=
  globalStateInv_of_mem_eq hG (written := [fR i])
    (fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rw [hRegs, Function.update_of_ne hrg])
    (by chain_not_mem) (by chain_not_mem) (by chain_not_mem) (fun _ => by chain_not_mem) hMem hTc

end Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked
