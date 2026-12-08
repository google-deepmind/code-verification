/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard -- proof-setup: allow-public-import RAMDataFits, wrapSessFsGuardProg, hndlPrefixPrePrologue, hndlPrefixPostPrologue appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import flatAbortLongQueries appears in public eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in public wrapSessFsGuard_haltsFlat_and_canon
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import simPrimAdv appears in public eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Execution, Honest Transport & Hardware `SmFsGuardedShort` for `wrapSessFsGuardProg` (`HndlPrefixFsGuardExec`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).

Proves the four operational theorems consumed by `HndlPrefixWrapProg`, `HndlPrefixWrapCoup`, and
`MultiSessLift`:
1. **`hndlPrefixPrePrologue_dispatch` & `hndlPrefixPostPrologue_dispatch`:** exact `PureExec`
   dispatch of `.inl (.inl .revealDhSecrets)` vs all other queries (preserving `s7`, and resetting
   `s6 := 0` in Stage 2).
2. **`wrapSessFsGuard_haltsFlat_and_canon`:** lifts `ramRunHaltsFlat` + `ramCanonQueriesWhere`
   (at `flatPrefixQBufOK2`) across `wrapSessFsGuardProg`, adding at most `9 * qP + nIO + 73` steps
   (`tStep = 10 * T₀ + nIO + 100`) and preserving `RAMDataFits w` and `s7 ≤ 1`.
3. **`wrapSessFsGuard_honest_support` & `wrapSessFsGuard_honest_exact`:** under
   `MPrimSessHonestBoth ℓ` and `RamAtMostSessQ ... 1`:
   * for **every** `s7 ∈ {0, 1}`, every execution halts non-aborting with `(out, proj8Data c'.data)`
     in the support of `p₀` (delivering `FlatModelNoAbortPred` unconditionally!),
   * when `s7 = 0` or `RamNoNonCorrSessQ`, the `MPrimSessHonestBoth ℓ` distribution matches `p₀`
     **identically** (while updating `s7` to `1` iff `SessGA.corr` returned `some _`).
4. **`wrapSessFsGuard_smFsGuardedShort`:** hardware FS-guard invariant on **all** short answers
   `≤ nAns` (even dishonest ones!), proving `SmFsGuardedShort` for `wrapSessFsGuardProg` so
   `flatCliStage2Comp` satisfies `eqOnAnsAt (fun _ => nAns) (guardPostCorrSm A) A`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum
  eqOnAnsAt evalRAMPhase packBits ramCanonQueriesWhere ramInstrPreCost ramLoad ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA SessGA mprimAnsBudget)
open Computational.Proofs.Hndl.CompCli.Defs (guardPostCorrSm guardPostCorrSmStep smDefaultResp)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftRel emb8 emb8_injective
  proj8 proj8Data proj8Data_set_emb8 proj8Data_set_hi proj8_empty revDh_iff_len_word s0 s1 s2 s3
  s4 s5 s6 s7 shiftLift8 shiftLift8_length shiftLiftInstr8 testBit_packBits_getD)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard (RAMDataFits encode_mprimSess_nonCorr_none
  fsGuardAbortStub fsGuardAbortStub_length fsGuardBodyAux fsGuardBodyAux_getElem?
  fsGuardBodyAux_length fsGuardTrampoline fsGuardTrampoline_length fsGuardTrampsAux
  fsGuardTrampsAux_getElem? fsGuard_noneSynth_exec fsTrampStride hndlPrefixPostPrologue
  hndlPrefixPostPrologue_length hndlPrefixPrePrologue hndlPrefixPrePrologue_length
  mem_and_one_eq_of_unpackWords_cons mem_and_two_eq_of_unpackWords_cons2
  mprimSessHonestBoth_nonCorr_none pureExec_bin_fg pureExec_branchEq_fg pureExec_branchLt_fg
  pureExec_const_fg pureExec_copy_fg pureExec_jump_fg pureExec_load_fg pureExec_store_fg
  pureExec_thenBin pureExec_thenBranchEq pureExec_thenBranchLt pureExec_thenConst
  pureExec_thenCopy pureExec_thenJump pureExec_thenLoad pureExec_thenStore
  qCountAux ramDataFits_empty ramDataFits_ramLoad
  ramDataFits_ramStepWithin ramDataFits_set ramDataFits_writeWords sess_corr_resp_and_eight_eq
  shortAnsAt_mprimSess_nonCorr_none wordsFor_eq_sub_div_succ wordsFor_succ_eq wrapSessFsGuardProg)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (flatAbortLongQueries)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  packBits_mem_lt unpackWords_length writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)

/-! ## §1. Local `PureExec` & Index Helpers -/

section Helpers

private theorem pureExec_congr_end {r w T S n : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c c₁ c₂ : RAMCfg r} (h : PureExec w T S memOK p n c c₁) (heq : c₁ = c₂) :
    PureExec w T S memOK p n c c₂ := heq ▸ h

private theorem mem_support_restrictAnsAt_query_iff {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {q0 : W.Domain} {a : W.Range q0} :
    a ∈ support (simulateQ (restrictAnsAt (spec := W) ansW)
      (OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))) ↔
    ShortAnsAt W ansW q0 a := by
  simp only [restrictAnsAt, ShortAnsAt, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, support_map, Set.mem_image]
  exact ⟨fun ⟨⟨_, h⟩, _, heq⟩ => heq ▸ h, fun h => ⟨⟨a, h⟩, by simp, rfl⟩⟩

private theorem emb8_ne_hi {r : ℕ} (x : Fin r) (k : ℕ) (hk : k < 8) :
    emb8 x ≠ (⟨r + k, by omega⟩ : Fin (r + 8)) := by
  intro h; have := congrArg Fin.val h; dsimp [emb8] at this; omega

/-- Index lookup in `wrapSessFsGuardProg`: prologue, body, `postRev`, abort stub, trampolines. -/
theorem wrapSessFsGuardProg_getElem?_prol {r w : ℕ} (p₀ postRev : RAMProgram r) {j : ℕ} (hj : j < 13) :
    (wrapSessFsGuardProg w p₀ postRev)[j]? = (hndlPrefixPostPrologue (r := r) (13 + p₀.length))[j]? := by
  unfold wrapSessFsGuardProg
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by simp [hj])]

theorem wrapSessFsGuardProg_getElem?_body {r w : ℕ} (p₀ postRev : RAMProgram r) {k : ℕ} (hk : k < p₀.length) :
    (wrapSessFsGuardProg w p₀ postRev)[k + 13]? =
      match p₀[k]? with
      | some (.query _ _ _ _) =>
          some (.jump ((13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)))
      | some ins => some (shiftLiftInstr8 13 ins)
      | none => none := by
  unfold wrapSessFsGuardProg
  let revDhPC := 13 + p₀.length
  let abortPC := revDhPC + postRev.length
  let trampBase := abortPC + 2
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp only [hndlPrefixPostPrologue_length, Nat.add_sub_cancel_right]
  rw [List.getElem?_append_left (by simp [hk])]
  have hB := fsGuardBodyAux_getElem? 13 trampBase 0 p₀ k hk
  dsimp only [trampBase, abortPC, revDhPC] at hB
  cases h : p₀[k]? with
  | none => simpa [h] using hB
  | some ins => cases ins <;> simpa [h] using hB

theorem wrapSessFsGuardProg_getElem?_rev {r w : ℕ} (p₀ postRev : RAMProgram r) {j : ℕ} (hj : j < postRev.length) :
    (wrapSessFsGuardProg w p₀ postRev)[j + (13 + p₀.length)]? =
      (shiftLift8 (13 + p₀.length) postRev)[j]? := by
  unfold wrapSessFsGuardProg
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
    Nat.add_sub_cancel_right]
  rw [List.getElem?_append_left (by simp [hj])]

theorem wrapSessFsGuardProg_getElem?_abort {r w : ℕ} (p₀ postRev : RAMProgram r) {j : ℕ} (hj : j < 2) :
    (wrapSessFsGuardProg w p₀ postRev)[(13 + p₀.length + postRev.length) + j]? =
      (fsGuardAbortStub (r := r))[j]? := by
  unfold wrapSessFsGuardProg
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
    shiftLift8_length]
  have hSub : 13 + p₀.length + postRev.length + j - (13 + p₀.length + postRev.length) = j := by omega
  rw [hSub, List.getElem?_append_left (by simp [hj])]

theorem wrapSessFsGuardProg_getElem?_tramp {r w : ℕ} (p₀ postRev : RAMProgram r) {k : ℕ}
    {ptr len outR outLen : Fin r} (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {j : ℕ} (hj : j < fsTrampStride) :
    let revDhPC := 13 + p₀.length
    let abortPC := revDhPC + postRev.length
    let trampBase := abortPC + 2
    let base := trampBase + fsTrampStride * qCountAux (p₀.take k)
    (wrapSessFsGuardProg w p₀ postRev)[base + j]? =
      (fsGuardTrampoline w abortPC base (13 + k + 1) ptr len outR outLen)[j]? := by
  intro revDhPC abortPC trampBase base
  unfold wrapSessFsGuardProg
  have hPrefLen : (hndlPrefixPostPrologue (r := r) revDhPC ++
      fsGuardBodyAux 13 trampBase 0 p₀ ++ shiftLift8 revDhPC postRev ++ fsGuardAbortStub).length =
      trampBase := by
    simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
      shiftLift8_length, fsGuardAbortStub_length, trampBase, abortPC, revDhPC]
  rw [List.getElem?_append_right (by rw [hPrefLen]; dsimp [base]; omega), hPrefLen]
  have hSub : base + j - trampBase = fsTrampStride * qCountAux (p₀.take k) + j := by
    dsimp [base]; omega
  rw [hSub]
  simpa [base] using fsGuardTrampsAux_getElem? w abortPC trampBase 13 0 0 p₀ k j hQ hj

/-- Monotonicity of `ramRunHaltsFlat` in `fuel`! -/
theorem ramRunHaltsFlat_mono_fuel {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r},
      f₁ ≤ f₂ →
      ramRunHaltsFlat W w p T Q S ansW memOK post f₁ qP qG wP c →
      ramRunHaltsFlat W w p T Q S ansW memOK post f₂ qP qG wP c
  | 0, _, _, _, _, _, _, h => False.elim h
  | f₁ + 1, 0, _, _, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, qP, qG, wP, c, hle, ⟨h1, h2, h3, h4, h5, hNext⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | halt _ _ => exact hN
        | next c' =>
            dsimp only at hN ⊢
            cases hpc : p[c.pc]? with
            | none => rw [hpc] at hN; exact ramRunHaltsFlat_mono_fuel (by omega) hN
            | some ins =>
                rw [hpc] at hN
                cases ins with
                | query _ _ _ _ => exact ramRunHaltsFlat_mono_fuel (by omega) hN
                | _ => exact ramRunHaltsFlat_mono_fuel (by omega) hN⟩

/-- Monotonicity of `ramCanonQueriesWhere` in `fuel` (when halting within `f₁`, larger fuel `f₂`
is identical since execution terminates before fuel runs out!). -/
theorem ramCanonQueriesWhere_mono_fuel_of_haltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r},
      f₁ ≤ f₂ →
      ramRunHaltsFlat W w p T Q S ansW memOK post f₁ qP qG wP c →
      ramCanonQueriesWhere W w qBufOK p T ansW f₁ c →
      ramCanonQueriesWhere W w qBufOK p T ansW f₂ c
  | 0, _, _, _, _, _, _, hH, _ => False.elim hH
  | f₁ + 1, 0, _, _, _, _, hle, _, _ => by omega
  | f₁ + 1, f₂ + 1, qP, qG, wP, c, hle, ⟨_, _, _, _, _, hNextH⟩, ⟨hCur, hNextC⟩ =>
      ⟨hCur, fun st hst => by
        have hNH := hNextH st hst
        have hNC := hNextC st hst
        cases st with
        | fault => trivial
        | halt _ _ => trivial
        | next c' =>
            dsimp only at hNH
            cases hpc : p[c.pc]? with
            | none =>
                rw [hpc] at hNH
                exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hNH hNC
            | some ins =>
                rw [hpc] at hNH
                cases ins with
                | query _ _ _ _ => exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hNH hNC
                | _ => exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hNH hNC⟩

/-- Prepend a deterministic `PureExec` prefix onto `ramRunHaltsFlat`. -/
theorem pureExec_ramRunHaltsFlat_fg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {k fuel qP qG wP : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) (hq : c₀.queries ≤ Q)
    (hRest : ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c₁) :
    ramRunHaltsFlat W w p T Q S ansW memOK post (k + fuel) qP qG wP c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ ht hs hm hQ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨ht, hq, hs, hm, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK
        cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query a b d e => exact False.elim (hNQ a b d e hpc)
            | _ => trivial
      · rw [hD] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
        subst hst; dsimp only
        cases hpc : p[c.pc]? with
        | none => simpa using ih (hQ.symm ▸ hq) hRest
        | some ins =>
            cases ins with
            | query a b d e => exact False.elim (hNQ a b d e hpc)
            | _ => simpa using ih (hQ.symm ▸ hq) hRest

/-- Prepend a deterministic `PureExec` prefix onto `ramCanonQueriesWhere`. -/
theorem pureExec_ramCanonQueriesWhere_fg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁)
    (hRest : ramCanonQueriesWhere W w qBufOK p T ansW fuel c₁) :
    ramCanonQueriesWhere W w qBufOK p T ansW (k + fuel) c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ _ _ _ _ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query a b d e => exact False.elim (hNQ a b d e hpc)
            | _ => trivial
      · rw [hD] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
        subst hst; exact ih hRest

/-- `ramRunWithin` equality for `PureExec` prefix under `restrictAnsPred P`. -/
theorem pureExec_ramRunWithin_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {P : (q : W.Domain) → W.Range q → Prop}
    {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) :
    simulateQ (restrictAnsPred (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T (k + fuel) c₀) =
      simulateQ (restrictAnsPred (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T fuel c₁) := by
  rw [h.ramRunWithin (W := W) (fuel := fuel)]

/-- Execute `fsGuardAbortStub` (`[.const s0 0, .halt s0 s0]`) into `ramRunHaltsFlat` + `ramCanonQueriesWhere`
with output `[]` and `0` queries in `2` steps! -/
theorem abortStub_haltsFlat_and_canon {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S abortPC : ℕ} {p : RAMProgram (r + 8)} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop}
    (hAb0 : p[abortPC]? = some (.const s0 0))
    (hAb1 : p[abortPC + 1]? = some (.halt s0 s0))
    {qP qG wP : ℕ} {c : RAMCfg (r + 8)}
    (hpc : c.pc = abortPC) (hTime : c.time + 2 ≤ T) (hQ : c.queries ≤ Q)
    (hS : c.touched.card ≤ S) (hM : memOK c.touched)
    (hPost : post [] ⟨c.data.set s0 0, c.touched⟩ (c.time + 2) qP qG wP) :
    ramRunHaltsFlat W w p T Q S ansW memOK post 2 qP qG wP c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW 2 c := by
  have e0 := pureExec_const_fg (w := w) (T := T) (p := p) (c := c) (d := s0) (v := 0) (by rw [hpc]; exact hAb0)
    (Nat.two_pow_pos w) (by omega) hS hM
  let c₁ := { c with pc := c.pc + 1, data := c.data.set s0 0, time := c.time + 1 }
  have hStep1 : ramStepWithin (spec := W) w RAMMacros.none T p c₁ =
      pure (.halt [] { c₁ with time := c₁.time + 1 }) := by
    have hpc1 : p[c₁.pc]? = some (.halt s0 s0) := by dsimp [c₁]; rw [hpc]; exact hAb1
    have hs0 : c₁.data.regs s0 = 0 := by simp [c₁, RAMData.set]
    have h0w : wordsFor w 0 = 0 := by unfold wordsFor; split_ifs with hw0; rfl; exact Nat.div_eq_of_lt (by omega)
    have hUnp0 : unpackWords w c₁.data.mem 0 0 = [] := by
      unfold unpackWords; simp [h0w]
    have hIco0 : Finset.Ico 0 (0 + 0) = ∅ := by simp
    unfold ramStepWithin ramStep
    simp only [hpc1, ramInstrPreCost, hs0, h0w, Nat.add_zero, show c₁.time + 1 ≤ T by dsimp [c₁]; omega,
      ↓reduceIte, show Fits w 0 from Nat.two_pow_pos w, hUnp0, hIco0, Finset.union_empty, pure_bind]
  have hH1 : ramRunHaltsFlat W w p T Q S ansW memOK post 1 qP qG wP c₁ := by
    refine ⟨by dsimp [c₁]; omega, hQ, hS, hM, ?_, fun st hst => ?_⟩
    · unfold ramQueryPreOK; rw [show p[c₁.pc]? = some (.halt s0 s0) by dsimp [c₁]; rw [hpc]; exact hAb1]; trivial
    · rw [hStep1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
      subst hst
      refine ⟨by dsimp [c₁]; omega, hQ, hS, hM, ?_⟩
      simpa [c₁, Nat.add_assoc] using hPost
  have hC1 : ramCanonQueriesWhere W w qBufOK p T ansW 1 c₁ := by
    refine ⟨by rw [show p[c₁.pc]? = some (.halt s0 s0) by dsimp [c₁]; rw [hpc]; exact hAb1]; trivial,
      fun st hst => ?_⟩
    rw [hStep1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst; trivial
  exact ⟨by simpa using pureExec_ramRunHaltsFlat_fg e0 hQ hH1,
    by simpa using pureExec_ramCanonQueriesWhere_fg e0 hC1⟩

/-- Execute `fsGuardAbortStub` directly inside `ramRunWithin` in `2` steps, preserving `s7`. -/
theorem abortStub_ramRunWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T abortPC : ℕ} {p : RAMProgram (r + 8)}
    (hAb0 : p[abortPC]? = some (.const s0 0))
    (hAb1 : p[abortPC + 1]? = some (.halt s0 s0))
    {fuel : ℕ} {c : RAMCfg (r + 8)}
    (hpc : c.pc = abortPC) (hFuel : 2 ≤ fuel) (hTime : c.time + 2 ≤ T) :
    ramRunWithin (spec := W) w RAMMacros.none p T fuel c =
      pure (some ([], ⟨c.pc + 1, c.data.set s0 0, c.time + 2, c.queries, c.touched⟩)) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  have hpc0 : p[c.pc]? = some (.const s0 0) := hpc ▸ hAb0
  have hStep0 : ramStepWithin (spec := W) w RAMMacros.none T p c =
      pure (.next ⟨c.pc + 1, c.data.set s0 0, c.time + 1, c.queries, c.touched⟩) := by
    unfold ramStepWithin ramStep ramInstrPreCost
    rw [hpc0]
    simp [show Fits w 0 from Nat.two_pow_pos w, show c.time + 1 ≤ T by omega]
  let c₁ : RAMCfg (r + 8) := ⟨c.pc + 1, c.data.set s0 0, c.time + 1, c.queries, c.touched⟩
  have hStep1 : ramStepWithin (spec := W) w RAMMacros.none T p c₁ =
      pure (.halt [] ⟨c.pc + 1, c.data.set s0 0, c.time + 2, c.queries, c.touched⟩) := by
    have hpc1 : p[c₁.pc]? = some (.halt s0 s0) := by dsimp [c₁]; rw [hpc]; exact hAb1
    have hs0 : c₁.data.regs s0 = 0 := by simp [c₁, RAMData.set]
    have h0w : wordsFor w 0 = 0 := by unfold wordsFor; split_ifs with hw0; rfl; exact Nat.div_eq_of_lt (by omega)
    have hUnp0 : unpackWords w c₁.data.mem 0 0 = [] := by unfold unpackWords; simp [h0w]
    have hIco0 : Finset.Ico 0 (0 + 0) = ∅ := by simp
    unfold ramStepWithin ramStep
    simp only [hpc1, ramInstrPreCost, hs0, h0w, Nat.add_zero,
      show c₁.time + 1 ≤ T by dsimp [c₁]; omega, ↓reduceIte,
      show Fits w 0 from Nat.two_pow_pos w, hUnp0, hIco0, Finset.union_empty, pure_bind]
    rfl
  change ramStepWithin (spec := W) w RAMMacros.none T p c >>= _ = _
  rw [hStep0, pure_bind]
  change ramStepWithin (spec := W) w RAMMacros.none T p c₁ >>= _ = _
  rw [hStep1, pure_bind]

/-- Any `ramRunHaltsFlat` configuration under nonempty short answers has at least one halting path
witnessing monotone `c.time ≤ tU₀`, `qP ≤ qP_e`, `qG ≤ qG_e`, `wP ≤ wP_e`, and `post`. -/
theorem ramRunHaltsFlat_exists_halt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt W ansW) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c →
      ∃ out_e snap_e tU₀ qP_e qG_e wP_e,
        c.time ≤ tU₀ ∧ qP ≤ qP_e ∧ qG ≤ qG_e ∧ wP ≤ wP_e ∧
        post out_e snap_e tU₀ qP_e qG_e wP_e
  | 0, _, _, _, _, h => False.elim h
  | fuel + 1, qP, qG, wP, c, ⟨_, _, _, _, _, hNext⟩ => by
      have hNoF : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := fun hf => hNext .fault hf
      -- Helper: extract witness from a single `st ∈ supportAnsAt`
      have hFrom : ∀ st ∈ supportAnsAt (spec := W) ansW
            (ramStepWithin (spec := W) w RAMMacros.none T p c),
            (∀ c', st = .next c' → c.time ≤ c'.time) →
            (∀ out c', st = .halt out c' → c.time ≤ c'.time) →
            ∃ out_e snap_e tU₀ qP_e qG_e wP_e,
              c.time ≤ tU₀ ∧ qP ≤ qP_e ∧ qG ≤ qG_e ∧ wP ≤ wP_e ∧
              post out_e snap_e tU₀ qP_e qG_e wP_e := by
        intro st hst hNextT hHaltT
        have hN := hNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt out c' =>
            exact ⟨out, ⟨c'.data, c'.touched⟩, c'.time, qP, qG, wP, hHaltT out c' rfl,
              le_rfl, le_rfl, le_rfl, hN.2.2.2.2⟩
        | next c' =>
            obtain ⟨out_e, snap_e, tU₀, qP_e, qG_e, wP_e, ht, hqp, hqg, hwp, hp⟩ :=
              ramRunHaltsFlat_exists_halt hNE hN
            have ht' : c.time ≤ c'.time := hNextT c' rfl
            refine ⟨out_e, snap_e, tU₀, qP_e, qG_e, wP_e, le_trans ht' ht, ?_, ?_, ?_, hp⟩
            · split_ifs at hqp <;> omega
            · split_ifs at hqg <;> omega
            · split_ifs at hwp <;> omega
      cases hpc : p[c.pc]? with
      | none =>
          exfalso; apply hNoF; simp [ramStepWithin, hpc, supportAnsAt]
      | some ins =>
          have hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T := by
            by_contra hOver; apply hNoF; simp [ramStepWithin, hpc, hOver, supportAnsAt]
          cases ins with
          | const d v =>
              by_cases hf : Fits w v
              · refine hFrom (.next { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 })
                  (by simp [ramStepWithin, hpc, hPre, ramStep, hf, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre, supportAnsAt])
                  (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
              · exfalso; apply hNoF; simp [ramStepWithin, hpc, hPre, ramStep, hf, supportAnsAt]
          | copy d s =>
              refine hFrom (.next { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 })
                (by simp [ramStepWithin, hpc, hPre, ramStep, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre, supportAnsAt])
                (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
          | bin op d a b =>
              by_cases hf : Fits w (op.eval (c.data.regs a) (c.data.regs b))
              · refine hFrom (.next { c with pc := c.pc + 1, data := c.data.set d (op.eval (c.data.regs a) (c.data.regs b)), time := c.time + 1 })
                  (by simp [ramStepWithin, hpc, hPre, ramStep, hf, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre, supportAnsAt])
                  (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
              · exfalso; apply hNoF; simp [ramStepWithin, hpc, hPre, ramStep, hf, supportAnsAt]
          | load d a =>
              refine hFrom (.next ⟨c.pc + 1, c.data.set d (c.data.mem (c.data.regs a)),
                  c.time + 1, c.queries, insert (c.data.regs a) c.touched⟩)
                (by simp [ramStepWithin, hpc, hPre, ramStep, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre, supportAnsAt])
                (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
          | store a s =>
              refine hFrom (.next ⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
                  c.time + 1, c.queries, insert (c.data.regs a) c.touched⟩)
                (by simp [ramStepWithin, hpc, hPre, ramStep, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre, supportAnsAt])
                (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
          | jump t =>
              refine hFrom (.next { c with pc := t, time := c.time + 1 })
                (by simp [ramStepWithin, hpc, hPre, ramStep, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre, supportAnsAt])
                (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
          | branch cnd t =>
              let holds : Bool := match cnd with
                | .eq i j => decide (c.data.regs i = c.data.regs j)
                | .lt i j => decide (c.data.regs i < c.data.regs j)
              refine hFrom (.next { c with pc := if holds then t else c.pc + 1, time := c.time + 1 })
                (by cases cnd <;> simp [ramStepWithin, hpc, hPre, ramStep, holds,
                      show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre, supportAnsAt])
                (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
          | halt ptr len =>
              by_cases hf : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
              · let nw := wordsFor w (c.data.regs len)
                refine hFrom (.halt (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))
                    ⟨c.pc, c.data, c.time + 1 + nw, c.queries,
                      c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw)⟩)
                  (by simp [ramStepWithin, hpc, hPre, ramStep, hf, nw,
                        show c.time + 1 + nw ≤ T by simpa [ramInstrPreCost, nw, Nat.add_assoc] using hPre, supportAnsAt])
                  (by intro _ h; cases h) (by intro _ _ h; cases h; dsimp; omega)
              · exfalso; apply hNoF; simp [ramStepWithin, hpc, hPre, ramStep, hf, supportAnsAt]
          | rand d s =>
              by_cases hf : Fits w 0
              · refine hFrom (.next { c with pc := c.pc + 1, data := c.data.set d 0, time := c.time + 1 }) ?_
                  (by intro _ h; cases h; dsimp; omega) (by intro _ _ h; cases h)
                unfold ramStepWithin ramStep
                simp only [hpc, hPre, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind,
                  mem_support_bind_iff]
                refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [restrictAnsAt], ?_⟩
                simp [hf, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre]
              · exfalso; apply hNoF
                unfold ramStepWithin ramStep
                simp only [hpc, hPre, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind,
                  mem_support_bind_iff]
                refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [restrictAnsAt], ?_⟩
                simp [hf]
          | «macro» id ptr len out outLen =>
              exfalso; apply hNoF
              unfold ramStepWithin ramStep RAMMacros.none
              by_cases hf : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
              · simp [hpc, hf, supportAnsAt]
              · simp [hpc, hf, supportAnsAt]
          | query ptr len outR outLen =>
              have hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hnf; apply hNoF; simp [ramStepWithin, hpc, hPre, ramStep, hnf, supportAnsAt]
              cases hDec : BitCodec.decode (α := W.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none =>
                  exfalso; apply hNoF; simp [ramStepWithin, hpc, hPre, ramStep, hFA, hDec, supportAnsAt]
              | some qr =>
                  obtain ⟨q0, _⟩ := qr
                  obtain ⟨a0, ha0⟩ := hNE q0
                  let bits := BitCodec.encode (⟨q0, a0⟩ : Σ q' : W.Domain, W.Range q')
                  let ws := packBits w bits
                  let nw := wordsFor w (c.data.regs len)
                  let c' : RAMCfg r :=
                    { pc := c.pc + 1
                      data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩
                      time := c.time + 1 + nw + ws.length
                      queries := c.queries + 1
                      touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                        Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                  have hMemA0 : ∀ st,
                      (if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
                        if c'.time ≤ T then RAMStep.next c' else .fault
                      else .fault) = st →
                      st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
                    intro st hst; subst hst
                    unfold ramStepWithin ramStep
                    simp only [hpc, hPre, ↓reduceIte, hFA, hDec, bind_assoc, supportAnsAt,
                      simulateQ_bind, mem_support_bind_iff]
                    refine ⟨a0, ?_, ?_⟩
                    · exact mem_support_restrictAnsAt_query_iff.2 ha0
                    · dsimp only [bits, ws, nw, c'] at *
                      split_ifs with h1 h2
                      · simp [h2]
                      · simp [h2]
                      · simp
                  by_cases hOk : (Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length)) ∧ c'.time ≤ T
                  · refine hFrom (.next c') (hMemA0 _ (by simp [hOk.1, hOk.2]))
                      (by intro _ h; cases h; dsimp [c']; omega) (by intro _ _ h; cases h)
                  · exfalso; apply hNoF
                    apply hMemA0 .fault
                    by_cases hF1 : Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length)
                    · simp [hF1, show ¬ c'.time ≤ T by intro ht; exact hOk ⟨hF1, ht⟩]
                    · simp [hF1]

/-- Helper: unfold `ramStepWithin` at a canonical `.query` instruction. -/
private theorem ramStepWithin_query_eq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q0 : W.Domain}
    (hpc : p[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := W.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, [])) :
    ramStepWithin (spec := W) w RAMMacros.none T p c =
      (OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0)) >>=
        fun ans =>
          let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
          let ws := packBits w bits
          let nw := wordsFor w (c.data.regs len)
          if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
            let c' : RAMCfg r :=
              { pc := c.pc + 1
                data := ⟨Function.update c.data.regs outLen bits.length,
                  writeWords c.data.mem (c.data.regs outR) ws⟩
                time := c.time + 1 + nw + ws.length
                queries := c.queries + 1
                touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                  Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
            if c'.time ≤ T then pure (.next c') else pure .fault
          else pure .fault := by
  unfold ramStepWithin ramStep
  simp only [hpc, ramInstrPreCost, show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T by omega,
    ↓reduceIte, hFA, hDec, bind_assoc]
  refine bind_congr fun ans => ?_
  split_ifs <;> simp_all

end Helpers

/-! ## §2. Stage-1 & Stage-2 Prologue Dispatch (`hndlPrefixPrePrologue` / `hndlPrefixPostPrologue`) -/

section PrologueDispatch

/-- Boolean recognizer for `.inl (.inl .revealDhSecrets)` in `(BhGA S ℓ).Domain` (no `Classical`). -/
@[expose] def isRevDhBh {S : Setup} {ℓ : ℕ} : (BhGA S ℓ).Domain → Bool
  | .inl (.inl .revealDhSecrets) => true
  | _ => false

theorem isRevDhBh_eq_true_iff {S : Setup} {ℓ : ℕ} (gq : (BhGA S ℓ).Domain) :
    isRevDhBh gq = true ↔ gq = .inl (.inl .revealDhSecrets) := by
  rcases gq with (kq | _) | _
  · cases kq <;> simp [isRevDhBh]
  · simp [isRevDhBh]
  · simp [isRevDhBh]

/-- Exact `PureExec` dispatch of `hndlPrefixPrePrologue` (12 instructions):
routes `.inl (.inl .revealDhSecrets)` to `revDhPC` in `≤ 11` steps and all other `gq` to PC `12` in
`≤ 12` steps, preserving `proj8Data`, `s7`, and `RAMDataFits w`. -/
theorem hndlPrefixPrePrologue_dispatch {S : Setup} {ℓ r w revDhPC T S_mem : ℕ}
    {memOK : Finset ℕ → Prop} {p : RAMProgram (r + 8)}
    (hw64 : 64 ≤ w)
    (hProl : ∀ j < 12, p[j]? = (hndlPrefixPrePrologue (r := r) revDhPC)[j]?)
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    {c₀ : RAMCfg (r + 8)} (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hDFits : RAMDataFits w snap.data)
    (hTime : 12 ≤ T) (hS : c₀.touched.card ≤ S_mem) (hM : memOK c₀.touched) :
    ∃ (steps : ℕ) (c₁ : RAMCfg (r + 8)),
      steps ≤ 12 ∧
      PureExec w T S_mem memOK p steps c₀ c₁ ∧
      c₁.pc = (if isRevDhBh gq then revDhPC else 12) ∧
      c₁.time = steps ∧ c₁.queries = 0 ∧
      c₁.touched = c₀.touched ∧
      proj8Data c₁.data = proj8Data c₀.data ∧
      c₁.data.regs s7 = snap.data.regs s7 ∧
      RAMDataFits w c₁.data := by
  have hw0 : 0 < w := by omega
  have hDF0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hDFits hLoad
  have hFit : ∀ v < 1000, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hBsPos : 1 ≤ (BitCodec.encode gq).length := by
    rcases gq with (_ | _) | _
    · change 1 ≤ (false :: _).length; simp
    · change 1 ≤ (false :: _).length; simp
    · change 1 ≤ (true :: _).length; simp
  have hPackPos : 1 ≤ (packBits w (BitCodec.encode gq)).length := by
    rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBsPos]
    exact Nat.succ_le_succ (Nat.zero_le _)
  -- Extract `c₀` fields from `ramLoad`
  have hLoadFields : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      c₀.data.mem 0 = (BitCodec.encode gq).length ∧
      c₀.data.mem 1 = (packBits w (BitCodec.encode gq)).getD 0 0 ∧
      0 ∈ c₀.touched ∧ 1 ∈ c₀.touched := by
    unfold ramLoad at hLoad; dsimp only at hLoad
    split_ifs at hLoad with hF; cases hLoad
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [show (0 : ℕ) = 0 + 0 by rfl, writeWords_in _ _ _ 0 (by simp)]
      rfl
    · dsimp only
      rw [show (1 : ℕ) = 0 + 1 by rfl, writeWords_in _ _ _ 1 (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPackPos]
    · exact Finset.mem_union_right _ (Finset.mem_range.2 (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_range.2 (by omega))
  obtain ⟨hpc0, ht0, hq0, hregs0, hm0, hm1, h0t, h1t⟩ := hLoadFields
  have hIns0 : insert 0 c₀.touched = c₀.touched := Finset.insert_eq_of_mem h0t
  have hIns1 : insert 1 c₀.touched = c₀.touched := Finset.insert_eq_of_mem h1t
  have hRevIff := revDh_iff_len_word (S := S) (β := CryptoVerification.E2E.BHDRCtlQuery S)
    (γ := ℕ × (SessGA ℓ).Domain) (by omega : 12 ≤ w) gq
  -- Steps 0..5: load mem[0], mem[1], test bit 0 (normalized with `pureExec_congr_end`)
  let d0 := c₀.data.set s0 0
  let d1 := d0.set s1 (c₀.data.mem 0)
  let d2 := d1.set s2 1
  let d3 := d2.set s3 (c₀.data.mem 1)
  let d4 := d3.set s4 (c₀.data.mem 1 &&& 1)
  have hFitW1 : Fits w (c₀.data.mem 1) := hDF0.2 1
  have hFitW0 : Fits w (c₀.data.mem 0) := hDF0.2 0
  have hFitAnd : Fits w (c₀.data.mem 1 &&& 1) := lt_of_le_of_lt Nat.and_le_right (hFit 1 (by decide))
  have hDF4 : RAMDataFits w d4 :=
    ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set hDF0
      s0 (hFit 0 (by decide))) s1 hFitW0) s2 (hFit 1 (by decide))) s3 hFitW1) s4 hFitAnd
  have hProj4 : proj8Data d4 = proj8Data c₀.data := by
    simp only [d4, d3, d2, d1, d0, proj8Data_set_hi _ s4 (by simp [s4]),
      proj8Data_set_hi _ s3 (by simp [s3]), proj8Data_set_hi _ s2 (by simp [s2]),
      proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s0 (by simp [s0])]
  have hd1s0 : d0.regs s0 = 0 := by simp [d0, RAMData.set]
  have hd2s2 : d2.regs s2 = 1 := by simp [d2, RAMData.set]
  have hd3s3 : d3.regs s3 = c₀.data.mem 1 := by simp [d3, RAMData.set]
  have hd3s2 : d3.regs s2 = 1 := by simp [d3, d2, RAMData.set, s2, s3, Function.update, Fin.ext_iff]
  have hd4s4 : d4.regs s4 = (c₀.data.mem 1 &&& 1) := by simp [d4, RAMData.set]
  have hd4s2 : d4.regs s2 = 1 := by simp [d4, d3, d2, RAMData.set, s2, s3, s4, Function.update, Fin.ext_iff]
  have hd4s1 : d4.regs s1 = c₀.data.mem 0 := by simp [d4, d3, d2, d1, RAMData.set, s1, s2, s3, s4, Function.update, Fin.ext_iff]
  have hd4s3 : d4.regs s3 = c₀.data.mem 1 := by simp [d4, d3, RAMData.set, s3, s4, Function.update, Fin.ext_iff]
  have hd4s7 : d4.regs s7 = snap.data.regs s7 := by
    simp [d4, d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s4, s7, Function.update, Fin.ext_iff, hregs0]
  have e0 : PureExec w T S_mem memOK p 1 c₀ ⟨1, d0, 1, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_const_fg (w := w) (T := T) (p := p) (c := c₀) (d := s0) (v := 0)
      (by rw [hpc0]; exact hProl 0 (by decide)) (hFit 0 (by decide)) (by omega) hS hM)
      (by simp [hpc0, ht0, hq0, d0])
  have e1 : PureExec w T S_mem memOK p 2 c₀ ⟨2, d1, 2, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenLoad e0 s1 s0 (hProl 1 (by decide)) (by omega) hS hM)
      (by simp [d1, d0, RAMData.set, hIns0])
  have e2 : PureExec w T S_mem memOK p 3 c₀ ⟨3, d2, 3, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenConst e1 s2 1 (hProl 2 (by decide)) (hFit 1 (by decide)) (by omega) hS hM) rfl
  have e3 : PureExec w T S_mem memOK p 4 c₀ ⟨4, d3, 4, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenLoad e2 s3 s2 (hProl 3 (by decide)) (by omega) hS hM)
      (by simp [d3, d2, d1, d0, RAMData.set, hIns1])
  have e4 : PureExec w T S_mem memOK p 5 c₀ ⟨5, d4, 5, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenBin e3 .and s4 s3 s2 (hProl 4 (by decide))
      (by rw [hd3s3, hd3s2]; exact hFitAnd) (by omega) hS hM)
      (by dsimp only [RAMBinOp.eval]; rw [hd3s3, hd3s2])
  have hP05 : PureExec w T S_mem memOK p 6 c₀
      ⟨if (c₀.data.mem 1 &&& 1) = 1 then 12 else 6, d4, 6, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e4 s4 s2 12 (hProl 5 (by decide)) (by omega) hS hM)
      (by simp only [hd4s4, hd4s2])
  by_cases hBit0 : (c₀.data.mem 1 &&& 1) = 1
  · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
      have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm1] at this; rw [this.2] at hBit0; simp at hBit0
    exact ⟨6, _, by decide, hP05, by simp [hBit0, hNeRev], rfl, rfl, rfl, hProj4, hd4s7, hDF4⟩
  · have hP05' : PureExec w T S_mem memOK p 6 c₀ ⟨6, d4, 6, 0, c₀.touched⟩ :=
      pureExec_congr_end hP05 (by simp only [hBit0, ↓reduceIte])
    let d6 := d4.set s4 12
    have hDF6 : RAMDataFits w d6 := ramDataFits_set hDF4 s4 (hFit 12 (by decide))
    have hProj6 : proj8Data d6 = proj8Data c₀.data := by rw [proj8Data_set_hi _ s4 (by simp [s4]), hProj4]
    have hd6s7 : d6.regs s7 = snap.data.regs s7 := by
      rw [show d6.regs s7 = d4.regs s7 by simp [d6, RAMData.set, s4, s7, Function.update, Fin.ext_iff], hd4s7]
    have hd6s1 : d6.regs s1 = c₀.data.mem 0 := by
      rw [show d6.regs s1 = d4.regs s1 by simp [d6, RAMData.set, s1, s4, Function.update, Fin.ext_iff], hd4s1]
    have hd6s3 : d6.regs s3 = c₀.data.mem 1 := by
      rw [show d6.regs s3 = d4.regs s3 by simp [d6, RAMData.set, s3, s4, Function.update, Fin.ext_iff], hd4s3]
    have hd6s4 : d6.regs s4 = 12 := by simp [d6, RAMData.set]
    have e6 : PureExec w T S_mem memOK p 7 c₀ ⟨7, d6, 7, 0, c₀.touched⟩ :=
      pureExec_congr_end (pureExec_thenConst hP05' s4 12 (hProl 6 (by decide)) (hFit 12 (by decide)) (by omega) hS hM) rfl
    have e7 : PureExec w T S_mem memOK p 8 c₀ ⟨if c₀.data.mem 0 = 12 then 9 else 8, d6, 8, 0, c₀.touched⟩ :=
      pureExec_congr_end (pureExec_thenBranchEq e6 s1 s4 9 (hProl 7 (by decide)) (by omega) hS hM)
        (by simp only [hd6s1, hd6s4])
    by_cases hLen12 : c₀.data.mem 0 = 12
    · have e7' : PureExec w T S_mem memOK p 8 c₀ ⟨9, d6, 8, 0, c₀.touched⟩ :=
        pureExec_congr_end e7 (by simp [hLen12])
      let d9 := d6.set s4 884
      have hDF9 : RAMDataFits w d9 := ramDataFits_set hDF6 s4 (hFit 884 (by decide))
      have hProj9 : proj8Data d9 = proj8Data c₀.data := by rw [proj8Data_set_hi _ s4 (by simp [s4]), hProj6]
      have hd9s7 : d9.regs s7 = snap.data.regs s7 := by
        rw [show d9.regs s7 = d6.regs s7 by simp [d9, RAMData.set, s4, s7, Function.update, Fin.ext_iff], hd6s7]
      have hd9s3 : d9.regs s3 = c₀.data.mem 1 := by
        rw [show d9.regs s3 = d6.regs s3 by simp [d9, RAMData.set, s3, s4, Function.update, Fin.ext_iff], hd6s3]
      have hd9s4 : d9.regs s4 = 884 := by simp [d9, RAMData.set]
      have e9 : PureExec w T S_mem memOK p 9 c₀ ⟨10, d9, 9, 0, c₀.touched⟩ :=
        pureExec_congr_end (pureExec_thenConst e7' s4 884 (hProl 9 (by decide)) (hFit 884 (by decide)) (by omega) hS hM) rfl
      have e10 : PureExec w T S_mem memOK p 10 c₀ ⟨if c₀.data.mem 1 = 884 then revDhPC else 11, d9, 10, 0, c₀.touched⟩ :=
        pureExec_congr_end (pureExec_thenBranchEq e9 s3 s4 revDhPC (hProl 10 (by decide)) (by omega) hS hM)
          (by simp only [hd9s3, hd9s4])
      by_cases hW884 : c₀.data.mem 1 = 884
      · have hRev : isRevDhBh gq = true := (isRevDhBh_eq_true_iff gq).2 (hRevIff.1 ⟨hm0 ▸ hLen12, hm1 ▸ hW884⟩)
        exact ⟨10, _, by decide, e10, by simp [hW884, hRev], rfl, rfl, rfl, hProj9, hd9s7, hDF9⟩
      · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
          have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm1] at this; exact hW884 this.2
        have e10' : PureExec w T S_mem memOK p 10 c₀ ⟨11, d9, 10, 0, c₀.touched⟩ :=
          pureExec_congr_end e10 (by simp [hW884])
        have e11 : PureExec w T S_mem memOK p 11 c₀ ⟨12, d9, 11, 0, c₀.touched⟩ :=
          pureExec_congr_end (pureExec_thenJump e10' 12 (hProl 11 (by decide)) (by omega) hS hM) rfl
        exact ⟨11, _, by decide, e11, by simp [hNeRev], rfl, rfl, rfl, hProj9, hd9s7, hDF9⟩
    · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
        have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm0] at this; exact hLen12 this.1
      have e7' : PureExec w T S_mem memOK p 8 c₀ ⟨8, d6, 8, 0, c₀.touched⟩ :=
        pureExec_congr_end e7 (by simp [hLen12])
      have e8 : PureExec w T S_mem memOK p 9 c₀ ⟨12, d6, 9, 0, c₀.touched⟩ :=
        pureExec_congr_end (pureExec_thenJump e7' 12 (hProl 8 (by decide)) (by omega) hS hM) rfl
      exact ⟨9, _, by decide, e8, by simp [hNeRev], rfl, rfl, rfl, hProj6, hd6s7, hDF6⟩

/-- Exact `PureExec` dispatch of `hndlPrefixPostPrologue` (13 instructions):
resets `s6 := 0`, preserves `s7`, and routes `.inl (.inl .revealDhSecrets)` to `revDhPC` and all
other `gq` to PC `13` in `≤ 12` steps! -/
theorem hndlPrefixPostPrologue_dispatch {S : Setup} {ℓ r w revDhPC T S_mem : ℕ}
    {memOK : Finset ℕ → Prop} {p : RAMProgram (r + 8)}
    (hw64 : 64 ≤ w)
    (hProl : ∀ j < 13, p[j]? = (hndlPrefixPostPrologue (r := r) revDhPC)[j]?)
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    {c₀ : RAMCfg (r + 8)} (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hDFits : RAMDataFits w snap.data)
    (hTime : 13 ≤ T) (hS : c₀.touched.card ≤ S_mem) (hM : memOK c₀.touched) :
    ∃ (steps : ℕ) (c₁ : RAMCfg (r + 8)),
      steps ≤ 13 ∧
      PureExec w T S_mem memOK p steps c₀ c₁ ∧
      c₁.pc = (if isRevDhBh gq then revDhPC else 13) ∧
      c₁.time = steps ∧ c₁.queries = 0 ∧
      c₁.touched = c₀.touched ∧
      proj8Data c₁.data = proj8Data c₀.data ∧
      c₁.data.regs s6 = 0 ∧
      c₁.data.regs s7 = snap.data.regs s7 ∧
      RAMDataFits w c₁.data := by
  have hw0 : 0 < w := by omega
  have hDF0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hDFits hLoad
  have hFit : ∀ v < 1000, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hBsPos : 1 ≤ (BitCodec.encode gq).length := by
    rcases gq with (_ | _) | _
    · change 1 ≤ (false :: _).length; simp
    · change 1 ≤ (false :: _).length; simp
    · change 1 ≤ (true :: _).length; simp
  have hPackPos : 1 ≤ (packBits w (BitCodec.encode gq)).length := by
    rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBsPos]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have hLoadFields : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      c₀.data.mem 0 = (BitCodec.encode gq).length ∧
      c₀.data.mem 1 = (packBits w (BitCodec.encode gq)).getD 0 0 ∧
      0 ∈ c₀.touched ∧ 1 ∈ c₀.touched := by
    unfold ramLoad at hLoad; dsimp only at hLoad
    split_ifs at hLoad with hF; cases hLoad
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [show (0 : ℕ) = 0 + 0 by rfl, writeWords_in _ _ _ 0 (by simp)]; rfl
    · dsimp only
      rw [show (1 : ℕ) = 0 + 1 by rfl, writeWords_in _ _ _ 1 (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPackPos]
    · exact Finset.mem_union_right _ (Finset.mem_range.2 (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_range.2 (by omega))
  obtain ⟨hpc0, ht0, hq0, hregs0, hm0, hm1, h0t, h1t⟩ := hLoadFields
  have hIns0 : insert 0 c₀.touched = c₀.touched := Finset.insert_eq_of_mem h0t
  have hIns1 : insert 1 c₀.touched = c₀.touched := Finset.insert_eq_of_mem h1t
  have hRevIff := revDh_iff_len_word (S := S) (β := CryptoVerification.E2E.BHDRCtlQuery S)
    (γ := ℕ × (SessGA ℓ).Domain) (by omega : 12 ≤ w) gq
  have hFitW1 : Fits w (c₀.data.mem 1) := hDF0.2 1
  have hFitW0 : Fits w (c₀.data.mem 0) := hDF0.2 0
  have hFitAnd : Fits w (c₀.data.mem 1 &&& 1) := lt_of_le_of_lt Nat.and_le_right (hFit 1 (by decide))
  let ds := c₀.data.set s6 0
  let d0 := ds.set s0 0
  let d1 := d0.set s1 (c₀.data.mem 0)
  let d2 := d1.set s2 1
  let d3 := d2.set s3 (c₀.data.mem 1)
  let d4 := d3.set s4 (c₀.data.mem 1 &&& 1)
  have hDF4 : RAMDataFits w d4 :=
    ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set
      (ramDataFits_set hDF0 s6 (hFit 0 (by decide))) s0 (hFit 0 (by decide))) s1 hFitW0)
      s2 (hFit 1 (by decide))) s3 hFitW1) s4 hFitAnd
  have hProj4 : proj8Data d4 = proj8Data c₀.data := by
    simp only [d4, d3, d2, d1, d0, ds, proj8Data_set_hi _ s4 (by simp [s4]),
      proj8Data_set_hi _ s3 (by simp [s3]), proj8Data_set_hi _ s2 (by simp [s2]),
      proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s0 (by simp [s0]),
      proj8Data_set_hi _ s6 (by simp [s6])]
  have hd3s3 : d3.regs s3 = c₀.data.mem 1 := by simp [d3, RAMData.set]
  have hd3s2 : d3.regs s2 = 1 := by simp [d3, d2, RAMData.set, s2, s3, Function.update, Fin.ext_iff]
  have hd4s4 : d4.regs s4 = (c₀.data.mem 1 &&& 1) := by simp [d4, RAMData.set]
  have hd4s2 : d4.regs s2 = 1 := by simp [d4, d3, d2, RAMData.set, s2, s3, s4, Function.update, Fin.ext_iff]
  have hd4s1 : d4.regs s1 = c₀.data.mem 0 := by simp [d4, d3, d2, d1, RAMData.set, s1, s2, s3, s4, Function.update, Fin.ext_iff]
  have hd4s3 : d4.regs s3 = c₀.data.mem 1 := by simp [d4, d3, RAMData.set, s3, s4, Function.update, Fin.ext_iff]
  have hd4s6 : d4.regs s6 = 0 := by
    simp [d4, d3, d2, d1, d0, ds, RAMData.set, s0, s1, s2, s3, s4, s6, Function.update, Fin.ext_iff]
  have hd4s7 : d4.regs s7 = snap.data.regs s7 := by
    simp [d4, d3, d2, d1, d0, ds, RAMData.set, s0, s1, s2, s3, s4, s6, s7, Function.update, Fin.ext_iff, hregs0]
  have es6 : PureExec w T S_mem memOK p 1 c₀ ⟨1, ds, 1, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_const_fg (w := w) (T := T) (p := p) (c := c₀) (d := s6) (v := 0)
      (by rw [hpc0]; exact hProl 0 (by decide)) (hFit 0 (by decide)) (by omega) hS hM)
      (by simp [hpc0, ht0, hq0, ds])
  have e0 : PureExec w T S_mem memOK p 2 c₀ ⟨2, d0, 2, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenConst es6 s0 0 (hProl 1 (by decide)) (hFit 0 (by decide)) (by omega) hS hM) rfl
  have e1 : PureExec w T S_mem memOK p 3 c₀ ⟨3, d1, 3, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenLoad e0 s1 s0 (hProl 2 (by decide)) (by omega) hS hM)
      (by simp [d1, d0, ds, RAMData.set, hIns0])
  have e2 : PureExec w T S_mem memOK p 4 c₀ ⟨4, d2, 4, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenConst e1 s2 1 (hProl 3 (by decide)) (hFit 1 (by decide)) (by omega) hS hM) rfl
  have e3 : PureExec w T S_mem memOK p 5 c₀ ⟨5, d3, 5, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenLoad e2 s3 s2 (hProl 4 (by decide)) (by omega) hS hM)
      (by simp [d3, d2, d1, d0, ds, RAMData.set, hIns1])
  have e4 : PureExec w T S_mem memOK p 6 c₀ ⟨6, d4, 6, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenBin e3 .and s4 s3 s2 (hProl 5 (by decide))
      (by rw [hd3s3, hd3s2]; exact hFitAnd) (by omega) hS hM)
      (by dsimp only [RAMBinOp.eval]; rw [hd3s3, hd3s2])
  have hP06 : PureExec w T S_mem memOK p 7 c₀
      ⟨if (c₀.data.mem 1 &&& 1) = 1 then 13 else 7, d4, 7, 0, c₀.touched⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e4 s4 s2 13 (hProl 6 (by decide)) (by omega) hS hM)
      (by simp only [hd4s4, hd4s2])
  by_cases hBit0 : (c₀.data.mem 1 &&& 1) = 1
  · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
      have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm1] at this; rw [this.2] at hBit0; simp at hBit0
    exact ⟨7, _, by decide, hP06, by simp [hBit0, hNeRev], rfl, rfl, rfl, hProj4, hd4s6, hd4s7, hDF4⟩
  · have hP06' : PureExec w T S_mem memOK p 7 c₀ ⟨7, d4, 7, 0, c₀.touched⟩ :=
      pureExec_congr_end hP06 (by simp only [hBit0, ↓reduceIte])
    let d7 := d4.set s4 12
    have hDF7 : RAMDataFits w d7 := ramDataFits_set hDF4 s4 (hFit 12 (by decide))
    have hProj7 : proj8Data d7 = proj8Data c₀.data := by rw [proj8Data_set_hi _ s4 (by simp [s4]), hProj4]
    have hd7s6 : d7.regs s6 = 0 := by
      rw [show d7.regs s6 = d4.regs s6 by simp [d7, RAMData.set, s4, s6, Function.update, Fin.ext_iff], hd4s6]
    have hd7s7 : d7.regs s7 = snap.data.regs s7 := by
      rw [show d7.regs s7 = d4.regs s7 by simp [d7, RAMData.set, s4, s7, Function.update, Fin.ext_iff], hd4s7]
    have hd7s1 : d7.regs s1 = c₀.data.mem 0 := by
      rw [show d7.regs s1 = d4.regs s1 by simp [d7, RAMData.set, s1, s4, Function.update, Fin.ext_iff], hd4s1]
    have hd7s3 : d7.regs s3 = c₀.data.mem 1 := by
      rw [show d7.regs s3 = d4.regs s3 by simp [d7, RAMData.set, s3, s4, Function.update, Fin.ext_iff], hd4s3]
    have hd7s4 : d7.regs s4 = 12 := by simp [d7, RAMData.set]
    have e7 : PureExec w T S_mem memOK p 8 c₀ ⟨8, d7, 8, 0, c₀.touched⟩ :=
      pureExec_congr_end (pureExec_thenConst hP06' s4 12 (hProl 7 (by decide)) (hFit 12 (by decide)) (by omega) hS hM) rfl
    have e8 : PureExec w T S_mem memOK p 9 c₀ ⟨if c₀.data.mem 0 = 12 then 10 else 9, d7, 9, 0, c₀.touched⟩ :=
      pureExec_congr_end (pureExec_thenBranchEq e7 s1 s4 10 (hProl 8 (by decide)) (by omega) hS hM)
        (by simp only [hd7s1, hd7s4])
    by_cases hLen12 : c₀.data.mem 0 = 12
    · have e8' : PureExec w T S_mem memOK p 9 c₀ ⟨10, d7, 9, 0, c₀.touched⟩ :=
        pureExec_congr_end e8 (by simp [hLen12])
      let d10 := d7.set s4 884
      have hDF10 : RAMDataFits w d10 := ramDataFits_set hDF7 s4 (hFit 884 (by decide))
      have hProj10 : proj8Data d10 = proj8Data c₀.data := by rw [proj8Data_set_hi _ s4 (by simp [s4]), hProj7]
      have hd10s6 : d10.regs s6 = 0 := by
        rw [show d10.regs s6 = d7.regs s6 by simp [d10, RAMData.set, s4, s6, Function.update, Fin.ext_iff], hd7s6]
      have hd10s7 : d10.regs s7 = snap.data.regs s7 := by
        rw [show d10.regs s7 = d7.regs s7 by simp [d10, RAMData.set, s4, s7, Function.update, Fin.ext_iff], hd7s7]
      have hd10s3 : d10.regs s3 = c₀.data.mem 1 := by
        rw [show d10.regs s3 = d7.regs s3 by simp [d10, RAMData.set, s3, s4, Function.update, Fin.ext_iff], hd7s3]
      have hd10s4 : d10.regs s4 = 884 := by simp [d10, RAMData.set]
      have e10 : PureExec w T S_mem memOK p 10 c₀ ⟨11, d10, 10, 0, c₀.touched⟩ :=
        pureExec_congr_end (pureExec_thenConst e8' s4 884 (hProl 10 (by decide)) (hFit 884 (by decide)) (by omega) hS hM) rfl
      have e11 : PureExec w T S_mem memOK p 11 c₀ ⟨if c₀.data.mem 1 = 884 then revDhPC else 12, d10, 11, 0, c₀.touched⟩ :=
        pureExec_congr_end (pureExec_thenBranchEq e10 s3 s4 revDhPC (hProl 11 (by decide)) (by omega) hS hM)
          (by simp only [hd10s3, hd10s4])
      by_cases hW884 : c₀.data.mem 1 = 884
      · have hRev : isRevDhBh gq = true := (isRevDhBh_eq_true_iff gq).2 (hRevIff.1 ⟨hm0 ▸ hLen12, hm1 ▸ hW884⟩)
        exact ⟨11, _, by decide, e11, by simp [hW884, hRev], rfl, rfl, rfl, hProj10, hd10s6, hd10s7, hDF10⟩
      · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
          have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm1] at this; exact hW884 this.2
        have e11' : PureExec w T S_mem memOK p 11 c₀ ⟨12, d10, 11, 0, c₀.touched⟩ :=
          pureExec_congr_end e11 (by simp [hW884])
        have e12 : PureExec w T S_mem memOK p 12 c₀ ⟨13, d10, 12, 0, c₀.touched⟩ :=
          pureExec_congr_end (pureExec_thenJump e11' 13 (hProl 12 (by decide)) (by omega) hS hM) rfl
        exact ⟨12, _, by decide, e12, by simp [hNeRev], rfl, rfl, rfl, hProj10, hd10s6, hd10s7, hDF10⟩
    · have hNeRev : isRevDhBh gq = false := Bool.eq_false_iff.2 fun hEq => by
        have := hRevIff.2 ((isRevDhBh_eq_true_iff gq).1 hEq); rw [← hm0] at this; exact hLen12 this.1
      have e8' : PureExec w T S_mem memOK p 9 c₀ ⟨9, d7, 9, 0, c₀.touched⟩ :=
        pureExec_congr_end e8 (by simp [hLen12])
      have e9 : PureExec w T S_mem memOK p 10 c₀ ⟨13, d7, 10, 0, c₀.touched⟩ :=
        pureExec_congr_end (pureExec_thenJump e8' 13 (hProl 9 (by decide)) (by omega) hS hM) rfl
      exact ⟨10, _, by decide, e9, by simp [hNeRev], rfl, rfl, rfl, hProj7, hd7s6, hd7s7, hDF7⟩

end PrologueDispatch

/-! ## §3. Trampoline Entry & Post-Query Return Execution -/

section TrampolineExec

/-- Trampoline entry (`body .jump base` + `0..12`) for `wrapSessFsGuardProg`. -/
private theorem fsGuard_trampEntry_mprim {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (hpc : c.pc = k + 13) (hDF : RAMDataFits w c.data)
    (hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 0)
    (hTchS : (insert (c.data.regs (emb8 ptr)) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs (emb8 ptr)) c.touched))
    (hTime : c.time + 6 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
    ∃ c₁ : RAMCfg (r + 8),
      PureExec w T S memOK p 6 c c₁ ∧
      c₁.pc = base + 13 ∧ c₁.time = c.time + 6 ∧ c₁.queries = c.queries ∧
      c₁.touched = insert (c.data.regs (emb8 ptr)) c.touched ∧
      proj8Data c₁.data = proj8Data c.data ∧
      c₁.data.regs s2 = 0 ∧ c₁.data.regs s6 = c.data.regs s6 ∧ c₁.data.regs s7 = c.data.regs s7 ∧
      RAMDataFits w c₁.data := by
  intro p base
  have hk : k < p₀.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hQ; cases hQ
  have hBody : p[k + 13]? = some (.jump base) := by
    have := wrapSessFsGuardProg_getElem?_body (w := w) p₀ postRev hk; rw [hQ] at this; exact this
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hS0 : c.touched.card ≤ S := (Finset.card_le_card (Finset.subset_insert _ _)).trans hTchS
  have hM0 : memOK c.touched := hMemSub _ _ (Finset.subset_insert _ _) hTchM
  have hFit : ∀ v < 16, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  let ptrV := c.data.regs (emb8 ptr)
  let word0 := c.data.mem ptrV
  let tch1 := insert ptrV c.touched
  let d0 := c.data.set s0 word0
  let d1 := d0.set s1 1
  let d2 := d1.set s2 0
  let d3 := d2.set s3 0
  have hd1s0 : d1.regs s0 = word0 := by simp [d1, d0, RAMData.set, s0, s1, Function.update, Fin.ext_iff]
  have hd1s1 : d1.regs s1 = 1 := by simp [d1, RAMData.set]
  have hd3s2 : d3.regs s2 = 0 := by simp [d3, d2, RAMData.set, s2, s3, Function.update, Fin.ext_iff]
  have hd3s3 : d3.regs s3 = 0 := by simp [d3, RAMData.set]
  have ej : PureExec w T S memOK p 1 c ⟨base, c.data, c.time + 1, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_jump_fg (w := w) (T := T) (p := p) (c := c) (tgt := base)
      (by rw [hpc]; exact hBody) (by omega) hS0 hM0) rfl
  have e0 : PureExec w T S memOK p 2 c ⟨base + 1, d0, c.time + 2, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenLoad ej s0 (emb8 ptr) (hTramp 0 (by decide)) (by omega) hS0 hM0)
      (by simp [d0, ptrV, word0, tch1, Nat.add_assoc])
  have e1 : PureExec w T S memOK p 3 c ⟨base + 2, d1, c.time + 3, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e0 s1 1 (hTramp 1 (by decide)) (hFit 1 (by decide)) (by omega) hTchS hTchM)
      (by simp [d1, Nat.add_assoc])
  have e2 : PureExec w T S memOK p 4 c ⟨base + 3, d2, c.time + 4, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBin e1 .and s2 s0 s1 (hTramp 2 (by decide))
      (by dsimp only [RAMBinOp.eval]; rw [hd1s0, hd1s1, hBit0]; exact hFit 0 (by decide))
      (by omega) hTchS hTchM)
      (by dsimp only [RAMBinOp.eval]; rw [hd1s0, hd1s1, hBit0])
  have e3 : PureExec w T S memOK p 5 c ⟨base + 4, d3, c.time + 5, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e2 s3 0 (hTramp 3 (by decide)) (hFit 0 (by decide)) (by omega) hTchS hTchM)
      (by simp [d3, Nat.add_assoc])
  have e4 : PureExec w T S memOK p 6 c ⟨base + 13, d3, c.time + 6, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e3 s2 s3 (base + 13) (hTramp 4 (by decide)) (by omega) hTchS hTchM)
      (by simp [hd3s2, hd3s3, Nat.add_assoc])
  refine ⟨_, e4, rfl, rfl, rfl, rfl, ?_, hd3s2, ?_, ?_, ?_⟩
  · simp only [d3, d2, d1, d0, proj8Data_set_hi _ s3 (by simp [s3]), proj8Data_set_hi _ s2 (by simp [s2]),
      proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s0 (by simp [s0])]
  · simp [d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s6, Function.update, Fin.ext_iff]
  · simp [d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s7, Function.update, Fin.ext_iff]
  · exact ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set hDF s0
      (hDF.2 _)) s1 (hFit 1 (by decide))) s2 (hFit 0 (by decide))) s3 (hFit 0 (by decide))

/-- Trampoline entry when `bit 0 = 1` and `s6 ≠ 0` (2nd `SessGA` query): reaches `abortPC` in 8 steps! -/
private theorem fsGuard_trampEntry_sessAbort {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (hpc : c.pc = k + 13) (_hDF : RAMDataFits w c.data)
    (hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1)
    (hs6 : c.data.regs s6 ≠ 0)
    (hTchS : (insert (c.data.regs (emb8 ptr)) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs (emb8 ptr)) c.touched))
    (hTime : c.time + 8 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let abortPC := 13 + p₀.length + postRev.length
    ∃ c₁ : RAMCfg (r + 8),
      PureExec w T S memOK p 8 c c₁ ∧
      c₁.pc = abortPC ∧ c₁.time = c.time + 8 ∧ c₁.queries = c.queries ∧
      c₁.touched = insert (c.data.regs (emb8 ptr)) c.touched := by
  intro p abortPC
  have hk : k < p₀.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hQ; cases hQ
  let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
  have hBody : p[k + 13]? = some (.jump base) := by
    have := wrapSessFsGuardProg_getElem?_body (w := w) p₀ postRev hk; rw [hQ] at this; exact this
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hS0 : c.touched.card ≤ S := (Finset.card_le_card (Finset.subset_insert _ _)).trans hTchS
  have hM0 : memOK c.touched := hMemSub _ _ (Finset.subset_insert _ _) hTchM
  have hFit : ∀ v < 16, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  let ptrV := c.data.regs (emb8 ptr)
  let word0 := c.data.mem ptrV
  let tch1 := insert ptrV c.touched
  let d0 := c.data.set s0 word0
  let d1 := d0.set s1 1
  let d2 := d1.set s2 1
  let d3 := d2.set s3 0
  have hd1s0 : d1.regs s0 = word0 := by simp [d1, d0, RAMData.set, s0, s1, Function.update, Fin.ext_iff]
  have hd1s1 : d1.regs s1 = 1 := by simp [d1, RAMData.set]
  have hd3s2 : d3.regs s2 = 1 := by simp [d3, d2, RAMData.set, s2, s3, Function.update, Fin.ext_iff]
  have hd3s3 : d3.regs s3 = 0 := by simp [d3, RAMData.set]
  have hd3s6 : d3.regs s6 = c.data.regs s6 := by
    simp [d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s6, Function.update, Fin.ext_iff]
  have ej : PureExec w T S memOK p 1 c ⟨base, c.data, c.time + 1, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_jump_fg (w := w) (T := T) (p := p) (c := c) (tgt := base)
      (by rw [hpc]; exact hBody) (by omega) hS0 hM0) rfl
  have e0 : PureExec w T S memOK p 2 c ⟨base + 1, d0, c.time + 2, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenLoad ej s0 (emb8 ptr) (hTramp 0 (by decide)) (by omega) hS0 hM0)
      (by simp [d0, ptrV, word0, tch1, Nat.add_assoc])
  have e1 : PureExec w T S memOK p 3 c ⟨base + 2, d1, c.time + 3, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e0 s1 1 (hTramp 1 (by decide)) (hFit 1 (by decide)) (by omega) hTchS hTchM)
      (by simp [d1, Nat.add_assoc])
  have e2 : PureExec w T S memOK p 4 c ⟨base + 3, d2, c.time + 4, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBin e1 .and s2 s0 s1 (hTramp 2 (by decide))
      (by dsimp only [RAMBinOp.eval]; rw [hd1s0, hd1s1, hBit0]; exact hFit 1 (by decide))
      (by omega) hTchS hTchM)
      (by dsimp only [RAMBinOp.eval]; rw [hd1s0, hd1s1, hBit0])
  have e3 : PureExec w T S memOK p 5 c ⟨base + 4, d3, c.time + 5, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e2 s3 0 (hTramp 3 (by decide)) (hFit 0 (by decide)) (by omega) hTchS hTchM)
      (by simp [d3, Nat.add_assoc])
  have e4 : PureExec w T S memOK p 6 c ⟨base + 5, d3, c.time + 6, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e3 s2 s3 (base + 13) (hTramp 4 (by decide)) (by omega) hTchS hTchM)
      (by simp [hd3s2, hd3s3, Nat.add_assoc])
  have e5 : PureExec w T S memOK p 7 c ⟨base + 6, d3, c.time + 7, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e4 s6 s3 (base + 7) (hTramp 5 (by decide)) (by omega) hTchS hTchM)
      (by simp [hd3s6, hd3s3, hs6, Nat.add_assoc])
  have e6 : PureExec w T S memOK p 8 c ⟨abortPC, d3, c.time + 8, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenJump e5 abortPC (hTramp 6 (by decide)) (by omega) hTchS hTchM)
      (by simp [Nat.add_assoc])
  exact ⟨_, e6, rfl, rfl, rfl, rfl⟩

/-- Trampoline entry when `bit 0 = 1` and `s6 = 0` (1st `SessGA` query):
* `bit 1 = 2` (`SessGA.corr`): snapshots `s5 := outR` via `+68..+69` and reaches `base + 13` in `13` steps with `s6 = 1, s2 = 2, s5 = c.data.regs (emb8 outR)`.
* `bit 1 = 0, s7 = 0` (non-corr, uncorrupted): reaches `base + 13` in `12` steps with `s6 = 1, s2 = 0`.
* `bit 1 = 0, s7 ≠ 0` (non-corr, corrupted): reaches `base + 24` in `13` steps with `s6 = 1, s3 = 0`. -/
private theorem fsGuard_trampEntry_sessFirst {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)} (hpc : c.pc = k + 13) (hDF : RAMDataFits w c.data)
    (hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1)
    (hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 0 ∨
             (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2)
    (hs6 : c.data.regs s6 = 0)
    (hTchS : (insert (c.data.regs (emb8 ptr)) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs (emb8 ptr)) c.touched))
    (hTime : c.time + 13 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
    let isCorr : Bool := decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2)
    let skip : Bool := (!isCorr) && decide (c.data.regs s7 ≠ 0)
    let steps : ℕ := if isCorr then 13 else if skip then 13 else 12
    ∃ c₁ : RAMCfg (r + 8),
      PureExec w T S memOK p steps c c₁ ∧
      c₁.pc = (if skip then base + 24 else base + 13) ∧
      c₁.time = c.time + steps ∧ c₁.queries = c.queries ∧
      c₁.touched = insert (c.data.regs (emb8 ptr)) c.touched ∧
      proj8Data c₁.data = proj8Data c.data ∧
      c₁.data.regs s2 = (if isCorr then 2 else 0) ∧
      c₁.data.regs s3 = 0 ∧
      (isCorr = true → c₁.data.regs s5 = c.data.regs (emb8 outR)) ∧
      c₁.data.regs s6 = 1 ∧ c₁.data.regs s7 = c.data.regs s7 ∧
      RAMDataFits w c₁.data := by
  intro p base isCorr skip steps
  have hk : k < p₀.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hQ; cases hQ
  have hBody : p[k + 13]? = some (.jump base) := by
    have := wrapSessFsGuardProg_getElem?_body (w := w) p₀ postRev hk; rw [hQ] at this; exact this
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hS0 : c.touched.card ≤ S := (Finset.card_le_card (Finset.subset_insert _ _)).trans hTchS
  have hM0 : memOK c.touched := hMemSub _ _ (Finset.subset_insert _ _) hTchM
  have hFit : ∀ v < 16, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  let ptrV := c.data.regs (emb8 ptr)
  let word0 := c.data.mem ptrV
  let tch1 := insert ptrV c.touched
  let d0 := c.data.set s0 word0
  let d1 := d0.set s1 1
  let d2 := d1.set s2 1
  let d3 := d2.set s3 0
  let d7 := d3.set s6 1
  let d8 := d7.set s1 2
  let d9 := d8.set s2 (word0 &&& 2)
  have hFitB1 : Fits w (word0 &&& 2) := lt_of_le_of_lt Nat.and_le_right (hFit 2 (by decide))
  have hDF9 : RAMDataFits w d9 :=
    ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set
      (ramDataFits_set (ramDataFits_set hDF s0 (hDF.2 _)) s1 (hFit 1 (by decide))) s2 (hFit 1 (by decide)))
      s3 (hFit 0 (by decide))) s6 (hFit 1 (by decide))) s1 (hFit 2 (by decide))) s2 hFitB1
  have hProj9 : proj8Data d9 = proj8Data c.data := by
    simp only [d9, d8, d7, d3, d2, d1, d0, proj8Data_set_hi _ s2 (by simp [s2]),
      proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s6 (by simp [s6]),
      proj8Data_set_hi _ s3 (by simp [s3]), proj8Data_set_hi _ s0 (by simp [s0])]
  have hd1s0 : d1.regs s0 = word0 := by simp [d1, d0, RAMData.set, s0, s1, Function.update, Fin.ext_iff]
  have hd1s1 : d1.regs s1 = 1 := by simp [d1, RAMData.set]
  have hd3s2 : d3.regs s2 = 1 := by simp [d3, d2, RAMData.set, s2, s3, Function.update, Fin.ext_iff]
  have hd3s3 : d3.regs s3 = 0 := by simp [d3, RAMData.set]
  have hd3s6 : d3.regs s6 = 0 := by
    rw [← hs6]; simp [d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s6, Function.update, Fin.ext_iff]
  have hd8s0 : d8.regs s0 = word0 := by
    simp [d8, d7, d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s6, Function.update, Fin.ext_iff]
  have hd8s1 : d8.regs s1 = 2 := by simp [d8, RAMData.set]
  have hd9s1 : d9.regs s1 = 2 := by simp [d9, d8, RAMData.set, s1, s2, Function.update, Fin.ext_iff]
  have hd9s2 : d9.regs s2 = (word0 &&& 2) := by simp [d9, RAMData.set]
  have hd9s3 : d9.regs s3 = 0 := by
    simp [d9, d8, d7, d3, RAMData.set, s1, s2, s3, s6, Function.update, Fin.ext_iff]
  have hd9s6 : d9.regs s6 = 1 := by
    simp [d9, d8, d7, RAMData.set, s1, s2, s6, Function.update, Fin.ext_iff]
  have hd9s7 : d9.regs s7 = c.data.regs s7 := by
    simp [d9, d8, d7, d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s6, s7, Function.update, Fin.ext_iff]
  have hd9out : d9.regs (emb8 outR) = c.data.regs (emb8 outR) := by
    have hlt := outR.isLt
    simp [d9, d8, d7, d3, d2, d1, d0, RAMData.set, s0, s1, s2, s3, s6, Function.update, Fin.ext_iff,
      emb8, Nat.ne_of_lt hlt, show outR.val ≠ r + 1 by omega, show outR.val ≠ r + 2 by omega,
      show outR.val ≠ r + 3 by omega, show outR.val ≠ r + 6 by omega]
  have ej : PureExec w T S memOK p 1 c ⟨base, c.data, c.time + 1, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_jump_fg (w := w) (T := T) (p := p) (c := c) (tgt := base)
      (by rw [hpc]; exact hBody) (by omega) hS0 hM0) rfl
  have e0 : PureExec w T S memOK p 2 c ⟨base + 1, d0, c.time + 2, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenLoad ej s0 (emb8 ptr) (hTramp 0 (by decide)) (by omega) hS0 hM0)
      (by simp [d0, ptrV, word0, tch1, Nat.add_assoc])
  have e1 : PureExec w T S memOK p 3 c ⟨base + 2, d1, c.time + 3, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e0 s1 1 (hTramp 1 (by decide)) (hFit 1 (by decide)) (by omega) hTchS hTchM)
      (by simp [d1, Nat.add_assoc])
  have e2 : PureExec w T S memOK p 4 c ⟨base + 3, d2, c.time + 4, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBin e1 .and s2 s0 s1 (hTramp 2 (by decide))
      (by dsimp only [RAMBinOp.eval]; rw [hd1s0, hd1s1, hBit0]; exact hFit 1 (by decide))
      (by omega) hTchS hTchM)
      (by dsimp only [RAMBinOp.eval]; rw [hd1s0, hd1s1, hBit0])
  have e3 : PureExec w T S memOK p 5 c ⟨base + 4, d3, c.time + 5, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e2 s3 0 (hTramp 3 (by decide)) (hFit 0 (by decide)) (by omega) hTchS hTchM)
      (by simp [d3, Nat.add_assoc])
  have e4 : PureExec w T S memOK p 6 c ⟨base + 5, d3, c.time + 6, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e3 s2 s3 (base + 13) (hTramp 4 (by decide)) (by omega) hTchS hTchM)
      (by simp [hd3s2, hd3s3, Nat.add_assoc])
  have e5 : PureExec w T S memOK p 7 c ⟨base + 7, d3, c.time + 7, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e4 s6 s3 (base + 7) (hTramp 5 (by decide)) (by omega) hTchS hTchM)
      (by simp [hd3s6, hd3s3, Nat.add_assoc])
  have e7 : PureExec w T S memOK p 8 c ⟨base + 8, d7, c.time + 8, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e5 s6 1 (hTramp 7 (by decide)) (hFit 1 (by decide)) (by omega) hTchS hTchM)
      (by simp [d7, Nat.add_assoc])
  have e8 : PureExec w T S memOK p 9 c ⟨base + 9, d8, c.time + 9, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e7 s1 2 (hTramp 8 (by decide)) (hFit 2 (by decide)) (by omega) hTchS hTchM)
      (by simp [d8, Nat.add_assoc])
  have e9 : PureExec w T S memOK p 10 c ⟨base + 10, d9, c.time + 10, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBin e8 .and s2 s0 s1 (hTramp 9 (by decide))
      (by dsimp only [RAMBinOp.eval]; rw [hd8s0, hd8s1]; exact hFitB1) (by omega) hTchS hTchM)
      (by dsimp only [RAMBinOp.eval]; rw [hd8s0, hd8s1])
  have hP10 : PureExec w T S memOK p 11 c
      ⟨if (word0 &&& 2) = 2 then base + 68 else base + 11, d9, c.time + 11, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e9 s2 s1 (base + 68) (hTramp 10 (by decide)) (by omega) hTchS hTchM)
      (by simp [hd9s2, hd9s1, Nat.add_assoc])
  rcases hBit1 with hB1_0 | hB1_2
  · have hCFalse : isCorr = false := by simp [isCorr, hB1_0]
    have hP10' : PureExec w T S memOK p 11 c ⟨base + 11, d9, c.time + 11, c.queries, tch1⟩ :=
      pureExec_congr_end hP10 (by simp [word0, ptrV, hB1_0])
    have e11 : PureExec w T S memOK p 12 c
        ⟨if c.data.regs s7 = 0 then base + 13 else base + 12, d9, c.time + 12, c.queries, tch1⟩ :=
      pureExec_congr_end (pureExec_thenBranchEq hP10' s7 s3 (base + 13) (hTramp 11 (by decide)) (by omega) hTchS hTchM)
        (by simp [hd9s7, hd9s3, Nat.add_assoc])
    by_cases hs7 : c.data.regs s7 = 0
    · have hSkFalse : skip = false := by simp [skip, hCFalse, hs7]
      have hSt12 : steps = 12 := by simp [steps, hCFalse, hSkFalse]
      refine ⟨⟨if c.data.regs s7 = 0 then base + 13 else base + 12, d9, c.time + 12, c.queries, tch1⟩,
        by rw [hSt12]; exact e11, by simp [hSkFalse, hs7], by simp [hSt12], rfl, rfl,
        hProj9, by rw [hd9s2, hB1_0, hCFalse]; rfl, hd9s3, by simp [hCFalse], hd9s6, hd9s7, hDF9⟩
    · have hSkTrue : skip = true := by simp [skip, hCFalse, hs7]
      have hSt13 : steps = 13 := by simp [steps, hCFalse, hSkTrue]
      have e11' : PureExec w T S memOK p 12 c ⟨base + 12, d9, c.time + 12, c.queries, tch1⟩ :=
        pureExec_congr_end e11 (by simp [hs7])
      have e12 : PureExec w T S memOK p 13 c ⟨base + 24, d9, c.time + 13, c.queries, tch1⟩ :=
        pureExec_congr_end (pureExec_thenJump e11' (base + 24) (hTramp 12 (by decide)) (by omega) hTchS hTchM)
          (by simp [Nat.add_assoc])
      refine ⟨⟨base + 24, d9, c.time + 13, c.queries, tch1⟩,
        by rw [hSt13]; exact e12, by simp [hSkTrue], by simp [hSt13], rfl, rfl,
        hProj9, by rw [hd9s2, hB1_0, hCFalse]; rfl, hd9s3, by simp [hCFalse], hd9s6, hd9s7, hDF9⟩
  · have hCTrue : isCorr = true := by simp [isCorr, hB1_2]
    have hSkFalse : skip = false := by simp [skip, hCTrue]
    have hSt13 : steps = 13 := by simp [steps, hCTrue]
    have hP10' : PureExec w T S memOK p 11 c ⟨base + 68, d9, c.time + 11, c.queries, tch1⟩ :=
      pureExec_congr_end hP10 (by simp [word0, ptrV, hB1_2])
    let d68 := d9.set s5 (c.data.regs (emb8 outR))
    have e68 : PureExec w T S memOK p 12 c ⟨base + 69, d68, c.time + 12, c.queries, tch1⟩ :=
      pureExec_congr_end (pureExec_thenCopy hP10' s5 (emb8 outR) (hTramp 68 (by decide)) (by omega) hTchS hTchM)
        (by simp [d68, hd9out, Nat.add_assoc])
    have e69 : PureExec w T S memOK p 13 c ⟨base + 13, d68, c.time + 13, c.queries, tch1⟩ :=
      pureExec_congr_end (pureExec_thenJump e68 (base + 13) (hTramp 69 (by decide)) (by omega) hTchS hTchM)
        (by simp [Nat.add_assoc])
    refine ⟨⟨base + 13, d68, c.time + 13, c.queries, tch1⟩,
      by rw [hSt13]; exact e69, by simp [hSkFalse], by simp [hSt13], rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [proj8Data_set_hi _ s5 (by simp [s5]), hProj9]
    · rw [show d68.regs s2 = d9.regs s2 by simp [d68, RAMData.set, s2, s5, Function.update, Fin.ext_iff],
        hd9s2, hCTrue]; exact hB1_2
    · rw [show d68.regs s3 = d9.regs s3 by simp [d68, RAMData.set, s3, s5, Function.update, Fin.ext_iff],
        hd9s3]
    · intro _; simp [d68, RAMData.set]
    · rw [show d68.regs s6 = d9.regs s6 by simp [d68, RAMData.set, s5, s6, Function.update, Fin.ext_iff],
        hd9s6]
    · rw [show d68.regs s7 = d9.regs s7 by simp [d68, RAMData.set, s5, s7, Function.update, Fin.ext_iff],
        hd9s7]
    · exact ramDataFits_set hDF9 s5 (hDF.1 (emb8 outR))

/-- Post-`.query` return (`base + 14 .. retPC`) when `s2 = 0` (`MPrimGA` or non-corr `SessGA`):
takes exactly `3` steps and preserves `proj8Data`, `s6`, `s7`, `touched`, `RAMDataFits w`. -/
private theorem fsGuard_trampReturn_fast {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)}
    (hpc : c.pc = (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k) + 14)
    (hs2 : c.data.regs s2 = 0) (hDF : RAMDataFits w c.data)
    (hS : c.touched.card ≤ S) (hM : memOK c.touched) (hTime : c.time + 3 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    ∃ c' : RAMCfg (r + 8),
      PureExec w T S memOK p 3 c c' ∧
      c'.pc = 13 + k + 1 ∧ c'.time = c.time + 3 ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ proj8Data c'.data = proj8Data c.data ∧
      c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7 ∧
      RAMDataFits w c'.data := by
  intro p
  let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hFit2 : Fits w 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  let d14 := c.data.set s1 2
  have hd14s1 : d14.regs s1 = 2 := by simp [d14, RAMData.set]
  have hd14s2 : d14.regs s2 = 0 := by
    rw [← hs2]; simp [d14, RAMData.set, s1, s2, Function.update, Fin.ext_iff]
  have e14 : PureExec w T S memOK p 1 c ⟨base + 15, d14, c.time + 1, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_const_fg (w := w) (T := T) (p := p) (c := c) (d := s1) (v := 2)
      (by rw [hpc]; exact hTramp 14 (by decide)) hFit2 (by omega) hS hM)
      (by simp [d14, hpc, base, Nat.add_assoc])
  have e15 : PureExec w T S memOK p 2 c ⟨base + 16, d14, c.time + 2, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e14 s2 s1 (base + 17) (hTramp 15 (by decide)) (by omega) hS hM)
      (by simp [hd14s2, hd14s1, Nat.add_assoc])
  have e16 : PureExec w T S memOK p 3 c ⟨13 + k + 1, d14, c.time + 3, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_thenJump e15 (13 + k + 1) (hTramp 16 (by decide)) (by omega) hS hM)
      (by simp [Nat.add_assoc])
  refine ⟨_, e16, rfl, rfl, rfl, rfl,
    proj8Data_set_hi c.data s1 (by simp [s1]) 2,
    by simp [d14, RAMData.set, s1, s6, Function.update, Fin.ext_iff],
    by simp [d14, RAMData.set, s1, s7, Function.update, Fin.ext_iff],
    ramDataFits_set hDF s1 hFit2⟩

/-- Post-`.query` return (`base + 14 .. retPC`) when `s2 = 2` (`SessGA.corr`):
reads bit 3 of `mem[s5]` (where `s5` holds the pre-query `outR` address), sets `s7 := 1` iff
bit 3 is `8` (`ans.isSome = true`), and returns to `13 + k + 1` in `≤ 9` steps! -/
private theorem fsGuard_trampReturn_corr {r w T S : ℕ} {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw64 : 64 ≤ w) {k : ℕ} {ptr len outR outLen : Fin r}
    (hQ : p₀[k]? = some (.query ptr len outR outLen))
    {c : RAMCfg (r + 8)}
    (hpc : c.pc = (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k) + 14)
    (hs2 : c.data.regs s2 = 2) (hDF : RAMDataFits w c.data)
    (hTchS : (insert (c.data.regs s5) c.touched).card ≤ S)
    (hTchM : memOK (insert (c.data.regs s5) c.touched))
    (hTime : c.time + 9 ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let isSomeB : Bool := decide ((c.data.mem (c.data.regs s5) &&& 8) = 8)
    let steps : ℕ := if isSomeB then 8 else 7
    ∃ c' : RAMCfg (r + 8),
      PureExec w T S memOK p steps c c' ∧
      c'.pc = 13 + k + 1 ∧ c'.time = c.time + steps ∧ c'.queries = c.queries ∧
      c'.touched = insert (c.data.regs s5) c.touched ∧
      proj8Data c'.data = proj8Data c.data ∧
      c'.data.regs s6 = c.data.regs s6 ∧
      c'.data.regs s7 = (if isSomeB then 1 else c.data.regs s7) ∧
      RAMDataFits w c'.data := by
  intro p isSomeB steps
  let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take k)
  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + k + 1) ptr len outR outLen)[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ hj
  have hS0 : c.touched.card ≤ S := (Finset.card_le_card (Finset.subset_insert _ _)).trans hTchS
  have hM0 : memOK c.touched := hMemSub _ _ (Finset.subset_insert _ _) hTchM
  have hFit : ∀ v < 16, Fits w v := fun v hv =>
    lt_of_lt_of_le (by omega : v < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  let outAddr := c.data.regs s5
  let wordOut := c.data.mem outAddr
  let tch1 := insert outAddr c.touched
  let d14 := c.data.set s1 2
  let d17 := d14.set s0 wordOut
  let d18 := d17.set s1 8
  let d19 := d18.set s2 (wordOut &&& 8)
  have hFitA8 : Fits w (wordOut &&& 8) := lt_of_le_of_lt Nat.and_le_right (hFit 8 (by decide))
  have hDF19 : RAMDataFits w d19 :=
    ramDataFits_set (ramDataFits_set (ramDataFits_set (ramDataFits_set hDF s1 (hFit 2 (by decide)))
      s0 (hDF.2 _)) s1 (hFit 8 (by decide))) s2 hFitA8
  have hProj19 : proj8Data d19 = proj8Data c.data := by
    simp only [d19, d18, d17, d14, proj8Data_set_hi _ s2 (by simp [s2]),
      proj8Data_set_hi _ s1 (by simp [s1]), proj8Data_set_hi _ s0 (by simp [s0])]
  have hd14s1 : d14.regs s1 = 2 := by simp [d14, RAMData.set]
  have hd14s2 : d14.regs s2 = 2 := by
    rw [← hs2]; simp [d14, RAMData.set, s1, s2, Function.update, Fin.ext_iff]
  have hd14s5 : d14.regs s5 = outAddr := by simp [d14, RAMData.set, s1, s5, Function.update, Fin.ext_iff, outAddr]
  have hd18s0 : d18.regs s0 = wordOut := by simp [d18, d17, RAMData.set, s0, s1, Function.update, Fin.ext_iff]
  have hd18s1 : d18.regs s1 = 8 := by simp [d18, RAMData.set]
  have hd19s1 : d19.regs s1 = 8 := by simp [d19, d18, RAMData.set, s1, s2, Function.update, Fin.ext_iff]
  have hd19s2 : d19.regs s2 = (wordOut &&& 8) := by simp [d19, RAMData.set]
  have hd19s6 : d19.regs s6 = c.data.regs s6 := by
    simp [d19, d18, d17, d14, RAMData.set, s0, s1, s2, s6, Function.update, Fin.ext_iff]
  have hd19s7 : d19.regs s7 = c.data.regs s7 := by
    simp [d19, d18, d17, d14, RAMData.set, s0, s1, s2, s7, Function.update, Fin.ext_iff]
  have e14 : PureExec w T S memOK p 1 c ⟨base + 15, d14, c.time + 1, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_const_fg (w := w) (T := T) (p := p) (c := c) (d := s1) (v := 2)
      (by rw [hpc]; exact hTramp 14 (by decide)) (hFit 2 (by decide)) (by omega) hS0 hM0)
      (by simp [d14, hpc, base, Nat.add_assoc])
  have e15 : PureExec w T S memOK p 2 c ⟨base + 17, d14, c.time + 2, c.queries, c.touched⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e14 s2 s1 (base + 17) (hTramp 15 (by decide)) (by omega) hS0 hM0)
      (by simp [hd14s2, hd14s1, Nat.add_assoc])
  have e17 : PureExec w T S memOK p 3 c ⟨base + 18, d17, c.time + 3, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenLoad e15 s0 s5 (hTramp 17 (by decide)) (by omega) hS0 hM0)
      (by rw [hd14s5]; rfl)
  have e18 : PureExec w T S memOK p 4 c ⟨base + 19, d18, c.time + 4, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenConst e17 s1 8 (hTramp 18 (by decide)) (hFit 8 (by decide)) (by omega) hTchS hTchM)
      (by simp [d18, Nat.add_assoc])
  have e19 : PureExec w T S memOK p 5 c ⟨base + 20, d19, c.time + 5, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBin e18 .and s2 s0 s1 (hTramp 19 (by decide))
      (by dsimp only [RAMBinOp.eval]; rw [hd18s0, hd18s1]; exact hFitA8) (by omega) hTchS hTchM)
      (by dsimp only [RAMBinOp.eval]; rw [hd18s0, hd18s1])
  have hP20 : PureExec w T S memOK p 6 c
      ⟨if (wordOut &&& 8) = 8 then base + 22 else base + 21, d19, c.time + 6, c.queries, tch1⟩ :=
    pureExec_congr_end (pureExec_thenBranchEq e19 s2 s1 (base + 22) (hTramp 20 (by decide)) (by omega) hTchS hTchM)
      (by simp [hd19s2, hd19s1, Nat.add_assoc])
  by_cases hB8 : (wordOut &&& 8) = 8
  · have hT : isSomeB = true := by simp [isSomeB, wordOut, outAddr, hB8]
    have hSt : steps = 8 := by simp [steps, hT]
    have hP20' : PureExec w T S memOK p 6 c ⟨base + 22, d19, c.time + 6, c.queries, tch1⟩ :=
      pureExec_congr_end hP20 (by simp [hB8])
    let d22 := d19.set s7 1
    have e22 : PureExec w T S memOK p 7 c ⟨base + 23, d22, c.time + 7, c.queries, tch1⟩ :=
      pureExec_congr_end (pureExec_thenConst hP20' s7 1 (hTramp 22 (by decide)) (hFit 1 (by decide)) (by omega) hTchS hTchM)
        (by simp [d22, Nat.add_assoc])
    have e23 : PureExec w T S memOK p 8 c ⟨13 + k + 1, d22, c.time + 8, c.queries, tch1⟩ :=
      pureExec_congr_end (pureExec_thenJump e22 (13 + k + 1) (hTramp 23 (by decide)) (by omega) hTchS hTchM)
        (by simp [Nat.add_assoc])
    refine ⟨⟨13 + k + 1, d22, c.time + 8, c.queries, tch1⟩,
      by rw [hSt]; exact e23, rfl, by simp [hSt], rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [proj8Data_set_hi _ s7 (by simp [s7]), hProj19]
    · rw [show d22.regs s6 = d19.regs s6 by simp [d22, RAMData.set, s6, s7, Function.update, Fin.ext_iff], hd19s6]
    · simp [d22, RAMData.set, hT]
    · exact ramDataFits_set hDF19 s7 (hFit 1 (by decide))
  · have hF : isSomeB = false := by simp [isSomeB, wordOut, outAddr, hB8]
    have hSt : steps = 7 := by simp [steps, hF]
    have hP20' : PureExec w T S memOK p 6 c ⟨base + 21, d19, c.time + 6, c.queries, tch1⟩ :=
      pureExec_congr_end hP20 (by simp [hB8])
    have e21 : PureExec w T S memOK p 7 c ⟨13 + k + 1, d19, c.time + 7, c.queries, tch1⟩ :=
      pureExec_congr_end (pureExec_thenJump hP20' (13 + k + 1) (hTramp 21 (by decide)) (by omega) hTchS hTchM)
        (by simp [Nat.add_assoc])
    exact ⟨⟨13 + k + 1, d19, c.time + 7, c.queries, tch1⟩,
      by rw [hSt]; exact e21, rfl, by simp [hSt], rfl, rfl, hProj19, hd19s6, by simp [hF, hd19s7], hDF19⟩

end TrampolineExec

/-! ## §4. `ramRunHaltsFlat` + `ramCanonQueriesWhere` Transfer Across `wrapSessFsGuardProg` -/

section HaltsFlatTransfer

/-- Helper: non-`.query` instruction lookup in `wrapSessFsGuardProg`. -/
private theorem ramStepWithin_nonQuery_match
    {r w : ℕ} {p₀ postRev : RAMProgram r}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hpc : c.pc = c₀.pc + 13)
    (hLt : c₀.pc < p₀.length) (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e)) :
    (wrapSessFsGuardProg w p₀ postRev)[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 13) := by
  rw [hpc, wrapSessFsGuardProg_getElem?_body p₀ postRev hLt]
  cases h : p₀[c₀.pc]? with
  | none => rfl
  | some ins =>
      cases ins with
      | query a b d e => exact absurd h (hNoQ a b d e)
      | _ => rfl

/-- Unified 3-way classification of any non-`.query` step of `p₀` lifted through `shiftLiftInstr8 13`
inside `wrapSessFsGuardProg w p₀ postRev`. Reused by `wrapSessFsGuard_haltsFlat_and_canon`,
`wrapSessFsGuard_honest_support`, `wrapSessFsGuard_honest_exact`, and `wrapSessFsGuard_smFsGuardedShort`! -/
private theorem nonQueryStep_classify {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₀ T : ℕ} {p₀ postRev : RAMProgram r} {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hpc : c.pc = c₀.pc + 13) (hdata : proj8Data c.data = c₀.data)
    (hDF : RAMDataFits w c.data)
    (hTchSub : c.touched ⊆ c₀.touched)
    (hLt : c₀.pc < p₀.length)
    (hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e))
    (hNoFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀))
    (hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T) :
    let p := wrapSessFsGuardProg w p₀ postRev
    let Rel (c' : RAMCfg (r + 8)) (c₀' : RAMCfg r) : Prop :=
      c'.pc = c₀'.pc + 13 ∧ proj8Data c'.data = c₀'.data ∧ RAMDataFits w c'.data ∧
      c'.queries = c.queries ∧ c₀'.queries = c₀.queries ∧
      c'.time = c.time + (c₀'.time - c₀.time) ∧ c₀.time < c₀'.time ∧
      c'.touched ⊆ c₀'.touched ∧ (c.touched = c₀.touched → c'.touched = c₀'.touched) ∧
      c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7
    (∃ c' c₀',
      ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') ∧
      ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') ∧
      Rel c' c₀') ∨
    (∃ out c' c₀',
      ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.halt out c') ∧
      ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.halt out c₀') ∧
      proj8Data c'.data = c₀'.data ∧ RAMDataFits w c'.data ∧
      c'.queries = c.queries ∧ c₀'.queries = c₀.queries ∧
      c'.time = c.time + (c₀'.time - c₀.time) ∧ c₀.time < c₀'.time ∧
      c'.touched ⊆ c₀'.touched ∧ (c.touched = c₀.touched → c'.touched = c₀'.touched) ∧
      c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7) ∨
    (∃ (m : ℕ) (f : Fin (m + 1) → RAMCfg (r + 8)) (f₀ : Fin (m + 1) → RAMCfg r),
      ramStepWithin (spec := W) w RAMMacros.none T p c =
        ((OracleSpec.query (spec := unifSpec + W) (.inl m) : OracleComp (unifSpec + W) (Fin (m + 1))) >>=
          fun v => pure (.next (f v))) ∧
      ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + W) (.inl m) : OracleComp (unifSpec + W) (Fin (m + 1))) >>=
          fun v => pure (.next (f₀ v))) ∧
      ∀ v, Rel (f v) (f₀ v)) := by
  intro p Rel
  have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
  have hpc1 : p[c.pc]? = some (shiftLiftInstr8 13 p₀[c₀.pc]) := by
    rw [ramStepWithin_nonQuery_match hpc hLt hNoQ, hpc0]; rfl
  have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
  have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
  have hPre0 : c₀.time + ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs ≤ T₀ := by
    by_contra hOver; apply hNoFault0; simp [ramStepWithin, hpc0, hOver, supportAnsAt]
  have hPre1 : c.time + ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs ≤ T := hTimeStep _ hpc0
  have hS6Ne : ∀ d : Fin r, s6 ≠ emb8 d := fun d => (emb8_ne_hi d 6 (by decide)).symm
  have hS7Ne : ∀ d : Fin r, s7 ≠ emb8 d := fun d => (emb8_ne_hi d 7 (by decide)).symm
  cases hIns : p₀[c₀.pc] with
  | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
  | «macro» id ptr len out outLen =>
      exfalso; apply hNoFault0
      rw [hIns] at hpc0 hPre0
      unfold ramStepWithin ramStep RAMMacros.none
      by_cases hf : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
      · simp [hpc0, hf, supportAnsAt]
      · simp [hpc0, hf, supportAnsAt]
  | const d v =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have hf : Fits w v := by
        by_contra hnf; apply hNoFault0; simp [ramStepWithin, hpc0, hPre0, ramStep, hnf, supportAnsAt]
      refine Or.inl ⟨⟨c.pc + 1, c.data.set (emb8 d) v, c.time + 1, c.queries, c.touched⟩,
        ⟨c₀.pc + 1, c₀.data.set d v, c₀.time + 1, c₀.queries, c₀.touched⟩, ?_, ?_, ?_⟩
      · simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hf,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, hf,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · dsimp only [Rel]; refine ⟨by omega, by rw [proj8Data_set_emb8, hdata], ramDataFits_set hDF _ hf, rfl, rfl,
          by omega, by omega, hTchSub, id, by simp [RAMData.set, Function.update_of_ne (hS6Ne d)],
          by simp [RAMData.set, Function.update_of_ne (hS7Ne d)]⟩
  | copy d s =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      refine Or.inl ⟨⟨c.pc + 1, c.data.set (emb8 d) (c.data.regs (emb8 s)), c.time + 1, c.queries, c.touched⟩,
        ⟨c₀.pc + 1, c₀.data.set d (c₀.data.regs s), c₀.time + 1, c₀.queries, c₀.touched⟩, ?_, ?_, ?_⟩
      · simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · dsimp only [Rel]; refine ⟨by omega, by rw [proj8Data_set_emb8, hdata, hRegEq], ramDataFits_set hDF _ (hDF.1 _),
          rfl, rfl, by omega, by omega, hTchSub, id,
          by simp [RAMData.set, Function.update_of_ne (hS6Ne d)],
          by simp [RAMData.set, Function.update_of_ne (hS7Ne d)]⟩
  | bin op d a b =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have hf : Fits w (op.eval (c₀.data.regs a) (c₀.data.regs b)) := by
        by_contra hnf; apply hNoFault0; simp [ramStepWithin, hpc0, hPre0, ramStep, hnf, supportAnsAt]
      refine Or.inl ⟨⟨c.pc + 1, c.data.set (emb8 d) (op.eval (c.data.regs (emb8 a)) (c.data.regs (emb8 b))),
          c.time + 1, c.queries, c.touched⟩,
        ⟨c₀.pc + 1, c₀.data.set d (op.eval (c₀.data.regs a) (c₀.data.regs b)),
          c₀.time + 1, c₀.queries, c₀.touched⟩, ?_, ?_, ?_⟩
      · simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hRegEq, hf,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, hf,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · dsimp only [Rel]; refine ⟨by omega, by rw [proj8Data_set_emb8, hdata, hRegEq, hRegEq],
          ramDataFits_set hDF _ (by rw [hRegEq, hRegEq]; exact hf), rfl, rfl, by omega, by omega,
          hTchSub, id, by simp [RAMData.set, Function.update_of_ne (hS6Ne d)],
          by simp [RAMData.set, Function.update_of_ne (hS7Ne d)]⟩
  | load d a =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      refine Or.inl ⟨⟨c.pc + 1, c.data.set (emb8 d) (c.data.mem (c.data.regs (emb8 a))),
          c.time + 1, c.queries, insert (c.data.regs (emb8 a)) c.touched⟩,
        ⟨c₀.pc + 1, c₀.data.set d (c₀.data.mem (c₀.data.regs a)),
          c₀.time + 1, c₀.queries, insert (c₀.data.regs a) c₀.touched⟩, ?_, ?_, ?_⟩
      · simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · dsimp only [Rel]; refine ⟨by omega, by rw [proj8Data_set_emb8, hdata, hMemEq, hRegEq],
          ramDataFits_set hDF _ (hDF.2 _), rfl, rfl, by omega, by omega,
          by rw [hRegEq]; exact Finset.insert_subset_insert _ hTchSub,
          fun hEq => by rw [hRegEq, hEq],
          by simp [RAMData.set, Function.update_of_ne (hS6Ne d)],
          by simp [RAMData.set, Function.update_of_ne (hS7Ne d)]⟩
  | store a s =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      refine Or.inl ⟨⟨c.pc + 1, ⟨c.data.regs, Function.update c.data.mem (c.data.regs (emb8 a)) (c.data.regs (emb8 s))⟩,
          c.time + 1, c.queries, insert (c.data.regs (emb8 a)) c.touched⟩,
        ⟨c₀.pc + 1, ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩,
          c₀.time + 1, c₀.queries, insert (c₀.data.regs a) c₀.touched⟩, ?_, ?_, ?_⟩
      · simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · dsimp only [Rel]; refine ⟨by omega, ?_, ⟨hDF.1, fun x => by
            by_cases hx : x = c.data.regs (emb8 a)
            · subst hx; simp [Function.update, hDF.1]
            · simp [Function.update, hx, hDF.2]⟩,
          rfl, rfl, by omega, by omega,
          by rw [hRegEq]; exact Finset.insert_subset_insert _ hTchSub,
          fun hEq => by rw [hRegEq, hEq], rfl, rfl⟩
        dsimp only [proj8Data]; rw [← hdata]; rfl
  | jump t =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      refine Or.inl ⟨⟨t + 13, c.data, c.time + 1, c.queries, c.touched⟩,
        ⟨t, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩, ?_, ?_, ?_⟩
      · simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · dsimp only [Rel]; exact ⟨rfl, hdata, hDF, rfl, rfl, by omega, by omega, hTchSub, id, rfl, rfl⟩
  | branch cnd t =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      let holds : Bool := match cnd with
        | .eq i j => decide (c₀.data.regs i = c₀.data.regs j)
        | .lt i j => decide (c₀.data.regs i < c₀.data.regs j)
      refine Or.inl ⟨⟨if holds then t + 13 else c.pc + 1, c.data, c.time + 1, c.queries, c.touched⟩,
        ⟨if holds then t else c₀.pc + 1, c₀.data, c₀.time + 1, c₀.queries, c₀.touched⟩, ?_, ?_, ?_⟩
      · cases cnd <;> simp [ramStepWithin, hpc1, shiftLiftInstr8, RamGadgets.liftCond8,
          ramInstrPreCost, ramStep, holds, hRegEq,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · cases cnd <;> simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, holds,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · dsimp only [Rel]; refine ⟨by split_ifs <;> omega, hdata, hDF, rfl, rfl, by omega, by omega, hTchSub, id, rfl, rfl⟩
  | halt ptr len =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have hf : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hnf; apply hNoFault0; simp [ramStepWithin, hpc0, hPre0, ramStep, hnf, supportAnsAt]
      let nw := wordsFor w (c₀.data.regs len)
      let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      refine Or.inr (Or.inl ⟨out,
        ⟨c.pc, c.data, c.time + 1 + nw, c.queries,
          c.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + nw)⟩,
        ⟨c₀.pc, c₀.data, c₀.time + 1 + nw, c₀.queries,
          c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + nw)⟩, ?_, ?_, ?_⟩)
      · have hPre1' : c.time + 1 + nw ≤ T := by simpa [ramInstrPreCost, nw, Nat.add_assoc] using hPre1
        simp [ramStepWithin, hpc1, shiftLiftInstr8, ramInstrPreCost, ramStep, hRegEq, hMemEq,
          hf, nw, out, show c.time + (1 + nw) ≤ T by omega, hPre1']
      · have hPre0' : c₀.time + 1 + nw ≤ T₀ := by simpa [ramInstrPreCost, nw, Nat.add_assoc] using hPre0
        simp [ramStepWithin, hpc0, ramInstrPreCost, ramStep, hf, nw, out,
          show c₀.time + (1 + nw) ≤ T₀ by omega, hPre0']
      · dsimp only
        exact ⟨hdata, hDF, rfl, rfl, by omega, by omega,
          Finset.union_subset_union_left hTchSub, fun hEq => by rw [hEq], rfl, rfl⟩
  | rand d s =>
      rw [hIns] at hpc0 hpc1 hPre0 hPre1
      have hFitV : ∀ v : Fin (c₀.data.regs s + 1), Fits w v.val := by
        intro v; by_contra hnf; apply hNoFault0
        unfold ramStepWithin ramStep
        simp only [hpc0, hPre0, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], by simp [hnf]⟩
      refine Or.inr (Or.inr ⟨c₀.data.regs s,
        fun v => ⟨c.pc + 1, c.data.set (emb8 d) v.val, c.time + 1, c.queries, c.touched⟩,
        fun v => ⟨c₀.pc + 1, c₀.data.set d v.val, c₀.time + 1, c₀.queries, c₀.touched⟩, ?_, ?_, ?_⟩)
      · unfold ramStepWithin ramStep
        simp only [hpc1, shiftLiftInstr8, ramInstrPreCost,
          show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1, ↓reduceIte, bind_assoc]
        have hsEq : c.data.regs (emb8 s) = c₀.data.regs s := hRegEq s
        revert hsEq
        generalize c.data.regs (emb8 s) = m
        rintro rfl
        refine bind_congr fun v => ?_
        simp [hFitV v, show c.time + 1 ≤ T by simpa [ramInstrPreCost] using hPre1]
      · unfold ramStepWithin ramStep
        simp only [hpc0, ramInstrPreCost,
          show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0, ↓reduceIte, bind_assoc]
        refine bind_congr fun v => ?_
        simp [hFitV v, show c₀.time + 1 ≤ T₀ by simpa [ramInstrPreCost] using hPre0]
      · intro v; dsimp only [Rel]
        exact ⟨by omega, by rw [proj8Data_set_emb8, hdata], ramDataFits_set hDF _ (hFitV v),
          rfl, rfl, by omega, by omega, hTchSub, id,
          by simp [RAMData.set, Function.update_of_ne (hS6Ne d)],
          by simp [RAMData.set, Function.update_of_ne (hS7Ne d)]⟩

set_option maxHeartbeats 1200000 in
/-- **Main Safety & Canon-Query Lift for `wrapSessFsGuardProg`:**
lifts `ramRunHaltsFlat` + `ramCanonQueriesWhere (flatPrefixQBufOK2 Pt ℓ nIO)` from `p₀` to
`p := wrapSessFsGuardProg w p₀ postRev` with fuel `T - c.time` (`10 * T₀ + nIO + 100 ≤ T`),
tight actual-time bound `tU ≤ tU₀ + 9 * qP' + nIO + 83`, `qG' ≤ 1`, `RAMDataFits w`, and `s7 ≤ 1`. -/
theorem wrapSessFsGuard_haltsFlat_and_canon {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let p := wrapSessFsGuardProg w p₀ postRev
    let post' : List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun out snap' tU qP' qG' wP' =>
        qG' ≤ 1 ∧
        ((out = [] ∧ ∃ out_e snap₀_e tU₀ qP_e qG_e wP_e,
            qP' ≤ qP_e ∧ wP' ≤ wP_e ∧ tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
            post out_e snap₀_e tU₀ qP_e qG_e wP_e) ∨
         (∃ snap₀' tU₀ qG₀,
            proj8Data snap'.data = snap₀'.data ∧
            snap'.touched ⊆ snap₀'.touched ∧
            tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
            post out snap₀' tU₀ qP' qG₀ wP' ∧
            RAMDataFits w snap'.data ∧ snap'.data.regs s7 ≤ 1))
    ∀ (fuel qP qG qG₀ wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      c.pc = c₀.pc + 13 →
      proj8Data c.data = c₀.data →
      RAMDataFits w c.data →
      c.queries ≤ c₀.queries →
      c.touched ⊆ c₀.touched →
      c.data.regs s6 ≤ 1 →
      c.data.regs s7 ≤ 1 →
      qG ≤ c.data.regs s6 →
      qP ≤ c₀.time →
      c.time ≤ c₀.time + 13 + 9 * qP + (if c.data.regs s6 = 0 then 0 else nIO + 60) →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀ →
      ramRunHaltsFlat W w p T Q S ansW memOK post' (T - c.time) qP qG wP c ∧
      ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c.time) c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _ => False.elim hH
  | fuel + 1, qP, qG, qG₀, wP, c, c₀, hpc, hdata, hDF, hqLe, hTchSub, hs6Le, hs7Le, hqGInv, hqPT, hPot, hH, hCan => by
      let W := MPrimGA ℓ Pt + SessGA ℓ
      let ansW := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      let p := wrapSessFsGuardProg w p₀ postRev
      let post' : List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop :=
        fun out snap' tU qP' qG' wP' =>
          qG' ≤ 1 ∧
          ((out = [] ∧ ∃ out_e snap₀_e tU₀ qP_e qG_e wP_e,
              qP' ≤ qP_e ∧ wP' ≤ wP_e ∧ tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
              post out_e snap₀_e tU₀ qP_e qG_e wP_e) ∨
           (∃ snap₀' tU₀ qG₀,
              proj8Data snap'.data = snap₀'.data ∧
              snap'.touched ⊆ snap₀'.touched ∧
              tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
              post out snap₀' tU₀ qP' qG₀ wP' ∧
              RAMDataFits w snap'.data ∧ snap'.data.regs s7 ≤ 1))
      have hw0 : 0 < w := by omega
      have hw64 : 64 ≤ w := hwLo
      obtain ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ := hH
      obtain ⟨hCurC0, hNextC0⟩ := hCan
      have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH0 .fault hf
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe; apply hNotFault0
        simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt]
      have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hSc : c.touched.card ≤ S := (Finset.card_le_card hTchSub).trans hs0
      have hMc : memOK c.touched := hMemSub _ _ hTchSub hm0
      have hTimeC : c.time + 27 ≤ T := by split_ifs at hPot <;> omega
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · rcases hIsQ with ⟨ptr, len, outR, outLen, hQ0⟩
        have hPreCost0 : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
          by_contra hOver; apply hNotFault0
          simp [ramStepWithin, hQ0, ramInstrPreCost,
            show ¬ c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, supportAnsAt]
        have hFA0 : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
          by_contra hnf; apply hNotFault0
          simp [ramStepWithin, hQ0, ramInstrPreCost,
            show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, ramStep, hnf, supportAnsAt]
        rw [hQ0] at hCurC0
        have hBufOK := hCurC0 hPreCost0
        let ptrV := c₀.data.regs ptr
        let L := c₀.data.regs len
        let outV := c₀.data.regs outR
        let nw := wordsFor w L
        have hPreCost0' : c₀.time + 1 + nw ≤ T₀ := hPreCost0
        let bs := unpackWords w c₀.data.mem ptrV L
        have hBSLen : bs.length = L := unpackWords_length hw0 c₀.data.mem ptrV L
        have hLPos : 1 ≤ L := by
          rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, _, _, hEq⟩
          · have : bs.length = (false :: BitCodec.encode pq).length := congrArg List.length hEq
            simp [hBSLen] at this; omega
          · have : bs.length = (true :: BitCodec.encode sq).length := congrArg List.length hEq
            simp [hBSLen] at this; omega
        have hNwPos : 1 ≤ nw := by
          dsimp only [nw]; rw [wordsFor_eq_sub_div_succ hw0 hLPos]; exact Nat.succ_le_succ (Nat.zero_le _)
        have hPtrInIco : ptrV ∈ Finset.Ico ptrV (ptrV + nw) := by
          have hNwPos' : 1 ≤ nw := hNwPos
          exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
        have hDecQ : ∃ q0 : W.Domain, bs = BitCodec.encode q0 ∧
            BitCodec.decode (α := W.Domain) bs = some (q0, []) := by
          rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, _, _, hEq⟩
          · refine ⟨.inl pq, hEq, ?_⟩
            dsimp only [bs, ptrV, L]; rw [hEq]
            change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
              (fun (x, r) => (Sum.inl x, r)) = some (.inl pq, [])
            have hDE := hLawM pq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
          · refine ⟨.inr sq, hEq, ?_⟩
            dsimp only [bs, ptrV, L]; rw [hEq]
            change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map
              (fun (x, r) => (Sum.inr x, r)) = some (.inr sq, [])
            have hDE := hLawS sq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
        obtain ⟨q0, hBsEnc, hDec⟩ := hDecQ
        have hStep0Ans : ∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
            let bits := BitCodec.encode (⟨q0, a⟩ : Σ q' : W.Domain, W.Range q')
            let ws := packBits w bits
            let c₀' : RAMCfg r :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                time := c₀.time + 1 + nw + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
            Fits w bits.length ∧ Fits w (outV + ws.length) ∧ c₀'.time ≤ T₀ ∧
            c₀'.touched.card ≤ S ∧ memOK c₀'.touched ∧
            ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
              (if bs.head? == some false then qP + 1 else qP)
              (if !(bs.head? == some false) then qG₀ + 1 else qG₀)
              (if bs.head? == some false then wP + (nw + ws.length) else wP) c₀' ∧
            ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀' := by
          intro a ha bits ws c₀'
          have hStepEq := ramStepWithin_query_eq hQ0 hPreCost0 hFA0 hDec
          have hMemA : ∀ st,
              (if Fits w bits.length ∧ Fits w (outV + ws.length) then
                if c₀'.time ≤ T₀ then RAMStep.next c₀' else .fault
              else .fault) = st →
              st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
            intro st hst; subst hst
            rw [hStepEq]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            refine ⟨a, ?_, ?_⟩
            · exact mem_support_restrictAnsAt_query_iff.2 ha
            · dsimp only [bits, ws, nw, outV, ptrV, L, c₀'] at *
              split_ifs <;> simp
          have hF : (Fits w bits.length ∧ Fits w (outV + ws.length)) ∧ c₀'.time ≤ T₀ := by
            by_contra hBad; apply hNotFault0; apply hMemA .fault
            by_cases h1 : Fits w bits.length ∧ Fits w (outV + ws.length)
            · simp [h1, show ¬ c₀'.time ≤ T₀ by intro ht; exact hBad ⟨h1, ht⟩]
            · simp [h1]
          have hMemNext : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) :=
            hMemA (.next c₀') (by simp [hF.1, hF.2])
          have hNH := hNextH0 (.next c₀') hMemNext
          have hNC := hNextC0 (.next c₀') hMemNext
          dsimp only at hNH
          rw [hQ0] at hNH
          have hTSub : c₀'.time - c₀.time - 1 = nw + ws.length := by dsimp [c₀']; omega
          rw [hTSub] at hNH
          have hNH' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
              (if bs.head? == some false then qP + 1 else qP)
              (if !(bs.head? == some false) then qG₀ + 1 else qG₀)
              (if bs.head? == some false then wP + (nw + ws.length) else wP) c₀' := by
            simpa [bs, ptrV, L] using hNH
          have hTchC₀' : c₀'.touched.card ≤ S ∧ memOK c₀'.touched := by
            cases fuel with
            | zero => exact False.elim hNH'
            | succ _ => exact ⟨hNH'.2.2.1, hNH'.2.2.2.1⟩
          exact ⟨hF.1.1, hF.1.2, hF.2, hTchC₀'.1, hTchC₀'.2, hNH', hNC⟩
        have hPtrTchOK : (insert ptrV c.touched).card ≤ S ∧ memOK (insert ptrV c.touched) := by
          obtain ⟨a0, ha0⟩ := hNE q0
          have h0 := hStep0Ans a0 ha0
          have hSub : insert ptrV c.touched ⊆
              c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                Finset.Ico outV (outV + (packBits w (BitCodec.encode (⟨q0, a0⟩ : Σ q' : W.Domain, W.Range q'))).length) :=
            Finset.insert_subset
              (Finset.mem_union_left _ (Finset.mem_union_right _ hPtrInIco))
              (hTchSub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          exact ⟨(Finset.card_le_card hSub).trans h0.2.2.2.1, hMemSub _ _ hSub h0.2.2.2.2.1⟩
        let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take c₀.pc)
        have hQTramp : p[base + 13]? = some (.query (emb8 ptr) (emb8 len) (emb8 outR) (emb8 outLen)) := by
          have hT13 := wrapSessFsGuardProg_getElem?_tramp (w := w) p₀ postRev hQ0 (j := 13) (by decide)
          simpa [p, base, fsGuardTrampoline] using hT13
        have hExecQueryAtBase13 : ∀ (c₁ : RAMCfg (r + 8)) (kEntry : ℕ) (isMPrim isCorr : Bool),
            PureExec w T S memOK p kEntry c c₁ →
            c₁.pc = base + 13 →
            c₁.time = c.time + kEntry →
            proj8Data c₁.data = c₀.data →
            RAMDataFits w c₁.data →
            c₁.queries = c.queries →
            c₁.touched = insert ptrV c.touched →
            c₁.data.regs s2 = (if isCorr then 2 else 0) →
            (isCorr = true → c₁.data.regs s5 = outV) →
            c₁.data.regs s6 = (if isMPrim then c.data.regs s6 else 1) →
            c₁.data.regs s7 = c.data.regs s7 →
            (isMPrim = true ↔ bs.head? = some false) →
            (isMPrim = false → c.data.regs s6 = 0) →
            (isCorr = true → ∃ P, q0 = .inr (.inr P)) →
            c₁.time + 1 + nw ≤ T →
            (∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
              let ws := packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q' : W.Domain, W.Range q'))
              c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                (c₀.time + 1 + nw + ws.length) + 13 +
                  9 * (if isMPrim then qP + 1 else qP) +
                  (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60)) →
            ramRunHaltsFlat W w p T Q S ansW memOK post' (T - c.time) qP qG wP c ∧
            ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c.time) c := by
          intro c₁ kEntry isMPrim isCorr hEntry hpc1 ht1Eq hdata1 hDF1 hq1 hTch1 hs2_1 hs5_1 hs6_1 hs7_1
            hMP_iff hs6Zero hCorrQ hPre1 hPotStep
          have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata1]; rfl
          have hMem1 : c₁.data.mem = c₀.data.mem := by rw [← hdata1]; rfl
          have hTch1Sub : c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ⊆ c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) := by
            rw [hTch1]
            exact Finset.union_subset
              (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco) (hTchSub.trans Finset.subset_union_left))
              Finset.subset_union_right
          have hStep1Eq := ramStepWithin_query_eq (W := W) (T := T) (p := p) (c := c₁)
            (ptr := emb8 ptr) (len := emb8 len) (outR := emb8 outR) (outLen := emb8 outLen) (q0 := q0)
            (hpc1 ▸ hQTramp) (by simpa [hReg1] using hPre1) (by simpa [hReg1] using hFA0)
            (by simpa [hMem1, hReg1] using hDec)
          have hPreOK1 : ramQueryPreOK w p Q S memOK c₁ := by
            unfold ramQueryPreOK; rw [hpc1, hQTramp]
            unfold ramQueryPreOK at hPre0; rw [hQ0] at hPre0
            simp only [hReg1]
            exact ⟨by omega, (Finset.card_le_card hTch1Sub).trans hPre0.2.1, hMemSub _ _ hTch1Sub hPre0.2.2⟩
          have hFuel1Eq : T - c₁.time = (T - c₁.time - 1) + 1 := by omega
          have hStepCont : ∀ st ∈ supportAnsAt (spec := W) ansW
                (ramStepWithin (spec := W) w RAMMacros.none T p c₁),
              ∃ (c₁' : RAMCfg (r + 8)), st = .next c₁' ∧
                ramRunHaltsFlat W w p T Q S ansW memOK post' (T - c₁.time - 1)
                  (if isMPrim then qP + 1 else qP)
                  (if isMPrim then qG else qG + 1)
                  (if isMPrim then wP + (c₁'.time - c₁.time - 1) else wP) c₁' ∧
                ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c₁.time - 1) c₁' := by
            intro st hst
            rw [hStep1Eq] at hst
            simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
            obtain ⟨a, haMem, hStA⟩ := hst
            have ha : ShortAnsAt W ansW q0 a := mem_support_restrictAnsAt_query_iff.1 haMem
            obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a ha
            let bits := BitCodec.encode (⟨q0, a⟩ : Σ q' : W.Domain, W.Range q')
            let ws := packBits w bits
            let c₀' : RAMCfg r :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                time := c₀.time + 1 + nw + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
            let c₁' : RAMCfg (r + 8) :=
              { pc := c₁.pc + 1
                data := ⟨Function.update c₁.data.regs (emb8 outLen) bits.length, writeWords c₁.data.mem outV ws⟩
                time := c₁.time + 1 + nw + ws.length
                queries := c₁.queries + 1
                touched := c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
            have hPotA := hPotStep a ha
            have hc1'TimeRet : c₁'.time + (if isCorr then 9 else 3) ≤ T := by
              have ht0'' : c₀.time + 1 + nw + ws.length ≤ T₀ := ht0'
              have hPotA' : c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                  (c₀.time + 1 + nw + ws.length) + 13 +
                    9 * (if isMPrim then qP + 1 else qP) +
                    (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60) := hPotA
              dsimp only [c₁']
              split_ifs at hPotA' ⊢ <;> omega
            have hStEq : st = .next c₁' := by
              have hF1 : Fits w bits.length ∧ Fits w (c₁.data.regs (emb8 outR) + ws.length) := by
                rw [hReg1]; exact ⟨hFitBits, hFitOut⟩
              have hT1 : c₁.time + 1 + wordsFor w (c₁.data.regs (emb8 len)) + ws.length ≤ T := by
                rw [hReg1]; dsimp only [c₁', nw, L] at hc1'TimeRet; split_ifs at hc1'TimeRet <;> omega
              simp only [bits, ws, nw, outV, ptrV, L, c₁', hReg1] at hF1 hT1 hStA ⊢
              simp only [hF1, hT1, and_self, ↓reduceIte] at hStA
              simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using hStA
            have hdata1' : proj8Data c₁'.data = c₀'.data := by
              dsimp only [proj8Data, c₁', c₀']; congr 1
              · funext j
                by_cases hj : j = outLen
                · subst hj; simp [Function.update]
                · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h)
                  simp [Function.update, hj, hne, hReg1]
              · rw [hMem1]
            have hDF1' : RAMDataFits w c₁'.data := by
              refine ⟨fun i => ?_, (ramDataFits_writeWords hDF1.1 hDF1.2 outV (fun u hu => packBits_mem_lt _ hu)).2⟩
              by_cases hi : i = emb8 outLen
              · subst hi; simpa [c₁', Function.update, bits] using hFitBits
              · simp [c₁', Function.update, hi, hDF1.1]
            have hTch1'Sub : c₁'.touched ⊆ c₀'.touched := Finset.union_subset_union_left hTch1Sub
            have hTch1'S : c₁'.touched.card ≤ S := (Finset.card_le_card hTch1'Sub).trans hTch0'S
            have hTch1'M : memOK c₁'.touched := hMemSub _ _ hTch1'Sub hTch0'M
            have hNeO : ∀ (k : ℕ) (hk : k < 8), (⟨r + k, by omega⟩ : Fin (r + 8)) ≠ emb8 outLen :=
              fun k hk => (emb8_ne_hi outLen k hk).symm
            have hs2_1' : c₁'.data.regs s2 = c₁.data.regs s2 := by
              simp [c₁', s2, Function.update_of_ne (hNeO 2 (by decide))]
            have hs6_1' : c₁'.data.regs s6 = c₁.data.regs s6 := by
              simp [c₁', s6, Function.update_of_ne (hNeO 6 (by decide))]
            have hs7_1' : c₁'.data.regs s7 = c₁.data.regs s7 := by
              simp [c₁', s7, Function.update_of_ne (hNeO 7 (by decide))]
            have hHeadBool : (bs.head? == some false) = isMPrim := by
              cases hMP : isMPrim <;> simp [hMP] at hMP_iff ⊢ <;> exact hMP_iff
            have hNH0'' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
                (if isMPrim then qP + 1 else qP)
                (if !isMPrim then qG₀ + 1 else qG₀)
                (if isMPrim then wP + (c₁'.time - c₁.time - 1) else wP) c₀' := by
              have hSubEq : c₁'.time - c₁.time - 1 = nw + ws.length := by dsimp [c₁']; omega
              rw [hSubEq, ← hHeadBool]; exact hNH0'
            -- Execute post-query return (`fsGuard_trampReturn_fast` or `fsGuard_trampReturn_corr`)
            have hRetStep : ∃ (kRet : ℕ) (c₂ : RAMCfg (r + 8)),
                PureExec w T S memOK p kRet c₁' c₂ ∧
                c₂.pc = (c₀.pc + 1) + 13 ∧
                c₂.time ≤ c₁'.time + (if isCorr then 9 else 3) ∧
                c₂.time = c₁'.time + kRet ∧
                c₂.queries = c₁'.queries ∧
                c₂.touched ⊆ c₀'.touched ∧
                proj8Data c₂.data = c₀'.data ∧
                c₂.data.regs s6 = c₁.data.regs s6 ∧
                c₂.data.regs s7 ≤ 1 ∧
                RAMDataFits w c₂.data := by
              cases hIsC : isCorr
              · simp only [hIsC, Bool.false_eq_true, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
                obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                  fsGuard_trampReturn_fast (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hw64 hQ0
                    (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                    hTch1'S hTch1'M hc1'TimeRet
                exact ⟨3, c₂, hExecR, by omega, by omega, ht2, hq2, hTch2 ▸ hTch1'Sub,
                  hData2.trans hdata1', hs6_2.trans hs6_1', by rw [hs7_2, hs7_1', hs7_1]; exact hs7Le, hDF2⟩
              · simp only [hIsC, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
                obtain ⟨P, hq0P⟩ := hCorrQ hIsC
                have hBitsPos : 1 ≤ bits.length := by
                  subst hq0P; let aOpt : Option (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) := a; change 1 ≤ (true :: true :: (match P with | .A => false | .B => true) :: BitCodec.encode aOpt).length; simp
                have hWsPos : 1 ≤ ws.length := by
                  dsimp only [ws]; rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBitsPos]
                  exact Nat.succ_le_succ (Nat.zero_le _)
                have hOutInTch : outV ∈ c₁'.touched :=
                  Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
                have hs5_1' : c₁'.data.regs s5 = outV :=
                  (show c₁'.data.regs s5 = c₁.data.regs s5 by
                    simp [c₁', s5, Function.update_of_ne (hNeO 5 (by decide))]).trans (hs5_1 hIsC)
                have hInsOut : insert (c₁'.data.regs s5) c₁'.touched = c₁'.touched :=
                  Finset.insert_eq_of_mem (hs5_1' ▸ hOutInTch)
                obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                  fsGuard_trampReturn_corr (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                    (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                    (by rw [hInsOut]; exact hTch1'S) (by rw [hInsOut]; exact hTch1'M) hc1'TimeRet
                refine ⟨_, c₂, hExecR, by omega, by split_ifs at ht2 ⊢ <;> omega, ht2, hq2,
                  (by rw [hTch2, hInsOut]; exact hTch1'Sub), hData2.trans hdata1', hs6_2.trans hs6_1', ?_, hDF2⟩
                rw [hs7_2, hs7_1', hs7_1]; split_ifs <;> omega
            obtain ⟨kRet, c₂, hExecR, hpc2, ht2Le, ht2Eq, hq2, hTch2Sub, hData2, hs6_2, hs7_2, hDF2⟩ := hRetStep
            have hqG'Le : (if isMPrim then qG else qG + 1) ≤ c₂.data.regs s6 := by
              rw [hs6_2, hs6_1]
              cases hMP : isMPrim
              · have := hs6Zero hMP; simp; omega
              · simp; exact hqGInv
            have hPot2 : c₂.time ≤ c₀'.time + 13 + 9 * (if isMPrim then qP + 1 else qP) +
                (if c₂.data.regs s6 = 0 then 0 else nIO + 60) := by
              rw [hs6_2, hs6_1]
              dsimp only [c₁', c₀', ws, bits] at ht2Le ⊢
              dsimp only [ws, bits] at hPotA
              omega
            have hIH := wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
              fuel (if isMPrim then qP + 1 else qP) (if isMPrim then qG else qG + 1)
              (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (c₁'.time - c₁.time - 1) else wP)
              hpc2 hData2 hDF2 (by dsimp [c₁', c₀'] at hq2 ⊢; omega) hTch2Sub
              (by rw [hs6_2, hs6_1]; split_ifs <;> omega) hs7_2 hqG'Le
              (by dsimp [c₀']; split_ifs <;> omega) hPot2 hNH0'' hNC0'
            have hq1Lt : c₁.queries < Q := by
              rw [hq1]
              have hqLt : c₀.queries < Q := by unfold ramQueryPreOK at hPre0; rw [hQ0] at hPre0; exact hPre0.1
              omega
            have hPreH := pureExec_ramRunHaltsFlat_fg hExecR (by dsimp only [c₁']; omega) hIH.1
            have hPreC := pureExec_ramCanonQueriesWhere_fg hExecR hIH.2
            have hFuelRet : kRet + (T - c₂.time) ≤ T - c₁.time - 1 := by
              dsimp [c₁'] at ht2Eq ⊢; omega
            exact ⟨c₁', hStEq, ramRunHaltsFlat_mono_fuel hFuelRet hPreH,
              ramCanonQueriesWhere_mono_fuel_of_haltsFlat hFuelRet hPreH hPreC⟩
          have hRun1 : ramRunHaltsFlat W w p T Q S ansW memOK post' (T - c₁.time) qP qG wP c₁ := by
            rw [hFuel1Eq]
            refine ⟨by omega, by omega, hTch1 ▸ hPtrTchOK.1, hTch1 ▸ hPtrTchOK.2, hPreOK1, fun st hst => ?_⟩
            obtain ⟨c₁', rfl, hH', _⟩ := hStepCont st hst
            dsimp only
            rw [hpc1, hQTramp]
            have hHead1 : ((unpackWords w c₁.data.mem (c₁.data.regs (emb8 ptr)) (c₁.data.regs (emb8 len))).head? ==
                some false) = isMPrim := by
              rw [hMem1, hReg1, hReg1]
              cases hMP : isMPrim <;> simp [hMP] at hMP_iff ⊢ <;> exact hMP_iff
            cases isMPrim <;> simpa [hHead1] using hH'
          have hCan1 : ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW (T - c₁.time) c₁ := by
            rw [hFuel1Eq]
            refine ⟨?_, fun st hst => ?_⟩
            · rw [hpc1, hQTramp]; intro _; simpa [hMem1, hReg1] using hBufOK
            · obtain ⟨c₁', rfl, _, hC'⟩ := hStepCont st hst; exact hC'
          have hFuelJoin : kEntry + (T - c₁.time) = T - c.time := by omega
          exact ⟨hFuelJoin ▸ pureExec_ramRunHaltsFlat_fg hEntry (by omega) hRun1,
            hFuelJoin ▸ pureExec_ramCanonQueriesWhere_fg hEntry hCan1⟩
        -- Now dispatch the 4 query arms based on `hBufOK`!
        rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, hSqLen, hRL, hEq⟩
        · -- Arm 1: `MPrimGA` (`bs = false :: BitCodec.encode pq`)
          have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 0 := by
            rw [hMemEq, hRegEq]
            exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, hs6_1, hs7_1, hDF1⟩ :=
            fsGuard_trampEntry_mprim (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
              hpc hDF hBit0 (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
          refine hExecQueryAtBase13 c₁ 6 true false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
            (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun _ => rfl, fun _ => rfl⟩) (by simp) (by simp)
            (by split_ifs at hPot <;> omega) (fun a _ => by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs at hPot ⊢ <;> omega)
        · -- Arm 2..4: `SessGA` (`bs = true :: BitCodec.encode sq`, `L ≤ nIO + 1`)
          have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1 := by
            rw [hMemEq, hRegEq]
            exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          have hLLeNIO : L ≤ nIO + 1 := by
            have : L = (true :: BitCodec.encode sq).length := by rw [← hBSLen]; exact congrArg List.length hEq
            simp only [List.length_cons] at this; omega
          by_cases hs6Zero : c.data.regs s6 = 0
          · -- First `SessGA` query (`s6 = 0`)
            cases hSq : sq with
            | inr P =>
                -- Arm 2: `SessGA.corr P` (`bit 1 = 2`)
                have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: true :: BitCodec.encode P := by
                  rw [hSq] at hEq; exact hEq
                have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2 := by
                  rw [hMemEq, hRegEq]
                  exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
                obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, hs5_1, hs6_1, hs7_1, hDF1⟩ :=
                  fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                    hpc hDF hBit0 (Or.inr hBit1) hs6Zero
                    (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                simp only [hBit1, decide_true, Bool.not_true, Bool.false_and, ↓reduceIte] at hEntry hpc1 ht1 hs2_1 hs5_1
                have hq0Eq : q0 = .inr (.inr P) := by
                  have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inr (.inr P)) := by
                    exact hBsEnc.symm.trans (by rw [hSq] at hEq; exact hEq)
                  have hD1 := hDec
                  rw [hBsEnc, this] at hD1
                  have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inr (.inr P))) =
                      some (.inr (.inr P), []) := by
                    change (BitCodec.decode (α := (SessGA ℓ).Domain)
                        (BitCodec.encode (α := (SessGA ℓ).Domain) (Sum.inr P))).map
                      (fun (x, r) => (Sum.inr x, r)) = some (.inr (.inr P), [])
                    have hDE := hLawS (Sum.inr P) []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
                  rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
                refine hExecQueryAtBase13 c₁ 13 false true hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                  (by rw [hTch1, hRegEq ptr]) hs2_1 (fun _ => (hs5_1 trivial).trans (hRegEq outR)) hs6_1 hs7_1
                  (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩) (fun _ => hs6Zero) (fun _ => ⟨P, hq0Eq⟩)
                  (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                  (fun a _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
            | inl sqL =>
                -- Non-corr `SessGA` (`bit 1 = 0`)
                have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: false :: BitCodec.encode sqL := by
                  rw [hSq] at hEq; exact hEq
                have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 0 := by
                  rw [hMemEq, hRegEq]
                  exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
                by_cases hs7Zero : c.data.regs s7 = 0
                · -- Arm 3: Uncorrupted non-corr `SessGA` (`s7 = 0`): execute `.query` normally!
                  obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, _, hs6_1, hs7_1, hDF1⟩ :=
                    fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                      hpc hDF hBit0 (Or.inl hBit1) hs6Zero
                      (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                  have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
                  have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = false := by rw [hs7Zero]; decide
                  simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1 hs2_1
                  refine hExecQueryAtBase13 c₁ 12 false false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                    (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩) (fun _ => hs6Zero)
                    (by simp) (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                    (fun a _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
                · -- Arm 4: Corrupted non-corr `SessGA` (`s7 ≠ 0`): synthesize `none` via `fsGuard_noneSynth_exec`!
                  obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, _, hs3_1, _, hs6_1, hs7_1, hDF1⟩ :=
                    fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                      hpc hDF hBit0 (Or.inl hBit1) hs6Zero
                      (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                  have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
                  have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = true := by simpa using hs7Zero
                  simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1
                  have hq0Eq : q0 = .inr (.inl sqL) := by
                    have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inr (.inl sqL)) := by
                      exact hBsEnc.symm.trans (by rw [hSq] at hEq; exact hEq)
                    have hD1 := hDec
                    rw [hBsEnc, this] at hD1
                    have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inr (.inl sqL))) =
                        some (.inr (.inl sqL), []) := by
                      change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode (Sum.inl sqL))).map
                        (fun (x, r) => (Sum.inr x, r)) = some (.inr (.inl sqL), [])
                      have hDE := hLawS (Sum.inl sqL) []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
                    rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
                  subst hq0Eq
                  let a0 : W.Range (.inr (.inl sqL)) :=
                  smDefaultResp (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)
                  have ha0 : ShortAnsAt W ansW (.inr (.inl sqL)) a0 :=
                    shortAnsAt_mprimSess_nonCorr_none (Pt := Pt) hnAns1 sqL
                  obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a0 ha0
                  have hEncNone : BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q') =
                      bs ++ [false] := by
                    rw [encode_mprimSess_nonCorr_none (Pt := Pt) sqL, ← hSq, ← hEq]
                  have hBitsLen : (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q')).length = L + 1 := by
                    rw [hEncNone, List.length_append, hBSLen]; rfl
                  have hWsEq : packBits w (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q')) =
                      packBits w (bs ++ [false]) := congrArg (packBits w) hEncNone
                  have hWsLen : (packBits w (bs ++ [false])).length = wordsFor w (L + 1) := by
                    rw [packBits_length hw0, List.length_append, hBSLen]; rfl
                  have hData1' : proj8Data c₁.data = c₀.data := hData1.trans hdata
                  have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j =>
                    congrFun (congrArg RAMData.regs hData1') j
                  have hMem1 : c₁.data.mem = c₀.data.mem := congrArg RAMData.mem hData1'
                  have hTchCapSub : c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                      Finset.Ico outV (outV + wordsFor w (L + 1)) ⊆
                      c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                        Finset.Ico outV (outV + (packBits w (BitCodec.encode
                          (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q'))).length) := by
                    rw [hWsEq, hWsLen, hTch1, hRegEq]
                    exact Finset.union_subset_union_left (Finset.union_subset
                      (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco)
                        (hTchSub.trans Finset.subset_union_left)) Finset.subset_union_right)
                  have h8NwLe : 8 * nw ≤ nIO + 8 := by
                    have hNwEq := wordsFor_eq_sub_div_succ hw0 hLPos
                    have hMulDiv : 8 * ((c₀.data.regs len - 1) / w) ≤ c₀.data.regs len - 1 :=
                      (Nat.mul_le_mul_right _ (by omega : 8 ≤ w)).trans (Nat.mul_div_le (c₀.data.regs len - 1) w)
                    dsimp only [nw, L] at hNwEq hLLeNIO ⊢; rw [hNwEq]; omega
                  have hTimeNS : c₁.time + 8 * nw + 26 ≤ T := by
                    simp only [hs6Zero, ↓reduceIte] at hPot; omega
                  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
                      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + c₀.pc + 1)
                        ptr len outR outLen)[j]? :=
                    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ0 hj
                  obtain ⟨kNS, c₂, hkNS, hExecNS, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                    fsGuard_noneSynth_exec hTramp hMemSub hwLo hwHi (c := c₁) hpc1 hs3_1 hDF1
                      (by rw [hReg1]; exact hLPos)
                      (by rw [hReg1, hReg1]; exact hFA0)
                      (by rw [hReg1]; exact hBitsLen ▸ hFitBits)
                      (by rw [hReg1, hReg1, ← hWsLen, ← hWsEq]; exact hFitOut)
                      (by simp only [hReg1]; exact (Finset.card_le_card hTchCapSub).trans hTch0'S)
                      (by simp only [hReg1]; exact hMemSub _ _ hTchCapSub hTch0'M)
                      (by simp only [hReg1]; exact hTimeNS)
                  rw [hReg1] at hkNS
                  let c₀' : RAMCfg r :=
                    { pc := c₀.pc + 1
                      data := ⟨Function.update c₀.data.regs outLen (L + 1),
                        writeWords c₀.data.mem outV (packBits w (bs ++ [false]))⟩
                      time := c₀.time + 1 + nw + (packBits w (bs ++ [false])).length
                      queries := c₀.queries + 1
                      touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                        Finset.Ico outV (outV + (packBits w (bs ++ [false])).length) }
                  have hC₀'Eq : c₀' = ⟨c₀.pc + 1,
                      ⟨Function.update c₀.data.regs outLen
                        (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q')).length,
                        writeWords c₀.data.mem outV (packBits w (BitCodec.encode
                          (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q')))⟩,
                      c₀.time + 1 + nw + (packBits w (BitCodec.encode
                        (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q'))).length,
                      c₀.queries + 1,
                      c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                        Finset.Ico outV (outV + (packBits w (BitCodec.encode
                          (⟨.inr (.inl sqL), a0⟩ : Σ q' : W.Domain, W.Range q'))).length)⟩ := by
                    simp [c₀', hBitsLen, hWsEq]
                  have hData2' : proj8Data c₂.data = c₀'.data := by
                    rw [hData2]; dsimp only [RAMData.set, c₀']; rw [hData1, hdata, hMem1, hReg1, hReg1, hReg1]
                  have hTch2' : c₂.touched ⊆ c₀'.touched := by
                    dsimp only [c₀', bs, ptrV, outV, nw, L] at hWsLen hTchCapSub ⊢
                    rw [hReg1, hReg1, hReg1, hMem1] at hTch2
                    rw [hWsLen] at hTch2 ⊢
                    rw [hWsEq, hWsLen] at hTchCapSub
                    exact hTch2.trans hTchCapSub
                  have hBsH : ((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) = false := by
                    rw [hEq2]; rfl
                  have hNH0'' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP (qG₀ + 1) wP c₀' := by
                    rw [hC₀'Eq]
                    simpa only [bs, hBsH, Bool.false_eq_true, Bool.not_false, ↓reduceIte, ptrV, outV, nw, L] using hNH0'
                  have hNC0'' : ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀' := by
                    rw [hC₀'Eq]; exact hNC0'
                  have hPot2 : c₂.time ≤ c₀'.time + 13 + 9 * qP + (if c₂.data.regs s6 = 0 then 0 else nIO + 60) := by
                    rw [hs6_2, hs6_1]; simp only [hs6Zero, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢
                    dsimp only [c₀', nw, L] at h8NwLe ⊢; omega
                  have hIH := wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
                    fuel qP qG (qG₀ + 1) wP (by dsimp only [c₀']; omega) hData2' hDF2
                    (by dsimp only [c₀']; omega) hTch2' (le_of_eq (hs6_2.trans hs6_1))
                    (by rw [hs7_2, hs7_1]; exact hs7Le) (by rw [hs6_2, hs6_1]; omega)
                    (by dsimp only [c₀']; omega) hPot2 hNH0'' hNC0''
                  have hAll := hEntry.trans hExecNS
                  have hFuelEq : 13 + kNS + (T - c₂.time) = T - c.time := by
                    dsimp only [nw, L] at hTimeNS; omega
                  exact ⟨hFuelEq ▸ pureExec_ramRunHaltsFlat_fg hAll (by omega) hIH.1,
                    hFuelEq ▸ pureExec_ramCanonQueriesWhere_fg hAll hIH.2⟩
          · -- 2nd `SessGA` query (`s6 = 1`): entry (8 steps) + abort stub (2 steps), halts with `out = []`!
            obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1⟩ :=
              fsGuard_trampEntry_sessAbort (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                hpc hDF hBit0 hs6Zero (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
            obtain ⟨out_e, snap₀_e, tU₀, qP_e, qG_e, wP_e, htE, hqPE, _, hwPE, hPostE⟩ :=
              ramRunHaltsFlat_exists_halt hNE (fuel := fuel + 1) ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩
            have hAb0 : p[13 + p₀.length + postRev.length]? = some (.const s0 0) := by
              simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 0) (by decide)
            have hAb1 : p[13 + p₀.length + postRev.length + 1]? = some (.halt s0 s0) := by
              simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 1) (by decide)
            have hTch1S : c₁.touched.card ≤ S := by rw [hTch1, hRegEq]; exact hPtrTchOK.1
            have hTch1M : memOK c₁.touched := by rw [hTch1, hRegEq]; exact hPtrTchOK.2
            have hTimeAb : c₁.time + 2 ≤ T := by split_ifs at hPot; omega
            have hAb := abortStub_haltsFlat_and_canon (W := W) (w := w) (T := T) (Q := Q) (S := S)
              (ansW := ansW) (memOK := memOK) (qBufOK := flatPrefixQBufOK2 Pt ℓ nIO) (post := post')
              (qP := qP) (qG := qG) (wP := wP)
              hAb0 hAb1 hpc1 hTimeAb (by omega) hTch1S hTch1M
              ⟨by omega, Or.inl ⟨rfl, out_e, snap₀_e, tU₀, qP_e, qG_e, wP_e, hqPE, hwPE,
                by simp only [hs6Zero, ↓reduceIte] at hPot; omega, hPostE⟩⟩
            have hFuelAb : 8 + 2 ≤ T - c.time := by omega
            have hR := pureExec_ramRunHaltsFlat_fg hEntry (by omega) hAb.1
            have hC := pureExec_ramCanonQueriesWhere_fg hEntry hAb.2
            exact ⟨ramRunHaltsFlat_mono_fuel hFuelAb hR,
              ramCanonQueriesWhere_mono_fuel_of_haltsFlat hFuelAb hR hC⟩
      · -- Non-query instruction: dispatch in 15 lines via `nonQueryStep_classify`!
        have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h =>
          hIsQ ⟨a, b, d, e, h⟩
        have hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T := by
          intro ins hins
          have hPre0 : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver; apply hNotFault0; simp [ramStepWithin, hins, hOver, supportAnsAt]
          split_ifs at hPot <;> omega
        have hCls := nonQueryStep_classify (postRev := postRev) hpc hdata hDF hTchSub hLt hNoQ hNotFault0 hTimeStep
        have hFuelEq : T - c.time = (T - c.time - 1) + 1 := by omega
        rw [hFuelEq]
        have hPpc : p[c.pc]? = some (shiftLiftInstr8 13 p₀[c₀.pc]) := by
          rw [ramStepWithin_nonQuery_match hpc hLt hNoQ, hpc0]; rfl
        have hNotQueryP : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e) := by
          intro a b d e hEq; rw [hPpc] at hEq
          cases hIns : p₀[c₀.pc] <;> simp [hIns, shiftLiftInstr8] at hEq
          exact hNoQ _ _ _ _ (hIns ▸ hpc0)
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · -- Deterministic `.next`
          have hMem0 : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by rw [hSt0]; simp [supportAnsAt]
          have hNH0 := hNextH0 (.next c₀') hMem0
          have hNC0 := hNextC0 (.next c₀') hMem0
          dsimp only at hNH0
          have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀' := by
            rw [hpc0] at hNH0
            cases hIns : p₀[c₀.pc] with
            | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
            | _ => simpa [hIns] using hNH0
          have hPot' : c'.time ≤ c₀'.time + 13 + 9 * qP + (if c'.data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6']; split_ifs at hPot ⊢ <;> omega
          have ⟨hIH_H, hIH_C⟩ := wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT
            hMemSub fuel qP qG qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega)
            (by omega) (by omega) hPot' hNH0' hNC0
          have hFuelLe : T - c'.time ≤ T - c.time - 1 := by omega
          refine ⟨⟨by omega, by omega, hSc, hMc, ?_, fun st hst => ?_⟩, ⟨?_, fun st hst => ?_⟩⟩
          · unfold ramQueryPreOK
            cases h : p[c.pc]? with
            | none => trivial
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => trivial
          · rw [hSt1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            subst hst; dsimp only
            cases h : p[c.pc]? with
            | none => exact ramRunHaltsFlat_mono_fuel hFuelLe hIH_H
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => exact ramRunHaltsFlat_mono_fuel hFuelLe hIH_H
          · cases h : p[c.pc]? with
            | none => trivial
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => trivial
          · rw [hSt1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            subst hst
            exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat hFuelLe hIH_H hIH_C
        · -- Deterministic `.halt`
          have hMem0 : RAMStep.halt out c₀' ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by rw [hSt0]; simp [supportAnsAt]
          obtain ⟨ht0', hq0_le, hs0', hm0', hPost0⟩ := hNextH0 (.halt out c₀') hMem0
          refine ⟨⟨by omega, by omega, hSc, hMc, ?_, fun st hst => ?_⟩, ⟨?_, fun st hst => ?_⟩⟩
          · unfold ramQueryPreOK
            cases h : p[c.pc]? with
            | none => trivial
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => trivial
          · rw [hSt1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            subst hst
            have hTchC' : c'.touched.card ≤ S := (Finset.card_le_card hTch').trans hs0'
            have hMemC' : memOK c'.touched := hMemSub _ _ hTch' hm0'
            have ht1_le : c'.time ≤ T := by split_ifs at hPot <;> omega
            have ht1_post : c'.time ≤ c₀'.time + 9 * qP + nIO + 83 := by split_ifs at hPot <;> omega
            exact ⟨ht1_le, by omega, hTchC', hMemC',
              ⟨by omega, Or.inr ⟨⟨c₀'.data, c₀'.touched⟩, c₀'.time, qG₀, hdata', hTch', ht1_post,
                hPost0, hDF', by dsimp only; omega⟩⟩⟩
          · cases h : p[c.pc]? with
            | none => trivial
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => trivial
          · rw [hSt1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
            subst hst; trivial
        · -- Random `.rand`
          refine ⟨⟨by omega, by omega, hSc, hMc, ?_, fun st hst => ?_⟩, ⟨?_, fun st hst => ?_⟩⟩
          · unfold ramQueryPreOK
            cases h : p[c.pc]? with
            | none => trivial
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => trivial
          · rw [hSt1] at hst
            simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hst
            obtain ⟨v, _, rfl⟩ := hst
            have hMem0 : RAMStep.next (f₀ v) ∈ supportAnsAt (spec := W) ansW
                (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
              rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, by simp [restrictAnsAt], by simp⟩
            have hNH0 := hNextH0 (.next (f₀ v)) hMem0
            have hNC0 := hNextC0 (.next (f₀ v)) hMem0
            dsimp only at hNH0
            have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP (f₀ v) := by
              rw [hpc0] at hNH0
              cases hIns : p₀[c₀.pc] with
              | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
              | _ => simpa [hIns] using hNH0
            obtain ⟨hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ := hRelV v
            have hPot' : (f v).time ≤ (f₀ v).time + 13 + 9 * qP + (if (f v).data.regs s6 = 0 then 0 else nIO + 60) := by
              rw [hs6']; split_ifs at hPot ⊢ <;> omega
            have ⟨hIH_H, _⟩ := wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT
              hMemSub fuel qP qG qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega)
              (by omega) (by omega) hPot' hNH0' hNC0
            have hFuelLe : T - (f v).time ≤ T - c.time - 1 := by omega
            dsimp only
            cases h : p[c.pc]? with
            | none => exact ramRunHaltsFlat_mono_fuel hFuelLe hIH_H
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => exact ramRunHaltsFlat_mono_fuel hFuelLe hIH_H
          · cases h : p[c.pc]? with
            | none => trivial
            | some ins =>
                cases ins with
                | query a b d e => exact absurd h (hNotQueryP a b d e)
                | _ => trivial
          · rw [hSt1] at hst
            simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hst
            obtain ⟨v, _, rfl⟩ := hst
            have hMem0 : RAMStep.next (f₀ v) ∈ supportAnsAt (spec := W) ansW
                (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
              rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, by simp [restrictAnsAt], by simp⟩
            have hNH0 := hNextH0 (.next (f₀ v)) hMem0
            have hNC0 := hNextC0 (.next (f₀ v)) hMem0
            dsimp only at hNH0
            have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP (f₀ v) := by
              rw [hpc0] at hNH0
              cases hIns : p₀[c₀.pc] with
              | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
              | _ => simpa [hIns] using hNH0
            obtain ⟨hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ := hRelV v
            have hPot' : (f v).time ≤ (f₀ v).time + 13 + 9 * qP + (if (f v).data.regs s6 = 0 then 0 else nIO + 60) := by
              rw [hs6']; split_ifs at hPot ⊢ <;> omega
            have ⟨hIH_H, hIH_C⟩ := wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT
              hMemSub fuel qP qG qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega)
              (by omega) (by omega) hPot' hNH0' hNC0
            exact ramCanonQueriesWhere_mono_fuel_of_haltsFlat (by omega) hIH_H hIH_C

end HaltsFlatTransfer

/-! ## §5. Honest-Distribution Support & Exact `s7`-Tracked Transport (`MPrimSessHonestBoth ℓ`) -/

section HonestTransport

/-- Query predicate selecting any `SessGA ℓ` query in `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
@[expose] def isSessDomain {Pt : Type} {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance instDecidablePredIsSessDomain {Pt : Type} {ℓ : ℕ} :
    DecidablePred (isSessDomain (Pt := Pt) (ℓ := ℓ)) := fun q =>
  match q with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue trivial

/-- Query predicate selecting any non-`corr` `SessGA ℓ` query in `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
@[expose] def isNonCorrSessDomain {Pt : Type} {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

instance instDecidablePredIsNonCorrSessDomain {Pt : Type} {ℓ : ℕ} :
    DecidablePred (isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ)) := fun q =>
  match q with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr (.inl _)) => isTrue trivial
  | .inr (.inr (.inr _)) => isFalse id

/-- Step handler tracking whether any `SessGA.corr` query returned `some _`. -/
@[expose] def trackCorrFlagStep {Pt : Type} {ℓ : ℕ}
    (P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop) :
    QueryImpl (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)
      (StateT Bool (OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)))
  | .inl u => StateT.lift
      (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inl u) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (unifSpec.Range u))
  | .inr (.inl mp) => StateT.lift
      (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inr (.inl mp)) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) _)
  | .inr (.inr (.inl sq)) => StateT.lift
      (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inr (.inr (.inl sq))) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) _)
  | .inr (.inr (.inr party)) => do
      let a ← StateT.lift
        (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)
          (.inr (.inr (.inr party))) :
          OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) _)
      if a.val.isSome then set true
      return a

/-- Run `oa` while tracking the persistent Forward-Secrecy corruption flag `corr : Bool`
(set to `true` iff some `SessGA.corr` answer has `.isSome = true`). -/
@[expose] def trackCorrFlag {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} (initCorr : Bool)
    (oa : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α) :
    OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (α × Bool) :=
  (simulateQ (trackCorrFlagStep P) oa).run initCorr

theorem trackCorrFlag_pure {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} (initCorr : Bool) (a : α) :
    trackCorrFlag (P := P) initCorr (pure a) = pure (a, initCorr) := by
  simp [trackCorrFlag]

theorem trackCorrFlag_bind {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α β : Type} (initCorr : Bool)
    (mx : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α)
    (f : α → OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) β) :
    trackCorrFlag (P := P) initCorr (mx >>= f) =
      trackCorrFlag (P := P) initCorr mx >>= fun p => trackCorrFlag (P := P) p.2 (f p.1) := by
  simp [trackCorrFlag, StateT.run_bind]

private theorem bind_congr_on_support {ι : Type} {W : OracleSpec.{0, 0} ι} {α β : Type}
    (mx : OracleComp W α) (f g : α → OracleComp W β)
    (h : ∀ x ∈ support mx, f x = g x) :
    (mx >>= f) = (mx >>= g) := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [h a (by simp)]
  | query_bind q k ih =>
      simp only [bind_assoc]
      congr 1; funext u
      exact ih u fun x hx => h x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)

private theorem support_restrictAnsPred_sub_supportAnsAt {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {α : Type} (oa : OracleComp (unifSpec + W) α) :
    support (simulateQ (restrictAnsPred (spec := W) P) oa) ⊆ supportAnsAt (spec := W) ansW oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa [supportAnsAt] using hx
  | query_bind q k ih =>
      intro x hx
      rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨r, hr, hrx⟩ := hx
      unfold supportAnsAt
      rw [simulateQ_bind, mem_support_bind_iff]
      rcases q with u | wq
      · exact ⟨r, by simp [restrictAnsAt], ih r hrx⟩
      · simp only [restrictAnsPred, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, support_map, Set.mem_image] at hr
        obtain ⟨⟨a, haP⟩, _, rfl⟩ := hr
        exact ⟨a, mem_support_restrictAnsAt_query_iff.2 (hP wq a haP), ih a hrx⟩

/-- Fuel independence of `simulateQ (restrictAnsPred P) (ramRunWithin ...)` once `ramRunHaltsFlat` holds! -/
private theorem ramRunWithin_restrictAnsPred_eq_of_haltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel₁ fuel₂ qP qG wP : ℕ} {c : RAMCfg r},
      fuel₁ ≤ fuel₂ →
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel₁ qP qG wP c →
      simulateQ (restrictAnsPred (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel₁ c) =
      simulateQ (restrictAnsPred (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel₂ c)
  | 0, _, _, _, _, _, _, hH => False.elim hH
  | fuel₁ + 1, 0, _, _, _, _, hLe, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, qP, qG, wP, c, hLe, ⟨_, _, _, _, _, hNext⟩ => by
      simp only [ramRunWithin, simulateQ_bind]
      refine bind_congr_on_support _ _ _ fun st hst => ?_
      have hMem := support_restrictAnsPred_sub_supportAnsAt hP _ hst
      have hN := hNext st hMem
      cases st with
      | fault => exact False.elim hN
      | halt out c' => rfl
      | next c' =>
          dsimp only at hN
          cases hpc : p[c.pc]? with
          | none =>
              rw [hpc] at hN
              exact ramRunWithin_restrictAnsPred_eq_of_haltsFlat hP (by omega) hN
          | some ins =>
              rw [hpc] at hN
              cases ins with
              | query ptr len outR outLen =>
                  exact ramRunWithin_restrictAnsPred_eq_of_haltsFlat hP (by omega) hN
              | _ =>
                  exact ramRunWithin_restrictAnsPred_eq_of_haltsFlat hP (by omega) hN

/-- Reusable query-site extractor for `p₀` at `ramRunHaltsFlat` + `ramCanonQueriesWhere (flatPrefixQBufOK2)`. -/
private theorem ramStep0Query_exec {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ Q S : ℕ}
    (hw0 : 0 < w)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    {p₀ : RAMProgram r} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {fuel qP qG₀ wP : ℕ} {c₀ : RAMCfg r}
    {ptr len outR outLen : Fin r}
    (hQ0 : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    (hH : ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (fuel + 1) qP qG₀ wP c₀)
    (hCan : ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) (fuel + 1) c₀) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let ptrV := c₀.data.regs ptr
    let L := c₀.data.regs len
    let outV := c₀.data.regs outR
    let nw := wordsFor w L
    let bs := unpackWords w c₀.data.mem ptrV L
    ∃ (q0 : W.Domain),
      c₀.time + 1 + nw ≤ T₀ ∧
      Fits w (ptrV + nw) ∧
      flatPrefixQBufOK2 Pt ℓ nIO L bs ∧
      1 ≤ L ∧ 1 ≤ nw ∧
      bs = BitCodec.encode q0 ∧
      BitCodec.decode (α := W.Domain) bs = some (q0, []) ∧
      (∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
        let bits := BitCodec.encode (⟨q0, a⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits w bits
        let c₀' : RAMCfg r :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
            time := c₀.time + 1 + nw + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
        Fits w bits.length ∧ Fits w (outV + ws.length) ∧ c₀'.time ≤ T₀ ∧
        c₀'.touched.card ≤ S ∧ memOK c₀'.touched ∧
        ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
          (if bs.head? == some false then qP + 1 else qP)
          (if !(bs.head? == some false) then qG₀ + 1 else qG₀)
          (if bs.head? == some false then wP + (nw + ws.length) else wP) c₀' ∧
        ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀') := by
  intro W ansW ptrV L outV nw bs
  obtain ⟨_, _, _, _, _, hNextH0⟩ := hH
  obtain ⟨hCurC0, hNextC0⟩ := hCan
  have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH0 .fault hf
  have hPreCost0 : c₀.time + 1 + nw ≤ T₀ := by
    by_contra hOver; apply hNotFault0
    dsimp only [nw, L] at hOver
    simp [ramStepWithin, hQ0, ramInstrPreCost,
      show ¬ c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, supportAnsAt]
  have hFA0 : Fits w (ptrV + nw) := by
    by_contra hnf; apply hNotFault0
    dsimp only [ptrV, nw, L] at hnf
    have hPre0' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by dsimp only [nw, L] at hPreCost0; omega
    simp [ramStepWithin, hQ0, ramInstrPreCost, hPre0', ramStep, hnf, supportAnsAt]
  rw [hQ0] at hCurC0
  have hBufOK : flatPrefixQBufOK2 Pt ℓ nIO L bs := hCurC0 hPreCost0
  have hBSLen : bs.length = L := unpackWords_length hw0 c₀.data.mem ptrV L
  have hLPos : 1 ≤ L := by
    rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, _, _, hEq⟩
    · have : bs.length = (false :: BitCodec.encode pq).length := congrArg List.length hEq
      simp [hBSLen] at this; omega
    · have : bs.length = (true :: BitCodec.encode sq).length := congrArg List.length hEq
      simp [hBSLen] at this; omega
  have hNwPos : 1 ≤ nw := by
    dsimp only [nw]; rw [wordsFor_eq_sub_div_succ hw0 hLPos]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hDecQ : ∃ q0 : W.Domain, bs = BitCodec.encode q0 ∧
      BitCodec.decode (α := W.Domain) bs = some (q0, []) := by
    rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, _, _, hEq⟩
    · refine ⟨.inl pq, hEq, ?_⟩
      rw [hEq]
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
        (fun (x, r) => (Sum.inl x, r)) = some (.inl pq, [])
      have hDE := hLawM pq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
    · refine ⟨.inr sq, hEq, ?_⟩
      rw [hEq]
      change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map
        (fun (x, r) => (Sum.inr x, r)) = some (.inr sq, [])
      have hDE := hLawS sq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
  obtain ⟨q0, hBsEnc, hDec⟩ := hDecQ
  refine ⟨q0, hPreCost0, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, fun a ha => ?_⟩
  dsimp only
  let bits := BitCodec.encode (⟨q0, a⟩ : Σ q' : W.Domain, W.Range q')
  let ws := packBits w bits
  let c₀' : RAMCfg r :=
    { pc := c₀.pc + 1
      data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
      time := c₀.time + 1 + nw + ws.length
      queries := c₀.queries + 1
      touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
  have hStepEq := ramStepWithin_query_eq hQ0 hPreCost0 hFA0 hDec
  have hMemA : ∀ st,
      (if Fits w bits.length ∧ Fits w (outV + ws.length) then
        if c₀'.time ≤ T₀ then RAMStep.next c₀' else .fault
      else .fault) = st →
      st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
    intro st hst; subst hst
    rw [hStepEq]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
    refine ⟨a, mem_support_restrictAnsAt_query_iff.2 ha, ?_⟩
    dsimp only [bits, ws, nw, outV, ptrV, L, c₀'] at *
    split_ifs <;> simp
  have hF : (Fits w bits.length ∧ Fits w (outV + ws.length)) ∧ c₀'.time ≤ T₀ := by
    by_contra hBad; apply hNotFault0; apply hMemA .fault
    by_cases h1 : Fits w bits.length ∧ Fits w (outV + ws.length)
    · simp [h1, show ¬ c₀'.time ≤ T₀ by intro ht; exact hBad ⟨h1, ht⟩]
    · simp [h1]
  have hMemNext : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) :=
    hMemA (.next c₀') (by simp [hF.1, hF.2])
  have hNH := hNextH0 (.next c₀') hMemNext
  have hNC := hNextC0 (.next c₀') hMemNext
  dsimp only at hNH
  rw [hQ0] at hNH
  have hTSub : c₀'.time - c₀.time - 1 = nw + ws.length := by dsimp [c₀']; omega
  rw [hTSub] at hNH
  have hNH' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
      (if bs.head? == some false then qP + 1 else qP)
      (if !(bs.head? == some false) then qG₀ + 1 else qG₀)
      (if bs.head? == some false then wP + (nw + ws.length) else wP) c₀' := by
    simpa [bs, ptrV, L] using hNH
  have hTchC₀' : c₀'.touched.card ≤ S ∧ memOK c₀'.touched := by
    cases fuel with
    | zero => exact False.elim hNH'
    | succ _ => exact ⟨hNH'.2.2.1, hNH'.2.2.2.1⟩
  exact ⟨hF.1.1, hF.1.2, hF.2, hTchC₀'.1, hTchC₀'.2, hNH', hNC⟩

private theorem simulateQ_restrictAnsPred_ramRunWithin_query {Pt : Type} [BitCodec Pt]
    {ℓ r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q0 : (MPrimGA ℓ Pt + SessGA ℓ).Domain}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    (hpc : p[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, []))
    (hAnsOK : ∀ a, P q0 a →
      let bits := BitCodec.encode (⟨q0, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T)
    (fuel : ℕ) :
    simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P)
      (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T (fuel + 1) c) =
    (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) (.inr q0) :
        OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P)
          { a : (MPrimGA ℓ Pt + SessGA ℓ).Range q0 // P q0 a }) >>= fun a =>
      let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      let ws := packBits w bits
      let nw := wordsFor w (c.data.regs len)
      let c' : RAMCfg r :=
        { pc := c.pc + 1
          data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩
          time := c.time + 1 + nw + ws.length
          queries := c.queries + 1
          touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
            Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P)
        (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel c') := by
  simp only [ramRunWithin, ramStepWithin_query_eq hpc hPre hFA hDec, bind_assoc, simulateQ_bind]
  simp only [restrictAnsPred, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun a => ?_
  obtain ⟨hF1, hF2, hT⟩ := hAnsOK a.val a.property
  simp +zetaHave only [Function.comp_apply, id_eq, pure_bind, hF1, hF2, and_self, hT, ↓reduceIte,
    simulateQ_pure]

set_option maxHeartbeats 1200000 in
/-- **Honest Support Transport (`wrapSessFsGuard_honest_support`):**
Under `MPrimSessHonestBoth ℓ` and `IsQueryBoundP ... isSessDomain qSess` with `s6 + qSess ≤ 1`,
for **both** `s7 = 0` AND `s7 = 1`, every execution of `wrapSessFsGuardProg w p₀ postRev` halts
non-aborting with `(out, proj8Data c'.data)` in the honest support of `p₀`! -/
theorem wrapSessFsGuard_honest_support {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) q a)
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let p := wrapSessFsGuardProg w p₀ postRev
    ∀ (fuel qP qG₀ wP qSess : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      c.pc = c₀.pc + 13 →
      proj8Data c.data = c₀.data →
      RAMDataFits w c.data →
      c.queries ≤ c₀.queries →
      c.touched ⊆ c₀.touched →
      c.data.regs s6 ≤ 1 →
      c.data.regs s7 ≤ 1 →
      c.data.regs s6 + qSess ≤ 1 →
      qP ≤ c₀.time →
      c.time ≤ c₀.time + 13 + 9 * qP + (if c.data.regs s6 = 0 then 0 else nIO + 60) →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀ →
      (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)).IsQueryBoundP isSessDomain qSess →
      ∀ o ∈ support (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := W) w RAMMacros.none p T (T - c.time) c)),
        ∃ out c' c₀',
          o = some (out, c') ∧
          some (out, c₀') ∈ support (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) ∧
          proj8Data c'.data = c₀'.data ∧
          c'.touched ⊆ c₀'.touched ∧
          RAMDataFits w c'.data ∧
          c'.data.regs s7 ≤ 1
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _, _ => False.elim hH
  | fuel + 1, qP, qG₀, wP, qSess, c, c₀, hpc, hdata, hDF, hqLe, hTchSub, hs6Le, hs7Le, hqSessInv,
      hqPT, hPot, hH, hCan, hQB, o, ho => by
      let W := MPrimGA ℓ Pt + SessGA ℓ
      let ansW := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
      let p := wrapSessFsGuardProg w p₀ postRev
      have hw0 : 0 < w := by omega
      have hw64 : 64 ≤ w := hwLo
      obtain ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ := hH
      have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH0 .fault hf
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe; apply hNotFault0
        simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt]
      have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hTimeC : c.time + 27 ≤ T := by split_ifs at hPot <;> omega
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · rcases hIsQ with ⟨ptr, len, outR, outLen, hQ0⟩
        obtain ⟨q0, hPreCost0, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, hStep0Ans⟩ :=
          ramStep0Query_exec hw0 hLawM hLawS hQ0 ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ hCan
        let ptrV := c₀.data.regs ptr
        let L := c₀.data.regs len
        let outV := c₀.data.regs outR
        let nw := wordsFor w L
        have hPreCost0' : c₀.time + 1 + nw ≤ T₀ := hPreCost0
        let bs := unpackWords w c₀.data.mem ptrV L
        have hBSLen : bs.length = L := unpackWords_length hw0 c₀.data.mem ptrV L
        have hPtrInIco : ptrV ∈ Finset.Ico ptrV (ptrV + nw) := by
          have hNwPos' : 1 ≤ nw := hNwPos
          exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
        have hPtrTchOK : (insert ptrV c.touched).card ≤ S ∧ memOK (insert ptrV c.touched) := by
          obtain ⟨a0, ha0⟩ := hNE q0
          have h0 := hStep0Ans a0 ha0
          have hSub : insert ptrV c.touched ⊆
              c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                Finset.Ico outV (outV + (packBits w (BitCodec.encode (⟨q0, a0⟩ : Σ q', W.Range q'))).length) :=
            Finset.insert_subset
              (Finset.mem_union_left _ (Finset.mem_union_right _ hPtrInIco))
              (hTchSub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          exact ⟨(Finset.card_le_card hSub).trans h0.2.2.2.1, hMemSub _ _ hSub h0.2.2.2.2.1⟩
        have hRun0Eq := simulateQ_restrictAnsPred_ramRunWithin_query (P := P_hon) hQ0 hPreCost0 hFA0 hDec
          (fun a ha => let h := hStep0Ans a (hHonShort q0 a ha); ⟨h.1, h.2.1, h.2.2.1⟩) fuel
        rw [hRun0Eq] at hQB ⊢
        rw [isQueryBoundP_query_bind_iff] at hQB
        let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take c₀.pc)
        have hQTramp : p[base + 13]? = some (.query (emb8 ptr) (emb8 len) (emb8 outR) (emb8 outLen)) := by
          have hT13 := wrapSessFsGuardProg_getElem?_tramp (w := w) p₀ postRev hQ0 (j := 13) (by decide)
          simpa [p, base, fsGuardTrampoline] using hT13
        -- Shared query execution helper at `base + 13`
        have hExecBase13 : ∀ (c₁ : RAMCfg (r + 8)) (kEntry : ℕ) (isMPrim isCorr : Bool),
            PureExec w T S memOK p kEntry c c₁ →
            c₁.pc = base + 13 → c₁.time = c.time + kEntry →
            proj8Data c₁.data = c₀.data → RAMDataFits w c₁.data →
            c₁.queries = c.queries → c₁.touched = insert ptrV c.touched →
            c₁.data.regs s2 = (if isCorr then 2 else 0) →
            (isCorr = true → c₁.data.regs s5 = outV) →
            c₁.data.regs s6 = (if isMPrim then c.data.regs s6 else 1) →
            c₁.data.regs s7 = c.data.regs s7 →
            (isMPrim = true ↔ bs.head? = some false) →
            (isMPrim = false → c.data.regs s6 = 0 ∧ 0 < qSess) →
            (isCorr = true → ∃ P, q0 = .inr (.inr P)) →
            c₁.time + 1 + nw ≤ T →
            (∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
              let ws := packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))
              c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                (c₀.time + 1 + nw + ws.length) + 13 +
                  9 * (if isMPrim then qP + 1 else qP) +
                  (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60)) →
            (∀ a : { a : W.Range q0 // P_hon q0 a },
              let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
              let ws := packBits w bits
              let c₀' : RAMCfg r :=
                { pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                  time := c₀.time + 1 + nw + ws.length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
              (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isSessDomain
                (if isMPrim then qSess else qSess - 1)) →
            ∃ out c' c₀', o = some (out, c') ∧
              some (out, c₀') ∈ support
                ((OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inr q0) :
                    OracleComp (unifSpec + specAnsPred W P_hon) { a // P_hon q0 a }) >>= fun a =>
                  let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
                  let ws := packBits w bits
                  let c₀' : RAMCfg r :=
                    { pc := c₀.pc + 1
                      data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                      time := c₀.time + 1 + nw + ws.length
                      queries := c₀.queries + 1
                      touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
                  simulateQ (restrictAnsPred (spec := W) P_hon)
                    (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')) ∧
              proj8Data c'.data = c₀'.data ∧ c'.touched ⊆ c₀'.touched ∧
              RAMDataFits w c'.data ∧ c'.data.regs s7 ≤ 1 := by
          intro c₁ kEntry isMPrim isCorr hEntry hpc1 ht1Eq hdata1 hDF1 hq1 hTch1 hs2_1 hs5_1 hs6_1 hs7_1
            hMP_iff hs6Zero hCorrQ hPre1 hPotStep hQBCont
          have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata1]; rfl
          have hMem1 : c₁.data.mem = c₀.data.mem := by rw [← hdata1]; rfl
          have hFuelEntry : kEntry + (T - c₁.time) = T - c.time := by omega
          have ho1 : o ∈ support (simulateQ (restrictAnsPred (spec := W) P_hon)
              (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time) c₁)) := by
            rw [← hFuelEntry, pureExec_ramRunWithin_restrictAnsPred hEntry] at ho; exact ho
          have hFuel1 : T - c₁.time = (T - c₁.time - 1) + 1 := by omega
          rw [hFuel1] at ho1
          have hRun1Eq := simulateQ_restrictAnsPred_ramRunWithin_query (P := P_hon)
            (hpc1 ▸ hQTramp) (by simpa [hReg1] using hPre1) (by simpa [hReg1] using hFA0)
            (by simpa [hMem1, hReg1] using hDec)
            (fun a ha => by
              have hS := hStep0Ans a (hHonShort q0 a ha)
              have hPA := hPotStep a (hHonShort q0 a ha)
              have ht0' : c₀.time + 1 + nw + (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length ≤ T₀ := hS.2.2.1
              refine ⟨hS.1, by rw [hReg1]; exact hS.2.1, ?_⟩
              rw [hReg1]; split_ifs at hPA <;> omega)
            (T - c₁.time - 1)
          rw [hRun1Eq, mem_support_bind_iff] at ho1
          obtain ⟨a, _, hoa⟩ := ho1
          have haS : ShortAnsAt W ansW q0 a.val := hHonShort q0 a.val a.property
          obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a.val haS
          let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
          let ws := packBits w bits
          let c₀' : RAMCfg r :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
              time := c₀.time + 1 + nw + ws.length
              queries := c₀.queries + 1
              touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
          let c₁' : RAMCfg (r + 8) :=
            { pc := c₁.pc + 1
              data := ⟨Function.update c₁.data.regs (emb8 outLen) bits.length, writeWords c₁.data.mem outV ws⟩
              time := c₁.time + 1 + nw + ws.length
              queries := c₁.queries + 1
              touched := c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
          have hTch1Sub : c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ⊆ c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) := by
            rw [hTch1]
            exact Finset.union_subset
              (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco) (hTchSub.trans Finset.subset_union_left))
              Finset.subset_union_right
          have hTch1'Sub : c₁'.touched ⊆ c₀'.touched := Finset.union_subset_union_left hTch1Sub
          have hTch1'S : c₁'.touched.card ≤ S := (Finset.card_le_card hTch1'Sub).trans hTch0'S
          have hTch1'M : memOK c₁'.touched := hMemSub _ _ hTch1'Sub hTch0'M
          have hdata1' : proj8Data c₁'.data = c₀'.data := by
            dsimp only [proj8Data, c₁', c₀']; congr 1
            · funext j
              by_cases hj : j = outLen
              · subst hj; simp [Function.update]
              · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h); simp [Function.update, hj, hne, hReg1]
            · rw [hMem1]
          have hDF1' : RAMDataFits w c₁'.data := by
            refine ⟨fun i => ?_, (ramDataFits_writeWords hDF1.1 hDF1.2 outV (fun u hu => packBits_mem_lt _ hu)).2⟩
            by_cases hi : i = emb8 outLen
            · subst hi; simpa [c₁', Function.update, bits] using hFitBits
            · simp [c₁', Function.update, hi, hDF1.1]
          have hNeO : ∀ (k : ℕ) (hk : k < 8), (⟨r + k, by omega⟩ : Fin (r + 8)) ≠ emb8 outLen :=
            fun k hk => (emb8_ne_hi outLen k hk).symm
          have hs2_1' : c₁'.data.regs s2 = c₁.data.regs s2 := by simp [c₁', s2, Function.update_of_ne (hNeO 2 (by decide))]
          have hs6_1' : c₁'.data.regs s6 = c₁.data.regs s6 := by simp [c₁', s6, Function.update_of_ne (hNeO 6 (by decide))]
          have hs7_1' : c₁'.data.regs s7 = c₁.data.regs s7 := by simp [c₁', s7, Function.update_of_ne (hNeO 7 (by decide))]
          have hPotA := hPotStep a.val haS
          have hc1'TimeRet : c₁'.time + (if isCorr then 9 else 3) ≤ T := by
            have ht0'' : c₀.time + 1 + nw + ws.length ≤ T₀ := ht0'
            have hPotA' : c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                (c₀.time + 1 + nw + ws.length) + 13 +
                  9 * (if isMPrim then qP + 1 else qP) +
                  (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60) := hPotA
            dsimp only [c₁']
            split_ifs at hPotA' ⊢ <;> omega
          have hRetStep : ∃ (kRet : ℕ) (c₂ : RAMCfg (r + 8)),
              PureExec w T S memOK p kRet c₁' c₂ ∧
              c₂.pc = (c₀.pc + 1) + 13 ∧ c₂.time ≤ c₁'.time + (if isCorr then 9 else 3) ∧
              c₂.time = c₁'.time + kRet ∧ c₂.queries = c₁'.queries ∧ c₂.touched ⊆ c₀'.touched ∧
              proj8Data c₂.data = c₀'.data ∧ c₂.data.regs s6 = c₁.data.regs s6 ∧
              c₂.data.regs s7 ≤ 1 ∧ RAMDataFits w c₂.data := by
            cases hIsC : isCorr
            · simp only [hIsC, Bool.false_eq_true, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
              obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                fsGuard_trampReturn_fast (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hw64 hQ0
                  (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                  hTch1'S hTch1'M hc1'TimeRet
              exact ⟨3, c₂, hExecR, by omega, by omega, ht2, hq2, hTch2 ▸ hTch1'Sub,
                hData2.trans hdata1', hs6_2.trans hs6_1', by rw [hs7_2, hs7_1', hs7_1]; exact hs7Le, hDF2⟩
            · simp only [hIsC, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
              obtain ⟨P, hq0P⟩ := hCorrQ hIsC
              have hBitsPos : 1 ≤ bits.length := by
                subst hq0P; let aOpt : Option (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) := a.val; change 1 ≤ (true :: true :: (match P with | .A => false | .B => true) :: BitCodec.encode aOpt).length; simp
              have hWsPos : 1 ≤ ws.length := by
                dsimp only [ws]; rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBitsPos]
                exact Nat.succ_le_succ (Nat.zero_le _)
              have hOutInTch : outV ∈ c₁'.touched :=
                Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
              have hs5_1' : c₁'.data.regs s5 = outV :=
                (show c₁'.data.regs s5 = c₁.data.regs s5 by
                  simp [c₁', s5, Function.update_of_ne (hNeO 5 (by decide))]).trans (hs5_1 hIsC)
              have hInsOut : insert (c₁'.data.regs s5) c₁'.touched = c₁'.touched :=
                Finset.insert_eq_of_mem (hs5_1' ▸ hOutInTch)
              obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                fsGuard_trampReturn_corr (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                  (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                  (by rw [hInsOut]; exact hTch1'S) (by rw [hInsOut]; exact hTch1'M) hc1'TimeRet
              refine ⟨_, c₂, hExecR, by omega, by split_ifs at ht2 ⊢ <;> omega, ht2, hq2,
                (by rw [hTch2, hInsOut]; exact hTch1'Sub), hData2.trans hdata1', hs6_2.trans hs6_1', ?_, hDF2⟩
              rw [hs7_2, hs7_1', hs7_1]; split_ifs <;> omega
          obtain ⟨kRet, c₂, hExecR, hpc2, ht2Le, ht2Eq, hq2, hTch2Sub, hData2, hs6_2, hs7_2, hDF2⟩ := hRetStep
          have hHeadBool : (bs.head? == some false) = isMPrim := by
            cases hMP : isMPrim <;> simp [hMP] at hMP_iff ⊢ <;> exact hMP_iff
          have hNH0'' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
              (if isMPrim then qP + 1 else qP)
              (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (nw + ws.length) else wP) c₀' := by
            rw [← hHeadBool]; exact hNH0'
          have hPot2 : c₂.time ≤ c₀'.time + 13 + 9 * (if isMPrim then qP + 1 else qP) +
              (if c₂.data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6_2, hs6_1]; dsimp only [c₁', c₀', ws, bits] at ht2Le ⊢; dsimp only [ws, bits] at hPotA; omega
          have hFlat2 := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel (if isMPrim then qP + 1 else qP) 0 (if !isMPrim then qG₀ + 1 else qG₀)
            (if isMPrim then wP + (nw + ws.length) else wP)
            hpc2 hData2 hDF2 (by dsimp [c₁', c₀'] at hq2 ⊢; omega) hTch2Sub
            (by rw [hs6_2, hs6_1]; split_ifs <;> omega) hs7_2 (Nat.zero_le _)
            (by dsimp [c₀']; split_ifs <;> omega) hPot2 hNH0'' hNC0').1
          have ho2 : o ∈ support (simulateQ (restrictAnsPred (spec := W) P_hon)
              (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₂.time) c₂)) := by
            have hFuelRet : kRet + (T - c₁.time - 1 - kRet) = T - c₁.time - 1 := by
              dsimp only [c₁'] at ht2Eq; omega
            have hoa' : o ∈ support (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1) c₁')) := by
              simpa only [c₁', bits, ws, nw, outV, ptrV, hReg1] using hoa
            rw [← hFuelRet, pureExec_ramRunWithin_restrictAnsPred hExecR] at hoa'
            rw [ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort
              (by dsimp only [c₁'] at ht2Eq; omega : T - c₂.time ≤ T - c₁.time - 1 - kRet) hFlat2]
            exact hoa'
          have hSessInv2 : c₂.data.regs s6 + (if isMPrim then qSess else qSess - 1) ≤ 1 := by
            rw [hs6_2, hs6_1]
            cases hMP : isMPrim
            · have := hs6Zero hMP; simp; omega
            · simp; exact hqSessInv
          obtain ⟨out, c', c₀'', hoEq, hMem0'', hData', hTch', hDF', hs7'⟩ :=
            wrapSessFsGuard_honest_support hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub
              fuel (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (nw + ws.length) else wP) (if isMPrim then qSess else qSess - 1)
              hpc2 hData2 hDF2 (by dsimp [c₁', c₀'] at hq2 ⊢; omega) hTch2Sub
              (by rw [hs6_2, hs6_1]; split_ifs <;> omega) hs7_2 hSessInv2
              (by dsimp [c₀']; split_ifs <;> omega) hPot2 hNH0'' hNC0' (hQBCont a) o ho2
          refine ⟨out, c', c₀'', hoEq, ?_, hData', hTch', hDF', hs7'⟩
          rw [mem_support_bind_iff]
          exact ⟨a, by simp, hMem0''⟩
        -- Dispatch on `hBufOK`!
        rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, hSqLen, _, hEq⟩
        · -- Arm 1: `MPrimGA`
          have hq0Eq : q0 = .inl pq := by
            have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inl pq) := by exact hBsEnc.symm.trans hEq
            have hD1 := hDec; rw [hBsEnc, this] at hD1
            have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inl pq)) = some (.inl pq, []) := by
              change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
                (fun (x, r) => (Sum.inl x, r)) = some (.inl pq, [])
              have hDE := hLawM pq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
            rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
          have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 0 := by
            rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, hs6_1, hs7_1, hDF1⟩ :=
            fsGuard_trampEntry_mprim (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
              hpc hDF hBit0 (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
          refine hExecBase13 c₁ 6 true false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
            (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun _ => rfl, fun _ => rfl⟩) (by simp) (by simp)
            (by split_ifs at hPot <;> omega) (fun _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs at hPot ⊢ <;> omega)
            (fun a => by
              have hNot : ¬ isSessDomain (Pt := Pt) (ℓ := ℓ) (.inr q0) := by rw [hq0Eq]; simp [isSessDomain]
              have hC := hQB.2 a; simp only [hNot, ↓reduceIte] at hC; exact hC)
        · -- Arm 2..4: `SessGA`: `hQB` forces `0 < qSess`, hence `c.data.regs s6 = 0`!
          have hq0Eq : q0 = .inr sq := by
            have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inr sq) := by exact hBsEnc.symm.trans hEq
            have hD1 := hDec; rw [hBsEnc, this] at hD1
            have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inr sq)) = some (.inr sq, []) := by
              change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map
                (fun (x, r) => (Sum.inr x, r)) = some (.inr sq, [])
              have hDE := hLawS sq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
            rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
          have hIsS : isSessDomain (Pt := Pt) (ℓ := ℓ) (.inr q0) := by rw [hq0Eq]; trivial
          have hqSessPos : 0 < qSess := hQB.1.resolve_left (fun hn => hn hIsS)
          have hs6Zero : c.data.regs s6 = 0 := by omega
          have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1 := by
            rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          have hLLeNIO : L ≤ nIO + 1 := by
            have : L = (true :: BitCodec.encode sq).length := by rw [← hBSLen]; exact congrArg List.length hEq
            simp only [List.length_cons] at this; omega
          cases hSq : sq with
          | inr P =>
              have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: true :: BitCodec.encode P := by
                rw [hSq] at hEq; exact hEq
              have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2 := by
                rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
              obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, hs5_1, hs6_1, hs7_1, hDF1⟩ :=
                fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                  hpc hDF hBit0 (Or.inr hBit1) hs6Zero
                  (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
              simp only [hBit1, decide_true, Bool.not_true, Bool.false_and, ↓reduceIte] at hEntry hpc1 ht1 hs2_1 hs5_1
              refine hExecBase13 c₁ 13 false true hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                (by rw [hTch1, hRegEq ptr]) hs2_1 (fun _ => (hs5_1 trivial).trans (hRegEq outR)) hs6_1 hs7_1
                (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩) (fun _ => ⟨hs6Zero, hqSessPos⟩) (fun _ => ⟨P, hSq ▸ hq0Eq⟩)
                (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
                (fun a => by have hC := hQB.2 a; simp only [hIsS, ↓reduceIte] at hC; exact hC)
          | inl sqL =>
              have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: false :: BitCodec.encode sqL := by
                rw [hSq] at hEq; exact hEq
              have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 0 := by
                rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
              by_cases hs7Zero : c.data.regs s7 = 0
              · obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, _, hs6_1, hs7_1, hDF1⟩ :=
                  fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                    hpc hDF hBit0 (Or.inl hBit1) hs6Zero
                    (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
                have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = false := by rw [hs7Zero]; decide
                simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1 hs2_1
                refine hExecBase13 c₁ 12 false false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                  (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩)
                  (fun _ => ⟨hs6Zero, hqSessPos⟩) (by simp)
                  (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                  (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
                  (fun a => by have hC := hQB.2 a; simp only [hIsS, ↓reduceIte] at hC; exact hC)
              · -- Arm 4: `s7 ≠ 0` — synthesize honest `smDefaultResp (.inl sqL)` without oracle call!
                obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, _, hs3_1, _, hs6_1, hs7_1, hDF1⟩ :=
                  fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                    hpc hDF hBit0 (Or.inl hBit1) hs6Zero
                    (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
                have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = true := by simpa using hs7Zero
                simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1
                have hq0L : q0 = .inr (.inl sqL) := hSq ▸ hq0Eq
                subst hq0L
                let a0 : W.Range (.inr (.inl sqL)) :=
                  smDefaultResp (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)
                have ha0Hon : P_hon (.inr (.inl sqL)) a0 := mprimSessHonestBoth_nonCorr_none (Pt := Pt) sqL
                have ha0 : ShortAnsAt W ansW (.inr (.inl sqL)) a0 :=
                  shortAnsAt_mprimSess_nonCorr_none (Pt := Pt) hnAns1 sqL
                obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a0 ha0
                have hEncNone : BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q') = bs ++ [false] := by
                  rw [encode_mprimSess_nonCorr_none (Pt := Pt) sqL, ← hSq, ← hEq]
                have hBitsLen : (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')).length = L + 1 := by
                  rw [hEncNone, List.length_append, hBSLen]; rfl
                have hWsEq : packBits w (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')) =
                    packBits w (bs ++ [false]) := congrArg (packBits w) hEncNone
                have hWsLen : (packBits w (bs ++ [false])).length = wordsFor w (L + 1) := by
                  rw [packBits_length hw0, List.length_append, hBSLen]; rfl
                have hData1' : proj8Data c₁.data = c₀.data := hData1.trans hdata
                have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j =>
                  congrFun (congrArg RAMData.regs hData1') j
                have hMem1 : c₁.data.mem = c₀.data.mem := congrArg RAMData.mem hData1'
                have hTchCapSub : c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                    Finset.Ico outV (outV + wordsFor w (L + 1)) ⊆
                    c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                      Finset.Ico outV (outV + (packBits w (BitCodec.encode
                        (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))).length) := by
                  rw [hWsEq, hWsLen, hTch1, hRegEq]
                  exact Finset.union_subset_union_left (Finset.union_subset
                    (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco)
                      (hTchSub.trans Finset.subset_union_left)) Finset.subset_union_right)
                have h8NwLe : 8 * nw ≤ nIO + 8 := by
                  have hNwEq := wordsFor_eq_sub_div_succ hw0 hLPos
                  have hMulDiv : 8 * ((c₀.data.regs len - 1) / w) ≤ c₀.data.regs len - 1 :=
                    (Nat.mul_le_mul_right _ (by omega : 8 ≤ w)).trans (Nat.mul_div_le (c₀.data.regs len - 1) w)
                  dsimp only [nw, L] at hLLeNIO ⊢; rw [hNwEq]; omega
                have hTimeNS : c₁.time + 8 * nw + 26 ≤ T := by
                  simp only [hs6Zero, ↓reduceIte] at hPot; omega
                have hTramp : ∀ j < fsTrampStride, p[base + j]? =
                    (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + c₀.pc + 1)
                      ptr len outR outLen)[j]? :=
                  fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ0 hj
                obtain ⟨kNS, c₂, hkNS, hExecNS, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                  fsGuard_noneSynth_exec hTramp hMemSub hwLo hwHi (c := c₁) hpc1 hs3_1 hDF1
                    (by rw [hReg1]; exact hLPos)
                    (by rw [hReg1, hReg1]; exact hFA0)
                    (by rw [hReg1]; exact hBitsLen ▸ hFitBits)
                    (by rw [hReg1, hReg1, ← hWsLen, ← hWsEq]; exact hFitOut)
                    (by simp only [hReg1]; exact (Finset.card_le_card hTchCapSub).trans hTch0'S)
                    (by simp only [hReg1]; exact hMemSub _ _ hTchCapSub hTch0'M)
                    (by simp only [hReg1]; exact hTimeNS)
                rw [hReg1] at hkNS
                let c₀' : RAMCfg r :=
                  { pc := c₀.pc + 1
                    data := ⟨Function.update c₀.data.regs outLen (L + 1),
                      writeWords c₀.data.mem outV (packBits w (bs ++ [false]))⟩
                    time := c₀.time + 1 + nw + (packBits w (bs ++ [false])).length
                    queries := c₀.queries + 1
                    touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                      Finset.Ico outV (outV + (packBits w (bs ++ [false])).length) }
                have hC₀'Eq : c₀' = ⟨c₀.pc + 1,
                    ⟨Function.update c₀.data.regs outLen
                      (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')).length,
                      writeWords c₀.data.mem outV (packBits w (BitCodec.encode
                        (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')))⟩,
                    c₀.time + 1 + nw + (packBits w (BitCodec.encode
                      (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))).length,
                    c₀.queries + 1,
                    c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                      Finset.Ico outV (outV + (packBits w (BitCodec.encode
                        (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))).length)⟩ := by
                  simp [c₀', hBitsLen, hWsEq]
                have hData2' : proj8Data c₂.data = c₀'.data := by
                  rw [hData2]; dsimp only [RAMData.set, c₀']; rw [hData1, hdata, hMem1, hReg1, hReg1, hReg1]
                have hTch2' : c₂.touched ⊆ c₀'.touched := by
                  dsimp only [c₀', bs, ptrV, outV, nw, L] at hWsLen hTchCapSub ⊢
                  rw [hReg1, hReg1, hReg1, hMem1] at hTch2
                  rw [hWsLen] at hTch2 ⊢
                  rw [hWsEq, hWsLen] at hTchCapSub
                  exact hTch2.trans hTchCapSub
                have hBsH : ((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) = false := by
                  rw [hEq2]; rfl
                have hNH0'' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP (qG₀ + 1) wP c₀' := by
                  rw [hC₀'Eq]
                  simpa only [hBsH, Bool.false_eq_true, Bool.not_false, ↓reduceIte, ptrV, outV, nw, L] using hNH0'
                have hNC0'' : ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀' := by
                  rw [hC₀'Eq]; exact hNC0'
                have hPot2 : c₂.time ≤ c₀'.time + 13 + 9 * qP + (if c₂.data.regs s6 = 0 then 0 else nIO + 60) := by
                  rw [hs6_2, hs6_1]; simp only [hs6Zero, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢
                  dsimp only [c₀', nw, L] at h8NwLe ⊢; omega
                have hQB2 : (simulateQ (restrictAnsPred (spec := W) P_hon)
                    (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isSessDomain (qSess - 1) := by
                  have hC := hQB.2 ⟨a0, ha0Hon⟩
                  simp only [hIsS, ↓reduceIte] at hC
                  rw [hC₀'Eq]; exact hC
                have hAll := hEntry.trans hExecNS
                have hFuelAll : 13 + kNS + (T - c₂.time) = T - c.time := by
                  dsimp only [nw, L] at hTimeNS; omega
                have ho2 : o ∈ support (simulateQ (restrictAnsPred (spec := W) P_hon)
                    (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₂.time) c₂)) := by
                  rw [← hFuelAll, pureExec_ramRunWithin_restrictAnsPred hAll] at ho; exact ho
                obtain ⟨out, c', c₀'', hoEq, hMem0'', hData', hTch', hDF', hs7'⟩ :=
                  wrapSessFsGuard_honest_support (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub
                    fuel qP (qG₀ + 1) wP (qSess - 1)
                    (by dsimp only [c₀']; omega) hData2' hDF2 (by dsimp only [c₀']; omega) hTch2'
                    (le_of_eq (hs6_2.trans hs6_1)) (by rw [hs7_2, hs7_1]; exact hs7Le)
                    (by rw [hs6_2, hs6_1]; omega) (by dsimp only [c₀']; omega) hPot2 hNH0'' hNC0'' hQB2 o ho2
                refine ⟨out, c', c₀'', hoEq, ?_, hData', hTch', hDF', hs7'⟩
                rw [mem_support_bind_iff]
                exact ⟨⟨a0, ha0Hon⟩, by simp, by dsimp +zetaHave only; rw [← hC₀'Eq]; exact hMem0''⟩
      · -- Non-query instruction
        have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
        have hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T := by
          intro ins hins
          have hPre0 : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver; apply hNotFault0; simp [ramStepWithin, hins, hOver, supportAnsAt]
          split_ifs at hPot <;> omega
        have hCls := nonQueryStep_classify (postRev := postRev) hpc hdata hDF hTchSub hLt hNoQ hNotFault0 hTimeStep
        have hFuelEq : T - c.time = (T - c.time - 1) + 1 := by omega
        rw [hFuelEq] at ho
        obtain ⟨_, hNextC0⟩ := hCan
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · have hMem0 : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by rw [hSt0]; simp [supportAnsAt]
          have hNH0 := hNextH0 (.next c₀') hMem0
          have hNC0 := hNextC0 (.next c₀') hMem0
          dsimp only at hNH0
          have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀' := by
            rw [hpc0] at hNH0
            cases hIns : p₀[c₀.pc] with
            | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
            | _ => simpa [hIns] using hNH0
          have hPot' : c'.time ≤ c₀'.time + 13 + 9 * qP + (if c'.data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6']; split_ifs at hPot ⊢ <;> omega
          have hFlat' := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel qP 0 qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega) (Nat.zero_le _)
            (by omega) hPot' hNH0' hNC0).1
          simp only [ramRunWithin, hSt1, pure_bind] at ho
          simp only [ramRunWithin, hSt0, pure_bind] at hQB ⊢
          rw [← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort (by omega : T - c'.time ≤ T - c.time - 1) hFlat'] at ho
          exact wrapSessFsGuard_honest_support hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub
            fuel qP qG₀ wP qSess hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega)
            (by omega) (by omega) hPot' hNH0' hNC0 hQB o ho
        · simp only [ramRunWithin, hSt1, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
          simp only [ramRunWithin, hSt0, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff]
          exact ⟨out, c', c₀', ho, rfl, hdata', hTch', hDF', by omega⟩
        · simp only [ramRunWithin, hSt1, bind_assoc, pure_bind, simulateQ_bind, restrictAnsPred,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, mem_support_bind_iff] at ho
          obtain ⟨v, _, hov⟩ := ho
          simp only [ramRunWithin, hSt0, bind_assoc, pure_bind, simulateQ_bind, restrictAnsPred,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hQB ⊢
          change OracleComp.IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inl m)) :
              OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>= _) _ _ at hQB
          rw [isQueryBoundP_query_bind_iff] at hQB
          have hNotS : ¬ isSessDomain (Pt := Pt) (ℓ := ℓ) (.inl m) := by simp [isSessDomain]
          have hQBv := hQB.2 v; simp only [hNotS, ↓reduceIte] at hQBv
          have hMem0 : RAMStep.next (f₀ v) ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt], by simp⟩
          have hNH0 := hNextH0 (.next (f₀ v)) hMem0
          have hNC0 := hNextC0 (.next (f₀ v)) hMem0
          dsimp only at hNH0
          have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP (f₀ v) := by
            rw [hpc0] at hNH0
            cases hIns : p₀[c₀.pc] with
            | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
            | _ => simpa [hIns] using hNH0
          obtain ⟨hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ := hRelV v
          have hPot' : (f v).time ≤ (f₀ v).time + 13 + 9 * qP + (if (f v).data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6']; split_ifs at hPot ⊢ <;> omega
          have hFlat' := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel qP 0 qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega) (Nat.zero_le _)
            (by omega) hPot' hNH0' hNC0).1
          rw [← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort (by omega : T - (f v).time ≤ T - c.time - 1) hFlat'] at hov
          obtain ⟨out, c', c₀', hoEq, hMem0', hData', hTch', hDF', hs7'⟩ :=
            wrapSessFsGuard_honest_support hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub
              fuel qP qG₀ wP qSess hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega)
              (by omega) (by omega) hPot' hNH0' hNC0 hQBv o hov
          refine ⟨out, c', c₀', hoEq, ?_, hData', hTch', hDF', hs7'⟩
          rw [mem_support_bind_iff]
          exact ⟨v, by simp, hMem0'⟩

set_option maxHeartbeats 1200000 in
/-- **Exact `s7`-Tracked Honest Transport (`wrapSessFsGuard_honest_exact`):**
When `c.touched = c₀.touched`, `c.data.regs s7 = if initCorr then 1 else 0`, `c.data.regs s6 + qSess ≤ 1`,
and `initCorr = false ∨ IsQueryBoundP ... isNonCorrSessDomain 0`, the `MPrimSessHonestBoth ℓ`
distribution of `wrapSessFsGuardProg` agrees **identically** with `trackCorrFlag initCorr` on `p₀`! -/
theorem wrapSessFsGuard_honest_exact {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) q a)
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let p := wrapSessFsGuardProg w p₀ postRev
    ∀ (fuel qP qG₀ wP qSess : ℕ) (initCorr : Bool) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      c.pc = c₀.pc + 13 →
      proj8Data c.data = c₀.data →
      RAMDataFits w c.data →
      c.queries ≤ c₀.queries →
      c.touched = c₀.touched →
      c.data.regs s6 ≤ 1 →
      c.data.regs s7 = (if initCorr then 1 else 0) →
      c.data.regs s6 + qSess ≤ 1 →
      qP ≤ c₀.time →
      c.time ≤ c₀.time + 13 + 9 * qP + (if c.data.regs s6 = 0 then 0 else nIO + 60) →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀ →
      (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)).IsQueryBoundP isSessDomain qSess →
      (initCorr = false ∨
        (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
          (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)).IsQueryBoundP isNonCorrSessDomain 0) →
      simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        ((fun o => o.map (fun (out, c') => ((out, proj8 ⟨c'.data, c'.touched⟩), decide (c'.data.regs s7 = 1)))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T (T - c.time) c) =
      (fun (o, corr') => o.map (fun (out, c₀') => ((out, ⟨c₀'.data, c₀'.touched⟩), corr'))) <$>
        trackCorrFlag initCorr
          (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _ => False.elim hH
  | fuel + 1, qP, qG₀, wP, qSess, initCorr, c, c₀, hpc, hdata, hDF, hqLe, hTchEq, hs6Le, hs7Eq,
      hqSessInv, hqPT, hPot, hH, hCan, hQB, hNoNC => by
      let W := MPrimGA ℓ Pt + SessGA ℓ
      let ansW := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
      let p := wrapSessFsGuardProg w p₀ postRev
      have hw0 : 0 < w := by omega
      have hw64 : 64 ≤ w := hwLo
      have hTchSub : c.touched ⊆ c₀.touched := hTchEq ▸ Finset.Subset.refl _
      have hs7Le : c.data.regs s7 ≤ 1 := by rw [hs7Eq]; split_ifs <;> omega
      obtain ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ := hH
      have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH0 .fault hf
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe; apply hNotFault0
        simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt]
      have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hTimeC : c.time + 27 ≤ T := by split_ifs at hPot <;> omega
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · rcases hIsQ with ⟨ptr, len, outR, outLen, hQ0⟩
        obtain ⟨q0, hPreCost0, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, hStep0Ans⟩ :=
          ramStep0Query_exec hw0 hLawM hLawS hQ0 ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ hCan
        let ptrV := c₀.data.regs ptr
        let L := c₀.data.regs len
        let outV := c₀.data.regs outR
        let nw := wordsFor w L
        have hPreCost0' : c₀.time + 1 + nw ≤ T₀ := hPreCost0
        let bs := unpackWords w c₀.data.mem ptrV L
        have hBSLen : bs.length = L := unpackWords_length hw0 c₀.data.mem ptrV L
        have hPtrInIco : ptrV ∈ Finset.Ico ptrV (ptrV + nw) := by
          have hNwPos' : 1 ≤ nw := hNwPos
          exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
        have hPtrTchOK : (insert ptrV c.touched).card ≤ S ∧ memOK (insert ptrV c.touched) := by
          obtain ⟨a0, ha0⟩ := hNE q0
          have h0 := hStep0Ans a0 ha0
          have hSub : insert ptrV c.touched ⊆
              c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                Finset.Ico outV (outV + (packBits w (BitCodec.encode (⟨q0, a0⟩ : Σ q', W.Range q'))).length) :=
            Finset.insert_subset
              (Finset.mem_union_left _ (Finset.mem_union_right _ hPtrInIco))
              (hTchSub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          exact ⟨(Finset.card_le_card hSub).trans h0.2.2.2.1, hMemSub _ _ hSub h0.2.2.2.2.1⟩
        have hRun0Eq := simulateQ_restrictAnsPred_ramRunWithin_query (P := P_hon) hQ0 hPreCost0 hFA0 hDec
          (fun a ha => let h := hStep0Ans a (hHonShort q0 a ha); ⟨h.1, h.2.1, h.2.2.1⟩) fuel
        rw [hRun0Eq] at hQB hNoNC ⊢
        rw [isQueryBoundP_query_bind_iff] at hQB
        let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take c₀.pc)
        have hQTramp : p[base + 13]? = some (.query (emb8 ptr) (emb8 len) (emb8 outR) (emb8 outLen)) := by
          have hT13 := wrapSessFsGuardProg_getElem?_tramp (w := w) p₀ postRev hQ0 (j := 13) (by decide)
          simpa [p, base, fsGuardTrampoline] using hT13
        -- Shared exact query execution helper at `base + 13`
        have hExecExact13 : ∀ (c₁ : RAMCfg (r + 8)) (kEntry : ℕ) (isMPrim isCorr : Bool),
            PureExec w T S memOK p kEntry c c₁ →
            c₁.pc = base + 13 → c₁.time = c.time + kEntry →
            proj8Data c₁.data = c₀.data → RAMDataFits w c₁.data →
            c₁.queries = c.queries → c₁.touched = insert ptrV c.touched →
            c₁.data.regs s2 = (if isCorr then 2 else 0) →
            (isCorr = true → c₁.data.regs s5 = outV) →
            c₁.data.regs s6 = (if isMPrim then c.data.regs s6 else 1) →
            c₁.data.regs s7 = c.data.regs s7 →
            (isMPrim = true ↔ bs.head? = some false) →
            (isMPrim = false → c.data.regs s6 = 0 ∧ 0 < qSess) →
            (isCorr = true → ∃ P, q0 = .inr (.inr P)) →
            (isCorr = false → ∀ P, q0 ≠ .inr (.inr P)) →
            c₁.time + 1 + nw ≤ T →
            (∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
              let ws := packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))
              c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                (c₀.time + 1 + nw + ws.length) + 13 +
                  9 * (if isMPrim then qP + 1 else qP) +
                  (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60)) →
            (∀ a : { a : W.Range q0 // P_hon q0 a },
              let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
              let ws := packBits w bits
              let c₀' : RAMCfg r :=
                { pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                  time := c₀.time + 1 + nw + ws.length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
              (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isSessDomain
                (if isMPrim then qSess else qSess - 1)) →
            (∀ a : { a : W.Range q0 // P_hon q0 a },
              let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
              let ws := packBits w bits
              let c₀' : RAMCfg r :=
                { pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                  time := c₀.time + 1 + nw + ws.length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
              (isCorr = false ∧ initCorr = false) ∨
              (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isNonCorrSessDomain 0) →
            simulateQ (restrictAnsPred (spec := W) P_hon)
              ((fun o => o.map (fun (out, c') => ((out, proj8 ⟨c'.data, c'.touched⟩), decide (c'.data.regs s7 = 1)))) <$>
                ramRunWithin (spec := W) w RAMMacros.none p T (T - c.time) c) =
            (fun (o, corr') => o.map (fun (out, c₀') => ((out, ⟨c₀'.data, c₀'.touched⟩), corr'))) <$>
              trackCorrFlag initCorr
                ((OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inr q0) :
                    OracleComp (unifSpec + specAnsPred W P_hon) { a // P_hon q0 a }) >>= fun a =>
                  let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
                  let ws := packBits w bits
                  let c₀' : RAMCfg r :=
                    { pc := c₀.pc + 1
                      data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                      time := c₀.time + 1 + nw + ws.length
                      queries := c₀.queries + 1
                      touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
                  simulateQ (restrictAnsPred (spec := W) P_hon)
                    (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')) := by
          intro c₁ kEntry isMPrim isCorr hEntry hpc1 ht1Eq hdata1 hDF1 hq1 hTch1 hs2_1 hs5_1 hs6_1 hs7_1
            hMP_iff hs6Zero hCorrQ hNotCorrQ hPre1 hPotStep hQBCont hNoNCCont
          have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata1]; rfl
          have hMem1 : c₁.data.mem = c₀.data.mem := by rw [← hdata1]; rfl
          have hFuelEntry : kEntry + (T - c₁.time) = T - c.time := by omega
          have hFuel1 : T - c₁.time = (T - c₁.time - 1) + 1 := by omega
          rw [simulateQ_map, ← hFuelEntry, pureExec_ramRunWithin_restrictAnsPred hEntry, hFuel1]
          have hRun1Eq := simulateQ_restrictAnsPred_ramRunWithin_query (P := P_hon)
            (hpc1 ▸ hQTramp) (by simpa [hReg1] using hPre1) (by simpa [hReg1] using hFA0)
            (by simpa [hMem1, hReg1] using hDec)
            (fun a ha => by
              have hS := hStep0Ans a (hHonShort q0 a ha)
              have hPA := hPotStep a (hHonShort q0 a ha)
              have ht0' : c₀.time + 1 + nw + (packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))).length ≤ T₀ := hS.2.2.1
              refine ⟨hS.1, by rw [hReg1]; exact hS.2.1, ?_⟩
              rw [hReg1]; split_ifs at hPA <;> omega)
            (T - c₁.time - 1)
          rw [hRun1Eq, map_bind, trackCorrFlag_bind]
          -- Compute `trackCorrFlag initCorr (query (.inr q0))`
          have hTrQ : trackCorrFlag (P := P_hon) initCorr
              (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inr q0) :
                OracleComp (unifSpec + specAnsPred W P_hon) { a // P_hon q0 a }) =
              (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inr q0) :
                OracleComp (unifSpec + specAnsPred W P_hon) { a // P_hon q0 a }) >>= fun a =>
                pure (a, match q0, a with
                  | .inr (.inr _), a => if a.val.isSome then true else initCorr
                  | _, _ => initCorr) := by
            unfold trackCorrFlag
            rcases q0 with mp | (sqL | party)
            · simp [trackCorrFlagStep]
            · simp [trackCorrFlagStep]
            · simp only [simulateQ_query, trackCorrFlagStep, OracleQuery.input_query,
                OracleQuery.cont_query, StateT.run_bind, StateT.run_lift,
                map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
              refine bind_congr fun a => ?_
              cases hS : a.val.isSome <;> simp [StateT.run_pure, StateT.run_set]
          rw [hTrQ, bind_assoc, map_bind]
          refine bind_congr fun a => ?_
          rw [pure_bind]
          have haS : ShortAnsAt W ansW q0 a.val := hHonShort q0 a.val a.property
          obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a.val haS
          let bits := BitCodec.encode (⟨q0, a.val⟩ : Σ q', W.Range q')
          let ws := packBits w bits
          let c₀' : RAMCfg r :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
              time := c₀.time + 1 + nw + ws.length
              queries := c₀.queries + 1
              touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
          let c₁' : RAMCfg (r + 8) :=
            { pc := c₁.pc + 1
              data := ⟨Function.update c₁.data.regs (emb8 outLen) bits.length, writeWords c₁.data.mem outV ws⟩
              time := c₁.time + 1 + nw + ws.length
              queries := c₁.queries + 1
              touched := c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
          have hTch1'Eq : c₁'.touched = c₀'.touched := by
            dsimp only [c₁', c₀']; rw [hTch1, hTchEq, Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hPtrInIco)]
          have hTch1'S : c₁'.touched.card ≤ S := hTch1'Eq ▸ hTch0'S
          have hTch1'M : memOK c₁'.touched := hTch1'Eq ▸ hTch0'M
          have hdata1' : proj8Data c₁'.data = c₀'.data := by
            dsimp only [proj8Data, c₁', c₀']; congr 1
            · funext j
              by_cases hj : j = outLen
              · subst hj; simp [Function.update]
              · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h); simp [Function.update, hj, hne, hReg1]
            · rw [hMem1]
          have hDF1' : RAMDataFits w c₁'.data := by
            refine ⟨fun i => ?_, (ramDataFits_writeWords hDF1.1 hDF1.2 outV (fun u hu => packBits_mem_lt _ hu)).2⟩
            by_cases hi : i = emb8 outLen
            · subst hi; simpa [c₁', Function.update, bits] using hFitBits
            · simp [c₁', Function.update, hi, hDF1.1]
          have hNeO : ∀ (k : ℕ) (hk : k < 8), (⟨r + k, by omega⟩ : Fin (r + 8)) ≠ emb8 outLen :=
            fun k hk => (emb8_ne_hi outLen k hk).symm
          have hs2_1' : c₁'.data.regs s2 = c₁.data.regs s2 := by simp [c₁', s2, Function.update_of_ne (hNeO 2 (by decide))]
          have hs6_1' : c₁'.data.regs s6 = c₁.data.regs s6 := by simp [c₁', s6, Function.update_of_ne (hNeO 6 (by decide))]
          have hs7_1' : c₁'.data.regs s7 = c₁.data.regs s7 := by simp [c₁', s7, Function.update_of_ne (hNeO 7 (by decide))]
          have hPotA := hPotStep a.val haS
          have hc1'TimeRet : c₁'.time + (if isCorr then 9 else 3) ≤ T := by
            have ht0'' : c₀.time + 1 + nw + ws.length ≤ T₀ := ht0'
            have hPotA' : c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                (c₀.time + 1 + nw + ws.length) + 13 +
                  9 * (if isMPrim then qP + 1 else qP) +
                  (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60) := hPotA
            dsimp only [c₁']
            split_ifs at hPotA' ⊢ <;> omega
          let nextCorr : Bool := match q0, a with
            | .inr (.inr _), a => if a.val.isSome then true else initCorr
            | _, _ => initCorr
          have hRetStep : ∃ (kRet : ℕ) (c₂ : RAMCfg (r + 8)),
              PureExec w T S memOK p kRet c₁' c₂ ∧
              c₂.pc = (c₀.pc + 1) + 13 ∧ c₂.time ≤ c₁'.time + (if isCorr then 9 else 3) ∧
              c₂.time = c₁'.time + kRet ∧ c₂.queries = c₁'.queries ∧ c₂.touched = c₀'.touched ∧
              proj8Data c₂.data = c₀'.data ∧ c₂.data.regs s6 = c₁.data.regs s6 ∧
              c₂.data.regs s7 = (if nextCorr then 1 else 0) ∧ RAMDataFits w c₂.data := by
            cases hIsC : isCorr
            · simp only [hIsC, Bool.false_eq_true, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
              obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                fsGuard_trampReturn_fast (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hw64 hQ0
                  (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                  hTch1'S hTch1'M hc1'TimeRet
              have hNCEq : nextCorr = initCorr := by
                dsimp only [nextCorr]
                rcases q0 with _ | (_ | party)
                · rfl
                · rfl
                · exact absurd rfl (hNotCorrQ hIsC party)
              exact ⟨3, c₂, hExecR, by omega, by omega, ht2, hq2, hTch2.trans hTch1'Eq,
                hData2.trans hdata1', hs6_2.trans hs6_1', by rw [hs7_2, hs7_1', hs7_1, hs7Eq, hNCEq], hDF2⟩
            · simp only [hIsC, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
              obtain ⟨P, hq0P⟩ := hCorrQ hIsC
              have hBitsPos : 1 ≤ bits.length := by
                subst hq0P; let aOpt : Option (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) := a.val; change 1 ≤ (true :: true :: (match P with | .A => false | .B => true) :: BitCodec.encode aOpt).length; simp
              have hWsPos : 1 ≤ ws.length := by
                dsimp only [ws]; rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBitsPos]
                exact Nat.succ_le_succ (Nat.zero_le _)
              have hOutInTch : outV ∈ c₁'.touched :=
                Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
              have hs5_1' : c₁'.data.regs s5 = outV :=
                (show c₁'.data.regs s5 = c₁.data.regs s5 by
                  simp [c₁', s5, Function.update_of_ne (hNeO 5 (by decide))]).trans (hs5_1 hIsC)
              have hInsOut : insert (c₁'.data.regs s5) c₁'.touched = c₁'.touched :=
                Finset.insert_eq_of_mem (hs5_1' ▸ hOutInTch)
              obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                fsGuard_trampReturn_corr (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                  (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                  (by rw [hInsOut]; exact hTch1'S) (by rw [hInsOut]; exact hTch1'M) hc1'TimeRet
              have hMemOut : c₁'.data.mem (c₁'.data.regs s5) = ws.getD 0 0 := by
                rw [hs5_1']; dsimp only [c₁']
                change writeWords c₁.data.mem outV ws (outV + 0) = ws.getD 0 0
                rw [writeWords_in c₁.data.mem outV ws 0 hWsPos]
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hWsPos]
              have hS7Match : c₂.data.regs s7 = if nextCorr then 1 else 0 := by
                rw [hs7_2, hs7_1', hs7_1, hs7Eq, hMemOut]
                subst hq0P
                have hA8 := sess_corr_resp_and_eight_eq (Pt := Pt) (ℓ := ℓ) (by omega : 4 ≤ w) P a.val
                dsimp only [ws, bits, nextCorr]
                rw [hA8]
                rcases Bool.eq_false_or_eq_true a.val.isSome with hS | hS <;> cases initCorr <;> simp [hS]
              exact ⟨_, c₂, hExecR, by omega, by split_ifs at ht2 ⊢ <;> omega, ht2, hq2,
                (hTch2.trans hInsOut).trans hTch1'Eq, hData2.trans hdata1', hs6_2.trans hs6_1', hS7Match, hDF2⟩
          obtain ⟨kRet, c₂, hExecR, hpc2, ht2Le, ht2Eq, hq2, hTch2Eq, hData2, hs6_2, hs7_2, hDF2⟩ := hRetStep
          have hHeadBool : (bs.head? == some false) = isMPrim := by
            cases hMP : isMPrim <;> simp [hMP] at hMP_iff ⊢ <;> exact hMP_iff
          have hNH0'' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
              (if isMPrim then qP + 1 else qP)
              (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (nw + ws.length) else wP) c₀' := by
            rw [← hHeadBool]; exact hNH0'
          have hPot2 : c₂.time ≤ c₀'.time + 13 + 9 * (if isMPrim then qP + 1 else qP) +
              (if c₂.data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6_2, hs6_1]; dsimp only [c₁', c₀', ws, bits] at ht2Le ⊢; dsimp only [ws, bits] at hPotA; omega
          have hFlat2 := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel (if isMPrim then qP + 1 else qP) 0 (if !isMPrim then qG₀ + 1 else qG₀)
            (if isMPrim then wP + (nw + ws.length) else wP)
            hpc2 hData2 hDF2 (by dsimp [c₁', c₀'] at hq2 ⊢; omega) (hTch2Eq ▸ Finset.Subset.refl _)
            (by rw [hs6_2, hs6_1]; split_ifs <;> omega) (by rw [hs7_2]; split_ifs <;> omega) (Nat.zero_le _)
            (by dsimp [c₀']; split_ifs <;> omega) hPot2 hNH0'' hNC0').1
          have hSessInv2 : c₂.data.regs s6 + (if isMPrim then qSess else qSess - 1) ≤ 1 := by
            rw [hs6_2, hs6_1]
            cases hMP : isMPrim
            · have := hs6Zero hMP; simp; omega
            · simp; exact hqSessInv
          have hNoNC2 : nextCorr = false ∨
              (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')).IsQueryBoundP isNonCorrSessDomain 0 := by
            rcases hNoNCCont a with ⟨hC0, hI0⟩ | hQB0
            · left; dsimp only [nextCorr]
              rcases q0 with _ | (_ | party)
              · exact hI0
              · exact hI0
              · exact absurd rfl (hNotCorrQ hC0 party)
            · exact Or.inr hQB0
          have hIH := wrapSessFsGuard_honest_exact (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub
            fuel (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
            (if isMPrim then wP + (nw + ws.length) else wP) (if isMPrim then qSess else qSess - 1)
            nextCorr hpc2 hData2 hDF2 (by dsimp [c₁', c₀'] at hq2 ⊢; omega) hTch2Eq
            (by rw [hs6_2, hs6_1]; split_ifs <;> omega) hs7_2 hSessInv2
            (by dsimp [c₀']; split_ifs <;> omega) hPot2 hNH0'' hNC0' (hQBCont a) hNoNC2
          have hFuelRet : kRet + (T - c₁.time - 1 - kRet) = T - c₁.time - 1 := by
            dsimp only [c₁'] at ht2Eq; omega
          have hRunC1' : simulateQ (restrictAnsPred (spec := W) P_hon)
              (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1) c₁') =
            simulateQ (restrictAnsPred (spec := W) P_hon)
              (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₂.time) c₂) := by
            rw [← hFuelRet, pureExec_ramRunWithin_restrictAnsPred hExecR]
            exact (ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort
              (by dsimp only [c₁'] at ht2Eq; omega : T - c₂.time ≤ T - c₁.time - 1 - kRet) hFlat2).symm
          have hGoalEq :
              (fun o => o.map (fun (out, c') => ((out, proj8 ⟨c'.data, c'.touched⟩), decide (c'.data.regs s7 = 1)))) <$>
                simulateQ (restrictAnsPred (spec := W) P_hon)
                  (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1) c₁') =
              (fun (o, corr') => o.map (fun (out, c₀') => ((out, ⟨c₀'.data, c₀'.touched⟩), corr'))) <$>
                trackCorrFlag nextCorr
                  (simulateQ (restrictAnsPred (spec := W) P_hon)
                    (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀')) := by
            rw [hRunC1', ← simulateQ_map]; exact hIH
          rcases q0 with mp | (sqL | P) <;>
            simpa only [c₁', c₀', bits, ws, nw, outV, ptrV, L, hReg1, nextCorr] using hGoalEq
        -- Dispatch on `hBufOK`!
        rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, _, _, hEq⟩
        · have hq0Eq : q0 = .inl pq := by
            have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inl pq) := by exact hBsEnc.symm.trans hEq
            have hD1 := hDec; rw [hBsEnc, this] at hD1
            have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inl pq)) = some (.inl pq, []) := by
              change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
                (fun (x, r) => (Sum.inl x, r)) = some (.inl pq, [])
              have hDE := hLawM pq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
            rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
          have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 0 := by
            rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, hs6_1, hs7_1, hDF1⟩ :=
            fsGuard_trampEntry_mprim (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
              hpc hDF hBit0 (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
          refine hExecExact13 c₁ 6 true false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
            (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun _ => rfl, fun _ => rfl⟩) (by simp) (by simp)
            (fun _ P h => by rw [hq0Eq] at h; cases h)
            (by split_ifs at hPot <;> omega) (fun _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs at hPot ⊢ <;> omega)
            (fun a => by
              have hNot : ¬ isSessDomain (Pt := Pt) (ℓ := ℓ) (.inr q0) := by rw [hq0Eq]; simp [isSessDomain]
              have hC := hQB.2 a; simp only [hNot, ↓reduceIte] at hC; exact hC)
            (fun a => by
              rcases hNoNC with hI0 | hNC0
              · exact Or.inl ⟨rfl, hI0⟩
              · rw [isQueryBoundP_query_bind_iff] at hNC0
                have hNot : ¬ isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ) (.inr q0) := by rw [hq0Eq]; simp [isNonCorrSessDomain]
                have hC := hNC0.2 a; simp only [hNot, ↓reduceIte] at hC; exact Or.inr hC)
        · have hq0Eq : q0 = .inr sq := by
            have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inr sq) := by exact hBsEnc.symm.trans hEq
            have hD1 := hDec; rw [hBsEnc, this] at hD1
            have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inr sq)) = some (.inr sq, []) := by
              change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map
                (fun (x, r) => (Sum.inr x, r)) = some (.inr sq, [])
              have hDE := hLawS sq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
            rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
          have hIsS : isSessDomain (Pt := Pt) (ℓ := ℓ) (.inr q0) := by rw [hq0Eq]; trivial
          have hqSessPos : 0 < qSess := hQB.1.resolve_left (fun hn => hn hIsS)
          have hs6Zero : c.data.regs s6 = 0 := by omega
          have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1 := by
            rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          cases hSq : sq with
          | inr P =>
              have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: true :: BitCodec.encode P := by
                rw [hSq] at hEq; exact hEq
              have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2 := by
                rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
              obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, hs5_1, hs6_1, hs7_1, hDF1⟩ :=
                fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                  hpc hDF hBit0 (Or.inr hBit1) hs6Zero
                  (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
              simp only [hBit1, decide_true, Bool.not_true, Bool.false_and, ↓reduceIte] at hEntry hpc1 ht1 hs2_1 hs5_1
              refine hExecExact13 c₁ 13 false true hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                (by rw [hTch1, hRegEq ptr]) hs2_1 (fun _ => (hs5_1 trivial).trans (hRegEq outR)) hs6_1 hs7_1
                (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩) (fun _ => ⟨hs6Zero, hqSessPos⟩) (fun _ => ⟨P, hSq ▸ hq0Eq⟩)
                (by simp)
                (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
                (fun a => by have hC := hQB.2 a; simp only [hIsS, ↓reduceIte] at hC; exact hC)
                (fun a => by
                  -- After 1st `SessGA` query (`qSess - 1 = 0`), zero `SessGA` queries remain ⇒ zero non-corr `SessGA` queries!
                  right
                  have hC := hQB.2 a; simp only [hIsS, ↓reduceIte] at hC
                  have hZ : qSess - 1 = 0 := by omega
                  rw [hZ] at hC
                  have hMonoPred : ∀ {α' : Type} (m : OracleComp (unifSpec + specAnsPred W P_hon) α'),
                      m.IsQueryBoundP (isSessDomain (Pt := Pt) (ℓ := ℓ)) 0 →
                      m.IsQueryBoundP (isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ)) 0 := by
                    intro α' m
                    induction m using OracleComp.inductionOn with
                    | pure _ => intro _; exact OracleComp.isQueryBoundP_pure _ _ _
                    | query_bind q k ih =>
                        intro hB
                        rw [isQueryBoundP_query_bind_iff] at hB ⊢
                        have hImp : isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ) q →
                            isSessDomain (Pt := Pt) (ℓ := ℓ) q := by
                          rcases q with _ | (_ | (_ | _)) <;> simp [isNonCorrSessDomain, isSessDomain]
                        refine ⟨hB.1.imp (fun hn h => hn (hImp h)) id, fun v => ?_⟩
                        have hV := hB.2 v
                        have hNotS : ¬ isSessDomain (Pt := Pt) (ℓ := ℓ) q :=
                          hB.1.resolve_right (by decide)
                        have hNotNC : ¬ isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ) q := fun h => hNotS (hImp h)
                        simp only [hNotS, ↓reduceIte] at hV
                        simp only [hNotNC, ↓reduceIte]
                        exact ih v hV
                  exact hMonoPred _ hC)
          | inl sqL =>
              -- Non-corr `SessGA`: `hNoNC` forces `initCorr = false` (hence `s7 = 0`)!
              have hInitF : initCorr = false := by
                rcases hNoNC with hI0 | hNC0
                · exact hI0
                · rw [isQueryBoundP_query_bind_iff] at hNC0
                  have hIsNC : isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ) (.inr q0) := by
                    rw [hq0Eq, hSq]; trivial
                  exact absurd (hNC0.1.resolve_left (fun hn => hn hIsNC)) (by decide)
              have hs7Zero : c.data.regs s7 = 0 := by rw [hs7Eq, hInitF]; rfl
              have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: false :: BitCodec.encode sqL := by
                rw [hSq] at hEq; exact hEq
              have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 0 := by
                rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
              obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, _, hs6_1, hs7_1, hDF1⟩ :=
                fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                  hpc hDF hBit0 (Or.inl hBit1) hs6Zero
                  (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
              have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
              have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = false := by rw [hs7Zero]; decide
              simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1 hs2_1
              refine hExecExact13 c₁ 12 false false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩)
                (fun _ => ⟨hs6Zero, hqSessPos⟩) (by simp)
                (fun _ P h => by rw [hq0Eq, hSq] at h; cases h)
                (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
                (fun a => by have hC := hQB.2 a; simp only [hIsS, ↓reduceIte] at hC; exact hC)
                (fun _ => Or.inl ⟨rfl, hInitF⟩)
      · -- Non-query instruction
        have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
        have hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T := by
          intro ins hins
          have hPre0 : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver; apply hNotFault0; simp [ramStepWithin, hins, hOver, supportAnsAt]
          split_ifs at hPot <;> omega
        have hCls := nonQueryStep_classify (postRev := postRev) hpc hdata hDF hTchSub hLt hNoQ hNotFault0 hTimeStep
        have hFuelEq : T - c.time = (T - c.time - 1) + 1 := by omega
        obtain ⟨_, hNextC0⟩ := hCan
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', hTchEq', hs6', hs7'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, hdata', hDF', hq1', hq0', ht1', ht0', hTch', hTchEq', hs6', hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · have hMem0 : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by rw [hSt0]; simp [supportAnsAt]
          have hNH0 := hNextH0 (.next c₀') hMem0
          have hNC0 := hNextC0 (.next c₀') hMem0
          dsimp only at hNH0
          have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀' := by
            rw [hpc0] at hNH0
            cases hIns : p₀[c₀.pc] with
            | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
            | _ => simpa [hIns] using hNH0
          have hPot' : c'.time ≤ c₀'.time + 13 + 9 * qP + (if c'.data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6']; split_ifs at hPot ⊢ <;> omega
          have hFlat' := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel qP 0 qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega) (Nat.zero_le _)
            (by omega) hPot' hNH0' hNC0).1
          rw [hFuelEq]; simp only [ramRunWithin, hSt1, hSt0, pure_bind] at hQB hNoNC ⊢
          rw [simulateQ_map, ← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort
            (by omega : T - c'.time ≤ T - c.time - 1) hFlat', ← simulateQ_map]
          exact wrapSessFsGuard_honest_exact hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub
            fuel qP qG₀ wP qSess initCorr hpc' hdata' hDF' (by omega) (hTchEq' hTchEq) (by omega)
            (hs7'.trans hs7Eq) (by omega) (by omega) hPot' hNH0' hNC0 hQB hNoNC
        · rw [hFuelEq]; simp only [ramRunWithin, hSt1, hSt0, pure_bind, map_pure, simulateQ_pure,
            trackCorrFlag_pure, Option.map_some, proj8, hdata', hTchEq' hTchEq, hs7', hs7Eq]
          cases initCorr <;> rfl
        · rw [hFuelEq]
          simp only [ramRunWithin, hSt1, hSt0, bind_assoc, pure_bind, map_bind, simulateQ_bind,
            restrictAnsPred, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hQB hNoNC ⊢
          rw [trackCorrFlag_bind]
          have hTrInl : trackCorrFlag (P := P_hon) initCorr
              (query (spec := unifSpec + specAnsPred W P_hon) (.inl m) :
                OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) =
              (query (spec := unifSpec + specAnsPred W P_hon) (.inl m) :
                OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>= fun v => pure (v, initCorr) := by
            simp [trackCorrFlag, trackCorrFlagStep]
          rw [hTrInl, bind_assoc, map_bind]
          change OracleComp.IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inl m)) :
              OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>= _) _ _ at hQB
          rw [isQueryBoundP_query_bind_iff] at hQB
          have hNotS : ¬ isSessDomain (Pt := Pt) (ℓ := ℓ) (.inl m) := by simp [isSessDomain]
          refine bind_congr fun v => ?_
          rw [pure_bind]
          dsimp only
          have hQBv := hQB.2 v; simp only [hNotS, ↓reduceIte] at hQBv
          have hNoNCv : initCorr = false ∨
              (simulateQ (restrictAnsPred (spec := W) P_hon)
                (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel (f₀ v))).IsQueryBoundP isNonCorrSessDomain 0 := by
            rcases hNoNC with hI0 | hNC0
            · exact Or.inl hI0
            · change OracleComp.IsQueryBoundP
                ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P_hon) (.inl m)) :
                  OracleComp (unifSpec + specAnsPred W P_hon) (Fin (m + 1))) >>= _) _ _ at hNC0
              rw [isQueryBoundP_query_bind_iff] at hNC0
              have hNotNC : ¬ isNonCorrSessDomain (Pt := Pt) (ℓ := ℓ) (.inl m) := by simp [isNonCorrSessDomain]
              have hC := hNC0.2 v; simp only [hNotNC, ↓reduceIte] at hC; exact Or.inr hC
          have hMem0 : RAMStep.next (f₀ v) ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt], by simp⟩
          have hNH0 := hNextH0 (.next (f₀ v)) hMem0
          have hNC0 := hNextC0 (.next (f₀ v)) hMem0
          dsimp only at hNH0
          have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP (f₀ v) := by
            rw [hpc0] at hNH0
            cases hIns : p₀[c₀.pc] with
            | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
            | _ => simpa [hIns] using hNH0
          obtain ⟨hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', hTchEq', hs6', hs7'⟩ := hRelV v
          have hPot' : (f v).time ≤ (f₀ v).time + 13 + 9 * qP + (if (f v).data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6']; split_ifs at hPot ⊢ <;> omega
          have hFlat' := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel qP 0 qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega) (Nat.zero_le _)
            (by omega) hPot' hNH0' hNC0).1
          rw [simulateQ_map, ← ramRunWithin_restrictAnsPred_eq_of_haltsFlat hHonShort
            (by omega : T - (f v).time ≤ T - c.time - 1) hFlat', ← simulateQ_map]
          exact wrapSessFsGuard_honest_exact hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub
            fuel qP qG₀ wP qSess initCorr hpc' hdata' hDF' (by omega) (hTchEq' hTchEq) (by omega)
            (hs7'.trans hs7Eq) (by omega) (by omega) hPot' hNH0' hNC0 hQBv hNoNCv

end HonestTransport

/-! ## §6. Hardware `SmFsGuardedShort` Invariant & `eqOnAnsAt` with `guardPostCorrSm` -/

section SmFsGuardedShortSection

/-- Hardware Forward-Secrecy invariant on **all** short oracle answers `≤ ansP` / `≤ nAns`
(even dishonest ones!):
* `corr = false` allows any `Prim` or `SessGA` query (`SessGA.corr` updates `corr ↦ corr || a.isSome`),
* `corr = true` allows ONLY `Prim`, uniform coins, and `SessGA.corr` (never non-`corr` `SessGA`!). -/
@[expose] def SmFsGuardedShort {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (ansP : Prim.Domain → ℕ) (nAns : ℕ)
    (post : α → Bool → Prop) :
    Bool → OracleComp (unifSpec + (Prim + SessGA ℓ)) α → Prop
  | corr, .pure a => post a corr
  | corr, .queryBind q k =>
    match q with
    | .inl _ => ∀ u, SmFsGuardedShort ansP nAns post corr (k u)
    | .inr (.inl mp) => ∀ a, ShortAnsAt Prim ansP mp a → SmFsGuardedShort ansP nAns post corr (k a)
    | .inr (.inr (.inr P)) =>
        ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inr P) a →
          SmFsGuardedShort ansP nAns post (corr || a.isSome) (k a)
    | .inr (.inr (.inl sq)) =>
        corr = false ∧
          ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inl sq) a →
            SmFsGuardedShort ansP nAns post false (k a)

theorem smFsGuardedShort_pure {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ} {post : α → Bool → Prop} {corr : Bool} {a : α}
    (h : post a corr) :
    SmFsGuardedShort (Prim := Prim) (ℓ := ℓ) ansP nAns post corr (pure a) := h

private theorem smFsGuardedShort_query_bind_iff {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ} {post : α → Bool → Prop} {corr : Bool}
    (q : (Prim + SessGA ℓ).Domain)
    (k : (Prim + SessGA ℓ).Range q → OracleComp (unifSpec + (Prim + SessGA ℓ)) α) :
    SmFsGuardedShort (Prim := Prim) (ℓ := ℓ) ansP nAns post corr
      ((liftM (OracleSpec.query (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q)) :
          OracleComp (unifSpec + (Prim + SessGA ℓ)) ((Prim + SessGA ℓ).Range q)) >>= k) ↔
      match q, k with
      | .inl mp, k => ∀ a, ShortAnsAt Prim ansP mp a → SmFsGuardedShort ansP nAns post corr (k a)
      | .inr (.inl sq), k =>
          corr = false ∧
            ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inl sq) a →
              SmFsGuardedShort ansP nAns post false (k a)
      | .inr (.inr P), k =>
          ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inr P) a →
            SmFsGuardedShort ansP nAns post (corr || a.isSome) (k a) := by
  have hEq : ((liftM (OracleSpec.query (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q)) :
        OracleComp (unifSpec + (Prim + SessGA ℓ)) ((Prim + SessGA ℓ).Range q)) >>= k) =
      OracleComp.queryBind (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q) k := by
    change OracleComp.queryBind (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q)
      (fun u => pure u >>= k) =
      OracleComp.queryBind (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q) k
    exact congrArg (OracleComp.queryBind (spec := unifSpec + (Prim + SessGA ℓ)) (.inr q))
      (funext fun u => pure_bind u k)
  rw [hEq]
  rcases q with mp | (sq | P) <;> rfl

theorem smFsGuardedShort_mono {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ} {post₁ post₂ : α → Bool → Prop}
    (hImp : ∀ a c, post₁ a c → post₂ a c) :
    ∀ {corr : Bool} {oa : OracleComp (unifSpec + (Prim + SessGA ℓ)) α},
      SmFsGuardedShort ansP nAns post₁ corr oa →
      SmFsGuardedShort ansP nAns post₂ corr oa := by
  intro corr oa
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => exact fun h => hImp a corr h
  | query_bind q k ih =>
      rcases q with u | (mp | (sq | P))
      · exact fun h v => ih v (h v)
      · exact fun h a ha => ih a (h a ha)
      · exact fun ⟨hF, hK⟩ => ⟨hF, fun a ha => ih a (hK a ha)⟩
      · exact fun h a ha => ih a (h a ha)

theorem smFsGuardedShort_bind {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ} {α β : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ}
    {post₁ : α → Bool → Prop} {post₂ : β → Bool → Prop} {corr : Bool}
    {mx : OracleComp (unifSpec + (Prim + SessGA ℓ)) α}
    {f : α → OracleComp (unifSpec + (Prim + SessGA ℓ)) β}
    (hmx : SmFsGuardedShort ansP nAns post₁ corr mx)
    (hf : ∀ a corr', post₁ a corr' → SmFsGuardedShort ansP nAns post₂ corr' (f a)) :
    SmFsGuardedShort ansP nAns post₂ corr (mx >>= f) := by
  induction mx using OracleComp.inductionOn generalizing corr with
  | pure a => exact hf a corr hmx
  | query_bind q k ih =>
      rcases q with u | (mp | (sq | P))
      · exact fun v => ih v (hmx v)
      · exact fun a ha => ih a (hmx a ha)
      · exact ⟨hmx.1, fun a ha => ih a (hmx.2 a ha)⟩
      · exact fun a ha => ih a (hmx a ha)

/-- Any `OracleComp (unifSpec + (Prim + SessGA ℓ))` that only issues uniform and `Prim` queries
along short-answer paths preserves `corr` and satisfies `SmFsGuardedShort` with `post a corr' ↔ a ∈ supportAnsAt ∧ corr' = corr`! -/
theorem smFsGuardedShort_of_noSess {ιP : Type} {Prim : OracleSpec.{0, 0} ιP} {ℓ : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nAns : ℕ} {corr : Bool}
    {oa : OracleComp (unifSpec + (Prim + SessGA ℓ)) α}
    (hNoSess : (simulateQ (restrictAnsAt (spec := Prim + SessGA ℓ)
      (ansBudgetSum ansP (fun _ : (SessGA ℓ).Domain => nAns))) oa).IsQueryBoundP
      (fun q => q matches .inr (.inr _)) 0) :
    SmFsGuardedShort ansP nAns
      (fun a corr' => a ∈ supportAnsAt (spec := Prim + SessGA ℓ)
        (ansBudgetSum ansP (fun _ : (SessGA ℓ).Domain => nAns)) oa ∧ corr' = corr)
      corr oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨by simp [supportAnsAt], rfl⟩
  | query_bind q k ih =>
      rcases q with u | (mp | sq)
      · intro v
        rw [simulateQ_bind] at hNoSess
        simp only [restrictAnsAt, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map] at hNoSess
        change (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (Prim + SessGA ℓ) (ansBudgetSum ansP fun _ => nAns)) (.inl u)) >>=
          fun x => simulateQ (restrictAnsAt (ansBudgetSum ansP fun _ => nAns)) (k x)).IsQueryBoundP _ 0 at hNoSess
        rw [isQueryBoundP_query_bind_iff] at hNoSess
        have hSub := hNoSess.2 v; simp at hSub
        refine smFsGuardedShort_mono (fun a c' ⟨hm, hc⟩ => ⟨?_, hc⟩) (ih v hSub)
        unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], hm⟩
      · intro a ha
        rw [simulateQ_bind] at hNoSess
        simp only [restrictAnsAt, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hNoSess
        change (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (Prim + SessGA ℓ) (ansBudgetSum ansP fun _ => nAns)) (.inr (.inl mp))) >>=
          fun x => simulateQ (restrictAnsAt (ansBudgetSum ansP fun _ => nAns)) (k x.val)).IsQueryBoundP _ 0 at hNoSess
        rw [isQueryBoundP_query_bind_iff] at hNoSess
        have haSum : ShortAnsAt (Prim + SessGA ℓ) (ansBudgetSum ansP (fun _ => nAns)) (.inl mp) a :=
          (shortAnsAt_sum_inl_iff Prim (SessGA ℓ) ansP (fun _ => nAns) mp a).2 ha
        have hSub := hNoSess.2 ⟨a, haSum⟩; simp at hSub
        refine smFsGuardedShort_mono (fun b c' ⟨hm, hc⟩ => ⟨?_, hc⟩) (ih a hSub)
        unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
        exact ⟨a, mem_support_restrictAnsAt_query_iff.2 haSum, hm⟩
      · exfalso
        rw [simulateQ_bind] at hNoSess
        simp only [restrictAnsAt, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hNoSess
        change (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (Prim + SessGA ℓ) (ansBudgetSum ansP fun _ => nAns)) (.inr (.inr sq))) >>=
          fun x => simulateQ (restrictAnsAt (ansBudgetSum ansP fun _ => nAns)) (k x.val)).IsQueryBoundP _ 0 at hNoSess
        rw [isQueryBoundP_query_bind_iff] at hNoSess
        exact absurd (hNoSess.1.resolve_left (fun hn => hn (by simp))) (by decide)

private theorem smFsGuardedShort_ramRunWithin_mono_fuel {Pt : Type} [BitCodec Pt]
    {ℓ r w nAns T Q S : ℕ} {p : RAMProgram r} {memOK : Finset ℕ → Prop}
    {postH : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {post : Option (List Bool × RAMCfg r) → Bool → Prop} :
    ∀ {fuel₁ fuel₂ qP qG wP : ℕ} {c : RAMCfg r} {corr : Bool},
      fuel₁ ≤ fuel₂ →
      ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p T Q S
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
        memOK postH fuel₁ qP qG wP c →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns post corr
        (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel₁ c) →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns post corr
        (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel₂ c)
  | 0, _, _, _, _, _, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, _, _, _, _, hLe, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, qP, qG, wP, c, corr, hLe, ⟨_, _, _, _, _, hNext⟩, hG => by
      let W := MPrimGA ℓ Pt + SessGA ℓ
      let ansW := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      -- Helper: any single step `stComp` with `SmFsGuardedShort` bind preserves monotonicity when `ramRunHaltsFlat` holds!
      have hStepLift : ∀ {α : Type} (mx : OracleComp (unifSpec + W) α)
          (f₁ f₂ : α → OracleComp (unifSpec + W) (Option (List Bool × RAMCfg r))) (b : Bool),
          SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b (mx >>= f₁) →
          (∀ x ∈ supportAnsAt (spec := W) ansW mx, ∀ b',
            SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b' (f₁ x) →
            SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b' (f₂ x)) →
          SmFsGuardedShort (mprimAnsBudget ℓ) nAns post b (mx >>= f₂) := by
        intro α mx f₁ f₂
        induction mx using OracleComp.inductionOn with
        | pure x =>
            intro b h1 hImp
            exact hImp x (by simp [supportAnsAt]) b h1
        | query_bind q k ih =>
            intro b h1 hImp
            rcases q with u | (mp | (sq | P))
            · intro v
              exact ih v b (h1 v) fun x hx => hImp x (by
                unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
                exact ⟨v, by simp [restrictAnsAt], hx⟩)
            · intro a ha
              have haS : ShortAnsAt W ansW (.inl mp) a :=
                (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) mp a).2 ha
              exact ih a b (h1 a ha) fun x hx => hImp x (by
                unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
                exact ⟨a, mem_support_restrictAnsAt_query_iff.2 haS, hx⟩)
            · refine ⟨h1.1, fun a ha => ?_⟩
              have haS : ShortAnsAt W ansW (.inr (.inl sq)) a :=
                (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) (Sum.inl sq) a).2 ha
              exact ih a false (h1.2 a ha) fun x hx => hImp x (by
                unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
                exact ⟨a, mem_support_restrictAnsAt_query_iff.2 haS, hx⟩)
            · intro a ha
              have haS : ShortAnsAt W ansW (.inr (.inr P)) a :=
                (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) (Sum.inr P) a).2 ha
              exact ih a (b || a.isSome) (h1 a ha) fun x hx => hImp x (by
                unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
                exact ⟨a, mem_support_restrictAnsAt_query_iff.2 haS, hx⟩)
      refine hStepLift (ramStepWithin (spec := W) w RAMMacros.none T p c) _ _ corr hG fun st hst b' hSt => ?_
      have hN := hNext st hst
      cases st with
      | fault => exact False.elim hN
      | halt out c' => exact hSt
      | next c' =>
          dsimp only at hN
          cases hpc : p[c.pc]? with
          | none =>
              rw [hpc] at hN
              exact smFsGuardedShort_ramRunWithin_mono_fuel (by omega) hN hSt
          | some ins =>
              rw [hpc] at hN
              cases ins with
              | query ptr len outR outLen =>
                  exact smFsGuardedShort_ramRunWithin_mono_fuel (by omega) hN hSt
              | _ =>
                  exact smFsGuardedShort_ramRunWithin_mono_fuel (by omega) hN hSt

set_option maxHeartbeats 1200000 in
/-- **Hardware `SmFsGuardedShort` Theorem for `wrapSessFsGuardProg`:**
holds on **ALL** short answers `≤ mprimAnsBudget ℓ` / `≤ nAns` (even dishonest ones!), guaranteeing
that once `s7 = 1`, `wrapSessFsGuardProg` NEVER issues any non-`corr` `SessGA` query! -/
theorem wrapSessFsGuard_smFsGuardedShort {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let p := wrapSessFsGuardProg w p₀ postRev
    let postG : Option (List Bool × RAMCfg (r + 8)) → Bool → Prop := fun o corr' =>
      match o with
      | none => False
      | some (out, c') => out = [] ∨ (RAMDataFits w c'.data ∧ c'.data.regs s7 = if corr' then 1 else 0)
    ∀ (fuel qP qG₀ wP : ℕ) (corr : Bool) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      c.pc = c₀.pc + 13 →
      proj8Data c.data = c₀.data →
      RAMDataFits w c.data →
      c.queries ≤ c₀.queries →
      c.touched ⊆ c₀.touched →
      c.data.regs s6 ≤ 1 →
      c.data.regs s7 = (if corr then 1 else 0) →
      qP ≤ c₀.time →
      c.time ≤ c₀.time + 13 + 9 * qP + (if c.data.regs s6 = 0 then 0 else nIO + 60) →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀ →
      ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀ →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns postG corr
        (ramRunWithin (spec := W) w RAMMacros.none p T (T - c.time) c)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _ => False.elim hH
  | fuel + 1, qP, qG₀, wP, corr, c, c₀, hpc, hdata, hDF, hqLe, hTchSub, hs6Le, hs7Eq,
      hqPT, hPot, hH, hCan => by
      let W := MPrimGA ℓ Pt + SessGA ℓ
      let ansW := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      let p := wrapSessFsGuardProg w p₀ postRev
      let postG : Option (List Bool × RAMCfg (r + 8)) → Bool → Prop := fun o corr' =>
        match o with
        | none => False
        | some (out, c') => out = [] ∨ (RAMDataFits w c'.data ∧ c'.data.regs s7 = if corr' then 1 else 0)
      have hw0 : 0 < w := by omega
      have hw64 : 64 ≤ w := hwLo
      have hs7Le : c.data.regs s7 ≤ 1 := by rw [hs7Eq]; split_ifs <;> omega
      obtain ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ := hH
      have hNotFault0 : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH0 .fault hf
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe; apply hNotFault0
        simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt]
      have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hTimeC : c.time + 27 ≤ T := by split_ifs at hPot <;> omega
      by_cases hIsQ : ∃ ptr len outR outLen, p₀[c₀.pc]? = some (.query ptr len outR outLen)
      · rcases hIsQ with ⟨ptr, len, outR, outLen, hQ0⟩
        obtain ⟨q0, hPreCost0, hFA0, hBufOK, hLPos, hNwPos, hBsEnc, hDec, hStep0Ans⟩ :=
          ramStep0Query_exec hw0 hLawM hLawS hQ0 ⟨ht0, hq0, hs0, hm0, hPre0, hNextH0⟩ hCan
        let ptrV := c₀.data.regs ptr
        let L := c₀.data.regs len
        let outV := c₀.data.regs outR
        let nw := wordsFor w L
        have hPreCost0' : c₀.time + 1 + nw ≤ T₀ := hPreCost0
        let bs := unpackWords w c₀.data.mem ptrV L
        have hBSLen : bs.length = L := unpackWords_length hw0 c₀.data.mem ptrV L
        have hPtrInIco : ptrV ∈ Finset.Ico ptrV (ptrV + nw) := by
          have hNwPos' : 1 ≤ nw := hNwPos
          exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
        have hPtrTchOK : (insert ptrV c.touched).card ≤ S ∧ memOK (insert ptrV c.touched) := by
          obtain ⟨a0, ha0⟩ := hNE q0
          have h0 := hStep0Ans a0 ha0
          have hSub : insert ptrV c.touched ⊆
              c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                Finset.Ico outV (outV + (packBits w (BitCodec.encode (⟨q0, a0⟩ : Σ q', W.Range q'))).length) :=
            Finset.insert_subset
              (Finset.mem_union_left _ (Finset.mem_union_right _ hPtrInIco))
              (hTchSub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          exact ⟨(Finset.card_le_card hSub).trans h0.2.2.2.1, hMemSub _ _ hSub h0.2.2.2.2.1⟩
        let base := (13 + p₀.length + postRev.length + 2) + fsTrampStride * qCountAux (p₀.take c₀.pc)
        have hQTramp : p[base + 13]? = some (.query (emb8 ptr) (emb8 len) (emb8 outR) (emb8 outLen)) := by
          have hT13 := wrapSessFsGuardProg_getElem?_tramp (w := w) p₀ postRev hQ0 (j := 13) (by decide)
          simpa [p, base, fsGuardTrampoline] using hT13
        -- Shared query-arm continuation helper (handles MPrimGA, SessGA.corr, and uncorrupted non-corr SessGA)
        have hExecG13 : ∀ (c₁ : RAMCfg (r + 8)) (kEntry : ℕ) (isMPrim isCorr : Bool),
            PureExec w T S memOK p kEntry c c₁ →
            c₁.pc = base + 13 → c₁.time = c.time + kEntry →
            proj8Data c₁.data = c₀.data → RAMDataFits w c₁.data →
            c₁.queries = c.queries → c₁.touched = insert ptrV c.touched →
            c₁.data.regs s2 = (if isCorr then 2 else 0) →
            (isCorr = true → c₁.data.regs s5 = outV) →
            c₁.data.regs s6 = (if isMPrim then c.data.regs s6 else 1) →
            c₁.data.regs s7 = c.data.regs s7 →
            (isMPrim = true ↔ bs.head? = some false) →
            (isCorr = true → ∃ P, q0 = .inr (.inr P)) →
            (isCorr = false → ∀ P, q0 ≠ .inr (.inr P)) →
            (∀ sqL, q0 = .inr (.inl sqL) → corr = false) →
            c₁.time + 1 + nw ≤ T →
            (∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
              let ws := packBits w (BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q'))
              c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                (c₀.time + 1 + nw + ws.length) + 13 +
                  9 * (if isMPrim then qP + 1 else qP) +
                  (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60)) →
            SmFsGuardedShort (mprimAnsBudget ℓ) nAns postG corr
              (ramRunWithin (spec := W) w RAMMacros.none p T (T - c.time) c) := by
          intro c₁ kEntry isMPrim isCorr hEntry hpc1 ht1Eq hdata1 hDF1 hq1 hTch1 hs2_1 hs5_1 hs6_1 hs7_1
            hMP_iff hCorrQ hNotCorrQ hNonCorrFalse hPre1 hPotStep
          have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata1]; rfl
          have hMem1 : c₁.data.mem = c₀.data.mem := by rw [← hdata1]; rfl
          have hFuelEntry : kEntry + (T - c₁.time) = T - c.time := by omega
          have hFuel1 : T - c₁.time = (T - c₁.time - 1) + 1 := by omega
          rw [← hFuelEntry, hEntry.ramRunWithin (W := W), hFuel1]
          simp only [ramRunWithin, ramStepWithin_query_eq (hpc1 ▸ hQTramp) (by simpa [hReg1] using hPre1)
            (by simpa [hReg1] using hFA0) (by simpa [hMem1, hReg1] using hDec), bind_assoc]
          have hCont : ∀ (a : W.Range q0), ShortAnsAt W ansW q0 a →
              let nextCorr : Bool := match q0, a with
                | .inr (.inr _), a => corr || a.isSome
                | _, _ => corr
              let bits := BitCodec.encode (⟨q0, a⟩ : Σ q', W.Range q')
              let ws := packBits w bits
              Fits w bits.length ∧ Fits w (c₁.data.regs (emb8 outR) + ws.length) ∧
                c₁.time + 1 + wordsFor w (c₁.data.regs (emb8 len)) + ws.length ≤ T ∧
                SmFsGuardedShort (mprimAnsBudget ℓ) nAns postG nextCorr
                  (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1)
                    { pc := c₁.pc + 1
                      data := ⟨Function.update c₁.data.regs (emb8 outLen) bits.length,
                        writeWords c₁.data.mem (c₁.data.regs (emb8 outR)) ws⟩
                      time := c₁.time + 1 + wordsFor w (c₁.data.regs (emb8 len)) + ws.length
                      queries := c₁.queries + 1
                      touched := c₁.touched ∪
                        Finset.Ico (c₁.data.regs (emb8 ptr)) (c₁.data.regs (emb8 ptr) + wordsFor w (c₁.data.regs (emb8 len))) ∪
                        Finset.Ico (c₁.data.regs (emb8 outR)) (c₁.data.regs (emb8 outR) + ws.length) }) := by
            intro a haS nextCorr bits ws
            obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a haS
            let c₀' : RAMCfg r :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem outV ws⟩
                time := c₀.time + 1 + nw + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
            let c₁' : RAMCfg (r + 8) :=
              { pc := c₁.pc + 1
                data := ⟨Function.update c₁.data.regs (emb8 outLen) bits.length, writeWords c₁.data.mem outV ws⟩
                time := c₁.time + 1 + nw + ws.length
                queries := c₁.queries + 1
                touched := c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) }
            have hPotA := hPotStep a haS
            have hc1'TimeRet : c₁'.time + (if isCorr then 9 else 3) ≤ T := by
              have ht0'' : c₀.time + 1 + nw + ws.length ≤ T₀ := ht0'
              have hPotA' : c₁.time + 1 + nw + ws.length + (if isCorr then 9 else 3) ≤
                  (c₀.time + 1 + nw + ws.length) + 13 +
                    9 * (if isMPrim then qP + 1 else qP) +
                    (if (if isMPrim then c.data.regs s6 else 1) = 0 then 0 else nIO + 60) := hPotA
              dsimp only [c₁']
              split_ifs at hPotA' ⊢ <;> omega
            have hF1 : Fits w bits.length ∧ Fits w (c₁.data.regs (emb8 outR) + ws.length) := by
              rw [hReg1]; exact ⟨hFitBits, hFitOut⟩
            have hT1 : c₁.time + 1 + wordsFor w (c₁.data.regs (emb8 len)) + ws.length ≤ T := by
              rw [hReg1]; dsimp only [c₁', nw, L] at hc1'TimeRet; split_ifs at hc1'TimeRet <;> omega
            refine ⟨hF1.1, hF1.2, hT1, ?_⟩
            have hTch1Sub : c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ⊆ c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) := by
              rw [hTch1]
              exact Finset.union_subset
                (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco) (hTchSub.trans Finset.subset_union_left))
                Finset.subset_union_right
            have hTch1'Sub : c₁'.touched ⊆ c₀'.touched := Finset.union_subset_union_left hTch1Sub
            have hTch1'S : c₁'.touched.card ≤ S := (Finset.card_le_card hTch1'Sub).trans hTch0'S
            have hTch1'M : memOK c₁'.touched := hMemSub _ _ hTch1'Sub hTch0'M
            have hdata1' : proj8Data c₁'.data = c₀'.data := by
              dsimp only [proj8Data, c₁', c₀']; congr 1
              · funext j
                by_cases hj : j = outLen
                · subst hj; simp [Function.update]
                · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h); simp [Function.update, hj, hne, hReg1]
              · rw [hMem1]
            have hDF1' : RAMDataFits w c₁'.data := by
              refine ⟨fun i => ?_, (ramDataFits_writeWords hDF1.1 hDF1.2 outV (fun u hu => packBits_mem_lt _ hu)).2⟩
              by_cases hi : i = emb8 outLen
              · subst hi; simpa [c₁', Function.update, bits] using hFitBits
              · simp [c₁', Function.update, hi, hDF1.1]
            have hNeO : ∀ (k : ℕ) (hk : k < 8), (⟨r + k, by omega⟩ : Fin (r + 8)) ≠ emb8 outLen :=
              fun k hk => (emb8_ne_hi outLen k hk).symm
            have hs2_1' : c₁'.data.regs s2 = c₁.data.regs s2 := by simp [c₁', s2, Function.update_of_ne (hNeO 2 (by decide))]
            have hs6_1' : c₁'.data.regs s6 = c₁.data.regs s6 := by simp [c₁', s6, Function.update_of_ne (hNeO 6 (by decide))]
            have hs7_1' : c₁'.data.regs s7 = c₁.data.regs s7 := by simp [c₁', s7, Function.update_of_ne (hNeO 7 (by decide))]
            have hRetStep : ∃ (kRet : ℕ) (c₂ : RAMCfg (r + 8)),
                PureExec w T S memOK p kRet c₁' c₂ ∧
                c₂.pc = (c₀.pc + 1) + 13 ∧ c₂.time ≤ c₁'.time + (if isCorr then 9 else 3) ∧
                c₂.time = c₁'.time + kRet ∧ c₂.queries = c₁'.queries ∧ c₂.touched ⊆ c₀'.touched ∧
                proj8Data c₂.data = c₀'.data ∧ c₂.data.regs s6 = c₁.data.regs s6 ∧
                c₂.data.regs s7 = (if nextCorr then 1 else 0) ∧ RAMDataFits w c₂.data := by
              cases hIsC : isCorr
              · simp only [hIsC, Bool.false_eq_true, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
                obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                  fsGuard_trampReturn_fast (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hw64 hQ0
                    (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                    hTch1'S hTch1'M hc1'TimeRet
                have hNCEq : nextCorr = corr := by
                  dsimp only [nextCorr]
                  rcases q0 with _ | (_ | party)
                  · rfl
                  · rfl
                  · exact absurd rfl (hNotCorrQ hIsC party)
                exact ⟨3, c₂, hExecR, by omega, by omega, ht2, hq2, hTch2 ▸ hTch1'Sub,
                  hData2.trans hdata1', hs6_2.trans hs6_1', by rw [hs7_2, hs7_1', hs7_1, hs7Eq, hNCEq], hDF2⟩
              · simp only [hIsC, ↓reduceIte] at hs2_1 hc1'TimeRet ⊢
                obtain ⟨P, hq0P⟩ := hCorrQ hIsC
                have hBitsPos : 1 ≤ bits.length := by
                  subst hq0P; let aOpt : Option (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) := a; change 1 ≤ (true :: true :: (match P with | .A => false | .B => true) :: BitCodec.encode aOpt).length; simp
                have hWsPos : 1 ≤ ws.length := by
                  dsimp only [ws]; rw [packBits_length hw0, wordsFor_eq_sub_div_succ hw0 hBitsPos]
                  exact Nat.succ_le_succ (Nat.zero_le _)
                have hOutInTch : outV ∈ c₁'.touched :=
                  Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
                have hs5_1' : c₁'.data.regs s5 = outV :=
                  (show c₁'.data.regs s5 = c₁.data.regs s5 by
                    simp [c₁', s5, Function.update_of_ne (hNeO 5 (by decide))]).trans (hs5_1 hIsC)
                have hInsOut : insert (c₁'.data.regs s5) c₁'.touched = c₁'.touched :=
                  Finset.insert_eq_of_mem (hs5_1' ▸ hOutInTch)
                obtain ⟨c₂, hExecR, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                  fsGuard_trampReturn_corr (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                    (c := c₁') (by dsimp [c₁']; rw [hpc1]) (hs2_1'.trans hs2_1) hDF1'
                    (by rw [hInsOut]; exact hTch1'S) (by rw [hInsOut]; exact hTch1'M) hc1'TimeRet
                have hMemOut : c₁'.data.mem (c₁'.data.regs s5) = ws.getD 0 0 := by
                  rw [hs5_1']; dsimp only [c₁']
                  change writeWords c₁.data.mem outV ws (outV + 0) = ws.getD 0 0
                  rw [writeWords_in c₁.data.mem outV ws 0 hWsPos]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hWsPos]
                have hS7Match : c₂.data.regs s7 = if nextCorr then 1 else 0 := by
                  rw [hs7_2, hs7_1', hs7_1, hs7Eq, hMemOut]
                  subst hq0P
                  have hA8 := sess_corr_resp_and_eight_eq (Pt := Pt) (ℓ := ℓ) (by omega : 4 ≤ w) P a
                  dsimp only [ws, bits, nextCorr]
                  rw [hA8]
                  rcases Bool.eq_false_or_eq_true a.isSome with hS | hS <;> cases corr <;> simp [hS]
                exact ⟨_, c₂, hExecR, by omega, by split_ifs at ht2 ⊢ <;> omega, ht2, hq2,
                  (by rw [hTch2, hInsOut]; exact hTch1'Sub), hData2.trans hdata1', hs6_2.trans hs6_1', hS7Match, hDF2⟩
            obtain ⟨kRet, c₂, hExecR, hpc2, ht2Le, ht2Eq, hq2, hTch2Sub, hData2, hs6_2, hs7_2, hDF2⟩ := hRetStep
            have hHeadBool : (bs.head? == some false) = isMPrim := by
              cases hMP : isMPrim <;> simp [hMP] at hMP_iff ⊢ <;> exact hMP_iff
            have hNH0'' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel
                (if isMPrim then qP + 1 else qP)
                (if !isMPrim then qG₀ + 1 else qG₀)
                (if isMPrim then wP + (nw + ws.length) else wP) c₀' := by
              rw [← hHeadBool]; exact hNH0'
            have hPot2 : c₂.time ≤ c₀'.time + 13 + 9 * (if isMPrim then qP + 1 else qP) +
                (if c₂.data.regs s6 = 0 then 0 else nIO + 60) := by
              rw [hs6_2, hs6_1]; dsimp only [c₁', c₀', ws, bits] at ht2Le ⊢; dsimp only [ws, bits] at hPotA; omega
            have hFlat2 := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
              fuel (if isMPrim then qP + 1 else qP) 0 (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (nw + ws.length) else wP)
              hpc2 hData2 hDF2 (by dsimp [c₁', c₀'] at hq2 ⊢; omega) hTch2Sub
              (by rw [hs6_2, hs6_1]; split_ifs <;> omega) (by rw [hs7_2]; split_ifs <;> omega) (Nat.zero_le _)
              (by dsimp [c₀']; split_ifs <;> omega) hPot2 hNH0'' hNC0').1
            have hIH := wrapSessFsGuard_smFsGuardedShort (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
              fuel (if isMPrim then qP + 1 else qP) (if !isMPrim then qG₀ + 1 else qG₀)
              (if isMPrim then wP + (nw + ws.length) else wP) nextCorr
              hpc2 hData2 hDF2 (by dsimp [c₁', c₀'] at hq2 ⊢; omega) hTch2Sub
              (by rw [hs6_2, hs6_1]; split_ifs <;> omega) hs7_2
              (by dsimp [c₀']; split_ifs <;> omega) hPot2 hNH0'' hNC0'
            have hFuelRet : kRet + (T - c₁.time - 1 - kRet) = T - c₁.time - 1 := by
              dsimp only [c₁'] at ht2Eq; omega
            have hEqC1' :
                ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1) c₁' =
                ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1 - kRet) c₂ := by
              nth_rw 1 [← hFuelRet]
              exact hExecR.ramRunWithin (W := W)
            have hG2 := smFsGuardedShort_ramRunWithin_mono_fuel
              (by dsimp only [c₁'] at ht2Eq; omega : T - c₂.time ≤ T - c₁.time - 1 - kRet) hFlat2 hIH
            simp only [hReg1]
            change SmFsGuardedShort (mprimAnsBudget ℓ) nAns postG nextCorr
              (ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time - 1) c₁')
            rw [hEqC1']; exact hG2
          rw [smFsGuardedShort_query_bind_iff]
          rcases q0 with mp | (sqL | P)
          · intro a ha
            obtain ⟨hF1, hF2, hT1, hG⟩ := hCont a ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) mp a).2 ha)
            dsimp only at hF1 hF2 hT1 hG ⊢
            simp +zetaHave only [hF1, hF2, and_self, hT1, ↓reduceIte, pure_bind]
            exact hG
          · have hF : corr = false := hNonCorrFalse sqL rfl
            refine ⟨hF, fun a ha => ?_⟩
            obtain ⟨hF1, hF2, hT1, hG⟩ := hCont a ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) (Sum.inl sqL) a).2 ha)
            dsimp only at hF1 hF2 hT1 hG ⊢
            simp +zetaHave only [hF1, hF2, and_self, hT1, ↓reduceIte, pure_bind]
            simpa [hF] using hG
          · intro a ha
            obtain ⟨hF1, hF2, hT1, hG⟩ := hCont a ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) (Sum.inr P) a).2 ha)
            dsimp only at hF1 hF2 hT1 hG ⊢
            simp +zetaHave only [hF1, hF2, and_self, hT1, ↓reduceIte, pure_bind]
            exact hG
        -- Dispatch the 4 query arms + 2nd-SessGA abort!
        rcases hBufOK with ⟨pq, hEq⟩ | ⟨sq, hSqLen, _, hEq⟩
        · have hq0Eq : q0 = .inl pq := by
            have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inl pq) := by exact hBsEnc.symm.trans hEq
            have hD1 := hDec; rw [hBsEnc, this] at hD1
            have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inl pq)) = some (.inl pq, []) := by
              change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
                (fun (x, r) => (Sum.inl x, r)) = some (.inl pq, [])
              have hDE := hLawM pq []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
            rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
          have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 0 := by
            rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, hs6_1, hs7_1, hDF1⟩ :=
            fsGuard_trampEntry_mprim (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
              hpc hDF hBit0 (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
          exact hExecG13 c₁ 6 true false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
            (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun _ => rfl, fun _ => rfl⟩) (by simp)
            (fun _ P h => by rw [hq0Eq] at h; cases h) (fun sqL h => by rw [hq0Eq] at h; cases h)
            (by split_ifs at hPot <;> omega) (fun _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs at hPot ⊢ <;> omega)
        · have hBit0 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 1) = 1 := by
            rw [hMemEq, hRegEq]; exact mem_and_one_eq_of_unpackWords_cons hw0 hEq
          have hLLeNIO : L ≤ nIO + 1 := by
            have : L = (true :: BitCodec.encode sq).length := by rw [← hBSLen]; exact congrArg List.length hEq
            simp only [List.length_cons] at this; omega
          by_cases hs6Zero : c.data.regs s6 = 0
          · cases hSq : sq with
            | inr P =>
                have hq0Eq : q0 = .inr (.inr P) := by
                  have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inr (.inr P)) := by
                    exact hBsEnc.symm.trans (by rw [hSq] at hEq; exact hEq)
                  have hD1 := hDec; rw [hBsEnc, this] at hD1
                  have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inr (.inr P))) =
                      some (.inr (.inr P), []) := by
                    change (BitCodec.decode (α := (SessGA ℓ).Domain)
                        (BitCodec.encode (α := (SessGA ℓ).Domain) (Sum.inr P))).map
                      (fun (x, r) => (Sum.inr x, r)) = some (.inr (.inr P), [])
                    have hDE := hLawS (Sum.inr P) []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
                  rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
                have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: true :: BitCodec.encode P := by
                  rw [hSq] at hEq; exact hEq
                have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2 := by
                  rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
                obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, hs5_1, hs6_1, hs7_1, hDF1⟩ :=
                  fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                    hpc hDF hBit0 (Or.inr hBit1) hs6Zero
                    (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                simp only [hBit1, decide_true, Bool.not_true, Bool.false_and, ↓reduceIte] at hEntry hpc1 ht1 hs2_1 hs5_1
                exact hExecG13 c₁ 13 false true hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                  (by rw [hTch1, hRegEq ptr]) hs2_1 (fun _ => (hs5_1 trivial).trans (hRegEq outR)) hs6_1 hs7_1
                  (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩) (fun _ => ⟨P, hq0Eq⟩) (by simp) (fun sqL h => by rw [hq0Eq] at h; cases h)
                  (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                  (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
            | inl sqL =>
                have hq0Eq : q0 = .inr (.inl sqL) := by
                  have : BitCodec.encode q0 = BitCodec.encode (α := W.Domain) (.inr (.inl sqL)) := by
                    exact hBsEnc.symm.trans (by rw [hSq] at hEq; exact hEq)
                  have hD1 := hDec; rw [hBsEnc, this] at hD1
                  have hD2 : BitCodec.decode (α := W.Domain) (BitCodec.encode (α := W.Domain) (.inr (.inl sqL))) =
                      some (.inr (.inl sqL), []) := by
                    change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode (Sum.inl sqL))).map
                      (fun (x, r) => (Sum.inr x, r)) = some (.inr (.inl sqL), [])
                    have hDE := hLawS (Sum.inl sqL) []; simp only [List.append_nil] at hDE; rw [hDE]; rfl
                  rw [hD2] at hD1; exact (Prod.mk.inj (Option.some.inj hD1)).1.symm
                have hEq2 : unpackWords w c₀.data.mem ptrV L = true :: false :: BitCodec.encode sqL := by
                  rw [hSq] at hEq; exact hEq
                have hBit1 : (c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 0 := by
                  rw [hMemEq, hRegEq]; exact mem_and_two_eq_of_unpackWords_cons2 (by omega) hEq2
                by_cases hs7Zero : c.data.regs s7 = 0
                · have hCorrF : corr = false := by
                    cases corr
                    · rfl
                    · simp only [↓reduceIte] at hs7Eq; omega
                  obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, hs2_1, _, _, hs6_1, hs7_1, hDF1⟩ :=
                    fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                      hpc hDF hBit0 (Or.inl hBit1) hs6Zero
                      (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                  have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
                  have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = false := by rw [hs7Zero]; decide
                  simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1 hs2_1
                  exact hExecG13 c₁ 12 false false hEntry hpc1 ht1 (hData1.trans hdata) hDF1 hq1
                    (by rw [hTch1, hRegEq ptr]) hs2_1 (by simp) hs6_1 hs7_1 (by dsimp only [bs, ptrV, L]; rw [hEq]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩) (by simp)
                    (fun _ P h => by rw [hq0Eq] at h; cases h) (fun _ _ => hCorrF)
                    (by simp only [hs6Zero, ↓reduceIte] at hPot; omega)
                    (fun _ _ => by simp only [hs6Zero, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢; omega)
                · -- Arm 4: `s7 ≠ 0`: zero-query `fsGuard_noneSynth_exec`!
                  obtain ⟨c₁, hEntry, hpc1, ht1, hq1, hTch1, hData1, _, hs3_1, _, hs6_1, hs7_1, hDF1⟩ :=
                    fsGuard_trampEntry_sessFirst (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                      hpc hDF hBit0 (Or.inl hBit1) hs6Zero
                      (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
                  have hIC : decide ((c.data.mem (c.data.regs (emb8 ptr)) &&& 2) = 2) = false := by rw [hBit1]; decide
                  have hSk : (!false && decide (c.data.regs s7 ≠ 0)) = true := by simpa using hs7Zero
                  simp only [hIC, hSk, Bool.false_eq_true, ↓reduceIte] at hEntry hpc1 ht1
                  subst hq0Eq
                  let a0 : W.Range (.inr (.inl sqL)) :=
                  smDefaultResp (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)
                  have ha0 : ShortAnsAt W ansW (.inr (.inl sqL)) a0 :=
                    shortAnsAt_mprimSess_nonCorr_none (Pt := Pt) hnAns1 sqL
                  obtain ⟨hFitBits, hFitOut, ht0', hTch0'S, hTch0'M, hNH0', hNC0'⟩ := hStep0Ans a0 ha0
                  have hEncNone : BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q') = bs ++ [false] := by
                    rw [encode_mprimSess_nonCorr_none (Pt := Pt) sqL, ← hSq, ← hEq]
                  have hBitsLen : (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')).length = L + 1 := by
                    rw [hEncNone, List.length_append, hBSLen]; rfl
                  have hWsEq : packBits w (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')) =
                      packBits w (bs ++ [false]) := congrArg (packBits w) hEncNone
                  have hWsLen : (packBits w (bs ++ [false])).length = wordsFor w (L + 1) := by
                    rw [packBits_length hw0, List.length_append, hBSLen]; rfl
                  have hData1' : proj8Data c₁.data = c₀.data := hData1.trans hdata
                  have hReg1 : ∀ j : Fin r, c₁.data.regs (emb8 j) = c₀.data.regs j := fun j =>
                    congrFun (congrArg RAMData.regs hData1') j
                  have hMem1 : c₁.data.mem = c₀.data.mem := congrArg RAMData.mem hData1'
                  have hTchCapSub : c₁.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                      Finset.Ico outV (outV + wordsFor w (L + 1)) ⊆
                      c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                        Finset.Ico outV (outV + (packBits w (BitCodec.encode
                          (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))).length) := by
                    rw [hWsEq, hWsLen, hTch1, hRegEq]
                    exact Finset.union_subset_union_left (Finset.union_subset
                      (Finset.insert_subset (Finset.mem_union_right _ hPtrInIco)
                        (hTchSub.trans Finset.subset_union_left)) Finset.subset_union_right)
                  have h8NwLe : 8 * nw ≤ nIO + 8 := by
                    have hNwEq := wordsFor_eq_sub_div_succ hw0 hLPos
                    have hMulDiv : 8 * ((c₀.data.regs len - 1) / w) ≤ c₀.data.regs len - 1 :=
                      (Nat.mul_le_mul_right _ (by omega : 8 ≤ w)).trans (Nat.mul_div_le (c₀.data.regs len - 1) w)
                    dsimp only [nw, L] at hNwEq hLLeNIO ⊢; rw [hNwEq]; omega
                  have hTimeNS : c₁.time + 8 * nw + 26 ≤ T := by
                    simp only [hs6Zero, ↓reduceIte] at hPot; omega
                  have hTramp : ∀ j < fsTrampStride, p[base + j]? =
                      (fsGuardTrampoline w (13 + p₀.length + postRev.length) base (13 + c₀.pc + 1)
                        ptr len outR outLen)[j]? :=
                    fun j hj => wrapSessFsGuardProg_getElem?_tramp p₀ postRev hQ0 hj
                  obtain ⟨kNS, c₂, hkNS, hExecNS, hpc2, ht2, hq2, hTch2, hData2, hs6_2, hs7_2, hDF2⟩ :=
                    fsGuard_noneSynth_exec hTramp hMemSub hwLo hwHi (c := c₁) hpc1 hs3_1 hDF1
                      (by rw [hReg1]; exact hLPos)
                      (by rw [hReg1, hReg1]; exact hFA0)
                      (by rw [hReg1]; exact hBitsLen ▸ hFitBits)
                      (by rw [hReg1, hReg1, ← hWsLen, ← hWsEq]; exact hFitOut)
                      (by simp only [hReg1]; exact (Finset.card_le_card hTchCapSub).trans hTch0'S)
                      (by simp only [hReg1]; exact hMemSub _ _ hTchCapSub hTch0'M)
                      (by simp only [hReg1]; exact hTimeNS)
                  rw [hReg1] at hkNS
                  let c₀' : RAMCfg r :=
                    { pc := c₀.pc + 1
                      data := ⟨Function.update c₀.data.regs outLen (L + 1),
                        writeWords c₀.data.mem outV (packBits w (bs ++ [false]))⟩
                      time := c₀.time + 1 + nw + (packBits w (bs ++ [false])).length
                      queries := c₀.queries + 1
                      touched := c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                        Finset.Ico outV (outV + (packBits w (bs ++ [false])).length) }
                  have hC₀'Eq : c₀' = ⟨c₀.pc + 1,
                      ⟨Function.update c₀.data.regs outLen
                        (BitCodec.encode (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')).length,
                        writeWords c₀.data.mem outV (packBits w (BitCodec.encode
                          (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q')))⟩,
                      c₀.time + 1 + nw + (packBits w (BitCodec.encode
                        (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))).length,
                      c₀.queries + 1,
                      c₀.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪
                        Finset.Ico outV (outV + (packBits w (BitCodec.encode
                          (⟨.inr (.inl sqL), a0⟩ : Σ q', W.Range q'))).length)⟩ := by
                    simp [c₀', hBitsLen, hWsEq]
                  have hData2' : proj8Data c₂.data = c₀'.data := by
                    rw [hData2]; dsimp only [RAMData.set, c₀']; rw [hData1, hdata, hMem1, hReg1, hReg1, hReg1]
                  have hTch2' : c₂.touched ⊆ c₀'.touched := by
                    dsimp only [c₀', bs, ptrV, outV, nw, L] at hWsLen hTchCapSub ⊢
                    rw [hReg1, hReg1, hReg1, hMem1] at hTch2
                    rw [hWsLen] at hTch2 ⊢
                    rw [hWsEq, hWsLen] at hTchCapSub
                    exact hTch2.trans hTchCapSub
                  have hBsH : ((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) = false := by
                    rw [hEq2]; rfl
                  have hNH0'' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP (qG₀ + 1) wP c₀' := by
                    rw [hC₀'Eq]
                    simpa only [hBsH, Bool.false_eq_true, Bool.not_false, ↓reduceIte, ptrV, outV, nw, L] using hNH0'
                  have hNC0'' : ramCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀ ansW fuel c₀' := by
                    rw [hC₀'Eq]; exact hNC0'
                  have hPot2 : c₂.time ≤ c₀'.time + 13 + 9 * qP + (if c₂.data.regs s6 = 0 then 0 else nIO + 60) := by
                    rw [hs6_2, hs6_1]; simp only [hs6Zero, Nat.one_ne_zero, ↓reduceIte] at hPot ⊢
                    dsimp only [c₀', nw, L] at h8NwLe ⊢; omega
                  have hAll := hEntry.trans hExecNS
                  have hFuelAll : 13 + kNS + (T - c₂.time) = T - c.time := by
                    dsimp only [nw, L] at hTimeNS; omega
                  rw [← hFuelAll, hAll.ramRunWithin (W := W)]
                  exact wrapSessFsGuard_smFsGuardedShort (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
                    fuel qP (qG₀ + 1) wP corr (by dsimp only [c₀']; omega) hData2' hDF2 (by dsimp only [c₀']; omega) hTch2'
                    (le_of_eq (hs6_2.trans hs6_1)) (by rw [hs7_2, hs7_1]; exact hs7Eq)
                    (by dsimp only [c₀']; omega) hPot2 hNH0'' hNC0''
          · -- 2nd `SessGA` (`s6 = 1`): zero-query abort stub returning `some ([], c_ab)`!
            obtain ⟨c₁, hEntry, hpc1, ht1, _, _⟩ :=
              fsGuard_trampEntry_sessAbort (w := w) (T := T) (S := S) (postRev := postRev) (memOK := memOK) hMemSub hw64 hQ0
                hpc hDF hBit0 hs6Zero (by rw [hRegEq ptr]; exact hPtrTchOK.1) (by rw [hRegEq ptr]; exact hPtrTchOK.2) (by omega)
            have hAb0 : p[13 + p₀.length + postRev.length]? = some (.const s0 0) := by
              simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 0) (by decide)
            have hAb1 : p[13 + p₀.length + postRev.length + 1]? = some (.halt s0 s0) := by
              simpa [p, fsGuardAbortStub] using wrapSessFsGuardProg_getElem?_abort (w := w) p₀ postRev (j := 1) (by decide)
            have hFuelAb : 8 + (T - c.time - 8) = T - c.time := by omega
            rw [← hFuelAb, hEntry.ramRunWithin (W := W)]
            have hAbEq := abortStub_ramRunWithin (W := W) (w := w) (T := T) (fuel := T - c.time - 8)
              hAb0 hAb1 hpc1 (by split_ifs at hPot; omega) (by omega)
            rw [hAbEq]
            exact Or.inl rfl
      · -- Non-query instruction
        have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
        have hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T := by
          intro ins hins
          have hPre0 : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver; apply hNotFault0; simp [ramStepWithin, hins, hOver, supportAnsAt]
          split_ifs at hPot <;> omega
        have hCls := nonQueryStep_classify (postRev := postRev) hpc hdata hDF hTchSub hLt hNoQ hNotFault0 hTimeStep
        have hFuelEq : T - c.time = (T - c.time - 1) + 1 := by omega
        obtain ⟨_, hNextC0⟩ := hCan
        rw [hFuelEq]
        rcases hCls with ⟨c', c₀', hSt1, hSt0, hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ |
            ⟨out, c', c₀', hSt1, hSt0, hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ |
            ⟨m, f, f₀, hSt1, hSt0, hRelV⟩
        · simp only [ramRunWithin, hSt1, pure_bind]
          have hMem0 : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by rw [hSt0]; simp [supportAnsAt]
          have hNH0 := hNextH0 (.next c₀') hMem0
          have hNC0 := hNextC0 (.next c₀') hMem0
          dsimp only at hNH0
          have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP c₀' := by
            rw [hpc0] at hNH0
            cases hIns : p₀[c₀.pc] with
            | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
            | _ => simpa [hIns] using hNH0
          have hPot' : c'.time ≤ c₀'.time + 13 + 9 * qP + (if c'.data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6']; split_ifs at hPot ⊢ <;> omega
          have hFlat' := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel qP 0 qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega) (Nat.zero_le _)
            (by omega) hPot' hNH0' hNC0).1
          exact smFsGuardedShort_ramRunWithin_mono_fuel (by omega : T - c'.time ≤ T - c.time - 1) hFlat'
            (wrapSessFsGuard_smFsGuardedShort hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
              fuel qP qG₀ wP corr hpc' hdata' hDF' (by omega) hTch' (by omega) (hs7'.trans hs7Eq)
              (by omega) hPot' hNH0' hNC0)
        · simp only [ramRunWithin, hSt1, pure_bind]
          exact Or.inr ⟨hDF', hs7'.trans hs7Eq⟩
        · simp only [ramRunWithin, hSt1, bind_assoc, pure_bind]
          intro v
          have hMem0 : RAMStep.next (f₀ v) ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt], by simp⟩
          have hNH0 := hNextH0 (.next (f₀ v)) hMem0
          have hNC0 := hNextC0 (.next (f₀ v)) hMem0
          dsimp only at hNH0
          have hNH0' : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG₀ wP (f₀ v) := by
            rw [hpc0] at hNH0
            cases hIns : p₀[c₀.pc] with
            | query a b d e => exact absurd (hIns ▸ hpc0) (hNoQ a b d e)
            | _ => simpa [hIns] using hNH0
          obtain ⟨hpc', hdata', hDF', hq1', hq0', ht1', ht0', hTch', _, hs6', hs7'⟩ := hRelV v
          have hPot' : (f v).time ≤ (f₀ v).time + 13 + 9 * qP + (if (f v).data.regs s6 = 0 then 0 else nIO + 60) := by
            rw [hs6']; split_ifs at hPot ⊢ <;> omega
          have hFlat' := (wrapSessFsGuard_haltsFlat_and_canon (postRev := postRev) hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
            fuel qP 0 qG₀ wP hpc' hdata' hDF' (by omega) hTch' (by omega) (by omega) (Nat.zero_le _)
            (by omega) hPot' hNH0' hNC0).1
          exact smFsGuardedShort_ramRunWithin_mono_fuel (by omega : T - (f v).time ≤ T - c.time - 1) hFlat'
            (wrapSessFsGuard_smFsGuardedShort hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub
              fuel qP qG₀ wP corr hpc' hdata' hDF' (by omega) hTch' (by omega) (hs7'.trans hs7Eq)
              (by omega) hPot' hNH0' hNC0)

private theorem flatAbortLongQueries_liftM_probComp {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {α β : Type} (n : ℕ) (dflt : β) (m : ProbComp α) (k : α → OracleComp (unifSpec + G) β) :
    flatAbortLongQueries n dflt ((liftM m : OracleComp (unifSpec + G) α) >>= k) =
      (liftM m : OracleComp (unifSpec + G) α) >>= fun a => flatAbortLongQueries n dflt (k a) := by
  induction m using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u f ih =>
      change flatAbortLongQueries n dflt
        ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + G) α) >>= k) =
        (OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + G) α) >>= fun a => flatAbortLongQueries n dflt (k a)
      simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
      exact bind_congr fun v => ih v

private theorem simulateQ_query_fg {ι : Type} {W : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (so : QueryImpl W m) (t : W.Domain) :
    simulateQ so (query (spec := W) t) = so t := by
  simp [OracleSpec.query]

private theorem guardPostCorrSm_liftM_probComp {St Msg Coins C α β : Type}
    (corr : Bool) (m : ProbComp α)
    (k : α → OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) β) :
    (simulateQ (guardPostCorrSmStep (St := St) (Msg := Msg) (Coins := Coins) (C := C))
      ((liftM m : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= k)).run' corr =
    (liftM m : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= fun a =>
      (simulateQ (guardPostCorrSmStep (St := St) (Msg := Msg) (Coins := Coins) (C := C)) (k a)).run' corr := by
  induction m using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u f ih =>
      change (simulateQ guardPostCorrSmStep
        ((OracleSpec.query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) (.inl u) :
          OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= k)).run' corr =
        (OracleSpec.query (spec := unifSpec + CryptoGames.SM.spec St Msg Coins C) (.inl u) :
          OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) (Fin (u + 1))) >>=
          fun v => (liftM (f v) : OracleComp (unifSpec + CryptoGames.SM.spec St Msg Coins C) α) >>= fun a =>
            (simulateQ guardPostCorrSmStep (k a)).run' corr
      simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_query, guardPostCorrSmStep,
        OracleQuery.input_query, OracleQuery.cont_query, StateT.run_lift,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      exact bind_congr fun v => by simpa [StateT.run'_eq, map_eq_bind_pure_comp] using ih v

private theorem simulateQ_restrictAnsAt_liftM_probComp_congr {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α β : Type} (m : ProbComp α)
    (f g : α → OracleComp (unifSpec + W) β)
    (h : ∀ a ∈ support m,
      simulateQ (restrictAnsAt (spec := W) ansW) (f a) =
      simulateQ (restrictAnsAt (spec := W) ansW) (g a)) :
    simulateQ (restrictAnsAt (spec := W) ansW) ((liftM m : OracleComp (unifSpec + W) α) >>= f) =
    simulateQ (restrictAnsAt (spec := W) ansW) ((liftM m : OracleComp (unifSpec + W) α) >>= g) := by
  induction m using OracleComp.inductionOn with
  | pure a => exact h a (by simp)
  | query_bind u k ih =>
      change simulateQ (restrictAnsAt (spec := W) ansW)
        ((OracleSpec.query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (Fin (u + 1))) >>=
          fun v => (liftM (k v) : OracleComp (unifSpec + W) α) >>= f) =
        simulateQ (restrictAnsAt (spec := W) ansW)
        ((OracleSpec.query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (Fin (u + 1))) >>=
          fun v => (liftM (k v) : OracleComp (unifSpec + W) α) >>= g)
      simp only [simulateQ_bind, restrictAnsAt, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine bind_congr fun v => ?_
      rw [← simulateQ_bind, ← simulateQ_bind]
      exact ih v fun a ha => h a (by rw [mem_support_bind_iff]; exact ⟨v, by simp, ha⟩)

/-- **Bridge from Hardware `SmFsGuardedShort` to `guardPostCorrSm` Equivalence (`eqOnAnsAt`):**
any `oa` satisfying `SmFsGuardedShort ansP nAns (fun _ _ => True) false oa`, simulated with any
short-answering `prim`, agrees identically with `guardPostCorrSm` on all `SessGA ℓ` answers `≤ nAns`! -/
theorem eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort {ιP : Type} {Prim : OracleSpec ιP} {ℓ : ℕ}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {nIO nAns : ℕ} {α : Type} {dflt : α}
    (prim : QueryImpl Prim ProbComp)
    (hPrim : ∀ q a, a ∈ support (prim q) → ShortAnsAt Prim ansP q a)
    (oa : OracleComp (unifSpec + (Prim + SessGA ℓ)) α)
    (hG : SmFsGuardedShort ansP nAns (fun _ _ => True) false oa) :
    eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
      (guardPostCorrSm (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) oa)))
      (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) oa)) := by
  have go : ∀ (corr : Bool) (c : OracleComp (unifSpec + (Prim + SessGA ℓ)) α),
      SmFsGuardedShort ansP nAns (fun _ _ => True) corr c →
      simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns))
        ((simulateQ guardPostCorrSmStep
          (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) c))).run' corr) =
      simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns))
        (flatAbortLongQueries nIO dflt (simulateQ (simPrimAdv prim (SessGA ℓ)) c)) := by
    intro corr c
    induction c using OracleComp.inductionOn generalizing corr with
    | pure a => intro _; simp [flatAbortLongQueries, StateT.run'_eq]
    | query_bind q k ih =>
        intro hC
        rcases q with u | (mp | (sq | P))
        · simp only [simulateQ_bind, simPrimAdv, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, flatAbortLongQueries, OracleComp.construct_query_bind,
            StateT.run'_eq, StateT.run_bind, guardPostCorrSmStep, StateT.run_lift,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
            simulateQ_query_fg, restrictAnsAt]
          exact bind_congr fun v => by
            simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using ih v corr (hC v)
        · rw [simulateQ_bind, simulateQ_query]
          simp only [simPrimAdv, OracleQuery.input_query, OracleQuery.cont_query, id_map]
          rw [flatAbortLongQueries_liftM_probComp, guardPostCorrSm_liftM_probComp]
          exact simulateQ_restrictAnsAt_liftM_probComp_congr (prim mp) _ _
            fun a ha => ih a corr (hC a (hPrim mp a ha))
        · rw [smFsGuardedShort_query_bind_iff] at hC
          obtain ⟨hF, hK⟩ := hC
          subst hF
          rw [simulateQ_bind, simulateQ_query]
          simp only [simPrimAdv, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            flatAbortLongQueries, OracleComp.construct_query_bind]
          split_ifs with hLen
          · simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_query,
              guardPostCorrSmStep, OracleQuery.input_query, OracleQuery.cont_query,
              StateT.run_get, StateT.run_lift, Bool.false_eq_true, ↓reduceIte,
              map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
              simulateQ_query_fg, restrictAnsAt]
            exact bind_congr fun a => by
              simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using
                ih a.val false (hK a.val a.property)
          · simp [StateT.run'_eq]
        · rw [smFsGuardedShort_query_bind_iff] at hC
          rw [simulateQ_bind, simulateQ_query]
          simp only [simPrimAdv, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            flatAbortLongQueries, OracleComp.construct_query_bind]
          split_ifs with hLen
          · simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_query,
              guardPostCorrSmStep, OracleQuery.input_query, OracleQuery.cont_query,
              StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
              pure_bind, simulateQ_query_fg, restrictAnsAt]
            refine bind_congr fun a => ?_
            have hC' := hC a.val a.property
            cases hS : a.val.isSome
            · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
              simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using
                ih a.val corr (by simpa [hS] using hC')
            · simp only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              simpa [StateT.run'_eq, flatAbortLongQueries, map_eq_bind_pure_comp] using
                ih a.val true (by simpa [hS] using hC')
          · simp [StateT.run'_eq]
  exact go false oa hG

end SmFsGuardedShortSection

/-! ## §8. `evalRAMPhase` Wrappers & `trackCorrFlag` / `IsQueryBoundP` Transport Helpers -/

section EvalRAMPhaseWrappers

theorem trackCorrFlag_map {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α β : Type} (f : α → β) (b : Bool)
    (m : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α) :
    trackCorrFlag (P := P) b (f <$> m) = Prod.map f id <$> trackCorrFlag (P := P) b m := by
  rw [map_eq_bind_pure_comp, trackCorrFlag_bind, map_eq_bind_pure_comp]
  exact bind_congr fun p => by simp [trackCorrFlag_pure]; rfl

theorem fst_mem_support_of_mem_support_trackCorrFlag {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} :
    ∀ {b : Bool} {m : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P) α} {p : α × Bool},
      p ∈ support (trackCorrFlag (P := P) b m) → p.1 ∈ support m := by
  intro b m
  induction m using OracleComp.inductionOn generalizing b with
  | pure a =>
      intro p hp
      rw [trackCorrFlag_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; simp
  | query_bind q k ih =>
      intro p hp
      rw [trackCorrFlag_bind, mem_support_bind_iff] at hp
      obtain ⟨⟨a, b'⟩, _, hp'⟩ := hp
      rw [mem_support_bind_iff]
      exact ⟨a, by simp, ih a hp'⟩

theorem isQueryBoundP_map_iff {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P] {q : ℕ} (f : α → β) (m : OracleComp spec α) :
    (f <$> m).IsQueryBoundP P q ↔ m.IsQueryBoundP P q := by
  induction m using OracleComp.inductionOn generalizing q with
  | pure a =>
      rw [map_pure]
      exact ⟨fun _ => OracleComp.isQueryBoundP_pure P a q, fun _ => OracleComp.isQueryBoundP_pure P (f a) q⟩
  | query_bind t k ih =>
      rw [map_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => (ih a).mp (h2 a)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun a => (ih a).mpr (h2 a)⟩⟩

private theorem ramLoad_proj8_pair {r w : ℕ} {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ : RAMCfg r} (hL₀ : ramLoad w (proj8 snap) bs = some c₀) :
    ∃ c : RAMCfg (r + 8),
      ramLoad w snap bs = some c ∧
      c.pc = 0 ∧ c.time = 0 ∧ c.queries = 0 ∧
      c.touched = c₀.touched ∧ proj8Data c.data = c₀.data ∧
      c.data.regs = snap.data.regs := by
  unfold ramLoad at hL₀ ⊢
  dsimp only at hL₀ ⊢
  split_ifs at hL₀ with hF
  cases hL₀
  exact ⟨⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩,
    by simp [hF], rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem none_not_mem_support_of_ramRunHaltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c →
      none ∉ support (simulateQ (restrictAnsPred (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T fuel c))
  | 0, _, _, _, _, h => False.elim h
  | fuel + 1, qP, qG, wP, c, ⟨_, _, _, _, _, hNext⟩ => by
      intro hNone
      rw [ramRunWithin.eq_def] at hNone
      simp only [simulateQ_bind, mem_support_bind_iff] at hNone
      obtain ⟨st, hst, hRest⟩ := hNone
      have hstA : st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) :=
        support_restrictAnsPred_sub_supportAnsAt hP _ hst
      have hN := hNext st hstA
      cases st with
      | fault => exact hN
      | halt out c' => simp [simulateQ_pure] at hRest
      | next c' => exact none_not_mem_support_of_ramRunHaltsFlat hP hN hRest

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_haltsFlat_and_canon` on any `gq ≠ .inl (.inl .revealDhSecrets)`. -/
theorem wrapSessFsGuard_evalRAMPhase_haltsFlat_and_canon {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Le : snap.data.regs s7 ≤ 1)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq)) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let p := wrapSessFsGuardProg w p₀ postRev
    let post' : List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun out snap' tU qP' qG' wP' =>
        qG' ≤ 1 ∧
        ((out = [] ∧ ∃ out_e snap₀_e tU₀ qP_e qG_e wP_e,
            qP' ≤ qP_e ∧ wP' ≤ wP_e ∧ tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
            post out_e snap₀_e tU₀ qP_e qG_e wP_e) ∨
         (∃ snap₀' tU₀ qG₀,
            proj8Data snap'.data = snap₀'.data ∧
            snap'.touched ⊆ snap₀'.touched ∧
            tU ≤ tU₀ + 9 * qP' + nIO + 83 ∧
            post out snap₀' tU₀ qP' qG₀ wP' ∧
            RAMDataFits w snap'.data ∧ snap'.data.regs s7 ≤ 1))
    RAMPhaseHaltsFlat W w p T Q S_mem ansW memOK post' snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) p T ansW snap (BitCodec.encode gq) := by
  intro W ansW p post'
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hFlat0
  obtain ⟨c, hLoad, hpc, ht, hq, htch, hdata, _⟩ := ramLoad_proj8_pair hLoad₀
  have hT0Pos : 1 ≤ T₀ := by cases T₀ with | zero => exact False.elim hRun₀ | succ _ => omega
  have hInit0 : c₀.queries ≤ Q ∧ c₀.touched.card ≤ S_mem ∧ memOK c₀.touched := by
    cases hT0 : T₀ with | zero => omega | succ m => rw [hT0] at hRun₀; exact ⟨hRun₀.2.1, hRun₀.2.2.1, hRun₀.2.2.2.1⟩
  obtain ⟨hq0, hs0, hm0⟩ := hInit0
  have hProlSlice : ∀ j < 13, p[j]? = (hndlPrefixPostPrologue (r := r) (13 + p₀.length))[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_prol p₀ postRev hj
  obtain ⟨steps, c₁, hStepsLe, eProl, hpc1, ht1, hq1, htch1, hdata1, hs6_1, hs7_1, hDF1⟩ :=
    hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := T) (S_mem := S_mem) (memOK := memOK)
      hwLo hProlSlice hLoad hDF (by omega) (htch ▸ hs0) (htch ▸ hm0)
  have hNotRev : isRevDhBh gq = false := by
    cases hR : isRevDhBh gq with
    | false => rfl
    | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hNeRev
  simp only [hNotRev, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hC0pc : c₀.pc = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0t : c₀.time = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0q : c₀.queries = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hMain := wrapSessFsGuard_haltsFlat_and_canon (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns)
    (T₀ := T₀) (T := T) (Q := Q) (S := S_mem) (p₀ := p₀) (postRev := postRev) (post := post)
    hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub T₀ 0 0 0 0
    (by omega) (hdata1.trans hdata) hDF1 (by omega) (htch1.trans htch ▸ Finset.Subset.refl _)
    (by omega) (by omega) (by omega) (by omega) (by rw [ht1, hC0t, hs6_1]; simp only [↓reduceIte]; omega)
    hRun₀ (hCan0 c₀ hLoad₀)
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  refine ⟨⟨c, hLoad, ?_⟩, fun c' hL' => ?_⟩
  · have hR := pureExec_ramRunHaltsFlat_fg eProl (by omega) (ht1 ▸ hMain.1)
    rwa [hFuelEq] at hR
  · rw [hLoad] at hL'; cases hL'
    have hC := pureExec_ramCanonQueriesWhere_fg eProl (ht1 ▸ hMain.2)
    rwa [hFuelEq] at hC

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_honest_support` on any `gq ≠ .inl (.inl .revealDhSecrets)`. -/
theorem wrapSessFsGuard_evalRAMPhase_honest_support {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) q a)
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Le : snap.data.regs s7 ≤ 1)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq))
    (hQB : (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ (proj8 snap)
        (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let p := wrapSessFsGuardProg w p₀ postRev
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq))),
      ∃ snap₀',
        (pr.1, snap₀') ∈ support (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) (BitCodec.encode gq))) ∧
        proj8Data pr.2.data = snap₀'.data ∧
        pr.2.touched ⊆ snap₀'.touched ∧
        RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 ≤ 1 := by
  intro W p pr hpr
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hFlat0
  obtain ⟨c, hLoad, hpc, ht, hq, htch, hdata, _⟩ := ramLoad_proj8_pair hLoad₀
  have hT0Pos : 1 ≤ T₀ := by cases T₀ with | zero => exact False.elim hRun₀ | succ _ => omega
  have hInit0 : c₀.touched.card ≤ S_mem ∧ memOK c₀.touched := by
    cases hT0 : T₀ with | zero => omega | succ m => rw [hT0] at hRun₀; exact ⟨hRun₀.2.2.1, hRun₀.2.2.2.1⟩
  obtain ⟨hs0, hm0⟩ := hInit0
  have hProlSlice : ∀ j < 13, p[j]? = (hndlPrefixPostPrologue (r := r) (13 + p₀.length))[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_prol p₀ postRev hj
  obtain ⟨steps, c₁, hStepsLe, eProl, hpc1, ht1, hq1, htch1, hdata1, hs6_1, hs7_1, hDF1⟩ :=
    hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := T) (S_mem := S_mem) (memOK := memOK)
      hwLo hProlSlice hLoad hDF (by omega) (htch ▸ hs0) (htch ▸ hm0)
  have hNotRev : isRevDhBh gq = false := by
    cases hR : isRevDhBh gq with
    | false => rfl
    | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hNeRev
  simp only [hNotRev, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hC0pc : c₀.pc = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0t : c₀.time = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0q : c₀.queries = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hEval0 : simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) (BitCodec.encode gq)) =
      (fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
      simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₀) := by
    unfold evalRAMPhase ramRunPhase; rw [hLoad₀]; dsimp only
    rw [simulateQ_bind, map_eq_bind_pure_comp]
    exact bind_congr fun o => by cases o <;> simp [simulateQ_pure]
  rw [hEval0] at hQB
  have hQBR := (isQueryBoundP_map_iff _ _).mp hQB
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  unfold evalRAMPhase ramRunPhase at hpr; rw [hLoad] at hpr; dsimp only at hpr
  have hRW := eProl.ramRunWithin (W := W) (fuel := T - steps)
  rw [hFuelEq] at hRW; rw [hRW, simulateQ_bind, mem_support_bind_iff] at hpr
  obtain ⟨o, ho, hprEq⟩ := hpr
  obtain ⟨out, c', c₀', rfl, hc0Mem, hData', hTch', hDF', hs7'⟩ :=
    wrapSessFsGuard_honest_support (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns)
      (T₀ := T₀) (T := T) (Q := Q) (S := S_mem) (p₀ := p₀) (postRev := postRev) (post := post)
      hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub T₀ 0 0 0 1
      (by omega) (hdata1.trans hdata) hDF1 (by omega) (htch1.trans htch ▸ Finset.Subset.refl _)
      (by omega) (by omega) (by omega) (by omega) (by rw [ht1, hC0t, hs6_1]; simp only [↓reduceIte]; omega)
      hRun₀ (hCan0 c₀ hLoad₀) hQBR o (ht1 ▸ ho)
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hprEq
  subst hprEq
  refine ⟨⟨c₀'.data, c₀'.touched⟩, ?_, hData', hTch', hDF', hs7'⟩
  rw [hEval0, support_map]
  exact ⟨some (out, c₀'), hc0Mem, rfl⟩

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_honest_exact` on any `gq ≠ .inl (.inl .revealDhSecrets)`. -/
theorem wrapSessFsGuard_evalRAMPhase_honest_exact {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hHonShort : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) q a)
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (initCorr : Bool) {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Eq : snap.data.regs s7 = if initCorr then 1 else 0)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq))
    (hQB : (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ (proj8 snap)
        (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1)
    (hNoNC : initCorr = false ∨
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ (proj8 snap)
          (BitCodec.encode gq))).IsQueryBoundP isNonCorrSessDomain 0) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let p := wrapSessFsGuardProg w p₀ postRev
    simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        ((fun pr => ((pr.1, proj8 pr.2), decide (pr.2.data.regs s7 = 1))) <$>
          evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq)) =
      trackCorrFlag initCorr
        (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) (BitCodec.encode gq))) := by
  intro W p
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hFlat0
  obtain ⟨c, hLoad, hpc, ht, hq, htch, hdata, _⟩ := ramLoad_proj8_pair hLoad₀
  have hT0Pos : 1 ≤ T₀ := by cases T₀ with | zero => exact False.elim hRun₀ | succ _ => omega
  have hInit0 : c₀.touched.card ≤ S_mem ∧ memOK c₀.touched := by
    cases hT0 : T₀ with | zero => omega | succ m => rw [hT0] at hRun₀; exact ⟨hRun₀.2.2.1, hRun₀.2.2.2.1⟩
  obtain ⟨hs0, hm0⟩ := hInit0
  have hProlSlice : ∀ j < 13, p[j]? = (hndlPrefixPostPrologue (r := r) (13 + p₀.length))[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_prol p₀ postRev hj
  obtain ⟨steps, c₁, hStepsLe, eProl, hpc1, ht1, hq1, htch1, hdata1, hs6_1, hs7_1, hDF1⟩ :=
    hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := T) (S_mem := S_mem) (memOK := memOK)
      hwLo hProlSlice hLoad hDF (by omega) (htch ▸ hs0) (htch ▸ hm0)
  have hNotRev : isRevDhBh gq = false := by
    cases hR : isRevDhBh gq with
    | false => rfl
    | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hNeRev
  simp only [hNotRev, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hC0pc : c₀.pc = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0t : c₀.time = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0q : c₀.queries = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hEval0 : simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) (BitCodec.encode gq)) =
      (fun o => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
      simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₀) := by
    unfold evalRAMPhase ramRunPhase; rw [hLoad₀]; dsimp only
    rw [simulateQ_bind, map_eq_bind_pure_comp]
    exact bind_congr fun o => by cases o <;> simp [simulateQ_pure]
  rw [hEval0] at hQB hNoNC ⊢
  have hQBR := (isQueryBoundP_map_iff _ _).mp hQB
  have hNoNCR : initCorr = false ∨
      (simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₀)).IsQueryBoundP isNonCorrSessDomain 0 :=
    hNoNC.imp id (fun h => (isQueryBoundP_map_iff _ _).mp h)
  have hExact := wrapSessFsGuard_honest_exact (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns)
    (T₀ := T₀) (T := T) (Q := Q) (S := S_mem) (p₀ := p₀) (postRev := postRev) (post := post)
    hwLo hwHi hnAns1 hLawM hLawS hNE hHonShort hT hMemSub T₀ 0 0 0 1 initCorr
    (by omega) (hdata1.trans hdata) hDF1 (by omega) (htch1.trans htch)
    (by omega) (hs7_1.trans hs7Eq) (by omega) (by omega) (by rw [ht1, hC0t, hs6_1]; simp only [↓reduceIte]; omega)
    hRun₀ (hCan0 c₀ hLoad₀) hQBR hNoNCR
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  have hNoNone := none_not_mem_support_of_ramRunHaltsFlat hHonShort hRun₀
  let dec : Option ((List Bool × RAMSnapshot r) × Bool) → (List Bool × RAMSnapshot r) × Bool :=
    fun o => match o with | some x => x | none => (([], RAMSnapshot.empty r), false)
  have hLHS : simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
      ((fun pr => ((pr.1, proj8 pr.2), decide (pr.2.data.regs s7 = 1))) <$>
        evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq)) =
      dec <$> simulateQ (restrictAnsPred (spec := W) (MPrimSessHonestBoth ℓ))
        ((fun o => o.map (fun (out, c') => ((out, proj8 ⟨c'.data, c'.touched⟩), decide (c'.data.regs s7 = 1)))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T (T - c₁.time) c₁) := by
    unfold evalRAMPhase ramRunPhase; rw [hLoad]; dsimp only
    have hRW := eProl.ramRunWithin (W := W) (fuel := T - steps)
    rw [hFuelEq] at hRW; rw [hRW, ht1]
    rw [map_bind, simulateQ_bind, simulateQ_map, Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_
    cases o with
    | none => simp only [dec, map_pure, simulateQ_pure, proj8_empty]; rfl
    | some oc => simp [dec, map_pure, simulateQ_pure]
  rw [hLHS, hExact, trackCorrFlag_map, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_on_support _ _ _ fun pr hpr => ?_
  have hMem0 := fst_mem_support_of_mem_support_trackCorrFlag hpr
  rcases pr with ⟨o, corr'⟩
  cases o with
  | none => exact absurd hMem0 hNoNone
  | some oc => rfl

/-- `evalRAMPhase` wrapper for `wrapSessFsGuard_smFsGuardedShort` on any `gq ≠ .inl (.inl .revealDhSecrets)`. -/
theorem wrapSessFsGuard_evalRAMPhase_smFsGuardedShort {S : Setup} {Pt : Type} [BitCodec Pt]
    {ℓ r w nIO nAns T₀ T Q S_mem : ℕ}
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192) (hnAns1 : 1 ≤ nAns)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)))
    (hT : 10 * T₀ + nIO + 100 ≤ T)
    {p₀ postRev : RAMProgram r}
    {memOK : Finset ℕ → Prop} (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (corr : Bool) {snap : RAMSnapshot (r + 8)} {gq : (BhGA S ℓ).Domain}
    (hDF : RAMDataFits w snap.data) (hs7Eq : snap.data.regs s7 = if corr then 1 else 0)
    (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hFlat0 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      memOK post (proj8 snap) (BitCodec.encode gq))
    (hCan0 : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (proj8 snap) (BitCodec.encode gq)) :
    let W := MPrimGA ℓ Pt + SessGA ℓ
    let p := wrapSessFsGuardProg w p₀ postRev
    SmFsGuardedShort (mprimAnsBudget ℓ) nAns
      (fun pr corr' => pr.1 = [] ∨ (RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = if corr' then 1 else 0))
      corr
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap (BitCodec.encode gq)) := by
  intro W p
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hFlat0
  obtain ⟨c, hLoad, hpc, ht, hq, htch, hdata, _⟩ := ramLoad_proj8_pair hLoad₀
  have hT0Pos : 1 ≤ T₀ := by cases T₀ with | zero => exact False.elim hRun₀ | succ _ => omega
  have hInit0 : c₀.touched.card ≤ S_mem ∧ memOK c₀.touched := by
    cases hT0 : T₀ with | zero => omega | succ m => rw [hT0] at hRun₀; exact ⟨hRun₀.2.2.1, hRun₀.2.2.2.1⟩
  obtain ⟨hs0, hm0⟩ := hInit0
  have hProlSlice : ∀ j < 13, p[j]? = (hndlPrefixPostPrologue (r := r) (13 + p₀.length))[j]? :=
    fun j hj => wrapSessFsGuardProg_getElem?_prol p₀ postRev hj
  obtain ⟨steps, c₁, hStepsLe, eProl, hpc1, ht1, hq1, htch1, hdata1, hs6_1, hs7_1, hDF1⟩ :=
    hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := T) (S_mem := S_mem) (memOK := memOK)
      hwLo hProlSlice hLoad hDF (by omega) (htch ▸ hs0) (htch ▸ hm0)
  have hNotRev : isRevDhBh gq = false := by
    cases hR : isRevDhBh gq with
    | false => rfl
    | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hNeRev
  simp only [hNotRev, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hC0pc : c₀.pc = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0t : c₀.time = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hC0q : c₀.queries = 0 := by unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hG := wrapSessFsGuard_smFsGuardedShort (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns)
    (T₀ := T₀) (T := T) (Q := Q) (S := S_mem) (p₀ := p₀) (postRev := postRev) (post := post)
    hwLo hwHi hnAns1 hLawM hLawS hNE hT hMemSub T₀ 0 0 0 corr
    (by omega) (hdata1.trans hdata) hDF1 (by omega) (htch1.trans htch ▸ Finset.Subset.refl _)
    (by omega) (hs7_1.trans hs7Eq) (by omega) (by rw [ht1, hC0t, hs6_1]; simp only [↓reduceIte]; omega)
    hRun₀ (hCan0 c₀ hLoad₀)
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  unfold evalRAMPhase ramRunPhase; rw [hLoad]; dsimp only
  have hRW := eProl.ramRunWithin (W := W) (fuel := T - steps)
  rw [hFuelEq] at hRW; rw [hRW]
  refine smFsGuardedShort_bind (ht1 ▸ hG) fun o corr' ho => ?_
  cases o with
  | none => exact False.elim ho
  | some oc => exact smFsGuardedShort_pure ho

end EvalRAMPhaseWrappers

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec
