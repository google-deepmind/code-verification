/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker -- proof-setup: allow-public-import PrefixSessMPrimRAMWithin, SessionPrefixChainInLeafClasses, SessLeafMPrimBoundB, PrefixCtx appear in public definitions and theorems
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AdvSub, AmbEnv, BankGeom, GlobalStateInv, InitBelow, rChain appear in public signatures
import Mathlib.Tactic.Linarith

/-!
# Dynamic-Context Bank-`0..3` Prefix Prologues & Slack Interface (`BankedPrefixLink`)

Provides the bank-`0..3` dynamic-`PrefixCtx` linker infrastructure for `#67 COMP-SESS-1`:
1. `sessionStepTimeMax_ge_nIO`, `encode_prefixCtx_eq_take_768`, `ramRunHaltsTimedWords`,
   `RAMPhaseHaltsTimedWords`, `PrefixSessMPrimRAMWithinSlack`,
   `SessionPrefixChainInLeafClassesSlack`, and `witZeroPrefixCtx`.
2. Unified `MPrimHubEnv` (`mprimHubEnv_adv`, `mprimHubEnv_coin`) and `snapInitP0`.
3. Stage-1 prologue code (`l3PrologueCode`), static bounds, and `CoupPureQB` execution engine
   (`l3Prologue_exec_coupQB`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK
  RAMWordWindow ShortAnsAt ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalRAMPhase
  instBitCodecBitVec instBitCodecProd instBitCodecVector packBits ramCanonQueriesWhere ramInstrBits
  ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK ramRunHaltsAt ramRunPhase ramStep
  ramStepWithin restrictAnsAt specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (ramTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes SessAdv stageOneAsProbComp)
open CryptoVerification.E2E.RAM (PrefixCtx SessPrimArgs SessionRAMFamily sessionWireMin)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA SessionGroupAndKemOK
  mprimAnsBudget sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax
  sessionTimeH simMPrimAdv)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  ramMPrimWordsAt sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (decode_prefixCtx_take_768
  encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Session.AbstractBridge (slotMultiWireAnsFit)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW Classes WFits)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_pass hubExec_stripFalse isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regRetIdx regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  ProgSmallC bankSz copyWordsCode_progSmallC ctxSlotAddr globalStateInv_of_hubNext hrChain
  hubBuf1Addr hubBuf2Addr immCapC primEnv_l2Adv primEnv_l2Coin progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC regAdvSaveOut regAdvSaveQLen regAdvSaveRet regSmall_fR_chain
  slotBase streamAppendCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB compileAdvUnit_instrSum_le_chain
  primEnvQB_l2Adv primEnvQB_l2Coin)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec RAMDataFits
  StreamAppendRegs capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum
  copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem exec_const exec_copy exec_jump
  fA fA_injective fR fR_injective fR_ne_fA isProtectedCapReg linkRegs not_isProtectedCapReg_fA
  not_isProtectedCapReg_fR packBits_length packBits_mem_lt packBits_nil queryDispatchLen
  ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin regALen regAOut regAPtr regCur
  regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW
  regZero streamAppendCode streamAppendCode_exec streamAppendCode_length sysReg sysReg_ne
  sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length wordsFor_mono
  wordsFor_zero writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispBasePC advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux
  advQuerySitesAux adv_step_classify_at compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit
  compileHaltStub compileHaltStubs compileHaltStubs_length compileQueryStub compileQueryStubsAux
  compileQueryStubsAux_length le_two_pow_advDispFuel progAllowed_append progAllowed_cons
  progAllowed_nil ramCanonQueriesBufAt_of_det ramCanonQueriesBufAt_of_rand
  streamAppendCode_progAllowed unpackWords_writeWords_packBits zeroMemRange zeroWordsCode
  zeroWordsCode_exec zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubFlipTagEntryPC hubLiftInr2EntryPC
  hubPassEntryPC hubStripFalseEntryPC regHubCaller shortAnsAt_sum_inl_iff)

/-! ## §1. `PrefixCtx` `768`-Bit Codec & Slack Interface -/

section GeometryAndSlack

/-- `sessionStepTimeMax ℓ qep qInst n` dominates `3072 * (sessionIOBound ℓ qep n + 1)`. -/
theorem sessionStepTimeMax_ge_nIO (ℓ qep qInst n : ℕ) :
    3072 * (sessionIOBound ℓ qep n + 1) ≤ sessionStepTimeMax ℓ qep qInst n := by
  unfold sessionStepTimeMax ramTime
  have hQ : 3 * (sessionIOBound ℓ qep n + 1) ≤ (qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h1024 : 3072 * (sessionIOBound ℓ qep n + 1) ≤
      1024 * ((qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1)) := by
    rw [show (3072 : ℕ) * _ = 1024 * (3 * (sessionIOBound ℓ qep n + 1)) by ring]
    exact Nat.mul_le_mul_left 1024 hQ
  exact le_trans h1024 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

private theorem testBit_bitsToNat :
    ∀ (bs : List Bool) (i : ℕ) (hi : i < bs.length), (bitsToNat bs).testBit i = bs[i]
  | [], _, hi => by simp at hi
  | b :: _, 0, _ => by cases b <;> simp [bitsToNat]
  | b :: tl, i + 1, hi => by
      have hDiv : ((if b then 1 else 0) + 2 * bitsToNat tl) / 2 = bitsToNat tl := by
        cases b <;> (simp; try omega)
      rw [Nat.testBit_succ]
      change (((if b then 1 else 0) + 2 * bitsToNat tl) / 2).testBit i = tl[i]'(by simp at hi; omega)
      rw [hDiv]; exact testBit_bitsToNat tl i (by simp at hi; omega)

private theorem encode_of_decode_bitVec (m : ℕ) {bs rem : List Bool} {v : BitVec m}
    (h : BitCodec.decode (α := BitVec m) bs = some (v, rem)) :
    BitCodec.encode v = bs.take m ∧ rem = bs.drop m := by
  unfold BitCodec.decode instBitCodecBitVec at h; dsimp only at h
  split at h
  · simp at h
  · rename_i hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hsLen : (bs.take m).length = m := List.length_take_of_le (Nat.le_of_not_lt hlt)
    refine ⟨?_, rfl⟩
    change (List.ofFn fun i : Fin m =>
      (BitVec.ofNat m (bitsToNat (bs.take m))).getLsbD i.val) = bs.take m
    apply List.ext_getElem (by simp [hsLen]) fun i hi1 _ => by
      have hiM : i < m := by simpa using hi1
      simp only [List.getElem_ofFn, BitVec.getLsbD_ofNat, hiM, decide_true, Bool.true_and]
      exact testBit_bitsToNat (bs.take m) i (by omega)

private theorem encode_of_decode_vector_bitVec8 :
    ∀ (m : ℕ) {bs rem : List Bool} {v : List.Vector (BitVec 8) m},
      instBitCodecVector.decodeVector (α := BitVec 8) m bs = some (v, rem) →
      BitCodec.encode v = bs.take (8 * m) ∧ rem = bs.drop (8 * m)
  | 0, _, _, _, h => by
      simp only [instBitCodecVector.decodeVector, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  | m + 1, bs, _, _, h => by
      simp only [instBitCodecVector.decodeVector] at h
      rcases hx : BitCodec.decode (α := BitVec 8) bs with _ | ⟨x, r1⟩ <;> rw [hx] at h
      · simp at h
      · dsimp only [Bind.bind, Option.bind] at h
        rcases hxs : instBitCodecVector.decodeVector (α := BitVec 8) m r1 with _ | ⟨xs, r2⟩ <;> rw [hxs] at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          obtain ⟨hEx, rfl⟩ := encode_of_decode_bitVec 8 hx
          obtain ⟨hExs, rfl⟩ := encode_of_decode_vector_bitVec8 m hxs
          have hMul : 8 * (m + 1) = 8 + 8 * m := by omega
          exact ⟨by change (x ::ᵥ xs).toList.flatMap BitCodec.encode = bs.take (8 * (m + 1))
                    rw [List.Vector.toList_cons, List.flatMap_cons, hEx, hMul, List.take_add]
                    exact congrArg (bs.take 8 ++ ·) hExs,
            by rw [List.drop_drop, hMul, Nat.add_comm 8]⟩

private theorem encode_of_decode_identityKey {bs rem : List Bool} {ik : IdentityKey}
    (h : BitCodec.decode (α := IdentityKey) bs = some (ik, rem)) :
    BitCodec.encode ik = bs.take 256 ∧ rem = bs.drop 256 := by
  simp only [BitCodec.decode, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨_, _⟩, ⟨⟨_, _⟩, hv, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ := h
  exact encode_of_decode_vector_bitVec8 32 hv

private theorem encode_of_decode_prod {α β : Type} [BitCodec α] [BitCodec β] {n m : ℕ}
    (hα : ∀ {bs rem : List Bool} {a : α},
      BitCodec.decode bs = some (a, rem) → BitCodec.encode a = bs.take n ∧ rem = bs.drop n)
    (hβ : ∀ {bs rem : List Bool} {b : β},
      BitCodec.decode bs = some (b, rem) → BitCodec.encode b = bs.take m ∧ rem = bs.drop m)
    {bs rem : List Bool} {p : α × β} (h : BitCodec.decode bs = some (p, rem)) :
    BitCodec.encode p = bs.take (n + m) ∧ rem = bs.drop (n + m) := by
  unfold BitCodec.decode instBitCodecProd at h; dsimp only at h
  rcases h1 : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩ <;> rw [h1] at h
  · simp at h
  · dsimp only [Bind.bind, Option.bind] at h
    rcases h2 : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩ <;> rw [h2] at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      obtain ⟨hEa, rfl⟩ := hα h1; obtain ⟨hEb, rfl⟩ := hβ h2
      exact ⟨by change BitCodec.encode a ++ BitCodec.encode b = bs.take (n + m); rw [hEa, hEb, List.take_add],
        by rw [List.drop_drop]⟩

/-- Any bitstring `bs` that decodes to `(ctx : PrefixCtx, rem)` has length `≥ 768` and its
`768`-bit prefix `bs.take 768` is bit-for-bit identical to `BitCodec.encode ctx`. -/
theorem encode_prefixCtx_eq_take_768 {bs rem : List Bool} {ctx : PrefixCtx}
    (h : BitCodec.decode (α := PrefixCtx) bs = some (ctx, rem)) :
    768 ≤ bs.length ∧ BitCodec.encode ctx = bs.take 768 :=
  ⟨(decode_prefixCtx_take_768 h).1,
   (encode_of_decode_prod encode_of_decode_identityKey
      (encode_of_decode_prod encode_of_decode_identityKey (encode_of_decode_bitVec 256)) h).1⟩

/-- Step-inductive halting certificate extending `ramRunHaltsStepAtTimed` with cumulative
`false :: _` (`MPrimGA`) `.query` I/O words `wAcc` (`c'.time - c.time - 1`). -/
@[expose] def ramRunHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop) :
    ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => False
  | fuel + 1, wAcc, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' =>
            let dw :=
              match p[c.pc]? with
              | some (.query ptr len _ _) =>
                  if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                      some false then
                    c'.time - c.time - 1
                  else 0
              | _ => 0
            ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel (wAcc + dw) c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries wAcc

/-- Phase-level counterpart of `ramRunHaltsTimedWords` starting at `wAcc = 0`. -/
@[expose] def RAMPhaseHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsTimedWords spec w p T Q S ansBudget memOK post T 0 c₀

private theorem ramRunHaltsTimedWords_to_ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {maxTime Q S : ℕ}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel wAcc c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK
        (fun out snap => ∃ t₁ q₁ w₁, post out snap t₁ q₁ w₁) fuel c
  | 0, _, _, hf => False.elim hf
  | fuel + 1, _, c, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsTimedWords_to_ramRunHaltsAt spec h
        | halt out c' =>
            obtain ⟨ht', hq', htc', hm', hp⟩ := h
            exact ⟨ht', hq', htc', hm', c'.time, c'.queries, _, hp⟩⟩

/-- **Slack-aware 2-stage native prefix predicate (`PrefixSessMPrimRAMWithinSlack`).** -/
@[expose] def PrefixSessMPrimRAMWithinSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w n_sess nAns T_ki D_B q_sm c_pref : ℕ) {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) : Prop :=
  (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q_sm) ∧
  (∀ o ∈ support oa_ram, AllGameQueriesFit n_sess (A_sm_ram o)) ∧
  ∃ (r T_exec c_exec W_mp : ℕ) (p₁ p₂ : RAMProgram r) (encSt : St → RAMSnapshot r) (Sp : ℕ),
    ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B ∧
    T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki ∧
    c_exec ≤ c_pref ∧
    RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r) [] ∧
    RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ,
          t₁ + T₂ ≤ T_exec ∧
          q₁ + c₂ ≤ c_exec ∧
          w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            snap₁ [])
      (RAMSnapshot.empty r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false)
      p₁ T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r) [] ∧
    (∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) ∧
    (∃ (ctx₀ : PrefixCtx)
        (g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St))
        (g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool),
      IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 ∧
      (∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) q_sm) ∧
      IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        ((fun p : List Bool × RAMSnapshot r => (decodeOrDefault ctx₀ p.1, p.2)) <$>
          evalRAMPhase w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r) [])
        (Prod.map id encSt <$> g₁) ∧
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram ∧
      (∀ o ∈ support g₁,
        eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂ T_exec (encSt o.2) [] >>=
            fun out => pure (decodeOrDefault false out))
          (g₂ o)) ∧
      (∀ o ∈ support oa_ram,
        eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
          (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o))))

/-- Slack-aware counterpart of `SessionPrefixChainInLeafClasses`. -/
@[expose] def SessionPrefixChainInLeafClassesSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_ki D_B c_pref : ℕ),
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
    Fits w D_B →
    ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
      PrefixSessMPrimRAMWithinSlack ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let T_H := sessionTimeH ℓ qep qInst T_ki n
      let D_H := sessionDescH D_sess D_B
      let c_H := c_pref + sessionPrimCap ℓ qep qInst
      SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H)
        (fun o => (D w nIO hWin C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q).toMaps
          P_args w q qep)
        A_sm_ram ∧
      ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
        SessionRAMLinkWAbs ℓ w nIO WF (D w nIO hWin) Kc ∧
        slotMultiWireAnsFit ℓ (WF C qep q).slot ∧
        ∀ X, (Kc C qep q).slot X →
          ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ nIO) X₀

/-- Canonical zero `PrefixCtx` (`768` zero bits). -/
def witZeroPrefixCtx : PrefixCtx :=
  let pk0 : PublicKey := ⟨List.Vector.replicate 32 0⟩
  let ik0 : IdentityKey := ⟨pk0⟩
  (ik0, ik0, 0)

end GeometryAndSlack

/-! ## §2. Unified `MPrimHubEnv` (`mprimHubEnv_adv` & `mprimHubEnv_coin`) -/

section Stage1PrologueEngine

@[expose] def snapInitP0 {r_A : ℕ} (w : ℕ) (snap₁ : RAMSnapshot r_A)
    (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  (∀ a < 4 * bankSz w, mem a = snap₁.data.mem a) ∧
  (∀ k : Fin r_A, regsA k = snap₁.data.regs k)

theorem snapInitP0_pres {r_A w : ℕ} {snap₁ : RAMSnapshot r_A} :
    ∀ (m₁ m₂ : ℕ → ℕ) (regsA : Fin r_A → ℕ),
      (∀ addr < 4 * bankSz w, m₂ addr = m₁ addr) →
      snapInitP0 w snap₁ m₁ regsA →
      snapInitP0 w snap₁ m₂ regsA :=
  fun _ _ _ hEq ⟨hM, hR⟩ => ⟨fun a ha => (hEq a ha).trans (hM a ha), hR⟩

private theorem decode_inl_retag_local {α β γ : Type} [BitCodec α] [BitCodec β] [BitCodec γ]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    BitCodec.decode (α := α ⊕ γ) bs = some (.inl a, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨a', r'⟩, ha, heq⟩ := h; cases heq; exact ⟨(a', r'), ha, rfl⟩
    · simp [BitCodec.decode] at h

/-- Unified `12 * W`-slope `MPrimGA ℓ Pt` hub interface across `CapMode.twoSum` and `CapMode.one`. -/
structure MPrimHubEnv {Pt : Type} [BitCodec Pt] (ℓ : ℕ)
    {ιOut : Type} (spec_out : OracleSpec ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode)
    (clsP : Fin 4 → spec_out.Domain → Bool) where
  hubOff : ℕ
  hHubOff : hubOff ≤ 447
  midHubPC : ℕ → ℕ
  midMinus : ℕ
  hMidHubEq : ∀ dPC,
    max 21 (midHubPC (dPC + queryDispatchLen mode) - midMinus) =
      (dPC + queryDispatchLen mode) + hubOff
  simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
    OracleComp (unifSpec + specAnsAt spec_out ansOut)
      { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }
  hSimQB : ∀ {β : Type} (pq : (MPrimGA ℓ Pt).Domain)
      (K : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
      (cap0 cap1 : ℕ),
    IsQueryBoundP (simMPrim pq >>= K) (fun q => liftPred (clsP 0) q = true) cap0 →
    IsQueryBoundP (simMPrim pq >>= K) (fun q => liftPred (clsP 1) q = true) cap1 →
    0 < cap0 ∧
    ∀ a, IsQueryBoundP (K a) (fun q => liftPred (clsP 0) q = true) (cap0 - 1) ∧
         IsQueryBoundP (K a) (fun q => liftPred (clsP 1) q = true) cap1
  exec_mprim : ∀ {r_A w slotWords maxTime abortPC dPC faultPC callerID : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_G_geom : BankGeom w slotWords)
    (_hMode : ModeSpec mode spec_out w clsP)
    (_hCaller : callerID < retTargets.length)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (c : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c →
    c.pc = (dPC + queryDispatchLen mode) + hubOff →
    c.data.regs (regHubCaller hrChain) = callerID →
    0 < c.data.regs (capReg 0) →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w →
    Fits w (c.data.regs regALen) →
    wordsFor w (c.data.regs regALen) ≤ bankSz w →
    BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem) →
    (∀ a : (MPrimGA ℓ Pt).Range pq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w bits.length ∧
      (packBits w bits).length ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w ∧
      c.time + 70 + 2 * (callerID + 1) +
        12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime) →
    c.time + 40 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime →
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c) =
        (simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        let bits := BitCodec.encode
          (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
            (MPrimGA ℓ Pt + SessGA ℓ).Range q')
        GlobalStateInv w (nextC ans) ∧
        (nextC ans).pc = retTargets[callerID]'_hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain 0 rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 62 + 2 * (callerID + 1) +
          12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length

/-- **Challenger `MPrimHubEnv` (`mprimHubEnv_adv`):** `CapMode.twoSum` via `hubExec_pass`. -/
@[expose] def mprimHubEnv_adv {Pt : Type} [BitCodec Pt] (ℓ : ℕ)
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    MPrimHubEnv (Pt := Pt) ℓ (MPrimGA ℓ Pt + W_leaf)
      (ansBudgetSum (mprimAnsBudget ℓ) bChal) .twoSum clsPredTwoSum where
  hubOff := 11
  hHubOff := by decide
  midHubPC := hubLiftInr2EntryPC
  midMinus := 70
  hMidHubEq dPC := by
    change max 21 ((dPC + 13 + 81) - 70) = dPC + 13 + 11; omega
  simMPrim := (primEnv_l2Adv (MPrimGA ℓ Pt) W_leaf (mprimAnsBudget ℓ) bChal).simPrim
  hSimQB := (primEnvQB_l2Adv (MPrimGA ℓ Pt) W_leaf (mprimAnsBudget ℓ) bChal).hSimQB
  exec_mprim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit _hInBuf hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    obtain ⟨nextW, hSimW, hPropsW⟩ :=
      hubExec_pass (spec := MPrimGA ℓ Pt + W_leaf)
        (ansBudget := ansBudgetSum (mprimAnsBudget ℓ) bChal)
        hMode hCaller H (clsL := 0) (by decide) (q := .inl pq) rfl c
        (by simpa [hubPassEntryPC] using hpc)
        hGInv.hZero hGInv.hOne hHC hCapPos (hGInv.hCapsFit 0) hLenFit hInFit hGInv.hMemFits
        (decode_inl_retag_local hDec)
        (fun ans => by
          obtain ⟨hF1, _, hOutB, hT⟩ :=
            hAnsFit ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) bChal pq ans.1).1 ans.2)
          have hBitsEq : BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + W_leaf).Domain, (MPrimGA ℓ Pt + W_leaf).Range q') =
            BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') := rfl
          rw [hBitsEq]; exact ⟨hF1, by unfold Fits; omega, by omega⟩)
        (by omega)
    let liftAns : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        { a : (MPrimGA ℓ Pt + W_leaf).Range (.inl pq) //
          ShortAnsAt (MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAnsBudget ℓ) bChal) (.inl pq) a } :=
      fun a => ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) bChal pq a.1).2 a.2⟩
    refine ⟨fun a => nextW (liftAns a), ?_, fun a => ?_⟩
    · rw [hSimW]; dsimp only [primEnv_l2Adv]
      rw [map_eq_bind_pure_comp, bind_assoc]; exact bind_congr fun _ => by simp [Function.comp, liftAns]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ :=
        hPropsW (liftAns a)
      obtain ⟨_, _, hOutB, _⟩ := hAnsFit a.1 a.2
      have hBitsEq : BitCodec.encode (⟨.inl pq, a.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + W_leaf).Domain, (MPrimGA ℓ Pt + W_leaf).Range q') =
        BitCodec.encode (⟨.inl pq, a.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') := rfl
      refine ⟨globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega)
          (by rw [hBitsEq]; omega) hTcN,
        hpcN, by simpa [liftAns, hBitsEq] using hOLN, hAON, hCapN, hSavedN,
        fun j hj => by simpa [liftAns, hBitsEq] using hInN j (by simpa [liftAns, hBitsEq] using hj),
        fun addr hH hO => hOutN addr hH (by simpa [liftAns, hBitsEq] using hO), hqN,
        by dsimp only [liftAns] at htN ⊢; rw [hBitsEq] at htN; omega⟩

/-- **PRG Distinguisher `MPrimHubEnv` (`mprimHubEnv_coin`):** `CapMode.one` via `hubExec_stripFalse`. -/
@[expose] def mprimHubEnv_coin {Pt : Type} [BitCodec Pt] (ℓ : ℕ) :
    MPrimHubEnv (Pt := Pt) ℓ (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) .one clsPredOne where
  hubOff := 15
  hHubOff := by decide
  midHubPC := hubFlipTagEntryPC
  midMinus := 310
  hMidHubEq dPC := by
    change max 21 ((dPC + 6 + 325) - 310) = dPC + 6 + 15; omega
  simMPrim := (primEnv_l2Coin (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).simPrim
  hSimQB := (primEnvQB_l2Coin (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).hSimQB
  exec_mprim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit hInBuf hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    obtain ⟨nextC, hSim, hProps⟩ :=
      hubExec_stripFalse (spec := MPrimGA ℓ Pt) (G := SessGA ℓ) (ansBudget := mprimAnsBudget ℓ)
        hMode hCaller H (clsL := 0) (by decide) (pq := pq) rfl c
        (by simpa [hubStripFalseEntryPC] using hpc)
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit 0)
        hLenFit hInFit hInBuf (Or.inl (by unfold hubBuf1Addr; omega)) hGInv.hMemFits hDec
        (fun ans => by
          obtain ⟨hF1, hWB, hOutB, hT⟩ := hAnsFit ans.1 ans.2
          exact ⟨hF1, hWB, by unfold Fits; omega, Or.inl (by unfold hubBuf1Addr; omega), hT⟩)
        hPreTime
    refine ⟨nextC, hSim, fun ans => ?_⟩
    obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ := hProps ans
    obtain ⟨_, _, hOutB, _⟩ := hAnsFit ans.1 ans.2
    exact ⟨globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega) (by omega) hTcN,
      hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN, htN⟩

/-! ## §3. Shared Link Register/Execution Helpers & Stage-1 Prologue Engine -/

private def IsLinkWorkSys {r_A : ℕ} (rg : Fin (linkRegs rChain r_A)) : Prop :=
  rg ∈ ([regStage, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
    regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused] : List _)

private def IsLinkWorkOrLowFR {r_A : ℕ} (rg : Fin (linkRegs rChain r_A)) : Prop :=
  IsLinkWorkSys rg ∨ rg = regHubCaller hrChain ∨ rg = regAdvSaveOut ∨
    rg = regAdvSaveRet ∨ rg = regAdvSaveQLen

private theorem isLinkWorkSys_eq {r_A : ℕ} {rg : Fin (linkRegs rChain r_A)} (h : IsLinkWorkSys rg) :
    ∃ (k : ℕ) (hk : k < 22), (k = 5 ∨ 10 ≤ k) ∧ rg = sysReg k hk := by
  simp only [IsLinkWorkSys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, by decide, rfl⟩

private theorem link_capReg_ne_wl {r_A : ℕ} (cls : Fin 4) {rg : Fin (linkRegs rChain r_A)}
    (h : IsLinkWorkOrLowFR rg) : capReg cls ≠ rg := by
  rcases h with h | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, hkr, rfl⟩ := isLinkWorkSys_eq h
    exact capReg_ne_sys cls (by omega) (by omega) (by omega) (by omega)
  all_goals exact capReg_ne_fR cls _

private theorem link_fA_ne_wl {r_A : ℕ} (k : Fin r_A) {rg : Fin (linkRegs rChain r_A)}
    (h : IsLinkWorkOrLowFR rg) : fA k ≠ rg := by
  rcases h with h | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, rfl⟩ := isLinkWorkSys_eq h; exact (sysReg_ne_fA _ _ k).symm
  all_goals exact (fR_ne_fA _ k).symm

private theorem link_fR_ne_work {r_A : ℕ} (i : Fin rChain) {rg : Fin (linkRegs rChain r_A)}
    (h : IsLinkWorkSys rg) : fR i ≠ rg :=
  let ⟨_, _, _, hr⟩ := isLinkWorkSys_eq h; hr ▸ (sysReg_ne_fR _ _ i).symm

private theorem link_constSys_ne_wl {r_A : ℕ} (k : ℕ) (hk : k < 22) (hk3 : k < 3)
    {rg : Fin (linkRegs rChain r_A)} (h : IsLinkWorkOrLowFR rg) : sysReg k hk ≠ rg := by
  rcases h with h | rfl | rfl | rfl | rfl
  · obtain ⟨j, hj, hjr, rfl⟩ := isLinkWorkSys_eq h; exact sysReg_ne (by omega)
  all_goals exact sysReg_ne_fR k hk _

private theorem not_mem_of_sub {α : Type} {P : α → Prop} {x : α} {L : List α}
    (hSub : ∀ y ∈ L, P y) (hX : ∀ y, P y → x ≠ y) : x ∉ L := fun hx => hX x (hSub x hx) rfl

private theorem fR_ne_of_val {r_A : ℕ} {i j : Fin rChain} (h : i.val ≠ j.val) :
    fR (r_A := r_A) i ≠ fR j := fun he => h (congrArg Fin.val (fR_injective he))

private theorem globalStateInv_of_fr_wl_fA {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    {L : List (Fin (linkRegs rChain r_A))} (hG : GlobalStateInv w c)
    (hSub : ∀ y ∈ L, IsLinkWorkOrLowFR y)
    (hFr : ∀ rg, rg ∉ L → (∀ j : Fin r_A, rg ≠ fA j) → c'.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) : GlobalStateInv w c' :=
  { hZero := (hFr regZero (not_mem_of_sub hSub (fun _ => link_constSys_ne_wl 0 (by decide) (by decide))) (fun j => sysReg_ne_fA 0 (by decide) j)).trans hG.hZero
    hOne  := (hFr regOne  (not_mem_of_sub hSub (fun _ => link_constSys_ne_wl 1 (by decide) (by decide))) (fun j => sysReg_ne_fA 1 (by decide) j)).trans hG.hOne
    hW    := (hFr regW    (not_mem_of_sub hSub (fun _ => link_constSys_ne_wl 2 (by decide) (by decide))) (fun j => sysReg_ne_fA 2 (by decide) j)).trans hG.hW
    hMemFits := hMemFits, hTouched := hTouched
    hCapsFit := fun cls => by
      rw [hFr (capReg cls) (not_mem_of_sub hSub (fun _ => link_capReg_ne_wl cls)) (fun j => capReg_ne_fA cls j)]
      exact hG.hCapsFit cls }

private theorem globalStateInv_of_fr_wl {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    {L : List (Fin (linkRegs rChain r_A))} (hG : GlobalStateInv w c)
    (hSub : ∀ y ∈ L, IsLinkWorkOrLowFR y) (hFr : ∀ rg, rg ∉ L → c'.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w) (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  globalStateInv_of_fr_wl_fA hG hSub (fun rg h _ => hFr rg h) hMemFits hTouched

private theorem globalStateInv_of_fr_fA {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    (hG : GlobalStateInv w c)
    (hFr : ∀ rg : Fin (linkRegs rChain r_A), (∀ j : Fin r_A, rg ≠ fA j) → c'.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w) (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  globalStateInv_of_fr_wl_fA (L := []) hG (by simp) (fun rg _ hA => hFr rg hA) hMemFits hTouched

private theorem bankLink_sub_q4 {r_A : ℕ} :
    ∀ y ∈ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))),
      IsLinkWorkOrLowFR y := by simp [IsLinkWorkOrLowFR, IsLinkWorkSys]

private theorem bankLink_sub_hub5 {r_A : ℕ} :
    ∀ y ∈ ([regHubCaller hrChain, regAPtr, regALen, regAOut, regRetIdx] :
      List (Fin (linkRegs rChain r_A))), IsLinkWorkOrLowFR y := by
  simp [IsLinkWorkOrLowFR, IsLinkWorkSys]

private theorem bankLink_sub_halt8 {r_A : ℕ} :
    ∀ y ∈ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] :
      List (Fin (linkRegs rChain r_A))), IsLinkWorkSys y := by simp [IsLinkWorkSys]

private theorem exec_three_consts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime basePC : ℕ} {p : RAMProgram r} {d₁ d₂ d₃ : Fin r} {v₁ v₂ v₃ : ℕ}
    (hProg : ProgAt p basePC [.const d₁ v₁, .const d₂ v₂, .const d₃ v₃])
    (h₁ : Fits w v₁) (h₂ : Fits w v₂) (h₃ : Fits w v₃)
    (c : RAMCfg r) (hpc : c.pc = basePC) (hT : c.time + 3 ≤ maxTime) :
    let c' : RAMCfg r :=
      ⟨basePC + 3, ((c.data.set d₁ v₁).set d₂ v₂).set d₃ v₃, c.time + 3, c.queries, c.touched⟩
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
    ∀ rg, rg ∉ ([d₁, d₂, d₃] : List _) → c'.data.regs rg = c.data.regs rg := by
  let c₁ : RAMCfg r := ⟨basePC + 1, c.data.set d₁ v₁, c.time + 1, c.queries, c.touched⟩
  let c₂ : RAMCfg r := ⟨basePC + 2, (c.data.set d₁ v₁).set d₂ v₂, c.time + 2, c.queries, c.touched⟩
  refine ⟨(by simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hProg 0 (by simp)) h₁ (by omega) :
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁).trans
      ((exec_const (spec := spec) c₁ (hProg 1 (by simp)) h₂ (by dsimp [c₁]; omega)).trans
        (exec_const (spec := spec) c₂ (hProg 2 (by simp)) h₃ (by dsimp [c₂]; omega))),
    fun rg h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp [RAMData.set, Function.update_of_ne h.1, Function.update_of_ne h.2.1, Function.update_of_ne h.2.2]⟩

private theorem ramMPrimWordsAt_of_det_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r w T fuel wRem : ℕ} {p : RAMProgram r}
    {ansB : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → ℕ} {c c' : RAMCfg r}
    (hW : ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p T ansB (fuel + 1) wRem c)
    (hSW : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c = pure (.next c'))
    (hts : c'.time = c.time + 1) :
    ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p T ansB fuel wRem c' := by
  have hWStep := hW (.next c') (by rw [hSW]; simp [supportAnsAt])
  dsimp only [ramMPrimWordsAt] at hWStep
  rcases hp : p[c.pc]? with _ | ins
  · simpa [hp] using hWStep
  · simp only [hp] at hWStep
    cases ins with
    | query p1 l1 _ _ =>
        by_cases hHd : (unpackWords w c.data.mem (c.data.regs p1) (c.data.regs l1)).head? = some false
        · simp only [hHd, ↓reduceIte, show c'.time - c.time - 1 = 0 by omega, Nat.sub_zero] at hWStep
          exact hWStep.2
        · simpa [hHd] using hWStep
    | _ => exact hWStep

private theorem ramStepWithin_rand_mem_eq_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {d s : Fin r} {c : RAMCfg r}
    {c_next : Fin (c.data.regs s + 1) → RAMCfg r}
    (hpA : p[c.pc]? = some (.rand d s)) (hPreT : c.time + 1 ≤ T)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) >>= fun u => pure (.next (c_next u)))
    (v : Fin (c.data.regs s + 1)) : (c_next v).data.mem = c.data.mem := by
  unfold ramStepWithin ramStep at hSW
  simp only [hpA, ramInstrPreCost, hPreT, ↓reduceIte, bind_assoc] at hSW
  have hMemS : RAMStep.next (c_next v) ∈
      support (((OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) >>= fun u => pure (.next (c_next u)))) :=
    (mem_support_bind_iff _ _ _).2 ⟨v, by simp, by simp⟩
  rw [← hSW, mem_support_bind_iff] at hMemS
  obtain ⟨u, _, hPure⟩ := hMemS
  by_cases hFitU : Fits w u.val <;> simp [hFitU, hPreT, RAMData.set] at hPure
  rw [hPure]

private theorem ramExec_rand_sim_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {n : ℕ} {c : RAMCfg r}
    {c_next : Fin (n + 1) → RAMCfg r}
    (hExec : ramExec (spec := spec) w p T c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= fun v =>
        ramExec (spec := spec) w p T (c_next v)) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T c) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inl n) :
        OracleComp (unifSpec + specAnsAt spec ansB) (Fin (n + 1))) >>= fun v =>
        simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T (c_next v))) := by
  rw [hExec, simulateQ_bind]
  change (restrictAnsAt (spec := spec) ansB (.inl n) >>= _) = _; simp [restrictAnsAt]

private theorem ramStepWithin_query_eq_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ptr len outR outLen : Fin r} {c : RAMCfg r}
    {q : spec.Domain} {rem : List Bool}
    (hpA : p[c.pc]? = some (.query ptr len outR outLen))
    (hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFitInA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramStepWithin (spec := spec) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
        let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
        let ws := packBits w b
        let nxt : RAMCfg r :=
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen b.length, writeWords c.data.mem (c.data.regs outR) ws⟩
            time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
            queries := c.queries + 1
            touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        if Fits w b.length ∧ Fits w (c.data.regs outR + ws.length) then
          if nxt.time ≤ T then pure (.next nxt) else pure .fault
        else pure .fault) := by
  unfold ramStepWithin ramStep
  simp only [hpA, ramInstrPreCost, show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T by omega,
    ↓reduceIte, hFitInA, hDec, bind_assoc]
  refine bind_congr fun a => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q''))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q''))).length ≤ T <;>
      simp [h1, h2, Finset.union_assoc]
  · simp [h1]

private theorem ramExec_query_sim_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {outR : Fin r} {c : RAMCfg r}
    {q : spec.Domain} {nextA : spec.Range q → RAMCfg r}
    (hcAT_lt : c.time < T)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
          let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
          if Fits w b.length ∧ Fits w (c.data.regs outR + (packBits w b).length) then
            if (nextA a).time ≤ T then pure (.next (nextA a)) else pure .fault
          else pure .fault))
    (hGood : ∀ a, ShortAnsAt spec ansB q a →
      let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
      Fits w b.length ∧ Fits w (c.data.regs outR + (packBits w b).length) ∧ (nextA a).time ≤ T) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T c) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansB) { a : spec.Range q // ShortAnsAt spec ansB q a }) >>=
        fun ans => simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T (nextA ans.1))) := by
  rw [ramExec_step w p T c hcAT_lt, hSW, bind_assoc, simulateQ_bind]
  simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  exact bind_congr fun ans => by obtain ⟨h1, h2, h3⟩ := hGood ans.1 ans.2; simp [h1, h2, h3]

private theorem ramStepWithin_query_mem_supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {outR : Fin r} {c : RAMCfg r}
    {q : spec.Domain} {nextA : spec.Range q → RAMCfg r} {a : spec.Range q}
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
          let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
          if Fits w b.length ∧ Fits w (c.data.regs outR + (packBits w b).length) then
            if (nextA a).time ≤ T then pure (.next (nextA a)) else pure .fault
          else pure .fault))
    (hS : ShortAnsAt spec ansB q a)
    (hFB : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')).length)
    (hFO : Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q''))).length))
    (hTA : (nextA a).time ≤ T) :
    RAMStep.next (nextA a) ∈
      supportAnsAt (spec := spec) ansB (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  unfold supportAnsAt; rw [hSW, simulateQ_bind, mem_support_bind_iff]
  exact ⟨a, by simp [restrictAnsAt]; exact hS, by simp [hFB, hFO, hTA]⟩

private theorem bankLink_streamAppendRegs {r_A : ℕ} :
    StreamAppendRegs (r := linkRegs rChain r_A)
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 := by
  refine ⟨?_, fun x hx hm => ?_⟩
  · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
    repeat' first | constructor | exact sysReg_ne (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hm with h | h | h | h | h <;> exact sysReg_ne (by decide) h

private theorem bankLink_nodup_q4 {r_A : ℕ} :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))) := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
  repeat' first | constructor | exact sysReg_ne (by decide)

private theorem bankLink_fA_not_mem_q4 {r_A : ℕ} (j : Fin r_A) :
    fA (r_R := rChain) j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) :=
  not_mem_of_sub bankLink_sub_q4 (fun _ => link_fA_ne_wl j)

private theorem compileAdvUnit_length_indep {r_A : ℕ} (p_A : RAMProgram r_A)
    (basePC qB hD flt : ℕ) :
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1
      regSrcB basePC qB hD flt p_A).length =
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1
      regSrcB 0 0 0 0 p_A).length := by
  have hBT : ∀ (f idx d1 d2 : ℕ) (ls1 ls2 : List (Fin (linkRegs rChain r_A) × ℕ)), ls1.length = ls2.length →
      (binTreeAux regRetIdx regTmp1 regSrcB f idx d1 ls1).length =
      (binTreeAux regRetIdx regTmp1 regSrcB f idx d2 ls2).length := by
    intro f; induction f with
    | zero => intro _ _ _ ls1 ls2 h; rcases ls1 with _ | ⟨_, _ | _⟩ <;> rcases ls2 with _ | ⟨_, _ | _⟩ <;> simp [binTreeAux] at h ⊢
    | succ f ih =>
        intro idx d1 d2 ls1 ls2 hlen
        rcases ls1 with _ | ⟨a1, _ | ⟨b1, t1⟩⟩ <;> rcases ls2 with _ | ⟨a2, _ | ⟨b2, t2⟩⟩
        all_goals try (simp at hlen; done)
        all_goals try rfl
        have htLen : t1.length = t2.length := by simpa using hlen
        have h1 := ih (idx + (a1 :: b1 :: t1).length / 2) (d1 + 2) (d2 + 2)
          ((a1 :: b1 :: t1).drop ((a1 :: b1 :: t1).length / 2))
          ((a2 :: b2 :: t2).drop ((a2 :: b2 :: t2).length / 2)) (by simp [hlen])
        simp only [binTreeAux, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h1 ⊢
        rw [htLen] at h1 ⊢; rw [h1]; exact congrArg _ (ih idx _ _ _ _ (by simp [htLen]))
  simp only [compileAdvUnit, List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
  exact congrArg _ (hBT _ 0 _ _ _ _ (by simp [advDispLeaves]))

private theorem head_false_of_decode_inl {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl : List Bool, bs = false :: tl := by
  rcases bs with _ | ⟨_ | _, tl⟩ <;> simp [BitCodec.decode] at h ⊢

private theorem tail_of_decode_inr {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {b : β}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inr b, rem)) :
    ∃ tl : List Bool, bs = true :: tl ∧ BitCodec.decode (α := β) tl = some (b, rem) := by
  rcases bs with _ | ⟨_ | _, tl⟩
  · simp [BitCodec.decode] at h
  · simp [BitCodec.decode] at h
  · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, hb, heq⟩ := h; cases heq; exact ⟨tl, rfl, hb⟩

private theorem isQueryBoundP_of_ansAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ) {α : Type} (X : OracleComp (unifSpec + W) α)
    (P : (unifSpec + W).Domain → Prop) [DecidablePred P] :
    ∀ {m : ℕ}, IsQueryBoundP X P m →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansB) X) P m := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i _ ih =>
      intro m hB; rw [isQueryBoundP_query_bind_iff] at hB
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases i with u | q
      · change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) >>= _) P m
        rw [isQueryBoundP_query_bind_iff]; exact ⟨hB.1, fun v => ih v (hB.2 v)⟩
      · dsimp only [restrictAnsAt]; rw [bind_map_left]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansB).query (.inr q)) >>= _) P m
        rw [isQueryBoundP_query_bind_iff]; exact ⟨hB.1, fun a => ih a.1 (hB.2 a.1)⟩

private theorem isQueryBoundP_bind_zero_local {ι : Type} {spec : OracleSpec ι}
    {α β : Type} {x : OracleComp spec α} {f : α → OracleComp spec β}
    {P : ι → Prop} [DecidablePred P] (hx : IsQueryBoundP x P 0)
    (hf : ∀ a ∈ support x, IsQueryBoundP (f a) P 0) : IsQueryBoundP (x >>= f) P 0 :=
  (isQueryBoundP_bind hx hf).mono (Nat.zero_le _)

private theorem time_lt_of_ramRunHaltsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S fuel : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (hH : ramRunHaltsAt W w p T Q S ansB memOK post (fuel + 1) c) : c.time < T := by
  have hNF : RAMStep.fault ∉
      supportAnsAt (spec := W) ansB (ramStepWithin (spec := W) w RAMMacros.none T p c) :=
    fun hf => hH.2.2.2.2.2 .fault hf
  rcases hp : p[c.pc]? with _ | instr
  · exact False.elim (hNF (by simp [supportAnsAt, ramStepWithin, hp]))
  · by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
    · have : 0 < ramInstrPreCost w RAMMacros.none instr c.data.regs := by
        cases instr <;> (dsimp [ramInstrPreCost]; omega)
      omega
    · exact False.elim (hNF (by simp [supportAnsAt, ramStepWithin, hp, hPre]))

/-- Per-query step glue for `.query` instructions in Stage-1 / Stage-2 (`≤ 595` steps). -/
@[expose] def stage2PrimQueryGlue : ℕ := 595

/-- Additional per-`SessGA`-query bit-copy glue in Stage-2 (`54 * (n_sess + 1) + 21 * nAns + 10`). -/
@[expose] def stage2SessExtraGlue (n_sess nAns : ℕ) : ℕ :=
  54 * (n_sess + 1) + 21 * nAns + 10

private theorem compileAdvUnit_progDisp {r_A : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    {unitBasePC qPC hPC faultPC : ℕ} {p_A : RAMProgram r_A}
    (hProgUnit : ProgAt p unitBasePC
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx
        regTmp1 regSrcB unitBasePC qPC hPC faultPC p_A)) :
    ProgAt p (advDispBasePC unitBasePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 (advDispBasePC unitBasePC p_A)
        (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC (advQuerySitesAux 0 p_A))) := by
  dsimp only [compileAdvUnit] at hProgUnit
  obtain ⟨_, hP3⟩ := ProgAt.split_append hProgUnit
  simpa [advDispBasePC, List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length, Nat.add_assoc] using hP3

private theorem ramDataFits_queryNext_local {r_A w : ℕ} {d : RAMData r_A}
    (hFits : RAMDataFits w d) (outLen outR : Fin r_A) (bits : List Bool)
    (hFB : Fits w bits.length) :
    RAMDataFits w ⟨Function.update d.regs outLen bits.length,
      writeWords d.mem (d.regs outR) (packBits w bits)⟩ := by
  refine ⟨fun j => by
    by_cases hj : j = outLen
    · subst hj; simpa [Fits] using hFB
    · simp [hj, hFits.1 j], fun addr => ?_⟩
  dsimp only
  by_cases ha : d.regs outR ≤ addr ∧ addr < d.regs outR + (packBits w bits).length
  · have hk' : addr - d.regs outR < (packBits w bits).length := by omega
    rw [show addr = d.regs outR + (addr - d.regs outR) by omega, writeWords_in _ _ _ _ hk']
    exact packBits_mem_lt bits (List.getElem_mem hk')
  · rw [writeWords_out _ _ _ _ (by omega)]; exact hFits.2 addr

private theorem stage2Sub_postHub_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w maxTime primRetPC dispPC unitBasePC k nextPC : ℕ} {outLen : Fin r_A}
    {p₂ : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    (hw1 : 1 ≤ w) (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (hk : k < (advQuerySitesAux 0 p₂).length)
    (hLeafK : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
      (advQuerySitesAux 0 p₂))[k]'(by simp [advDispLeaves, hk]) =
        (fA (r_R := rChain) (r_A := r_A) outLen, nextPC))
    (hProgPR : ProgAt p primRetPC [ .copy regSrcB regOutLen, .jump dispPC ])
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
          (advQuerySitesAux 0 p₂))))
    (c_nh : RAMCfg (linkRegs rChain r_A)) (bitsLen : ℕ)
    (hGL_nh : GlobalStateInv w c_nh) (hpc_nh : c_nh.pc = primRetPC)
    (hOL_nh : c_nh.data.regs regOutLen = bitsLen) (hRI_nh : c_nh.data.regs regRetIdx = k)
    (hTime_nh : c_nh.time + (2 * w + 6) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_nh = ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧ c_d.pc = nextPC ∧ c_d.data.mem = c_nh.data.mem ∧
      c_d.queries = c_nh.queries ∧ c_d.data.regs (fA outLen) = bitsLen ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen → c_d.data.regs rg = c_nh.data.regs rg) ∧
      c_d.time ≤ c_nh.time + 2 * advDispFuel (advQuerySitesAux 0 p₂).length + 4 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let leaves := advDispLeaves embA unitBasePC (advQuerySitesAux 0 p₂)
  have hFuelLeW := advDispFuel_le_of_lt_pow hw1 hSitesLt
  let c_pr1 := RAMCfg.mk (primRetPC + 1) (c_nh.data.set regSrcB bitsLen) (c_nh.time + 1) c_nh.queries c_nh.touched
  let c_pr2 := RAMCfg.mk dispPC c_pr1.data (c_pr1.time + 1) c_pr1.queries c_pr1.touched
  have ePR : ramExec (spec := spec_out) w p maxTime c_nh = ramExec (spec := spec_out) w p maxTime c_pr2 := by
    refine Eq.trans ?_ (exec_jump c_pr1 (hProgPR 1 (by simp)) (by dsimp [c_pr1]; omega))
    simpa [c_pr1, hpc_nh] using exec_copy (spec := spec_out) c_nh
      (by rw [hpc_nh]; exact hProgPR 0 (by simp)) hOL_nh (by omega)
  obtain ⟨c_d, hExDisp, hpcD, hmemD, hqD, htcD, htD, hValD, hFrD⟩ :=
    binTreeAux_exec (spec := spec_out) (maxTime := maxTime) regRetIdx regTmp1 regSrcB
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 dispPC leaves k
      (by simp [leaves, advDispLeaves, hk])
      (by simpa [leaves, advDispLeaves] using le_two_pow_advDispFuel (advQuerySitesAux 0 p₂).length)
      (by unfold Fits; simpa [leaves, advDispLeaves] using hSitesLt)
      hProgDisp c_pr2 rfl
      (by dsimp [c_pr2, c_pr1, RAMData.set]
          rw [Function.update_of_ne (sysReg_ne (by decide) : regRetIdx ≠ regSrcB), hRI_nh, Nat.zero_add])
      (by dsimp [c_pr2, c_pr1]; omega)
  rw [hLeafK] at hpcD hValD hFrD; dsimp only at hpcD hValD
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen → c_d.data.regs rg = c_nh.data.regs rg :=
    fun rg nT1 nSB nOut => (hFrD rg nT1 nOut).trans (Function.update_of_ne nSB _ _)
  exact ⟨c_d, ePR.trans hExDisp,
    globalStateInv_of_fr_wl_fA hGL_nh (L := [regTmp1, regSrcB])
      (by simp [IsLinkWorkOrLowFR, IsLinkWorkSys])
      (fun rg hNot hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        exact hFrAll rg hNot.1 hNot.2 (hA outLen))
      (fun a => by rw [hmemD]; exact hGL_nh.hMemFits a)
      (fun a ha => by rw [htcD] at ha; exact hGL_nh.hTouched a ha),
    hpcD, hmemD, hqD, hValD.trans (by simp [c_pr2, c_pr1, RAMData.set]), hFrAll,
    by dsimp [c_pr2, c_pr1] at htD; omega⟩

private theorem glue_step_split {qA qc g : ℕ} (hQ : qA + 1 ≤ qc) :
    (qc - qA) * g = (qc - (qA + 1)) * g + g := by
  rw [show qc - qA = (qc - (qA + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]

private theorem ico4B_end_le {w outA pb : ℕ} (hPos : 0 < pb)
    (hIco : ∀ x ∈ Finset.Ico outA (outA + pb), x < 4 * bankSz w) :
    outA + pb ≤ 4 * bankSz w := by
  have := hIco (outA + pb - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega

private theorem out_ico4B_of_ge_4B {w outA pb a : ℕ} (h4 : 4 * bankSz w ≤ a)
    (hIco : ∀ x ∈ Finset.Ico outA (outA + pb), x < 4 * bankSz w) :
    a < outA ∨ outA + pb ≤ a := by
  rcases Nat.eq_zero_or_pos pb with rfl | hPos
  · exact Nat.lt_or_ge _ _
  · exact Or.inr (by have := ico4B_end_le hPos hIco; omega)

private theorem mprim_hub_and_disp_exec {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {r_A w slotWords T_A nAns maxTime abortPC dPC faultPC unitBasePC primRetPC dispPC callerID k c0 c1 : ℕ}
    {rets : List ℕ} {p_A : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    {ptr len outR outLen : Fin r_A}
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hCallerLt : callerID < rets.length) (hRetEq : rets[callerID]'hCallerLt = primRetPC)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) rets faultPC p)
    (hTLtBank : T_A ≤ bankSz w) (hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hk : k < (advQuerySitesAux 0 p_A).length) (c_A : RAMCfg r_A)
    (hSite : (advQuerySitesAux 0 p_A)[k] = (c_A.pc, ptr, len, outR, outLen))
    (hProgPR : ProgAt p primRetPC [ .copy regSrcB regOutLen, .jump dispPC ])
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC (advQuerySitesAux 0 p_A))))
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (c_L c_hub : RAMCfg (linkRegs rChain r_A)) (hFitsA : RAMDataFits w c_A.data)
    (hPreT : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A)
    (hIcoIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < 4 * bankSz w)
    (hUnpL : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (.inl pq, rem))
    (hAnsA : ∀ (a : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inl pq)),
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (.inl pq) a →
      let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) ∧
        c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A ∧
        ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < 4 * bankSz w)
    (hMem : ∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a)
    (hGL_hub : GlobalStateInv w c_hub) (hpcHub : c_hub.pc = dPC + queryDispatchLen mode + HE.hubOff)
    (hHCHub : c_hub.data.regs (regHubCaller hrChain) = callerID) (hPos0 : 0 < c0)
    (hAPHub : c_hub.data.regs regAPtr = c_A.data.regs ptr)
    (hALHub : c_hub.data.regs regALen = c_A.data.regs len)
    (hAOHub : c_hub.data.regs regAOut = c_A.data.regs outR)
    (hRIHub : c_hub.data.regs regRetIdx = k)
    (hC0Hub : c_hub.data.regs (capReg 0) = c0) (hC1Hub : c_hub.data.regs (capReg 1) = c1)
    (hFAHub : ∀ j : Fin r_A, c_hub.data.regs (fA j) = c_A.data.regs j)
    (hmemHub : c_hub.data.mem = c_L.data.mem)
    (hPre1 : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      c_hub.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c_A.data.regs len) +
        12 * (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ maxTime)
    (hPre2 : c_hub.time + 40 + 12 * wordsFor w (c_A.data.regs len) ≤ maxTime)
    (hPostT : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a → ∀ tNh,
      tNh ≤ c_hub.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c_A.data.regs len) +
        12 * (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length →
      tNh + (2 * w + 6) ≤ maxTime) :
    ∃ nextH : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_hub) =
        (HE.simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (nextH ans))) ∧
      ∀ ans₁,
        let bits := BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
        ∃ c_d : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := spec_out) w p maxTime (nextH ans₁) = ramExec (spec := spec_out) w p maxTime c_d ∧
          GlobalStateInv w c_d ∧ c_d.pc = unitBasePC + (c_A.pc + 1) ∧
          c_d.data.regs (capReg 0) = c0 - 1 ∧ c_d.data.regs (capReg 1) = c1 ∧
          (∀ j : Fin r_A, c_d.data.regs (fA j) = Function.update c_A.data.regs outLen bits.length j) ∧
          (∀ a < 4 * bankSz w, c_d.data.mem a = writeWords c_A.data.mem (c_A.data.regs outR) (packBits w bits) a) ∧
          (∀ a, (a < 12 * bankSz w ∨ 14 * bankSz w ≤ a) →
            (a < c_A.data.regs outR ∨ c_A.data.regs outR + (packBits w bits).length ≤ a) →
            c_d.data.mem a = c_L.data.mem a) ∧
          (∀ rg, IsHubSavedReg hrChain 0 rg → rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen →
            c_d.data.regs rg = c_hub.data.regs rg) ∧
          c_d.queries = c_hub.queries + 1 ∧
          c_d.time ≤ c_hub.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c_A.data.regs len) +
            12 * (packBits w bits).length + 2 * advDispFuel (advQuerySitesAux 0 p_A).length + 4 := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  obtain ⟨tl, hBsFalse⟩ := head_false_of_decode_inl hDec
  have hPosWIn : 0 < wordsFor w (c_A.data.regs len) := by
    have hUL := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hBsFalse, List.length_cons] at hUL; unfold wordsFor; simp [Nat.ne_of_gt hw0]; omega
  obtain ⟨nextH, hSimH, hPropsH⟩ :=
    HE.exec_mprim G_geom hMode hCallerLt H pq rem c_hub hGL_hub hpcHub hHCHub
      (by rw [hC0Hub]; exact hPos0)
      (by rw [hAPHub, hALHub]; exact ico4B_end_le hPosWIn hIcoIn)
      (by rw [hALHub]; exact hFitsA.1 len) (by rw [hALHub]; omega)
      (by rw [hmemHub, hAPHub, hALHub, hUnpL]; exact hDec)
      (fun a ha => by
        obtain ⟨hFB, _, hTA, hIcoOut⟩ := hAnsA a ((shortAnsAt_sum_inl_iff _ _ pq a).2 ha)
        refine ⟨hFB, by omega, ?_, by rw [hALHub]; exact hPre1 a ha⟩
        rw [hAOHub]; refine ico4B_end_le ?_ hIcoOut
        rw [packBits_length hw0]
        change 0 < wordsFor w (false :: BitCodec.encode (⟨pq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q')).length
        unfold wordsFor; simp [Nat.ne_of_gt hw0]; omega)
      (by rw [hALHub]; exact hPre2)
  refine ⟨nextH, hSimH, fun ans₁ => ?_⟩
  obtain ⟨hGL_nh, hpc_nh, hOL_nh, _, hC0_nh, hSaved_nh, hMemIn_nh, hMemOut_nh, hq_nh, ht_nh⟩ :=
    hPropsH ans₁
  rw [hRetEq] at hpc_nh; rw [hALHub] at ht_nh
  let bits := BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
  obtain ⟨c_d, hExPost, hGL_d, hpcD, hmemD, hqD, hValD, hFrAll, htD⟩ :=
    stage2Sub_postHub_exec (spec_out := spec_out) (outLen := outLen) (nextPC := unitBasePC + c_A.pc + 1) hw1 hSitesLt hk
      (by simp [advDispLeaves, List.getElem_map, hSite]) hProgPR hProgDisp
      (nextH ans₁) bits.length hGL_nh hpc_nh hOL_nh
      ((hSaved_nh regRetIdx (isHubSavedReg_regRetIdx hrChain 0)).trans hRIHub)
      (hPostT ans₁.1 ans₁.2 _ ht_nh)
  have hCapT (c : Fin 4) : capReg (r_R := rChain) (r_A := r_A) c ≠ regTmp1 :=
    capReg_ne_sys c (by decide) (by decide) (by decide) (by decide)
  have hCapS (c : Fin 4) : capReg (r_R := rChain) (r_A := r_A) c ≠ regSrcB :=
    capReg_ne_sys c (by decide) (by decide) (by decide) (by decide)
  refine ⟨c_d, hExPost, hGL_d, by omega,
    by rw [hFrAll (capReg 0) (hCapT 0) (hCapS 0) (capReg_ne_fA 0 _), hC0_nh, hC0Hub],
    by rw [hFrAll (capReg 1) (hCapT 1) (hCapS 1) (capReg_ne_fA 1 _),
        hSaved_nh (capReg 1) (isHubSavedReg_otherCap hrChain (by decide)), hC1Hub],
    fun j => by
      by_cases hj : j = outLen
      · subst hj; rw [Function.update_self, hValD]
      · rw [Function.update_of_ne hj,
          hFrAll (fA j) (sysReg_ne_fA 16 (by decide) j).symm (sysReg_ne_fA 20 (by decide) j).symm
            (fun h => hj (fA_injective h)),
          hSaved_nh (fA j) (isHubSavedReg_fA hrChain 0 j), hFAHub j],
    fun a ha => by
      by_cases hIn : c_A.data.regs outR ≤ a ∧ a < c_A.data.regs outR + (packBits w bits).length
      · have hk' : a - c_A.data.regs outR < (packBits w bits).length := by omega
        rw [hmemD]
        conv_lhs => rw [show a = c_hub.data.regs regAOut + (a - c_A.data.regs outR) by rw [hAOHub]; omega, hMemIn_nh _ hk']
        conv_rhs => rw [show a = c_A.data.regs outR + (a - c_A.data.regs outR) by omega, writeWords_in _ _ _ _ hk']
      · dsimp only [bits] at hIn ⊢
        rw [hmemD, hMemOut_nh a (Or.inl (by unfold hubBuf1Addr; omega)) (by rw [hAOHub]; omega),
          hmemHub, writeWords_out _ _ _ _ (by omega), hMem a ha],
    fun a hOutHub hOutAns => by
      rw [hmemD, hMemOut_nh a (by unfold hubBuf1Addr hubBuf2Addr; omega) (by rw [hAOHub]; exact hOutAns), hmemHub],
    fun rg hS n1 n2 n3 => (hFrAll rg n1 n2 n3).trans (hSaved_nh rg hS),
    hqD.trans hq_nh, by omega⟩

private theorem unpackWords_eq_take_of_le (w : ℕ) (hw0 : 0 < w) (mem : ℕ → ℕ) (addr m n : ℕ)
    (hle : m ≤ n) :
    unpackWords w mem addr m = (unpackWords w mem addr n).take m := by
  apply List.ext_getElem
  · rw [unpackWords_length hw0, List.length_take, unpackWords_length hw0, Nat.min_eq_left hle]
  · intro i hi1 _
    rw [unpackWords_length hw0] at hi1
    rw [List.getElem_take, unpackWords_getElem hw0 mem addr m i hi1,
      unpackWords_getElem hw0 mem addr n i (lt_of_lt_of_le hi1 hle)]

/-- Map an `OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS)` whose `SessGA`
queries are unreachable (`0` budget) into `OracleComp (unifSpec + specAnsAt spec_out ansOut)`. -/
@[expose] def liftStage1AnsComp {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {nAns : ℕ} {α : Type} (dflt : α) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) α →
    OracleComp (unifSpec + specAnsAt spec_out ansOut) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + specAnsAt spec_out ansOut) α)
    (fun a => pure a)
    (fun q _ rec =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>= rec
      | .inr (.inl pq) =>
          HE.simMPrim pq >>= fun ans =>
            rec ⟨ans.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ => nAns) pq ans.1).2 ans.2⟩
      | .inr (.inr _) => pure dflt)

@[simp] theorem liftStage1AnsComp_pure {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {nAns : ℕ} {α : Type} (dflt a : α) :
    liftStage1AnsComp (nAns := nAns) HE dflt (pure a) = pure a := rfl

private theorem liftStage1AnsComp_bind_of_noInr {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {nAns : ℕ} {α β : Type} (dflt₁ : α) (dflt₂ : β)
    (t₁ : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) α)
    (t₂ : α → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) β)
    (hZeroSm : IsQueryBoundP t₁ (fun q => q matches .inr (.inr _)) 0) :
    liftStage1AnsComp HE dflt₂ (t₁ >>= t₂) =
      (liftStage1AnsComp HE dflt₁ t₁ >>= fun x => liftStage1AnsComp HE dflt₂ (t₂ x)) := by
  induction t₁ using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZeroSm; rw [bind_assoc]
      rcases q with u | (pq | sq)
      · change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
            fun v => liftStage1AnsComp HE dflt₂ (mx v >>= t₂)) =
          (((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
            fun v => liftStage1AnsComp HE dflt₁ (mx v)) >>= _)
        rw [bind_assoc]; exact bind_congr fun v => ih v (by simpa using hZeroSm.2 v)
      · change (HE.simMPrim pq >>= fun ans => liftStage1AnsComp HE dflt₂ (mx ⟨ans.1, _⟩ >>= t₂)) =
          ((HE.simMPrim pq >>= fun ans => liftStage1AnsComp HE dflt₁ (mx ⟨ans.1, _⟩)) >>= _)
        rw [bind_assoc]; exact bind_congr fun ans => ih _ (by simpa using hZeroSm.2 _)
      · rcases hZeroSm.1 with hF | hLt
        · exact (hF rfl).elim
        · omega

/-- Optional `17`-instruction `saveTopSlot28` prefix for `l3PrologueCode`. -/
@[expose] def l3ProloguePreCode {r_A : ℕ} (w slotWords inBitLen basePC : ℕ)
    (saveTopSlot28 : Bool) : RAMProgram (linkRegs rChain r_A) :=
  if saveTopSlot28 then
    let nw := wordsFor w inBitLen
    [ .const regAPtr 1,
      .const regOutPtr (slotBase w slotWords 28),
      .const regALen nw ] ++
    copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
    zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + nw) (basePC + 11)
  else []

private theorem l3ProloguePreCode_length {r_A : ℕ} (w slotWords inBitLen basePC : ℕ)
    (saveTopSlot28 : Bool) :
    (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28).length =
      if saveTopSlot28 then 17 else 0 := by
  cases saveTopSlot28 <;> simp [l3ProloguePreCode, copyWordsCode_length, zeroWordsCode_length]

@[expose] def l3PrologueCode {r_A : ℕ}
    (w slotWords inBitLen callerBase hubOff : ℕ) (saveTopSlot28 : Bool)
    (p₁ : RAMProgram r_A)
    (basePC nextPC afterDPC faultPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0
  let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen
  let p1HaltPC := p1QStubPC + 4
  let dispPC := advDispBasePC p1BasePC p₁
  l3ProloguePreCode w slotWords inBitLen basePC saveTopSlot28 ++
  compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++
  [ .const (regHubCaller hrChain) callerBase,
    .jump (afterDPC + hubOff),
    .copy regSrcB regOutLen,
    .jump dispPC ] ++
  [ .const regALen 768,
    .const regOutPtr (ctxSlotAddr w slotWords),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3) ++
  [ .jump nextPC ]

theorem l3PrologueCode_length {r_A : ℕ}
    (w slotWords inBitLen callerBase hubOff : ℕ) (saveTopSlot28 : Bool)
    (p₁ : RAMProgram r_A)
    (basePC nextPC afterDPC faultPC : ℕ) :
    let embA := fA (r_R := rChain) (r_A := r_A)
    let preLen := if saveTopSlot28 then 17 else 0
    let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      0 0 0 0 p₁).length
    (l3PrologueCode w slotWords inBitLen callerBase hubOff saveTopSlot28 p₁
      basePC nextPC afterDPC faultPC).length = preLen + unitLen + 30 := by
  intro embA preLen unitLen; dsimp only [l3PrologueCode]
  have hUL := compileAdvUnit_length_indep p₁ (basePC + preLen)
    (basePC + preLen + unitLen) (basePC + preLen + unitLen + 4) faultPC
  simp only [List.length_append, List.length_cons, List.length_nil,
    l3ProloguePreCode_length, streamAppendCode_length]
  dsimp only [embA, preLen, unitLen] at hUL ⊢; omega

private theorem binTreeAux_progAllowed_inRange {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t → t ≤ basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length → tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | _, _, _, [], _, _ | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, InstrAllowed]
  | _, _, _, [(outR, retPC)], hL, _ => by
      obtain ⟨ho, hr⟩ := hL (outR, retPC) (by simp); simp [binTreeAux, InstrAllowed, ho, hr]
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, hL, hIn => by
      let ls := l₁ :: l₂ :: rest
      let rTree := binTreeAux regRet regTmp regVal fuel (idxBase + ls.length / 2) (basePC + 2) (ls.drop (ls.length / 2))
      let lTree := binTreeAux regRet regTmp regVal fuel idxBase (basePC + 2 + rTree.length) (ls.take (ls.length / 2))
      have hTotLen : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).length =
          2 + rTree.length + lTree.length := by dsimp only [ls, rTree, lTree, binTreeAux]; simp; omega
      refine progAllowed_append (progAllowed_append
        (progAllowed_cons.2 ⟨by simp [InstrAllowed, hTmp],
          progAllowed_cons.2 ⟨hIn (basePC + 2 + rTree.length) (by omega) (by omega), progAllowed_nil _ _⟩⟩)
        (binTreeAux_progAllowed_inRange regRet regTmp regVal hTmp fuel _ (basePC + 2) _
          (fun p hp => hL p (List.mem_of_mem_drop hp))
          (fun t ht1 ht2 => hIn t (by omega) (by change t ≤ basePC + 2 + rTree.length at ht2; omega))))
        (binTreeAux_progAllowed_inRange regRet regTmp regVal hTmp fuel idxBase _ _
          (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t ht1 ht2 => hIn t (by omega) (by change t ≤ basePC + 2 + rTree.length + lTree.length at ht2; omega)))

private theorem advQuerySitesAux_len_add {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length = (advQuerySitesAux 0 xs).length
  | _, [] => rfl
  | pc, i :: rest => by cases i <;> simp [advQuerySitesAux, advQuerySitesAux_len_add (pc + 1) rest, advQuerySitesAux_len_add 1 rest]

private theorem advHaltSitesAux_len_add {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advHaltSitesAux pc xs).length = (advHaltSitesAux 0 xs).length
  | _, [] => rfl
  | pc, i :: rest => by cases i <;> simp [advHaltSitesAux, advHaltSitesAux_len_add (pc + 1) rest, advHaltSitesAux_len_add 1 rest]

private theorem mem_advQuerySitesAux_lt {r_A : ℕ} :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)) {s}, s ∈ advQuerySitesAux pc₀ xs → s.1 < pc₀ + xs.length
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | pc₀, i :: rest, s, h => by
      cases i with
      | query _ _ _ _ =>
          rcases List.mem_cons.1 h with rfl | hR
          · simp
          · have := mem_advQuerySitesAux_lt (pc₀ + 1) rest hR; simp; omega
      | _ => have := mem_advQuerySitesAux_lt (pc₀ + 1) rest h; simp; omega

private theorem compileAdvBodyAux_progAllowed_inRange {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (hEmb : ∀ j, regOK (embA j) = true)
    (advBasePC qStubsBase hStubsBase faultPC L_A maxPC : ℕ)
    (hLA : advBasePC + L_A ≤ maxPC) (hQGe : advBasePC ≤ qStubsBase) (hHGe : advBasePC ≤ hStubsBase)
    (hFault : tgtOK faultPC) (hIn : ∀ t, advBasePC ≤ t → t ≤ maxPC → tgtOK t) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      qStubsBase + 5 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ maxPC →
      hStubsBase + 3 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ maxPC →
      ProgAllowed regOK tgtOK (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs)
  | _, _, [], _, _ => by simp [compileAdvBodyAux, InstrAllowed, hFault]
  | qOrd, hOrd, instr :: rest, hQBnd, hHBnd => by
      simp only [compileAdvBodyAux, progAllowed_cons]
      have ih := fun q' h' hq hh => compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC qStubsBase
        hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn q' h' rest hq hh
      cases instr <;>
        simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons,
          advQuerySitesAux_len_add 1 rest, advHaltSitesAux_len_add 1 rest] at hQBnd hHBnd
      · exact ⟨by simp [InstrAllowed, hEmb], ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨by simp [InstrAllowed, hEmb], ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨by simp [InstrAllowed, hEmb], ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨by simp [InstrAllowed, hEmb], ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨by simp [InstrAllowed], ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨by dsimp [InstrAllowed]; split_ifs <;> [exact hIn _ (by omega) (by omega); exact hFault],
          ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨by dsimp [InstrAllowed]; split_ifs <;> [exact hIn _ (by omega) (by omega); exact hFault],
          ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨by simp [InstrAllowed, hEmb], ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨hIn (qStubsBase + 5 * qOrd) (by omega) (by omega), ih (qOrd + 1) hOrd (by omega) (by omega)⟩
      · exact ⟨hFault, ih qOrd hOrd (by omega) (by omega)⟩
      · exact ⟨hIn (hStubsBase + 3 * hOrd) (by omega) (by omega), ih qOrd (hOrd + 1) (by omega) (by omega)⟩

private theorem compileAdvUnit_progAllowed_inRange {r_A r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEmb : ∀ j, regOK (embA j) = true) (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true) (hTmp : regOK regTmp = true)
    (hQH : tgtOK qHandlerPC) (hHH : tgtOK hHandlerPC) (hFault : tgtOK faultPC)
    (hIn : ∀ t, advBasePC ≤ t → t ≤ advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A).length → tgtOK t) :
    ProgAllowed regOK tgtOK (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A) := by
  have hQStubs : ∀ k₀ sites, ProgAllowed regOK tgtOK (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites) := by
    intro k₀ sites; induction sites generalizing k₀ with
    | nil => exact progAllowed_nil _ _
    | cons s rest ih => exact progAllowed_append (by simp [compileQueryStub, InstrAllowed, hP, hL, hO, hR, hQH]) (ih _)
  have hHStubs : ∀ sites, ProgAllowed regOK tgtOK (compileHaltStubs embA regAPtr regALen hHandlerPC sites) := by
    intro sites; induction sites with
    | nil => exact progAllowed_nil _ _
    | cons s rest ih => exact progAllowed_append (by simp [compileHaltStub, InstrAllowed, hP, hL, hHH]) ih
  let totLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A).length
  have hTotGe : p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length + 3 * (advHaltSitesAux 0 p_A).length +
      (binTreeAux regRetIdx regTmp regVal (advDispFuel (advQuerySitesAux 0 p_A).length) 0
        (advBasePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length + 3 * (advHaltSitesAux 0 p_A).length)
        (advDispLeaves embA advBasePC (advQuerySitesAux 0 p_A))).length = totLen := by
    simp only [totLen, compileAdvUnit, List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
  dsimp only [compileAdvUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC _ _ faultPC p_A.length (advBasePC + totLen)
      (by omega) (by omega) (by omega) hFault hIn 0 0 p_A (by omega) (by omega))
    (hQStubs 0 _)) (hHStubs _))
    (binTreeAux_progAllowed_inRange regRetIdx regTmp regVal hTmp _ 0 _ _
      (fun p hp => by
        simp only [advDispLeaves, List.mem_map] at hp; obtain ⟨s, hs, rfl⟩ := hp
        have := mem_advQuerySitesAux_lt 0 p_A hs; exact ⟨hEmb s.2.2.2.2, hIn (advBasePC + s.1 + 1) (by omega) (by omega)⟩)
      (fun t ht1 ht2 => hIn t (by omega) (by omega)))

private theorem advDispBasePC_le_unit {r_A : ℕ} (p₁ : RAMProgram r_A) (basePC : ℕ) :
    advDispBasePC basePC p₁ ≤ basePC + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length := by
  unfold advDispBasePC compileAdvUnit
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]; omega

theorem l3PrologueCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords inBitLen callerBase hubOff : ℕ) (hHubOff : hubOff ≤ 447)
    (saveTopSlot28 : Bool) (p₁ : RAMProgram r_A)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hNext : tgtOK nextPC) (hAfter : ∀ off, off ≤ 447 → tgtOK (afterDPC + off)) (hFlt : tgtOK faultPC)
    (hIn : ∀ t, basePC ≤ t →
      t ≤ basePC + ((if saveTopSlot28 then 17 else 0) +
        (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 30) →
      tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (l3PrologueCode w slotWords inBitLen callerBase hubOff saveTopSlot28 p₁ basePC nextPC afterDPC faultPC) := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0; let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen; let p1HaltPC := p1QStubPC + 4; let dispPC := advDispBasePC p1BasePC p₁
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hDispLe : dispPC ≤ p1BasePC + unitLen := advDispBasePC_le_unit p₁ p1BasePC
  have hIn' : ∀ t, basePC ≤ t → t ≤ p1HaltPC + 26 → tgtOK t := fun t h1 h2 =>
    hIn t h1 (by dsimp [p1HaltPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at h2 ⊢; omega)
  dsimp only [l3PrologueCode]
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_)
    (by simp [ProgAllowed, InstrAllowed, hNext])
  · cases saveTopSlot28 with
    | false => simp [l3ProloguePreCode, ProgAllowed]
    | true =>
        dsimp only [l3ProloguePreCode]; simp only [↓reduceIte]
        have hGe17 : basePC + 17 ≤ p1HaltPC + 26 := by dsimp [p1HaltPC, p1QStubPC, p1BasePC, preLen]; omega
        refine progAllowed_append (progAllowed_append
          (by simp [ProgAllowed, InstrAllowed, isProtectedCapReg, sysReg])
          (by simp [copyWordsCode, ProgAllowed, InstrAllowed, isProtectedCapReg, sysReg,
                hIn' (basePC + 3 + 8) (by omega) (by omega), hIn' (basePC + 3 + 1) (by omega) (by omega)]))
          (zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11) rfl rfl
            (hIn' (basePC + 11 + 2) (by omega) (by omega)) (hIn' (basePC + 11 + 6) (by omega) (by omega)))
  · exact compileAdvUnit_progAllowed_inRange embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB p1BasePC p1QStubPC p1HaltPC faultPC p₁
      (fun k => by simp [embA, not_isProtectedCapReg_fA]) rfl rfl rfl rfl rfl
      (hIn' p1QStubPC (by dsimp [p1QStubPC, p1BasePC]; omega) (by omega))
      (hIn' p1HaltPC (by dsimp [p1HaltPC, p1QStubPC, p1BasePC]; omega) (by omega))
      hFlt (fun t ht1 ht2 => by rw [hUL] at ht2; exact hIn' t (by dsimp [p1BasePC] at ht1; omega) (by dsimp [p1HaltPC, p1QStubPC, unitLen, embA] at ht2 ⊢; omega))
  · have hDispIn : tgtOK dispPC := hIn' dispPC (by unfold dispPC advDispBasePC; dsimp [p1BasePC]; omega) (by omega)
    dsimp only [dispPC, p1BasePC, preLen] at hDispIn
    have hNotHC : isProtectedCapReg (regHubCaller (r_A := r_A) hrChain) = false := not_isProtectedCapReg_fR (r_A := r_A) 0
    simp only [ProgAllowed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by simp [InstrAllowed, hNotHC], hAfter hubOff hHubOff, by simp [InstrAllowed, isProtectedCapReg, sysReg], hDispIn⟩
  · simp [ProgAllowed, InstrAllowed, isProtectedCapReg, sysReg]
  · apply streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (p1HaltPC + 3)
    all_goals first | rfl | exact hIn' _ (by dsimp [p1HaltPC, p1QStubPC, p1BasePC]; omega) (by omega)

theorem l3PrologueCode_instrBits_le {r_A w slotWords inBitLen callerBase hubOff : ℕ}
    (G_geom : BankGeom w slotWords) (hHubOff : hubOff ≤ 447)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w) (hCallerLt : callerBase < immCapC)
    (saveTopSlot28 : Bool) (p₁ : RAMProgram r_A) (basePC nextPC afterDPC faultPC : ℕ)
    (hEnd : basePC + ((if saveTopSlot28 then 17 else 0) +
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 30) + 10 < immCapC)
    (hNext : nextPC < immCapC) (hAfter : afterDPC + 460 < immCapC) (hFlt : faultPC < immCapC) :
    ((l3PrologueCode w slotWords inBitLen callerBase hubOff saveTopSlot28 p₁ basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤
    512 * (p₁.map ramInstrBits).sum + 26000 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0; let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen; let p1HaltPC := p1QStubPC + 4; let dispPC := advDispBasePC p1BasePC p₁
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hCapLe : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
  have hU := compileAdvUnit_instrSum_le_chain p1BasePC p1QStubPC p1HaltPC faultPC p₁
    (by dsimp only [embA, p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen] at hUL hEnd ⊢; rw [hUL]; omega)
    (by dsimp only [p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)
    (by dsimp only [p1HaltPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega) (by omega)
  have hDispLt : dispPC < immCapC := by
    have := advDispBasePC_le_unit p₁ p1BasePC; dsimp [dispPC, p1BasePC, preLen, unitLen, embA] at this hEnd ⊢; omega
  have hT28 : slotBase w slotWords 28 < immCapC := G_geom.slot_lt_immCap (by decide)
  have hCtxLt : ctxSlotAddr w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have hB4 : 4 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hC : ∀ k, k ≤ 768 → k < immCapC := fun _ hk => lt_of_le_of_lt hk (by unfold immCapC; decide)
  have hPreBits : ((l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28).map ramInstrBits).sum ≤ 500 * 17 := by
    cases saveTopSlot28 with
    | false => simp [l3ProloguePreCode]
    | true =>
        dsimp only [l3ProloguePreCode]; simp only [↓reduceIte]
        have hSmPre : ProgSmallC
            (([ .const regAPtr 1, .const regOutPtr (slotBase w slotWords 28), .const regALen (wordsFor w inBitLen) ] : RAMProgram (linkRegs rChain r_A)) ++
              copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
              zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11)) :=
          progSmallC_append (progSmallC_append
            (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hC 1 (by decide), hT28, show wordsFor w inBitLen < immCapC by omega])
            (by apply copyWordsCode_progSmallC; all_goals first | exact regSmall_sys _ | omega))
            (by apply zeroWordsCode_progSmallC; all_goals first | exact regSmall_sys _ | omega)
        have hSum := ramInstrBits_sum_le_of_progSmallC hSmPre
        simp only [List.length_append, List.length_cons, List.length_nil, copyWordsCode_length, zeroWordsCode_length] at hSum; omega
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  have hSmTail : ProgSmallC
      (([ .const (regHubCaller hrChain) callerBase, .jump (afterDPC + hubOff), .copy regSrcB regOutLen, .jump dispPC ] : RAMProgram (linkRegs rChain r_A)) ++
        [ .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0 ] ++
        streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3) ++
        [ .jump nextPC ]) :=
    progSmallC_append (progSmallC_append (progSmallC_append
      (by simp [ProgSmallC, InstrSmallC, rsHC, regSmall_sys, hCallerLt, show afterDPC + hubOff < immCapC by omega, hDispLt])
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hC 768 le_rfl, hCtxLt, hC 0 (by decide)]))
      (by apply streamAppendCode_progSmallC
          all_goals first | exact regSmall_sys _ | (dsimp [p1HaltPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)))
      (by simp [ProgSmallC, InstrSmallC, hNext])
  have hBTail := ramInstrBits_sum_le_of_progSmallC hSmTail
  simp only [List.length_append, List.length_cons, List.length_nil, streamAppendCode_length, List.map_append, List.sum_append] at hBTail
  dsimp only [l3PrologueCode]; simp only [List.map_append, List.sum_append]
  dsimp only [embA, p1BasePC, p1QStubPC, p1HaltPC, dispPC, preLen, unitLen] at hU hPreBits hBTail ⊢; omega

private theorem zeroSmExec_stage1 {Pt : Type} [BitCodec Pt] {ℓ r_A w T_exec c_exec Sp nAns : ℕ}
    (p₁ : RAMProgram r_A) {post₁ : List Bool → RAMSnapshot r_A → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r_A) (wAcc : ℕ),
      ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false) p₁ T_exec
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) fuel c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c)) (fun q => q matches .inr (.inr _)) 0
  | 0, _, _, hHT, _ => False.elim hHT
  | fuel + 1, c, wAcc, hHT, hC => by
      have hLt := time_lt_of_ramRunHaltsAt (ramRunHaltsTimedWords_to_ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) hHT)
      rw [ramExec_step w p₁ T_exec c hLt, simulateQ_bind]
      refine isQueryBoundP_bind_zero_local (isQueryBoundP_of_ansAt (W := MPrimGA ℓ Pt + SessGA ℓ) _ _ _ (m := 0) ?_) fun st hst => ?_
      · unfold ramStepWithin; rcases hp : p₁[c.pc]? with _ | instr
        · exact isQueryBoundP_pure _ _ _
        · dsimp only; split_ifs with hPre
          · refine isQueryBoundP_bind_zero_local ?_ fun st _ => by cases st <;> (dsimp only; try split_ifs) <;> exact isQueryBoundP_pure _ _ _
            unfold ramStep; simp only [hp]; cases instr with
            | rand d s =>
                change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).query (.inl (c.data.regs s))) >>= _) _ 0
                rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun _ => isQueryBoundP_pure _ _ _⟩
            | query ptr len outR outLen =>
                dsimp only; split_ifs with hFitIn
                · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨pq | sq, rem⟩
                  · exact isQueryBoundP_pure _ _ _
                  · change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).query (.inr (.inl pq))) >>= _) _ 0
                    rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun _ => by dsimp only; split_ifs <;> exact isQueryBoundP_pure _ _ _⟩
                  · exfalso; obtain ⟨_, hBsTrue, _⟩ := tail_of_decode_inr hDec
                    have hHd := hC.1; simp only [hp] at hHd; simp only [ramInstrPreCost] at hPre
                    have hF := hHd (by omega); rw [hBsTrue] at hF; simp at hF
                · exact isQueryBoundP_pure _ _ _
            | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none, isQueryBoundP_pure]
            | _ => dsimp only; (try split_ifs) <;> exact isQueryBoundP_pure _ _ _
          · exact isQueryBoundP_pure _ _ _
      · have hN := hHT.2.2.2.2.2 st hst; have hCN := hC.2 st hst
        cases st with
        | fault => exact False.elim hN
        | halt _ _ => exact isQueryBoundP_pure _ _ _
        | next c' =>
            dsimp only [ramRunHaltsTimedWords] at hN; rcases hp : p₁[c.pc]? with _ | ins <;> simp only [hp] at hN
            · exact zeroSmExec_stage1 p₁ fuel c' wAcc hN hCN
            · cases ins with
              | query _ _ _ _ => dsimp only at hN; split_ifs at hN <;> exact zeroSmExec_stage1 p₁ fuel c' _ hN hCN
              | _ => exact zeroSmExec_stage1 p₁ fuel c' wAcc hN hCN

private theorem l3ProloguePre_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime basePC cap0 cap1 : ℕ} {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProgPre : ProgAt p basePC (l3ProloguePreCode w slotWords inBitLen basePC saveTopSlot28))
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (c_prol : RAMCfg (linkRegs rChain r_A))
    (hGProl : GlobalStateInv w c_prol) (hpcProl : c_prol.pc = basePC)
    (hCap0Prol : c_prol.data.regs (capReg 0) = cap0) (hCap1Prol : c_prol.data.regs (capReg 1) = cap1)
    (hFR0 : ∀ i : Fin rChain, c_prol.data.regs (fR i) = 0)
    (hFA0 : ∀ k : Fin r_A, c_prol.data.regs (fA k) = 0)
    (hM0 : c_prol.data.mem 0 = inBitLen)
    (hMIn : ∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j])
    (hMZero : ∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0)
    (hQ0 : c_prol.queries = 0)
    (hTimePre : c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) ≤ maxTime) :
    ∃ c_p1 : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_prol = ramExec (spec := spec_out) w p maxTime c_p1 ∧
      GlobalStateInv w c_p1 ∧ c_p1.pc = basePC + (if saveTopSlot28 then 17 else 0) ∧
      c_p1.data.regs (capReg 0) = cap0 ∧ c_p1.data.regs (capReg 1) = cap1 ∧
      (∀ i : Fin rChain, c_p1.data.regs (fR i) = 0) ∧ (∀ k : Fin r_A, c_p1.data.regs (fA k) = 0) ∧
      (∀ a < 12 * bankSz w, c_p1.data.mem a = 0) ∧
      (saveTopSlot28 = true →
        unpackWords w c_p1.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) ∧
      c_p1.queries = 0 ∧
      c_p1.time ≤ c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  cases saveTopSlot28 with
  | false =>
      have hIB0 : inBitLen = 0 := hInZeroFalse rfl
      refine ⟨c_prol, rfl, hGProl, by simp [hpcProl], hCap0Prol, hCap1Prol, hFR0, hFA0, fun a _ => ?_,
        fun h => Bool.noConfusion h, hQ0, by simp⟩
      by_cases ha0 : a = 0
      · subst ha0; rw [hM0, hIB0]
      · exact hMZero a (by rw [hIB0, wordsFor_zero]; omega)
  | true =>
      dsimp only [l3ProloguePreCode] at hProgPre; simp only [↓reduceIte] at hProgPre hTimePre
      obtain ⟨hPre01, hPreZero0⟩ := ProgAt.split_append hProgPre
      obtain ⟨hPreConsts, hPreCopy0⟩ := ProgAt.split_append hPre01
      let nw := wordsFor w inBitLen; let t28 := slotBase w slotWords 28
      have hNwSlot : nw ≤ 2 * slotWords := hInSlot rfl
      have hT28Ge : 14 * bankSz w + 28 * slotWords ≤ t28 := by unfold t28 slotBase; omega
      have hT28End : t28 + nw ≤ 15 * bankSz w := by have := G_geom.hSlot_fit; unfold t28 slotBase; omega
      obtain ⟨e02, hFr3⟩ := exec_three_consts (spec := spec_out) (w := w) (maxTime := maxTime) hPreConsts
        (by unfold Fits; clear * - hPow hPosB; omega)
        (by unfold Fits; clear * - hT28End hPow hPosB; omega)
        (by unfold Fits; clear * - hInBank0 hPow hPosB; omega)
        c_prol hpcProl (by clear * - hTimePre; omega)
      set s3 : RAMCfg (linkRegs rChain r_A) :=
        ⟨basePC + 3, ((c_prol.data.set regAPtr 1).set regOutPtr t28).set regALen nw,
          c_prol.time + 3, c_prol.queries, c_prol.touched⟩
      have hCWR : CopyWordsRegs (r := linkRegs rChain r_A)
          regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 := by
        constructor <;> exact sysReg_ne (by decide)
      have hAP3 : s3.data.regs regAPtr = 1 := by
        simp [s3, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regOutPtr)]
      have hOP3 : s3.data.regs regOutPtr = t28 := by
        simp [s3, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regALen)]
      have hAL3 : s3.data.regs regALen = nw := by simp [s3, RAMData.set]
      have hO3 : s3.data.regs regOne = 1 := (hFr3 regOne (by simp [sysReg, Fin.ext_iff])).trans hGProl.hOne
      obtain ⟨s4, e3, hpc4, hmem4, hq4, htc4, ht4, hfr4⟩ :=
        copyWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hCWR
          (by simpa [Nat.add_assoc] using hPreCopy0) s3 rfl hO3
          (by rw [hAP3, hAL3, hOP3]; clear * - hInBank0 hT28Ge; exact Or.inl (by omega))
          (by rw [hAP3, hAL3]; unfold Fits; clear * - hInBank0 hPow hPosB; omega)
          (by rw [hOP3, hAL3]; unfold Fits; clear * - hT28End hPow hPosB; omega)
          (by rw [hAL3]; dsimp [s3, nw]; clear * - hTimePre; omega)
      rw [hAP3, hOP3, hAL3] at hmem4 htc4; rw [hAL3] at ht4
      have hNodupZ : List.Nodup ([regZero, regOne, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))) := by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        repeat' first | constructor | exact sysReg_ne (by decide)
      obtain ⟨s5, e4, hpc5, hmem5, hq5, htc5, ht5, hfr5⟩ :=
        zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
          regZero regOne regTmp1 regTmp2 hNodupZ 0 (1 + nw) (basePC + 11)
          (by unfold Fits; rw [Nat.zero_add]; dsimp [nw]; clear * - hInBank0 hPow hPosB; omega)
          (by simpa [copyWordsCode_length, Nat.add_assoc] using hPreZero0) s4 (by omega)
          ((hfr4 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
            ((hFr3 regZero (by simp [sysReg, Fin.ext_iff])).trans hGProl.hZero))
          ((hfr4 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hO3)
          (by dsimp [s3, nw] at ht4 ⊢; clear * - ht4 hTimePre; omega)
      have hFr5 : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) →
          s5.data.regs rg = c_prol.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nAP, nOP, nAL, nCu, nT1, nT2⟩
        rw [hfr5 rg nT1 nT2, hfr4 rg nCu nT1 nT2, hFr3 rg (by simp [nAP, nOP, nAL])]
      have hSub5 : ∀ y ∈ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))),
          IsLinkWorkSys y := by simp [IsLinkWorkSys]
      have hG5 : GlobalStateInv w s5 :=
        globalStateInv_of_fr_wl hGProl (fun y hy => Or.inl (hSub5 y hy)) hFr5
          (fun a => by
            rw [hmem5]; unfold zeroMemRange; split_ifs
            · exact Nat.two_pow_pos w
            · rw [hmem4]; unfold copyWordsMem; split_ifs <;> exact hGProl.hMemFits _)
          (fun a ha => by
            rw [htc5] at ha; rcases Finset.mem_union.1 ha with ha4 | haZ
            · rcases Finset.mem_union.1 (htc4 ha4) with ha0S | haD
              · rcases Finset.mem_union.1 ha0S with ha0 | haS
                · exact hGProl.hTouched a ha0
                · simp only [Finset.mem_Ico] at haS; dsimp [nw] at haS; clear * - haS hInBank0 hPow hPosB; omega
              · simp only [Finset.mem_Ico] at haD; clear * - haD hT28End hPow hPosB; omega
            · simp only [Finset.mem_Ico] at haZ; dsimp [nw] at haZ; clear * - haZ hInBank0 hPow hPosB; omega)
      have hUnpT28 : unpackWords w s5.data.mem t28 inBitLen = BitCodec.encode x := by
        rw [← hInEq]
        refine (unpackWords_congr w t28 _ fun j hj => ?_).trans
          (unpackWords_writeWords_packBits hw0 (fun _ => 0) t28 (BitCodec.encode x))
        rw [hInEq] at hj; have hjP : j < (packBits w (BitCodec.encode x)).length := by rw [packBits_length hw0, hInEq]; exact hj
        rw [hmem5]; unfold zeroMemRange; simp only [show ¬ (0 ≤ t28 + j ∧ t28 + j < 0 + (1 + nw)) by omega, ↓reduceIte]
        rw [hmem4]; unfold copyWordsMem; simp only [show t28 ≤ t28 + j ∧ t28 + j < t28 + nw by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        exact (hMIn j hjP).trans (writeWords_in _ _ _ j hjP).symm
      refine ⟨s5, e02.trans (e3.trans e4), hG5, by simp only [↓reduceIte]; omega,
        (hFr5 (capReg 0) (not_mem_of_sub (fun y hy => Or.inl (hSub5 y hy)) (fun _ => link_capReg_ne_wl 0))).trans hCap0Prol,
        (hFr5 (capReg 1) (not_mem_of_sub (fun y hy => Or.inl (hSub5 y hy)) (fun _ => link_capReg_ne_wl 1))).trans hCap1Prol,
        fun i => (hFr5 (fR i) (not_mem_of_sub hSub5 (fun _ => link_fR_ne_work i))).trans (hFR0 i),
        fun k => (hFr5 (fA k) (not_mem_of_sub (fun y hy => Or.inl (hSub5 y hy)) (fun _ => link_fA_ne_wl k))).trans (hFA0 k),
        fun a ha12 => by
          rw [hmem5]; unfold zeroMemRange; split_ifs
          · rfl
          · rw [hmem4]; unfold copyWordsMem
            simp only [show ¬ (t28 ≤ a ∧ a < t28 + nw) by omega, ↓reduceIte]
            exact hMZero a (by omega),
        fun _ => hUnpT28, by rw [hq5, hq4]; exact hQ0,
        by dsimp [s3, nw] at ht5 ht4 ⊢; clear * - ht5 ht4; omega⟩

private theorem l3PrologueHalt_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime p1HaltPC nextPC : ℕ} {ptr len : Fin r_A}
    {p : RAMProgram (linkRegs rChain r_A)} (G_geom : BankGeom w slotWords)
    (hProgHPre : ProgAt p p1HaltPC
      [ .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0 ])
    (hProgApp : ProgAt p (p1HaltPC + 3)
      (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)))
    (hProgEnd : ProgAt p (p1HaltPC + 25) [ .jump nextPC ])
    (c_A : RAMCfg r_A) (c_L c_h0 : RAMCfg (linkRegs rChain r_A))
    (outBits : List Bool) (ctx : PrefixCtx) (hGL : GlobalStateInv w c_L)
    (hpcH0 : c_h0.pc = p1HaltPC) (hmemH0 : c_h0.data.mem = c_L.data.mem)
    (hqH0 : c_h0.queries = c_L.queries) (htcH0 : c_h0.touched = c_L.touched)
    (hAPH0 : c_h0.data.regs regAPtr = c_A.data.regs ptr)
    (hFrH0 : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAPtr, regALen] : List _) → c_h0.data.regs rg = c_L.data.regs rg)
    (hUnpH : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hTake768 : outBits.take 768 = BitCodec.encode ctx) (h768LeReg : 768 ≤ c_A.data.regs len)
    (hFitH : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hIcoH : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
      (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < 4 * bankSz w)
    (hTimeH0 : c_h0.time + (21 * 768 + 6) ≤ maxTime) :
    ∃ c_next : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_h0 = ramExec (spec := spec_out) w p maxTime c_next ∧
      GlobalStateInv w c_next ∧ c_next.pc = nextPC ∧
      c_next.data.mem = writeWords c_L.data.mem (ctxSlotAddr w slotWords) (packBits w (BitCodec.encode ctx)) ∧
      c_next.queries = c_L.queries ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_next.data.regs rg = c_L.data.regs rg) ∧
      (14 * bankSz w + slotWords ≤ ctxSlotAddr w slotWords ∧
        ctxSlotAddr w slotWords + (packBits w (BitCodec.encode ctx)).length ≤ slotBase w slotWords 28) ∧
      c_next.time ≤ c_h0.time + (21 * 768 + 6) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSLo := G_geom.hSlot_lo
  have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let ctxSlot := ctxSlotAddr w slotWords
  have hCtxGe : 14 * bankSz w + slotWords ≤ ctxSlot := by unfold ctxSlot ctxSlotAddr slotBase; omega
  have hCtxEnd : ctxSlot + wordsFor w 768 ≤ 14 * bankSz w + 5 * slotWords := by
    unfold ctxSlot ctxSlotAddr slotBase wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have h2 : (768 + w - 1) / w ≤ 16 := Nat.div_le_of_le_mul (by have := G_geom.hw_lo; omega)
    clear * - h2 hSLo; omega
  have h768Fits : Fits w 768 := by
    unfold Fits; have h1 : 768 < 2 ^ 64 := by decide
    have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) G_geom.hw_lo; omega
  obtain ⟨eh02, hFr3⟩ := exec_three_consts (spec := spec_out) (maxTime := maxTime) hProgHPre h768Fits
    (by unfold Fits; clear * - hCtxEnd hSF hPow hPosB; omega) (Nat.two_pow_pos w)
    c_h0 hpcH0 (by clear * - hTimeH0; omega)
  set h3 : RAMCfg (linkRegs rChain r_A) :=
    ⟨p1HaltPC + 3, ((c_h0.data.set regALen 768).set regOutPtr ctxSlot).set regSrcB 0,
      c_h0.time + 3, c_h0.queries, c_h0.touched⟩
  have hAP_h3 : h3.data.regs regAPtr = c_A.data.regs ptr :=
    (hFr3 regAPtr (by simp [sysReg, Fin.ext_iff])).trans hAPH0
  have hAL_h3 : h3.data.regs regALen = 768 := by
    simp [h3, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regSrcB),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr)]
  have hOP_h3 : h3.data.regs regOutPtr = ctxSlot := by
    simp [h3, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regSrcB)]
  have hSB_h3 : h3.data.regs regSrcB = 0 := by simp [h3, RAMData.set]
  have hW768Le : wordsFor w 768 ≤ wordsFor w (c_A.data.regs len) := wordsFor_mono w h768LeReg
  have hPosW768 : 0 < wordsFor w 768 := by unfold wordsFor; simp [Nat.ne_of_gt hw0]; omega
  obtain ⟨h4, eh3, hpcH4, _, hmemH4, hqH4, htcH4, htH4, hfrH4⟩ :=
    streamAppendCode_exec (spec := spec_out) (maxTime := maxTime) hw0 bankLink_streamAppendRegs hProgApp
      c_L.data.mem [] h3 rfl
      ((hFr3 regZero (by simp [sysReg, Fin.ext_iff])).trans ((hFrH0 regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero))
      ((hFr3 regOne  (by simp [sysReg, Fin.ext_iff])).trans ((hFrH0 regOne  (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne))
      ((hFr3 regW    (by simp [sysReg, Fin.ext_iff])).trans ((hFrH0 regW    (by simp [sysReg, Fin.ext_iff])).trans hGL.hW))
      hSB_h3 (by change c_h0.data.mem = _; rw [hmemH0, packBits_nil, writeWords_nil])
      (by rw [hAP_h3, hAL_h3, hOP_h3]
          have hIn := hIcoH (c_A.data.regs ptr + wordsFor w 768 - 1)
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          exact Or.inl (by omega))
      (by rw [hAL_h3]; exact h768Fits)
      (by rw [hAP_h3, hAL_h3]; unfold Fits at hFitH ⊢; omega)
      (by rw [List.length_nil, Nat.zero_add, hAL_h3]; exact h768Fits)
      (by rw [hOP_h3, List.length_nil, Nat.zero_add, hAL_h3]; unfold Fits; clear * - hCtxEnd hSF hPow hPosB; omega)
      (by rw [hAL_h3]; dsimp [h3]; clear * - hTimeH0; omega)
  rw [hOP_h3, hAP_h3, hAL_h3, List.nil_append, show h3.data.mem = c_L.data.mem from hmemH0,
    unpackWords_eq_take_of_le w hw0 c_L.data.mem (c_A.data.regs ptr) 768 (c_A.data.regs len) h768LeReg,
    hUnpH, hTake768] at hmemH4
  let c_next := RAMCfg.mk nextPC h4.data (h4.time + 1) h4.queries h4.touched
  have eh4 : ramExec (spec := spec_out) w p maxTime h4 = ramExec (spec := spec_out) w p maxTime c_next := by
    have hpcH4' : h4.pc = p1HaltPC + 25 := by omega
    simpa [c_next, hpcH4'] using exec_jump (spec := spec_out) h4 (by rw [hpcH4']; exact hProgEnd 0 (by simp))
      (by rw [hAL_h3] at htH4; dsimp [h3] at htH4; clear * - htH4 hTimeH0; omega)
  have hFrNext : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_next.data.regs rg = c_L.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nAP, nAL, nOP, nSB, nCu, nT1, nT2, nT3⟩
    rw [show c_next.data.regs rg = h4.data.regs rg from rfl, hfrH4 rg (by simp [nSB, nCu, nT1, nT2, nT3]),
      hFr3 rg (by simp [nAL, nOP, nSB]), hFrH0 rg (by simp [nAP, nAL])]
  have hGL_next : GlobalStateInv w c_next :=
    globalStateInv_of_fr_wl hGL (fun y hy => Or.inl (bankLink_sub_halt8 y hy)) hFrNext
      (fun a => by change h4.data.mem a < 2 ^ w; rw [hmemH4]; exact writeWords_packBits_lt hGL.hMemFits _ _ a)
      (fun a ha => by
        have ha4 := htcH4 ha; rw [hAP_h3, hAL_h3, hOP_h3] at ha4
        change a ∈ (c_h0.touched ∪ _) ∪ _ at ha4; rw [htcH0] at ha4
        simp only [List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at ha4
        rcases ha4 with (ha0 | hI1) | hI2
        · exact hGL.hTouched a ha0
        · have hIn := hIcoH a (Finset.mem_Ico.2 ⟨hI1.1, lt_of_lt_of_le hI1.2 (by omega)⟩); omega
        · clear * - hI2 hCtxEnd hSF hPow hPosB; omega)
  exact ⟨c_next, eh02.trans (eh3.trans eh4), hGL_next, rfl, hmemH4,
    by dsimp [c_next]; rw [hqH4]; exact hqH0, hFrNext,
    ⟨hCtxGe, by rw [packBits_length hw0, encode_prefixCtx_length]; unfold slotBase; clear * - hCtxEnd; omega⟩,
    by rw [hAL_h3] at htH4; dsimp [c_next, h3] at htH4 ⊢; clear * - htH4; omega⟩

/-- **Universal Stage-1 Prologue `CoupPureQB` Execution Engine (`l3Prologue_exec_coupQB`).** -/
theorem l3Prologue_exec_coupQB {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {In_top β : Type} [BitCodec In_top]
    {r_A w slotWords depth inBitLen callerBase T_exec c_exec W_mp Sp nAns : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hCallerSmall : callerBase ≤ 64)
    (p₁ : RAMProgram r_A)
    {post₁ : List Bool → RAMSnapshot r_A → ℕ → ℕ → ℕ → Prop}
    (hPostCtx : ∀ out snap₁ t₁ q₁ w₁, post₁ out snap₁ t₁ q₁ w₁ →
      ∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem))
    (hTExecLtBank : T_exec ≤ bankSz w)
    (hSitesLt : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r_A) [])
    {maxTime abortPC dPC faultPC basePC nextPC : ℕ}
    {preRets postRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ [basePC + (if saveTopSlot28 then 17 else 0) +
        (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 2] ++ postRets)
      faultPC p)
    (hPreLen : preRets.length = callerBase)
    (hProg : ProgAt p basePC
      (l3PrologueCode w slotWords inBitLen callerBase HE.hubOff saveTopSlot28 p₁
        basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (postStart : ℕ)
    (K_halt : List Bool × RAMSnapshot r_A → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (cap0 cap1 : ℕ) (c_prol : RAMCfg (linkRegs rChain r_A))
    (hGProl : GlobalStateInv w c_prol) (hpcProl : c_prol.pc = basePC)
    (hCap0Prol : c_prol.data.regs (capReg 0) = cap0) (hCap1Prol : c_prol.data.regs (capReg 1) = cap1)
    (hFR0 : ∀ i : Fin rChain, c_prol.data.regs (fR i) = 0)
    (hFA0 : ∀ k : Fin r_A, c_prol.data.regs (fA k) = 0)
    (hM0 : c_prol.data.mem 0 = inBitLen)
    (hMIn : ∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j])
    (hMZero : ∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0)
    (hQ0 : c_prol.queries = 0)
    (hTimeProl : c_prol.time + ((if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
      T_exec + c_exec * stage2PrimQueryGlue + 12 * W_mp + 16200) + postStart ≤ maxTime)
    (hCont : ∀ (out₁ : List Bool) (snap₁ : RAMSnapshot r_A)
        (ctx : PrefixCtx) (rem : List Bool) (t₁ q₁ w₁ : ℕ)
        (c_next : RAMCfg (linkRegs rChain r_A)),
      post₁ out₁ snap₁ t₁ q₁ w₁ →
      BitCodec.decode out₁ = some (ctx, rem) →
      RAMDataFits w snap₁.data →
      t₁ ≤ T_exec → q₁ ≤ c_exec → w₁ ≤ W_mp →
      GlobalStateInv w c_next →
      snapInitP0 w snap₁ c_next.data.mem (fun k => c_next.data.regs (fA k)) →
      unpackWords w c_next.data.mem (ctxSlotAddr w slotWords) 768 = BitCodec.encode ctx →
      (∀ a, 4 * bankSz w ≤ a → a < (4 + depth) * bankSz w → c_next.data.mem a = 0) →
      (∀ i : Fin rChain,
        ((16 ≤ i.val ∧ i.val < 16 + 12 * depth) ∨ (128 ≤ i.val ∧ i.val < 128 + 256 * depth)) →
        c_next.data.regs (fR i) = 0) →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0 - q₁ →
      c_next.data.regs (capReg 1) = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) →
      c_next.time ≤ c_prol.time +
        (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
        t₁ + q₁ * stage2PrimQueryGlue + 12 * w₁ + 16200 →
      c_next.queries = q₁ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - q₁) cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_next))
        (K_halt (out₁, snap₁))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_prol))
      (liftStage1AnsComp HE ([], RAMSnapshot.empty r_A)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) [])) >>= K_halt) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hwHi : w ≤ 192 := G_geom.hw_hi
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0; let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen; let p1HaltPC := p1QStubPC + 4; let dispPC := advDispBasePC p1BasePC p₁
  let afterDPC := dPC + queryDispatchLen mode
  let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hUL' : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      (basePC + if saveTopSlot28 = true then 17 else 0)
      (basePC + ((if saveTopSlot28 = true then 17 else 0) + unitLen))
      (basePC + ((if saveTopSlot28 = true then 17 else 0) + (unitLen + 4))) faultPC p₁).length = unitLen := by
    simpa [p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hUL
  dsimp only [l3PrologueCode] at hProg
  obtain ⟨hP01234, hProgEnd0⟩ := ProgAt.split_append hProg
  obtain ⟨hP0123, hProgApp0⟩ := ProgAt.split_append hP01234
  obtain ⟨hP012, hProgHPre0⟩ := ProgAt.split_append hP0123
  obtain ⟨hP01, hProgQS0⟩ := ProgAt.split_append hP012
  obtain ⟨hProgPre, hProgUnit0⟩ := ProgAt.split_append hP01
  have hProgUnit : ProgAt p p1BasePC (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB p1BasePC p1QStubPC p1HaltPC faultPC p₁) := by
    simpa [l3ProloguePreCode_length, p1BasePC, preLen] using hProgUnit0
  have hProgQS : ProgAt p p1QStubPC [.const (regHubCaller hrChain) callerBase, .jump (afterDPC + HE.hubOff), .copy regSrcB regOutLen, .jump dispPC] := by
    simpa [l3ProloguePreCode_length, hUL', p1BasePC, p1QStubPC, dispPC, afterDPC, preLen, unitLen, embA, Nat.add_assoc] using hProgQS0
  have hProgHPre : ProgAt p p1HaltPC [.const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0] := by
    simpa [l3ProloguePreCode_length, hUL', p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hProgHPre0
  have hProgApp : ProgAt p (p1HaltPC + 3) (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)) := by
    simpa [l3ProloguePreCode_length, hUL', p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hProgApp0
  have hProgEnd : ProgAt p (p1HaltPC + 25) [.jump nextPC] := by
    simpa [l3ProloguePreCode_length, hUL', streamAppendCode_length, p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hProgEnd0
  have hProgDisp := compileAdvUnit_progDisp hProgUnit
  clear hP01234 hProgEnd0 hP0123 hProgApp0 hP012 hProgHPre0 hP01 hProgQS0 hProgUnit0 hProg
  obtain ⟨c_p1, hExPre, hGP1, hpcP1, hCap0P1, hCap1P1, hFR_p1, hFA_p1, hMem12_p1, hUnpT28_p1, hQP1, htP1⟩ :=
    l3ProloguePre_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hInSlot hInBank0 hProgPre x hInEq hInZeroFalse
      c_prol hGProl hpcProl hCap0Prol hCap1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 (by omega)
  let c_A₀ : RAMCfg r_A := ⟨0, ⟨fun _ => 0, fun _ => 0⟩, 0, 0, Finset.range 1⟩
  have hLoad0 : ramLoad w (RAMSnapshot.empty r_A) ([] : List Bool) = some c_A₀ := by
    unfold ramLoad
    have hWW : writeWords (fun _ => 0) 0 [0] = (fun _ => 0) := funext fun a => by
      by_cases ha : a = 0
      · subst ha; rfl
      · exact writeWords_out _ 0 [0] a (Or.inr (by simp; omega))
    simp [c_A₀, RAMSnapshot.empty, RAMData.zero, packBits_nil,
      show Fits w 0 by unfold Fits; exact Nat.two_pow_pos w,
      show Fits w 1 by unfold Fits; exact Nat.one_lt_two_pow (by omega), hWW]
  obtain ⟨c_A₀_raw, hLoadRaw, hHT₀⟩ := hHalts₁
  obtain rfl : c_A₀_raw = c_A₀ := by rw [hLoad0] at hLoadRaw; exact (Option.some.inj hLoadRaw).symm
  have hPhaseEq : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r_A) []) =
    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A₀) >>= fun res =>
      match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad0, simulateQ_bind]
    exact bind_congr fun res => by cases res <;> simp
  rw [hExPre, hPhaseEq,
    liftStage1AnsComp_bind_of_noInr (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
      ([], RAMSnapshot.empty r_A) _ _ (zeroSmExec_stage1 p₁ T_exec c_A₀ 0 hHT₀ (hCanon₁ c_A₀ hLoad0)), bind_assoc]
  let preTime := c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0)
  suffices hLoop : ∀ (fuel : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs rChain r_A)) (wAcc wRem : ℕ),
      RAMDataFits w c_A.data →
      ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c_A →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false) p₁ T_exec ansMPS fuel c_A →
      ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel wRem c_A →
      wAcc + wRem ≤ W_mp → c_A.queries ≤ cap0 → GlobalStateInv w c_L → c_L.pc = p1BasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 - c_A.queries → c_L.data.regs (capReg 1) = cap1 →
      (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
      (∀ i : Fin rChain, 3 ≤ i.val → c_L.data.regs (fR i) = 0) →
      (∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a) →
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0) →
      (saveTopSlot28 = true → unpackWords w c_L.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) →
      c_L.queries = c_A.queries →
      c_L.time ≤ preTime + c_A.time + c_A.queries * stage2PrimQueryGlue + 12 * wAcc →
      c_L.time + ((T_exec - c_A.time) + (c_exec - c_A.queries) * stage2PrimQueryGlue + 12 * wRem + 16200) + postStart ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - c_A.queries) cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (liftStage1AnsComp (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A)) >>=
          fun res => liftStage1AnsComp (nAns := nAns) HE ([], RAMSnapshot.empty r_A)
            (match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) >>= K_halt) by
    simpa [c_A₀] using hLoop T_exec c_A₀ c_p1 0 W_mp (ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoad0) hHT₀ (hCanon₁ c_A₀ hLoad0) (hWords₁ c_A₀ hLoad0)
      (Nat.zero_add W_mp).le (Nat.zero_le _) hGP1 (by simp [c_A₀, hpcP1, p1BasePC, preLen]) (by simp [c_A₀, hCap0P1]) hCap1P1
      (fun j => hFA_p1 j) (fun i _ => hFR_p1 i) (fun a ha => hMem12_p1 a (by omega)) (fun a _ ha12 => hMem12_p1 a ha12)
      hUnpT28_p1 hQP1 (by dsimp [preTime, c_A₀] at htP1 ⊢; omega) (by dsimp [c_A₀]; linarith)
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hHT; exact False.elim hHT
  | succ fuel ih =>
      intro c_A c_L wAcc wRem hFitsA hHT hC hW hWAccRem hQLeCap0 hGL hpcL hC0 hC1
        hRegs hFR3 hMem hMem4_12 hT28 hQL htL_acc hTime
      have hH := ramRunHaltsTimedWords_to_ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) hHT
      rcases adv_step_classify_at (MPrimGA ℓ Pt + SessGA ℓ) spec_out embA fA_injective
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (bankLink_nodup_q4 (r_A := r_A)) bankLink_fA_not_mem_q4
          (maxTime_L := maxTime) (faultPC := faultPC) hProgUnit hH hpcL hRegs hMem with
        ⟨c_A', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c_A_next, hpA, hPreT, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_sum, rem, hpA, ⟨hk, hSite⟩, hPreQ, hPreT, hFitInA,
          hIcoIn, hUnpL, hDec, hAnsA, hStubL⟩ |
        ⟨ptr, len, outBits, c_A', hpA, hSW, hts, hUnpH, hPreT, hFitH, hIcoH, _, hStubL⟩
      · have hcAT_lt : c_A.time < T_exec := by cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ := hStepL (by omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A =
            ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A' := by rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, pure_bind]
        have hFitsA' : RAMDataFits w c_A'.data := (ramDataFits_ramStepWithin hFitsA (by rw [hSW]; simp)).1 _ rfl
        have hHT' : ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
            (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c_A' := by
          have hStepT := hHT.2.2.2.2.2 (.next c_A') (by rw [hSW]; simp [supportAnsAt])
          dsimp only [ramRunHaltsTimedWords] at hStepT
          rcases hp : p₁[c_A.pc]? with _ | ins
          · simpa [hp] using hStepT
          · simp only [hp] at hStepT
            cases ins with
            | query _ _ _ _ => dsimp only at hStepT; split_ifs at hStepT <;> simpa [show c_A'.time - c_A.time - 1 = 0 by omega] using hStepT
            | _ => simpa only [Nat.add_zero] using hStepT
        rw [hExL, hExA, ← hqs]
        exact ih c_A' c_L' wAcc wRem hFitsA' hHT' (ramCanonQueriesBufAt_of_det hC hSW) (ramMPrimWordsAt_of_det_local hW hSW hts)
          hWAccRem (by rw [hqs]; exact hQLeCap0)
          (globalStateInv_of_fr_fA hGL hFrR
            (fun a => by by_cases ha : a < 4 * bankSz w; { rw [hMem' a ha]; exact hFitsA'.2 a }; { rw [hMemO a (by omega)]; exact hGL.hMemFits a })
            (fun a ha => by rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI; { exact hGL.hTouched a ha0 }; { rw [Finset.mem_Ico] at haI; omega }))
          hpcL' (by rw [hFrR (capReg 0) fun j => capReg_ne_fA 0 j, hC0, hqs]) ((hFrR (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hRegs' (fun i hi => (hFrR (fR i) fun j => fR_ne_fA i j).trans (hFR3 i hi)) hMem'
          (fun a ha4 ha12 => (hMemO a ha4).trans (hMem4_12 a ha4 ha12))
          (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun _ _ => hMemO _ (by unfold slotBase; omega)).trans (hT28 hSave))
          (by rw [hqL', hQL, hqs]) (by rw [htL', hts, hqs]; clear * - htL_acc; omega)
          (by rw [htL', hts, hqs]; have := (by clear * - hcAT_lt; omega : T_exec - (c_A.time + 1) + 1 = T_exec - c_A.time); linarith)
      · have hcAT_lt : c_A.time < T_exec := by omega
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        rw [ramExec_rand_sim_local (ansB := ansOut) hExL,
            ramExec_rand_sim_local (ansB := ansMPS) (by rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, bind_assoc]; rfl)]
        change CoupPureQB _ _ _ (cap0 - c_A.queries) cap1 _
          (((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c_A.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c_A.data.regs s + 1))) >>=
            fun v => liftStage1AnsComp (nAns := nAns) HE _ (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (c_A_next v)))) >>= _)
        rw [bind_assoc]
        refine CoupPureQB.query_inl (P0 := liftPred (clsP 0)) (P1 := liftPred (clsP 1)) (c_A.data.regs s) rfl rfl _ _ fun v => ?_
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htv, hqv, hTcv⟩ := hBrL v
        have hInSuppV : RAMStep.next (c_A_next v) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c_A) := by
          unfold supportAnsAt; rw [hSW, simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp⟩
        have hQvEq := (hTQv v).2; rw [← hQvEq]
        exact ih (c_A_next v) (c_L_next v) wAcc wRem
          ((ramDataFits_ramStepWithin hFitsA (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩)).1 _ rfl)
          (by simpa [hpA] using hHT.2.2.2.2.2 (.next (c_A_next v)) hInSuppV)
          (ramCanonQueriesBufAt_of_rand hC hSW v) (by simpa [hpA] using hW (.next (c_A_next v)) hInSuppV)
          hWAccRem (by rw [hQvEq]; exact hQLeCap0)
          (globalStateInv_of_fr_fA hGL hFrv (fun a => by rw [hMemv]; exact hGL.hMemFits a) (fun a ha => by rw [hTcv] at ha; exact hGL.hTouched a ha))
          hpcLv (by rw [hFrv (capReg 0) fun j => capReg_ne_fA 0 j, hC0, hQvEq]) ((hFrv (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hRegsv (fun i hi => (hFrv (fR i) fun j => fR_ne_fA i j).trans (hFR3 i hi))
          (fun a ha => by rw [hMemv, ramStepWithin_rand_mem_eq_local hpA hPreT hSW v, hMem a ha])
          (fun a ha4 ha12 => by rw [hMemv]; exact hMem4_12 a ha4 ha12) (fun hSave => by rw [hMemv]; exact hT28 hSave)
          (by rw [hqv, hQL, hQvEq]) (by rw [htv, (hTQv v).1, hQvEq]; clear * - htL_acc; omega)
          (by rw [htv, (hTQv v).1, hQvEq]; have := (by clear * - hcAT_lt; omega : T_exec - (c_A.time + 1) + 1 = T_exec - c_A.time); linarith)
      · have hcAT_lt : c_A.time < T_exec := by omega
        rcases q_sum with pq | sq
        swap
        · exfalso; obtain ⟨_, hBsTrue, _⟩ := tail_of_decode_inr hDec
          have hHd := hC.1; simp only [hpA] at hHd; have hF := hHd hPreT; rw [hBsTrue] at hF; simp at hF
        obtain ⟨tl, hBsFalse⟩ := head_false_of_decode_inl hDec
        have hTimeQ := hTime; rw [glue_step_split hPreQ] at hTimeQ; unfold stage2PrimQueryGlue at hTimeQ
        obtain ⟨c_q, hExStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ := hStubL (lt_trans hk hSitesLt) (by omega)
        let c_qs1 := RAMCfg.mk (p1QStubPC + 1) (c_q.data.set (regHubCaller hrChain) callerBase) (c_q.time + 1) c_q.queries c_q.touched
        let c_hub := RAMCfg.mk (afterDPC + HE.hubOff) c_qs1.data (c_qs1.time + 1) c_qs1.queries c_qs1.touched
        have eQS0 : ramExec (spec := spec_out) w p maxTime c_q = ramExec (spec := spec_out) w p maxTime c_qs1 := by
          simpa [c_qs1, hpcQ] using exec_const (spec := spec_out) c_q (by rw [hpcQ]; exact hProgQS 0 (by simp))
            (by unfold Fits; have h64 : 64 < 2 ^ 64 := by decide
                have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) G_geom.hw_lo; omega) (by omega)
        have eQS1 : ramExec (spec := spec_out) w p maxTime c_qs1 = ramExec (spec := spec_out) w p maxTime c_hub :=
          exec_jump c_qs1 (hProgQS 1 (by simp)) (by dsimp [c_qs1]; omega)
        have hFrHub : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regHubCaller hrChain, regAPtr, regALen, regAOut, regRetIdx] : List _) →
            c_hub.data.regs rg = c_L.data.regs rg := fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          dsimp only [c_hub, c_qs1, RAMData.set]; rw [Function.update_of_ne hrg.1]; exact hFrQ rg (by simp [hrg.2])
        have hGL_hub : GlobalStateInv w c_hub :=
          globalStateInv_of_fr_wl hGL bankLink_sub_hub5 hFrHub
            (fun a => by dsimp [c_hub, c_qs1, RAMData.set]; rw [hmemQ]; exact hGL.hMemFits a)
            (fun a ha => by dsimp [c_hub, c_qs1] at ha; rw [htcQ] at ha; exact hGL.hTouched a ha)
        let nextA : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inl pq) → RAMCfg r_A := fun a =>
          let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
          let ws := packBits w bits
          ⟨c_A.pc + 1, ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩,
            c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length, c_A.queries + 1,
            c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length)⟩
        have hSW_q := ramStepWithin_query_eq_local hpA hPreT hFitInA hDec
        have hSimQ := ramExec_query_sim_local (ansB := ansMPS) (nextA := nextA) hcAT_lt hSW_q
          (fun a ha => let ⟨h1, h2, h3, _, _⟩ := hAnsA a ha; ⟨h1, h2, h3⟩)
        have hW_pq : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
            let dw := wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length
            dw ≤ wRem ∧ ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel (wRem - dw) (nextA a) ∧
            ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel (wAcc + dw) (nextA a) := fun a ha => by
          have hS := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) pq a).2 ha
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA a hS
          have hInSupp := ramStepWithin_query_mem_supportAnsAt (nextA := nextA) hSW_q hS hFB hFO hTA
          have hWStep := hW (.next (nextA a)) hInSupp; have hHTStep := hHT.2.2.2.2.2 (.next (nextA a)) hInSupp
          simp only [hpA, hBsFalse, List.head?_cons, ↓reduceIte] at hWStep hHTStep
          have hDiff : (nextA a).time - c_A.time - 1 = wordsFor w (c_A.data.regs len) +
            (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length := by dsimp [nextA]; omega
          rw [hDiff] at hWStep hHTStep; exact ⟨hWStep.1, hWStep.2, hHTStep⟩
        rw [hExStub, eQS0, eQS1, hSimQ]
        change CoupPureQB _ _ _ (cap0 - c_A.queries) cap1 _
          ((HE.simMPrim pq >>= fun ans => liftStage1AnsComp (nAns := nAns) HE _
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (nextA ans.1)))) >>= _)
        rw [bind_assoc]; intro hB0 hB1
        obtain ⟨hPos0, hNextQB⟩ := HE.hSimQB pq _ (cap0 - c_A.queries) cap1 hB0 hB1
        have hCallerLt : callerBase < (preRets ++ [p1QStubPC + 2] ++ postRets).length := by simp [hPreLen]
        have hRetTargetEq : (preRets ++ [p1QStubPC + 2] ++ postRets)[callerBase]'hCallerLt = p1QStubPC + 2 := by
          rw [List.getElem_append_left (by simp [hPreLen]), List.getElem_append_right (by omega)]; simp [hPreLen]
        have hProgPR_s1 : ProgAt p (p1QStubPC + 2) [.copy regSrcB regOutLen, .jump dispPC] := fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi1 | rfl
          · simp at hi1; subst hi1; simpa [Nat.add_zero] using hProgQS 2 (by simp)
          · simpa [Nat.add_assoc] using hProgQS 3 (by simp)
        obtain ⟨⟨a_ne, ha_ne⟩⟩ := hMpNE pq; have hDwLe_ne := (hW_pq a_ne ha_ne).1
        have hHubSys : ∀ {k : ℕ} {hk : k < 22} {v : ℕ}, c_q.data.regs (sysReg k hk) = v →
            c_hub.data.regs (sysReg k hk) = v := fun {k hk _} h => by
          dsimp [c_hub, c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR k hk _)]; exact h
        obtain ⟨nextH, hSimH, hPostH⟩ :=
          mprim_hub_and_disp_exec HE G_geom hMode hCallerLt hRetTargetEq H hTExecLtBank hSitesLt hk c_A hSite hProgPR_s1 hProgDisp
            pq rem c_L c_hub hFitsA (by omega) hIcoIn hUnpL hDec
            (fun a ha => let ⟨h1, h2, h3, h4, _⟩ := hAnsA a ha; ⟨h1, h2, h3, h4⟩) hMem hGL_hub rfl (by simp [c_hub, c_qs1, RAMData.set]) hPos0
            (hHubSys hAPQ) (hHubSys hALQ) (hHubSys hAOQ) (hHubSys hRIQ)
            ((hFrHub (capReg 0) (not_mem_of_sub bankLink_sub_hub5 (fun _ => link_capReg_ne_wl 0))).trans hC0)
            ((hFrHub (capReg 1) (not_mem_of_sub bankLink_sub_hub5 (fun _ => link_capReg_ne_wl 1))).trans hC1)
            (fun j => (hFrHub (embA j) (not_mem_of_sub bankLink_sub_hub5 (fun _ => link_fA_ne_wl j))).trans (hRegs j))
            hmemQ
            (fun a ha => by have := (hW_pq a ha).1; dsimp [c_hub, c_qs1]; omega) (by dsimp [c_hub, c_qs1]; omega)
            (fun a ha tNh htNh => by have := (hW_pq a ha).1; dsimp [c_hub, c_qs1] at htNh; omega)
        rw [hSimH]
        refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans₁ ans₂ hAnsEq => ?_; subst hAnsEq
        have hS := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) pq ans₁.1).2 ans₁.2
        obtain ⟨hFB, hFO, hTA, hIcoOut, _⟩ := hAnsA ans₁.1 hS
        obtain ⟨hDwLe, hWNext, hHTNext⟩ := hW_pq ans₁.1 ans₁.2
        obtain ⟨c_d, hExPost, hGL_d, hpcD, hC0D, hC1D, hRegsD, hMemD, hMemOutHub, hSavedD, hqD, htD⟩ := hPostH ans₁
        have hFuelLeW := advDispFuel_le_of_lt_pow hw1 hSitesLt
        rw [hExPost]
        let dw := wordsFor w (c_A.data.regs len) +
          (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length
        have hStepIH := ih (nextA ans₁.1) c_d (wAcc + dw) (wRem - dw)
          (ramDataFits_queryNext_local hFitsA outLen outR _ hFB) hHTNext
          (hC.2 (.next (nextA ans₁.1)) (ramStepWithin_query_mem_supportAnsAt (nextA := nextA) hSW_q hS hFB hFO hTA))
          hWNext (by omega) (by dsimp [nextA]; omega) hGL_d hpcD (by dsimp [nextA]; rw [hC0D]; omega) hC1D hRegsD
          (fun i hi3 => (hSavedD (fR i) (isHubSavedReg_fR hrChain 0 i (by omega) (by omega))
            (sysReg_ne_fR 16 (by decide) i).symm (sysReg_ne_fR 20 (by decide) i).symm (fR_ne_fA i _)).trans
            ((hFrHub (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                                exact ⟨fR_ne_of_val (by dsimp [regHubCaller]; omega), (sysReg_ne_fR 10 (by decide) i).symm,
                                  (sysReg_ne_fR 11 (by decide) i).symm, (sysReg_ne_fR 12 (by decide) i).symm, (sysReg_ne_fR 13 (by decide) i).symm⟩)).trans (hFR3 i hi3)))
          hMemD
          (fun a ha4 ha12 => (hMemOutHub a (Or.inl ha12) (out_ico4B_of_ge_4B ha4 hIcoOut)).trans (hMem4_12 a ha4 ha12))
          (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun _ _ =>
            hMemOutHub _ (Or.inr (by unfold slotBase; omega)) (out_ico4B_of_ge_4B (by unfold slotBase; omega) hIcoOut)).trans (hT28 hSave))
          (by rw [hqD]; dsimp [c_hub, c_qs1, nextA]; rw [hqQ, hQL])
          (by dsimp [c_hub, c_qs1, nextA, dw] at htD ⊢; rw [Nat.add_mul, Nat.one_mul]; unfold stage2PrimQueryGlue at htL_acc ⊢; clear * - htD htQ htL_acc hCallerSmall hFuelLeW hwHi; omega)
          (by dsimp [c_hub, c_qs1, nextA] at htD hTA hDwLe ⊢; unfold stage2PrimQueryGlue
              have hS1 : T_exec - (c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                  (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) +
                (1 + dw) = T_exec - c_A.time := by dsimp only [dw]; clear * - hTA; omega
              have hS2 : wRem - dw + dw = wRem := by dsimp only [dw] at hDwLe ⊢; clear * - hDwLe; omega
              dsimp only [dw] at hS1 hS2 ⊢; linarith)
        rw [show cap0 - (nextA ans₁.1).queries = cap0 - c_A.queries - 1 by dsimp [nextA]; omega] at hStepIH
        exact hStepIH (hNextQB ans₁).1 (hNextQB ans₁).2
      · have hcAT_lt : c_A.time < T_exec := by omega
        obtain ⟨c_h0, hExH, hpcH0, hmemH0, hqH0, htcH0, htH0, hAPH0, _, hFrH0⟩ := hStubL (by omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A = pure (some (outBits, c_A')) := by
          rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, pure_bind]
        obtain ⟨hCA_t, hCA_q, _, _, hPost₁⟩ := hHT.2.2.2.2.2 (.halt outBits c_A') (by unfold supportAnsAt; rw [hSW]; simp)
        obtain ⟨ctx, remCtx, hDecCtx⟩ := hPostCtx outBits ⟨c_A'.data, c_A'.touched⟩ c_A'.time c_A'.queries wAcc hPost₁
        obtain ⟨h768Le, hTake768⟩ := encode_prefixCtx_eq_take_768 hDecCtx
        have hOutLenEq : c_A.data.regs len = outBits.length := by
          have := unpackWords_length hw0 c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len); rw [hUnpH] at this; exact this.symm
        have hCA'_eq : c_A'.data = c_A.data ∧ c_A'.queries = c_A.queries ∧ c_A.time + 1 ≤ c_A'.time := by
          unfold ramStepWithin ramStep at hSW
          simp [hpA, ramInstrPreCost, show c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_exec by omega, hPreT, hFitH] at hSW
          rw [← hSW.2]; exact ⟨rfl, rfl, by dsimp; omega⟩
        obtain ⟨c_next, hExPostH, hGL_next, hpcNext, hmemNext, hqNext, hFrNext, ⟨hCtxGe, hCtxEnd28⟩, htNext⟩ :=
          l3PrologueHalt_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hProgHPre hProgApp hProgEnd c_A c_L c_h0 outBits ctx
            hGL hpcH0 hmemH0 hqH0 htcH0 hAPH0 hFrH0 hUnpH hTake768.symm (by omega) hFitH hIcoH (by omega)
        rw [hExH, hExPostH, hExA]; simp only [simulateQ_pure, liftStage1AnsComp, OracleComp.construct_pure, pure_bind]
        rw [hCA'_eq.2.1] at hCA_q
        exact hCont outBits ⟨c_A'.data, c_A'.touched⟩ ctx remCtx c_A'.time c_A.queries wAcc c_next
          (hCA'_eq.2.1 ▸ hPost₁) hDecCtx ((ramDataFits_ramStepWithin hFitsA (by rw [hSW]; simp)).2 outBits c_A' rfl)
          hCA_t hCA_q (by omega) hGL_next
          ⟨fun a ha4 => by rw [hmemNext, writeWords_out _ _ _ a (by omega), hCA'_eq.1, hMem a ha4],
           fun j => by dsimp only; rw [hFrNext (fA j) (not_mem_of_sub bankLink_sub_halt8 (fun _ h => link_fA_ne_wl j (Or.inl h))), hCA'_eq.1]; exact hRegs j⟩
          (by rw [hmemNext, ← encode_prefixCtx_length (ctx := ctx)]; exact unpackWords_writeWords_packBits hw0 _ _ _)
          (fun a ha4 ha4d => by
            have ha12 : a < 12 * bankSz w := lt_of_lt_of_le ha4d (Nat.mul_le_mul_right (bankSz w) (by omega))
            rw [hmemNext, writeWords_out _ _ _ a (by omega)]; exact hMem4_12 a ha4 ha12)
          (fun i hi => by rw [hFrNext (fR i) (not_mem_of_sub bankLink_sub_halt8 (fun _ => link_fR_ne_work i))]; exact hFR3 i (by omega))
          hpcNext
          ((hFrNext (capReg 0) (not_mem_of_sub bankLink_sub_halt8 (fun _ h => link_capReg_ne_wl 0 (Or.inl h)))).trans hC0)
          ((hFrNext (capReg 1) (not_mem_of_sub bankLink_sub_halt8 (fun _ h => link_capReg_ne_wl 1 (Or.inl h)))).trans hC1)
          (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun _ _ =>
            by rw [hmemNext, writeWords_out _ _ _ _ (by omega)]).trans (hT28 hSave))
          (by dsimp [preTime] at htL_acc; have := hCA'_eq.2.2; omega) (hqNext.trans hQL)

end Stage1PrologueEngine

end Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
