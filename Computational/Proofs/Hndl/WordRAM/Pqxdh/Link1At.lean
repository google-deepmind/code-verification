/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink1  -- proof-setup: allow-public-import
public import Computational.Specifications.Assumptions.HndlAssumptions  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

/-!
# Per-Query Answer-Budget Extension of `TransducerLink1` (`Link1At`)

Untrusted, proof-side only (`std3` axioms only). Extends `TransducerLink1`'s single-stage native
Word-RAM linker `Link1Params.prog` (without modifying `TransducerLink1.lean`) from a uniform scalar
answer cap `fun _ => P.nAns_A` to a per-query answer-bit budget `ansA : G.Domain → ℕ`
(specifically `hndlKeyIndAnsBudget S b n` on `keyIndSpec S`):

1. **`FallbackSpecAt` & `toEmptyFallbackSpec` (§1):**
   Refines `FallbackSpec` so `P.nAns_A` serves as the fast-path floor (`2 ^ 10`) while
   `P.fallbackCode` inspects `mem[stageBase]` (first word of `BitCodec.encode gq`), preserves
   in-budget responses `out_R.length ≤ ansA gq` verbatim, and clamps oversized responses
   (`out_R.length > ansA gq`) to a canonical short fallback. Converting to `FallbackSpec emptySpec`
   reuses `Link1Params.wf_dispatch`, `wf_cap`, `isQueryBoundP_evalOracleRAM`,
   `allQueriesFit_evalOracleRAM`, and `PqMFTightReloc.link1_ramProgramBits_le_tight` with zero code
   duplication.
2. **21-instruction HNDL tag-dispatch fallback `hndlAnsCapFallbackCode` (§2):**
   Decodes the prefix-free `BitCodec ℕ` query tag from `mem[stageBase]` via three bitmask checks
   (`&&& 63 = 13` for `.genSPK`, `&&& 253 = 53` for `.initiateOPK`/`.initiateNoOPK`,
   `&&& 1023 = 221` for `.revealDhSecrets`), clamping to `hndlKeyIndAnsBudget S b n gq` in `≤ 19`
   steps and `≤ 3696 ≤ 4096` bits.
3. **Per-query execution, worst-case halting, and honest observational equivalence (§3):**
   `qPost_exec_at`, `prog_halts_at`, and `prog_obs_honest_at` at any `ansA : G.Domain → ℕ` with
   `∀ gq, P.nAns_A ≤ ansA gq ∧ ansA gq ≤ maxAns`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesAt RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec WireCodec decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase natFieldBits natToBits packBits ramCanonQueriesAt ramInstrBits
  ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runRAMHandleLoop specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound hndlKeyIndAnsBudget)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  natFieldBits_le_of_lt_pow ramExec ramExec_det_halt ramExec_det_next ramExec_step
  ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapInertInstr CapMode IsRelocPreservedReg
  ModeSpec PhaseRel RAMDataFits ShortAnsNonemptyAt ValidCapTarget activeCapSum activeCapSum_congr
  capReg concatPackToACode concatPackToACode_exec concatPackToACode_length exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_jump exec_load exec_store fR isQueryBoundP_map_iff isRelocPreservedReg_sys linkRegs
  modeCapTotal modeNumClasses not_isProtectedCapReg_sys packBits_length packBits_mem_lt regALen
  regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regW regZero relocOff relocProg_halts_sim_capQ sysReg sysReg_ne
  sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length wordsFor_mono
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AllQueriesFitShortAt advDispBasePC
  advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux
  adv_step_classify_at allQueriesFitShortAt_of_allQueriesFit compileAdvBodyAux
  compileAdvBodyAux_length compileAdvUnit compileHaltStubs compileHaltStubs_length
  compileQueryStubsAux compileQueryStubsAux_length eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left le_two_pow_advDispFuel)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params embA1
  embA1_injective embA1_ne_regAbortPtr fR_ne_embA1 fR_ne_regAbortPtr isQueryBoundP_narrowHonest
  isQueryBoundP_simulateQ_restrictAnsAt isRelocPreservedReg_embA1 isRelocPreservedReg_regAbortLen
  isRelocPreservedReg_regAbortPtr np_ramRunHaltsAt_of_phaseSupport ramCanonQueriesAt_at_query_local
  ramCanonQueriesAt_step_det ramCanonQueriesAt_step_rand ramPhaseHaltsStepAt_of_ramExec
  randStep_mem_eq regAbortLen regAbortPtr relocProg_exec_obs_honest restrictHonest specHonest
  supportHonest supportHonest_mono sysReg_ne_embA1 sysReg_ne_regAbortPtr tl2_ramRunHaltsAt_bounds
  tl2_ramRunHaltsAt_iff wordsFor_le_one_of_le)

/-! ## §1. Per-query `FallbackSpecAt` & Zero-Cost `emptySpec` Bridge -/

/-- Per-query `qHandlerPC` fallback contract extending `FallbackSpec`: `nAnsMin` (`= P.nAns_A`) is
the fast-path floor; when `nAnsMin < regOutLen`, `fallbackCode` inspects `mem[stageBase]`,
preserves `(regOutPtr, regOutLen)` verbatim whenever `out_R.length ≤ ansA gq`, and writes a
canonical `ShortAnsAt G ansA` fallback answer into `[dfltBase, dfltBase + dfltWords)` otherwise. -/
structure FallbackSpecAt {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} (w nAnsMin maxAns stageBase dfltBase dfltWords fallbackLen fallbackSteps : ℕ)
    (ansA : G.Domain → ℕ)
    (fallbackCode : ℕ → RAMProgram (linkRegs r_R (r_A + 1))) : Prop where
  len_eq : ∀ basePC, (fallbackCode basePC).length = fallbackLen
  steps_le : fallbackSteps ≤ 64
  dfltWords_pos : 1 ≤ dfltWords
  ans_ge_min : ∀ gq, nAnsMin ≤ ansA gq
  ans_le_max : ∀ gq, ansA gq ≤ maxAns
  cap_inert :
    ∀ basePC bootDonePC dLen (dPCs : List ℕ),
      bootDonePC ≤ basePC →
      (∀ dPC ∈ dPCs, basePC + fallbackLen ≤ dPC ∨ dPC + dLen ≤ basePC) →
      ∀ instr ∈ fallbackCode basePC, CapInertInstr bootDonePC dLen dPCs instr
  bits_le :
    ∀ basePC,
      w ≤ 192 →
      dfltBase < 2 ^ 192 →
      basePC + fallbackLen < 2 ^ 192 →
      ((fallbackCode basePC).map ramInstrBits).sum ≤ 4096
  exec :
    ∀ {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      {maxTime : ℕ} {p : RAMProgram (linkRegs r_R (r_A + 1))}
      (basePC : ℕ) (_hProg : ProgAt p basePC (fallbackCode basePC))
      (gq : G.Domain) (out_R : List Bool) (decR : (t : G.Domain) → List Bool → G.Range t)
      (_hEncPair : BitCodec.encode gq ++ out_R =
        BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q'))
      (c : RAMCfg (linkRegs r_R (r_A + 1))),
      c.pc = basePC →
      c.data.regs regZero = 0 →
      c.data.regs regOne = 1 →
      c.data.regs regW = w →
      c.data.regs regStage = stageBase →
      nAnsMin < c.data.regs regOutLen →
      unpackWords w c.data.mem stageBase (c.data.regs regALen) = BitCodec.encode gq →
      unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R →
      dfltBase + dfltWords < 2 ^ w →
      c.time + fallbackSteps ≤ maxTime →
      ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : G.Range gq),
        ramExec (spec := W) w p maxTime c = ramExec (spec := W) w p maxTime c' ∧
        c'.pc = basePC + fallbackLen ∧
        ShortAnsAt G ansA gq ans_eff ∧
        (out_R.length ≤ ansA gq → ans_eff = decR gq out_R) ∧
        c'.data.regs regOutLen ≤ ansA gq ∧
        BitCodec.encode gq ++
            unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
          BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q') ∧
        ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧
          c'.data.regs regOutLen = c.data.regs regOutLen) ∨
         (dfltBase ≤ c'.data.regs regOutPtr ∧
          c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + dfltWords)) ∧
        (∀ addr, (addr < dfltBase ∨ dfltBase + dfltWords ≤ addr) →
          c'.data.mem addr = c.data.mem addr) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪
          Finset.Ico dfltBase (dfltBase + dfltWords) ∧
        c'.time ≤ c.time + fallbackSteps ∧
        ∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] :
            List (Fin (linkRegs r_R (r_A + 1)))) →
          c'.data.regs rg = c.data.regs rg

/-- Empty oracle specification used to transport `FallbackSpecAt` into `TransducerLink1`'s
game-independent syntactic theorems (`wf_dispatch`, `wf_cap`, `isQueryBoundP_evalOracleRAM`,
`link1_ramProgramBits_le_tight`). -/
@[expose] def emptySpec : OracleSpec Empty := fun e => Empty.elim e

instance instBitCodecEmpty : BitCodec Empty where
  encode := Empty.elim
  decode _ := none

instance instBitCodecEmptySigma : BitCodec (Σ q : emptySpec.Domain, emptySpec.Range q) where
  encode s := Empty.elim s.1
  decode _ := none

/-- Any `FallbackSpecAt` satisfies `FallbackSpec emptySpec` with identical syntactic metadata
(`len_eq`, `steps_le`, `dfltWords_pos`, `cap_inert`, `bits_le`), reusing `TransducerLink1`'s
`wf_cap`, `isQueryBoundP_evalOracleRAM`, and `PqMFTightReloc.link1_ramProgramBits_le_tight`. -/
theorem FallbackSpecAt.toEmptyFallbackSpec {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A w nAnsMin maxAns stageBase dfltBase dfltWords fallbackLen fallbackSteps : ℕ}
    {ansA : G.Domain → ℕ} {fallbackCode : ℕ → RAMProgram (linkRegs r_R (r_A + 1))}
    (h : FallbackSpecAt G w nAnsMin maxAns stageBase dfltBase dfltWords fallbackLen fallbackSteps
      ansA fallbackCode) :
    FallbackSpec emptySpec w nAnsMin stageBase dfltBase dfltWords fallbackLen fallbackSteps
      fallbackCode where
  len_eq := h.len_eq
  steps_le := h.steps_le
  dfltWords_pos := h.dfltWords_pos
  cap_inert := h.cap_inert
  bits_le := h.bits_le
  exec _ _ gq := Empty.elim gq

/-! ## §2. 21-Instruction HNDL Per-Query Cap Fallback (`hndlAnsCapFallbackCode`) -/

/-- 21-instruction HNDL per-query answer-budget dispatcher (`fallbackLen = 21`, `≤ 19` steps,
`≤ 3696` bits): inspects the low 10 bits of `mem[stageBase]` (first word of `BitCodec.encode gq`)
and compares `regOutLen` against `hndlKeyIndAnsBudget S b n gq` (`2 ^ 15` on `.genSPK` /
`.initiateOPK` / `.initiateNoOPK`, `min maxAns (2 ^ w - 1)` on `.revealDhSecrets`, fallback
`[false, false]` = `.noneResp` on any oversize answer). -/
@[expose] def hndlAnsCapFallbackCode {r_R r_A : ℕ} (w dfltBase maxAns : ℕ) (basePC : ℕ) :
    RAMProgram (linkRegs r_R (r_A + 1)) :=
  [ .load regTmp3 regStage,
    .const regTmp1 63,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 13,
    .branch (.eq regTmp2 regTmp1) (basePC + 17),
    .const regTmp1 253,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 53,
    .branch (.eq regTmp2 regTmp1) (basePC + 17),
    .const regTmp1 1023,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 221,
    .branch (.eq regTmp2 regTmp1) (basePC + 19),
    .const regOutPtr dfltBase,
    .store regOutPtr regZero,
    .const regOutLen 2,
    .jump (basePC + 21),
    .const regTmp1 (2 ^ 15),
    .jump (basePC + 20),
    .const regTmp1 (min maxAns (2 ^ w - 1)),
    .branch (.lt regTmp1 regOutLen) (basePC + 13) ]

private theorem natFieldBits_sysReg_le_12 {r_R r_A k : ℕ} (hk : k < 22) :
    natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 12 := by
  have hlt : (sysReg (r_R := r_R) (r_A := r_A) k hk).val < 2 ^ 5 := by simp [sysReg]; omega
  exact le_trans (natFieldBits_le_of_lt_pow hlt) (by decide)

private theorem nat_and_eq_iff_testBit {x m v k : ℕ} (hm : m < 2 ^ k) (hv : v < 2 ^ k) :
    (x &&& m) = v ↔ ∀ i < k, (x.testBit i && m.testBit i) = v.testBit i := by
  constructor
  · intro h i _; rw [← h, Nat.testBit_and]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · exact h i hi
    · have hm0 : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      have hv0 : v.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hm0, hv0, Bool.and_false]

private theorem testBit_mem0_of_unpackWords {w len : ℕ} {mem : ℕ → ℕ} {stageBase : ℕ}
    {bs : List Bool} (hw : 10 ≤ w)
    (hUnp : unpackWords w mem stageBase len = bs)
    {k : ℕ} (hk10 : k < 10) (hkBs : k < bs.length) :
    (mem stageBase).testBit k = bs[k] := by
  have hLen : len = bs.length := by
    have hL := unpackWords_length (w := w) (by omega) mem stageBase len
    rw [hUnp] at hL; exact hL.symm
  have hkLen : k < len := hLen ▸ hkBs
  have hG := unpackWords_getElem (w := w) (by omega) mem stageBase len k hkLen
  have hDiv : k / w = 0 := Nat.div_eq_of_lt (by omega)
  have hMod : k % w = k := Nat.mod_eq_of_lt (by omega)
  rw [hDiv, hMod, Nat.add_zero] at hG
  have hIdx : (unpackWords w mem stageBase len)[k]'(by rw [unpackWords_length (by omega)]; exact hkLen) = bs[k] := by
    congr 1
  rw [← hG, hIdx]

private theorem enc_nat_val :
    enc (0 : ℕ) = [false, false] ∧
    enc (1 : ℕ) = [true, true, false, false] ∧
    enc (2 : ℕ) = [true, false, true, true, false, false] ∧
    enc (3 : ℕ) = [true, true, true, true, false, false] ∧
    enc (4 : ℕ) = [true, false, true, false, true, true, false, false] ∧
    enc (5 : ℕ) = [true, true, true, false, true, true, false, false] ∧
    enc (6 : ℕ) = [true, false, true, true, true, true, false, false] ∧
    enc (7 : ℕ) = [true, true, true, true, true, true, false, false] ∧
    enc (8 : ℕ) = [true, false, true, false, true, false, true, true, false, false] ∧
    enc (9 : ℕ) = [true, true, true, false, true, false, true, true, false, false] ∧
    enc (10 : ℕ) = [true, false, true, true, true, false, true, true, false, false] ∧
    enc (11 : ℕ) = [true, true, true, true, true, false, true, true, false, false] ∧
    enc (12 : ℕ) = [true, false, true, false, true, true, true, true, false, false] ∧
    enc (13 : ℕ) = [true, true, true, false, true, true, true, true, false, false] := by
  have h0 : natToBits 0 = [] := by simp [natToBits]
  have h1 : natToBits 1 = [true] := by simp [natToBits, h0]
  have h2 : natToBits 2 = [false, true] := by simp [natToBits, h1]
  have h3 : natToBits 3 = [true, true] := by simp [natToBits, h1]
  have h4 : natToBits 4 = [false, false, true] := by simp [natToBits, h2]
  have h5 : natToBits 5 = [true, false, true] := by simp [natToBits, h2]
  have h6 : natToBits 6 = [false, true, true] := by simp [natToBits, h3]
  have h7 : natToBits 7 = [true, true, true] := by simp [natToBits, h3]
  have h8 : natToBits 8 = [false, false, false, true] := by simp [natToBits, h4]
  have h9 : natToBits 9 = [true, false, false, true] := by simp [natToBits, h4]
  have h10 : natToBits 10 = [false, true, false, true] := by simp [natToBits, h5]
  have h11 : natToBits 11 = [true, true, false, true] := by simp [natToBits, h5]
  have h12 : natToBits 12 = [false, false, true, true] := by simp [natToBits, h6]
  have h13 : natToBits 13 = [true, false, true, true] := by simp [natToBits, h6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [enc, BitCodec.encode, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

/-- Prefix-free bitmask classification of `mem[stageBase]` for any `KeyIndQuery S`:
* `w0 &&& 63 = 13` iff `.genSPK`
* `w0 &&& 253 = 53` iff `.initiateOPK` or `.initiateNoOPK`
* `w0 &&& 1023 = 221` iff `.revealDhSecrets` -/
private theorem keyIndQuery_tagMasks {S : Setup} {w len stageBase : ℕ} {mem : ℕ → ℕ}
    (hw : 10 ≤ w) (gq : KeyIndQuery S)
    (hUnp : unpackWords w mem stageBase len = BitCodec.encode gq) :
    let w0 := mem stageBase
    match gq with
    | .genSPK _ _ => (w0 &&& 63) = 13
    | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) = 53
    | .revealDhSecrets => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) ≠ 53 ∧ (w0 &&& 1023) = 221
    | _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) ≠ 53 ∧ (w0 &&& 1023) ≠ 221 := by
  intro w0
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13⟩ := enc_nat_val
  have hBit : ∀ (k : ℕ) (hk10 : k < 10) (hkBs : k < (BitCodec.encode gq).length),
      w0.testBit k = (BitCodec.encode gq)[k] :=
    fun k hk10 hkBs => testBit_mem0_of_unpackWords hw hUnp hk10 hkBs
  have hNeBit : ∀ (m v k : ℕ), (w0.testBit k && m.testBit k) ≠ v.testBit k → (w0 &&& m) ≠ v := by
    intro m v k hne heq
    apply hne
    rw [← Nat.testBit_and, heq]
  have hPfxL : ∀ (pfx rest : List Bool),
      BitCodec.encode gq = pfx ++ rest →
      ∀ (k : ℕ) (hk10 : k < 10) (hkT : k < pfx.length),
        w0.testBit k = pfx[k] := by
    intro pfx rest hEq k hk10 hkT
    have hkBs : k < (BitCodec.encode gq).length := by rw [hEq, List.length_append]; omega
    rw [hBit k hk10 hkBs]
    simp only [hEq, List.getElem_append_left hkT]
  cases gq with
  | initPrin u =>
      have hEq : BitCodec.encode (KeyIndQuery.initPrin (S := S) u) = [false, false] ++ enc u := by
        simp [BitCodec.encode, he0]
      have hb0 := hPfxL _ _ hEq 0 (by decide) (by decide)
      refine ⟨hNeBit 63 13 0 (by rw [hb0]; decide),
              hNeBit 253 53 0 (by rw [hb0]; decide),
              hNeBit 1023 221 0 (by rw [hb0]; decide)⟩
  | corruptIK u =>
      have hEq : BitCodec.encode (KeyIndQuery.corruptIK (S := S) u) = [true, true, false, false] ++ enc u := by
        simp [BitCodec.encode, he1]
      have hb2 := hPfxL _ _ hEq 2 (by decide) (by decide)
      refine ⟨hNeBit 63 13 2 (by rw [hb2]; decide),
              hNeBit 253 53 2 (by rw [hb2]; decide),
              hNeBit 1023 221 2 (by rw [hb2]; decide)⟩
  | genSPK u j =>
      have hEq : BitCodec.encode (KeyIndQuery.genSPK (S := S) u j) =
          [true, false, true, true, false, false] ++ (enc u ++ enc j) := by
        simp [BitCodec.encode, he2]
      rw [nat_and_eq_iff_testBit (k := 6) (by decide) (by decide)]
      intro i hi
      interval_cases i <;> (rw [hPfxL _ _ hEq _ (by decide) (by decide)]; decide)
  | genOPK u j o =>
      have hEq : BitCodec.encode (KeyIndQuery.genOPK (S := S) u j o) =
          [true, true, true, true, false, false] ++ (enc u ++ enc j ++ enc o) := by
        simp [BitCodec.encode, List.append_assoc, he3]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      refine ⟨hNeBit 63 13 1 (by rw [hb1]; decide),
              hNeBit 253 53 4 (by rw [hb4]; decide),
              hNeBit 1023 221 4 (by rw [hb4]; decide)⟩
  | initiateOPK u i b =>
      have hEq : BitCodec.encode (KeyIndQuery.initiateOPK (S := S) u i b) =
          [true, false, true, false, true, true, false, false] ++ (enc u ++ enc i ++ enc b) := by
        simp [BitCodec.encode, List.append_assoc, he4]
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      refine ⟨hNeBit 63 13 4 (by rw [hb4]; decide), ?_⟩
      rw [nat_and_eq_iff_testBit (k := 8) (by decide) (by decide)]
      intro k hk
      interval_cases k <;> (rw [hPfxL _ _ hEq _ (by decide) (by decide)]; decide)
  | initiateNoOPK u i b =>
      have hEq : BitCodec.encode (KeyIndQuery.initiateNoOPK (S := S) u i b) =
          [true, true, true, false, true, true, false, false] ++ (enc u ++ enc i ++ enc b) := by
        simp [BitCodec.encode, List.append_assoc, he5]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      refine ⟨hNeBit 63 13 1 (by rw [hb1]; decide), ?_⟩
      rw [nat_and_eq_iff_testBit (k := 8) (by decide) (by decide)]
      intro k hk
      interval_cases k <;> (rw [hPfxL _ _ hEq _ (by decide) (by decide)]; decide)
  | acceptOPK k j o h =>
      have hEq : BitCodec.encode (KeyIndQuery.acceptOPK (S := S) k j o h) =
          [true, false, true, true, true, true, false, false] ++ (enc k ++ enc j ++ enc o ++ enc h) := by
        simp [BitCodec.encode, List.append_assoc, he6]
      have hb3 := hPfxL _ _ hEq 3 (by decide) (by decide)
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 4 (by rw [hb4]; decide),
              hNeBit 253 53 3 (by rw [hb3]; decide),
              hNeBit 1023 221 6 (by rw [hb6]; decide)⟩
  | acceptNoOPK k j l h =>
      have hEq : BitCodec.encode (KeyIndQuery.acceptNoOPK (S := S) k j l h) =
          [true, true, true, true, true, true, false, false] ++ (enc k ++ enc j ++ enc l ++ enc h) := by
        simp [BitCodec.encode, List.append_assoc, he7]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb3 := hPfxL _ _ hEq 3 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 1 (by rw [hb1]; decide),
              hNeBit 253 53 3 (by rw [hb3]; decide),
              hNeBit 1023 221 6 (by rw [hb6]; decide)⟩
  | testSession sid =>
      have hEq : BitCodec.encode (KeyIndQuery.testSession (S := S) sid) =
          [true, false, true, false, true, false, true, true, false, false] ++ enc sid := by
        simp [BitCodec.encode, he8]
      have hb3 := hPfxL _ _ hEq 3 (by decide) (by decide)
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 4 (by rw [hb4]; decide),
              hNeBit 253 53 6 (by rw [hb6]; decide),
              hNeBit 1023 221 3 (by rw [hb3]; decide)⟩
  | roQuery s =>
      have hEq : BitCodec.encode (KeyIndQuery.roQuery (S := S) s) =
          [true, true, true, false, true, false, true, true, false, false] ++ enc s := by
        simp [BitCodec.encode, he9]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb3 := hPfxL _ _ hEq 3 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 1 (by rw [hb1]; decide),
              hNeBit 253 53 6 (by rw [hb6]; decide),
              hNeBit 1023 221 3 (by rw [hb3]; decide)⟩
  | revealDhSecrets =>
      have hEq : BitCodec.encode (KeyIndQuery.revealDhSecrets (S := S)) =
          [true, false, true, true, true, false, true, true, false, false] ++ [] := by
        simp [BitCodec.encode, he10]
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 4 (by rw [hb4]; decide), hNeBit 253 53 6 (by rw [hb6]; decide), ?_⟩
      rw [nat_and_eq_iff_testBit (k := 10) (by decide) (by decide)]
      intro k hk
      interval_cases k <;> (rw [hPfxL _ _ hEq _ (by decide) (by decide)]; decide)
  | revealSessionKey sid =>
      have hEq : BitCodec.encode (KeyIndQuery.revealSessionKey (S := S) sid) =
          [true, true, true, true, true, false, true, true, false, false] ++ enc sid := by
        simp [BitCodec.encode, he11]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 1 (by rw [hb1]; decide),
              hNeBit 253 53 6 (by rw [hb6]; decide),
              hNeBit 1023 221 1 (by rw [hb1]; decide)⟩
  | registerKey sk =>
      have hEq : BitCodec.encode (KeyIndQuery.registerKey (S := S) sk) =
          [true, false, true, false, true, true, true, true, false, false] ++ enc sk := by
        simp [BitCodec.encode, he12]
      have hb4 := hPfxL _ _ hEq 4 (by decide) (by decide)
      have hb5 := hPfxL _ _ hEq 5 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 4 (by rw [hb4]; decide),
              hNeBit 253 53 6 (by rw [hb6]; decide),
              hNeBit 1023 221 5 (by rw [hb5]; decide)⟩
  | revealSpkSk u j =>
      have hEq : BitCodec.encode (KeyIndQuery.revealSpkSk (S := S) u j) =
          [true, true, true, false, true, true, true, true, false, false] ++ (enc u ++ enc j) := by
        simp [BitCodec.encode, he13]
      have hb1 := hPfxL _ _ hEq 1 (by decide) (by decide)
      have hb5 := hPfxL _ _ hEq 5 (by decide) (by decide)
      have hb6 := hPfxL _ _ hEq 6 (by decide) (by decide)
      refine ⟨hNeBit 63 13 1 (by rw [hb1]; decide),
              hNeBit 253 53 6 (by rw [hb6]; decide),
              hNeBit 1023 221 5 (by rw [hb5]; decide)⟩

private theorem and_le_right_nat (a b : ℕ) : (a &&& b) ≤ b := Nat.and_le_right

private theorem unpackWords_zero_two {w dfltBase : ℕ} (hw : 2 ≤ w) (m : ℕ → ℕ) :
    unpackWords w (Function.update m dfltBase 0) dfltBase 2 = [false, false] := by
  have hL : (unpackWords w (Function.update m dfltBase 0) dfltBase 2).length = 2 :=
    unpackWords_length (by omega) _ _ 2
  refine List.ext_getElem (by simp [hL]) fun i hi1 _ => ?_
  have hi2 : i < 2 := by omega
  rw [unpackWords_getElem (by omega) _ _ 2 i hi2]
  have hDiv : i / w = 0 := Nat.div_eq_of_lt (by omega)
  rw [hDiv, Nat.add_zero, Function.update_self, Nat.zero_testBit]
  interval_cases i <;> rfl

private theorem list_sum_le_sum_of_forall2 :
    ∀ {xs ys : List ℕ}, List.Forall₂ (· ≤ ·) xs ys → xs.sum ≤ ys.sum
  | [], [], _ => le_rfl
  | _ :: _, _ :: _, .cons h hl => Nat.add_le_add h (list_sum_le_sum_of_forall2 hl)

private theorem hndlAnsCapFallback_bits_le {r_R r_A : ℕ}
    (w dfltBase maxAns basePC : ℕ)
    (hw192 : w ≤ 192) (hDflt : dfltBase < 2 ^ 192) (hPC192 : basePC + 21 < 2 ^ 192) :
    ((hndlAnsCapFallbackCode (r_R := r_R) (r_A := r_A) w dfltBase maxAns basePC).map ramInstrBits).sum ≤ 4096 := by
  have hReg : ∀ k (hk : k < 22),
      natFieldBits (sysReg (r_R := r_R) (r_A := r_A + 1) k hk).val ≤ 12 :=
    fun _ hk => natFieldBits_sysReg_le_12 hk
  have hB192 : ∀ x < 2 ^ 192, natFieldBits x ≤ 386 := fun _ hx =>
    le_trans (natFieldBits_le_of_lt_pow hx) (by decide)
  have hPowW192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hMax192 : min maxAns (2 ^ w - 1) < 2 ^ 192 :=
    lt_of_le_of_lt (Nat.min_le_right _ _)
      (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos) hPowW192)
  have hS0 := hReg 0 (by decide); have hS5 := hReg 5 (by decide)
  have hS14 := hReg 14 (by decide); have hS15 := hReg 15 (by decide)
  have hS16 := hReg 16 (by decide); have hS17 := hReg 17 (by decide); have hS18 := hReg 18 (by decide)
  have hD := hB192 dfltBase hDflt
  have hM := hB192 _ hMax192
  have hP13 := hB192 (basePC + 13) (lt_of_le_of_lt (Nat.add_le_add_left (by decide) basePC) hPC192)
  have hP17 := hB192 (basePC + 17) (lt_of_le_of_lt (Nat.add_le_add_left (by decide) basePC) hPC192)
  have hP19 := hB192 (basePC + 19) (lt_of_le_of_lt (Nat.add_le_add_left (by decide) basePC) hPC192)
  have hP20 := hB192 (basePC + 20) (lt_of_le_of_lt (Nat.add_le_add_left (by decide) basePC) hPC192)
  have hP21 := hB192 (basePC + 21) hPC192
  have hC63 : natFieldBits 63 ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by decide)) (by decide)
  have hC13 : natFieldBits 13 ≤ 10 := le_trans (natFieldBits_le_of_lt_pow (k := 4) (by decide)) (by decide)
  have hC253 : natFieldBits 253 ≤ 18 := le_trans (natFieldBits_le_of_lt_pow (k := 8) (by decide)) (by decide)
  have hC53 : natFieldBits 53 ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by decide)) (by decide)
  have hC1023 : natFieldBits 1023 ≤ 22 := le_trans (natFieldBits_le_of_lt_pow (k := 10) (by decide)) (by decide)
  have hC221 : natFieldBits 221 ≤ 18 := le_trans (natFieldBits_le_of_lt_pow (k := 8) (by decide)) (by decide)
  have hC2 : natFieldBits 2 ≤ 6 := le_trans (natFieldBits_le_of_lt_pow (k := 2) (by decide)) (by decide)
  have hC215 : natFieldBits (2 ^ 15) ≤ 34 := le_trans (natFieldBits_le_of_lt_pow (k := 16) (by decide)) (by decide)
  have hSum := list_sum_le_sum_of_forall2 (xs := (hndlAnsCapFallbackCode (r_R := r_R) (r_A := r_A) w dfltBase maxAns basePC).map ramInstrBits)
    (ys := [28, 30, 44, 26, 415, 34, 44, 30, 415, 38, 44, 34, 415, 402, 28, 22, 390, 50, 390, 402, 415]) <| by
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))))))))))))))
    · exact Nat.add_le_add (Nat.add_le_add_left hS18 4) hS5
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC63
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 8) hS18) hS16
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC13
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 5) hS16) hP17
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC253
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 8) hS18) hS16
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC53
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 5) hS16) hP17
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC1023
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 8) hS18) hS16
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC221
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS17 5) hS16) hP19
    · exact Nat.add_le_add (Nat.add_le_add_left hS14 4) hD
    · exact Nat.add_le_add (Nat.add_le_add_left hS14 4) hS0
    · exact Nat.add_le_add (Nat.add_le_add_left hS15 4) hC2
    · exact Nat.add_le_add_left hP21 4
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hC215
    · exact Nat.add_le_add_left hP20 4
    · exact Nat.add_le_add (Nat.add_le_add_left hS16 4) hM
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS16 5) hS15) hP13
  exact le_trans hSum (by decide)

set_option maxHeartbeats 600000 in
/-- Full `FallbackSpecAt` certificate for `hndlAnsCapFallbackCode` against
`hndlKeyIndAnsBudget S b n` (`64 ≤ w`, `hndlKeyIndAnsBound S b n < 2 ^ w`). -/
theorem hndlAnsCapFallback_spec (S : Setup) (b : QueryBudget) {r_R r_A : ℕ}
    (w n stageBase dfltBase : ℕ) (hw : 64 ≤ w)
    (hMaxFit : hndlKeyIndAnsBound S b n < 2 ^ w) :
    FallbackSpecAt (r_R := r_R) (r_A := r_A) (keyIndSpec S) w (2 ^ 10)
      (hndlKeyIndAnsBound S b n) stageBase dfltBase 1 21 19
      (hndlKeyIndAnsBudget S b n)
      (hndlAnsCapFallbackCode w dfltBase (hndlKeyIndAnsBound S b n)) where
  len_eq _ := rfl
  steps_le := by decide
  dfltWords_pos := le_rfl
  ans_ge_min gq := by
    cases gq <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
  ans_le_max gq := by
    cases gq <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
  cap_inert basePC bootDonePC dLen dPCs hBoot hDisj instr hMem := by
    have hV : ∀ k ≤ 21, ValidCapTarget bootDonePC dLen dPCs (basePC + k) := fun k hk =>
      ⟨by omega, fun dPC hd hIn => by rcases hDisj dPC hd with h | h <;> omega⟩
    simp only [hndlAnsCapFallbackCode, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 17 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 17 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 19 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · trivial
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 21 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 20 (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hV 13 (by decide)
  bits_le basePC hw192 hDflt hPC192 :=
    hndlAnsCapFallback_bits_le w dfltBase (hndlKeyIndAnsBound S b n) basePC hw192 hDflt hPC192
  exec {ιW W _ _ maxTime p} basePC hProg gq out_R decR hEncPair c hpc hZ _ _ hStg hOver
      hStgUnp hOutUnp hDfltFit hTime := by
    have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have hMinEq : min (hndlKeyIndAnsBound S b n) (2 ^ w - 1) = hndlKeyIndAnsBound S b n :=
      Nat.min_eq_left (by omega)
    have hOutLenEq : out_R.length = c.data.regs regOutLen := by
      rw [← hOutUnp, unpackWords_length (by omega)]
    have hIns : ∀ i (hi : i < 21),
        p[basePC + i]? = some (hndlAnsCapFallbackCode (r_R := r_R) (r_A := r_A) w dfltBase
          (hndlKeyIndAnsBound S b n) basePC)[i] :=
      fun i hi => by
        have hlen : i < (hndlAnsCapFallbackCode (r_R := r_R) (r_A := r_A) w dfltBase
            (hndlKeyIndAnsBound S b n) basePC).length := by
          simpa [hndlAnsCapFallbackCode] using hi
        simpa [List.getElem?_eq_getElem hlen] using hProg i hi
    have hF1 : ∀ v < 2 ^ 16, Fits w v := fun _ hv => lt_of_lt_of_le hv (le_trans (by decide) hPow64)
    let w0 := c.data.mem stageBase
    -- Execute fallback block `13..16` from any state `cF` at `basePC + 13` with `time ≤ c.time + 15`
    have runFallback : ∀ (cF : RAMCfg (linkRegs r_R (r_A + 1))),
        cF.pc = basePC + 13 → cF.data.regs regZero = 0 → cF.data.mem = c.data.mem →
        cF.queries = c.queries → cF.time ≤ c.time + 15 →
        cF.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) →
        (∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
          cF.data.regs rg = c.data.regs rg) →
        hndlKeyIndAnsBudget S b n gq < out_R.length →
        ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : KeyIndResponse),
          ramExec (spec := W) w p maxTime cF = ramExec (spec := W) w p maxTime c' ∧
          c'.pc = basePC + 21 ∧
          ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b n) gq ans_eff ∧
          (out_R.length ≤ hndlKeyIndAnsBudget S b n gq → ans_eff = decR gq out_R) ∧
          c'.data.regs regOutLen ≤ hndlKeyIndAnsBudget S b n gq ∧
          BitCodec.encode gq ++ unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
            BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
          ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧ c'.data.regs regOutLen = c.data.regs regOutLen) ∨
           (dfltBase ≤ c'.data.regs regOutPtr ∧
            c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + 1)) ∧
          (∀ addr, (addr < dfltBase ∨ dfltBase + 1 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
          c'.queries = c.queries ∧
          c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪ Finset.Ico dfltBase (dfltBase + 1) ∧
          c'.time ≤ c.time + 19 ∧
          ∀ rg : Fin (linkRegs r_R (r_A + 1)),
            rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
            c'.data.regs rg = c.data.regs rg := by
      intro cF hpcF hZF hMemF hQF hTimeF hTcF hRgF hGtBud
      let c14 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨basePC + 14, cF.data.set regOutPtr dfltBase, cF.time + 1, cF.queries, cF.touched⟩
      have hs13 : ramExec (spec := W) w p maxTime cF = ramExec (spec := W) w p maxTime c14 := by
        simpa [c14, hpcF] using exec_const (spec := W) (w := w) (maxTime := maxTime) cF (hpcF ▸ hIns 13 (by decide)) (by unfold Fits; omega) (by omega)
      let c15 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨basePC + 15, ⟨c14.data.regs, Function.update c14.data.mem dfltBase 0⟩,
          c14.time + 1, c14.queries, insert dfltBase c14.touched⟩
      have hs14 : ramExec (spec := W) w p maxTime c14 = ramExec (spec := W) w p maxTime c15 := by
        have hOP : c14.data.regs regOutPtr = dfltBase := by simp [c14, RAMData.set]
        have hZ14 : c14.data.regs regZero = 0 := by
          simp [c14, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutPtr), hZF]
        simpa [c15] using exec_store (spec := W) (w := w) (maxTime := maxTime) c14
          (hIns 14 (by decide)) hOP hZ14 (by dsimp [c14]; omega)
      let c16 : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨basePC + 16, c15.data.set regOutLen 2, c15.time + 1, c15.queries, c15.touched⟩
      have hs15 : ramExec (spec := W) w p maxTime c15 = ramExec (spec := W) w p maxTime c16 := by
        simpa [c16] using exec_const (spec := W) (w := w) (maxTime := maxTime) c15 (hIns 15 (by decide)) (hF1 2 (by decide)) (by dsimp [c15, c14]; omega)
      let cEnd : RAMCfg (linkRegs r_R (r_A + 1)) :=
        ⟨basePC + 21, c16.data, c16.time + 1, c16.queries, c16.touched⟩
      have hs16 : ramExec (spec := W) w p maxTime c16 = ramExec (spec := W) w p maxTime cEnd :=
        exec_jump (spec := W) (w := w) (maxTime := maxTime) c16 (hIns 16 (by decide)) (by dsimp [c16, c15, c14]; omega)
      have hOPe : cEnd.data.regs regOutPtr = dfltBase := by
        simp [cEnd, c16, c15, c14, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
      have hOLe : cEnd.data.regs regOutLen = 2 := by simp [cEnd, c16, RAMData.set]
      have hMeme : cEnd.data.mem = Function.update c.data.mem dfltBase 0 := by
        simp [cEnd, c16, c15, c14, RAMData.set, hMemF]
      have hGe2 : 2 ≤ hndlKeyIndAnsBudget S b n gq := by
        cases gq <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
      have hNoneEnc : BitCodec.encode KeyIndResponse.noneResp = [false, false] := by
        change enc (0 : ℕ) = [false, false]; exact enc_nat_val.1
      refine ⟨cEnd, KeyIndResponse.noneResp, hs13.trans (hs14.trans (hs15.trans hs16)), rfl,
        by change (BitCodec.encode gq ++ BitCodec.encode KeyIndResponse.noneResp).length ≤
              (BitCodec.encode gq).length + hndlKeyIndAnsBudget S b n gq
           rw [List.length_append, hNoneEnc, List.length_cons, List.length_cons, List.length_nil]; omega,
        fun hLe => absurd hLe (by omega),
        by rw [hOLe]; exact hGe2,
        by rw [hOPe, hOLe, hMeme, unpackWords_zero_two (by omega), ← hNoneEnc]; rfl,
        Or.inr ⟨by rw [hOPe], by rw [hOPe, hOLe]; have := wordsFor_le_one_of_le (w := w) (n := 2) (by omega) (by omega); omega⟩,
        fun addr hOut => by rw [hMeme]; exact Function.update_of_ne (by rcases hOut with h | h <;> omega) _ _,
        hQF, fun x hx => by
          dsimp [cEnd, c16, c15, c14] at hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          · exact Finset.mem_union_left _ (hTcF hx'),
        by dsimp [cEnd, c16, c15, c14]; omega,
        fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          have h1 : cEnd.data.regs rg = cF.data.regs rg := by
            simp [cEnd, c16, c15, c14, RAMData.set, Function.update_of_ne hrg.1, Function.update_of_ne hrg.2.1]
          exact h1.trans (hRgF rg (by simp [hrg]))⟩
    -- Execute threshold check at `basePC + 20` (`regTmp1 = cap = hndlKeyIndAnsBudget S b n gq`)
    have runCheck : ∀ (c20 : RAMCfg (linkRegs r_R (r_A + 1))),
        c20.pc = basePC + 20 → c20.data.regs regZero = 0 → c20.data.mem = c.data.mem →
        c20.data.regs regOutPtr = c.data.regs regOutPtr → c20.data.regs regOutLen = c.data.regs regOutLen →
        c20.data.regs regTmp1 = hndlKeyIndAnsBudget S b n gq →
        c20.queries = c.queries → c20.time ≤ c.time + 14 →
        c20.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) →
        (∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
          c20.data.regs rg = c.data.regs rg) →
        ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : KeyIndResponse),
          ramExec (spec := W) w p maxTime c20 = ramExec (spec := W) w p maxTime c' ∧
          c'.pc = basePC + 21 ∧
          ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b n) gq ans_eff ∧
          (out_R.length ≤ hndlKeyIndAnsBudget S b n gq → ans_eff = decR gq out_R) ∧
          c'.data.regs regOutLen ≤ hndlKeyIndAnsBudget S b n gq ∧
          BitCodec.encode gq ++ unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
            BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
          ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧ c'.data.regs regOutLen = c.data.regs regOutLen) ∨
           (dfltBase ≤ c'.data.regs regOutPtr ∧
            c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + 1)) ∧
          (∀ addr, (addr < dfltBase ∨ dfltBase + 1 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
          c'.queries = c.queries ∧
          c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪ Finset.Ico dfltBase (dfltBase + 1) ∧
          c'.time ≤ c.time + 19 ∧
          ∀ rg : Fin (linkRegs r_R (r_A + 1)),
            rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
            c'.data.regs rg = c.data.regs rg := by
      intro c20 hpc20 hZ20 hMem20 hOP20 hOL20 hCap20 hQ20 hTime20 hTc20 hRg20
      by_cases hGt : hndlKeyIndAnsBudget S b n gq < c.data.regs regOutLen
      · let c13 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 13, c20.data, c20.time + 1, c20.queries, c20.touched⟩
        have hs20 : ramExec (spec := W) w p maxTime c20 = ramExec (spec := W) w p maxTime c13 :=
          exec_branch_lt_true (spec := W) c20 (hpc20 ▸ hIns 20 (by decide)) (by rw [hCap20, hOL20]; exact hGt) (by omega)
        obtain ⟨c', ans_eff, hsF, hRest⟩ := runFallback c13 rfl hZ20 hMem20 hQ20 (by dsimp [c13]; omega) hTc20 hRg20 (by omega)
        exact ⟨c', ans_eff, hs20.trans hsF, hRest⟩
      · let c21 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 21, c20.data, c20.time + 1, c20.queries, c20.touched⟩
        have hs20 : ramExec (spec := W) w p maxTime c20 = ramExec (spec := W) w p maxTime c21 := by
          simpa [c21, hpc20] using exec_branch_lt_false (spec := W) (w := w) (maxTime := maxTime) c20
            (hpc20 ▸ hIns 20 (by decide)) (by rw [hCap20, hOL20]; omega) (by omega)
        have hShort : ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b n) gq (decR gq out_R) := by
          change (BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', (keyIndSpec S).Range q')).length ≤
            (BitCodec.encode gq).length + hndlKeyIndAnsBudget S b n gq
          rw [← hEncPair, List.length_append]; omega
        exact ⟨c21, decR gq out_R, hs20, rfl, hShort, fun _ => rfl, by dsimp [c21]; rw [hOL20]; omega,
          by dsimp [c21]; rw [hOP20, hOL20, hMem20, hOutUnp]; exact hEncPair,
          Or.inl ⟨hOP20, hOL20⟩, fun a _ => congrFun hMem20 a, hQ20,
          fun x hx => Finset.mem_union_left _ (hTc20 hx), by dsimp [c21]; omega, hRg20⟩
    -- Execute steps 0..3: load `w0 := mem[stageBase]`, compute `regTmp2 := w0 &&& 63`, `regTmp1 := 13`
    let c1 : RAMCfg (linkRegs r_R (r_A + 1)) :=
      ⟨basePC + 1, c.data.set regTmp3 w0, c.time + 1, c.queries, insert stageBase c.touched⟩
    have hs0 : ramExec (spec := W) w p maxTime c = ramExec (spec := W) w p maxTime c1 := by
      simpa [c1, hpc, w0] using exec_load (spec := W) (w := w) (maxTime := maxTime) c
        (hpc ▸ hIns 0 (by decide)) hStg rfl (by omega)
    let c2 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 2, c1.data.set regTmp1 63, c1.time + 1, c1.queries, c1.touched⟩
    have hs1 : ramExec (spec := W) w p maxTime c1 = ramExec (spec := W) w p maxTime c2 := by
      simpa [c2] using exec_const (spec := W) (w := w) (maxTime := maxTime) c1 (hIns 1 (by decide)) (hF1 63 (by decide)) (by dsimp [c1]; omega)
    let c3 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 3, c2.data.set regTmp2 (w0 &&& 63), c2.time + 1, c2.queries, c2.touched⟩
    have hs2 : ramExec (spec := W) w p maxTime c2 = ramExec (spec := W) w p maxTime c3 := by
      have hT3 : c2.data.regs regTmp3 = w0 := by
        simp [c2, c1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1)]
      have hT1 : c2.data.regs regTmp1 = 63 := by simp [c2, RAMData.set]
      have hFitA : Fits w (w0 &&& 63) := hF1 _ (lt_of_le_of_lt (and_le_right_nat w0 63) (by decide))
      simpa [c3] using exec_bin (spec := W) (w := w) (maxTime := maxTime) c2 (hIns 2 (by decide))
        (by simp [MainSecurity.RAMBinOp.eval, hT3, hT1]) hFitA (by dsimp [c2, c1]; omega)
    let c4 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 4, c3.data.set regTmp1 13, c3.time + 1, c3.queries, c3.touched⟩
    have hs3 : ramExec (spec := W) w p maxTime c3 = ramExec (spec := W) w p maxTime c4 := by
      simpa [c4] using exec_const (spec := W) (w := w) (maxTime := maxTime) c3 (hIns 3 (by decide)) (hF1 13 (by decide)) (by dsimp [c3, c2, c1]; omega)
    have hPres4 : ∀ rg : Fin (linkRegs r_R (r_A + 1)),
        rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c4.data.regs rg = c.data.regs rg := by
      intro rg h1 h2 h3
      simp [c4, c3, c2, c1, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    have hTc4 : c4.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) := by
      intro x hx; dsimp [c4, c3, c2, c1] at hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      · exact Finset.mem_union_left _ hx'
    have hT3_4 : c4.data.regs regTmp3 = w0 := by
      simp [c4, c3, c2, c1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1),
        Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp2)]
    have hT2_4 : c4.data.regs regTmp2 = w0 &&& 63 := by
      simp [c4, c3, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regTmp1)]
    have hT1_4 : c4.data.regs regTmp1 = 13 := by simp [c4, RAMData.set]
    have ht4 : c4.time = c.time + 4 := by dsimp [c4, c3, c2, c1]
    have hq4 : c4.queries = c.queries := rfl
    have hm4 : c4.data.mem = c.data.mem := rfl
    -- Helper to run `17 -> 18 -> 20` (`cap = 2 ^ 15`)
    have runCap215 : ∀ (c17 : RAMCfg (linkRegs r_R (r_A + 1))),
        c17.pc = basePC + 17 → c17.data.regs regZero = 0 → c17.data.mem = c.data.mem →
        c17.data.regs regOutPtr = c.data.regs regOutPtr → c17.data.regs regOutLen = c.data.regs regOutLen →
        c17.queries = c.queries → c17.time ≤ c.time + 12 →
        c17.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) →
        (∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
          c17.data.regs rg = c.data.regs rg) →
        hndlKeyIndAnsBudget S b n gq = 2 ^ 15 →
        ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : KeyIndResponse),
          ramExec (spec := W) w p maxTime c17 = ramExec (spec := W) w p maxTime c' ∧
          c'.pc = basePC + 21 ∧
          ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b n) gq ans_eff ∧
          (out_R.length ≤ hndlKeyIndAnsBudget S b n gq → ans_eff = decR gq out_R) ∧
          c'.data.regs regOutLen ≤ hndlKeyIndAnsBudget S b n gq ∧
          BitCodec.encode gq ++ unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
            BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
          ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧ c'.data.regs regOutLen = c.data.regs regOutLen) ∨
           (dfltBase ≤ c'.data.regs regOutPtr ∧
            c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + 1)) ∧
          (∀ addr, (addr < dfltBase ∨ dfltBase + 1 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
          c'.queries = c.queries ∧
          c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪ Finset.Ico dfltBase (dfltBase + 1) ∧
          c'.time ≤ c.time + 19 ∧
          ∀ rg : Fin (linkRegs r_R (r_A + 1)),
            rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
            c'.data.regs rg = c.data.regs rg := by
      intro c17 hpc17 hZ17 hMem17 hOP17 hOL17 hQ17 hTime17 hTc17 hRg17 hBud15
      let c18 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 18, c17.data.set regTmp1 (2 ^ 15), c17.time + 1, c17.queries, c17.touched⟩
      have hs17 : ramExec (spec := W) w p maxTime c17 = ramExec (spec := W) w p maxTime c18 := by
        have hEq := exec_const (spec := W) (w := w) (maxTime := maxTime) c17
          (hpc17 ▸ hIns 17 (by decide)) (hF1 (2 ^ 15) (by decide)) (by omega)
        simpa [c18, hpc17, Nat.add_assoc] using hEq
      let c20 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 20, c18.data, c18.time + 1, c18.queries, c18.touched⟩
      have hs18 : ramExec (spec := W) w p maxTime c18 = ramExec (spec := W) w p maxTime c20 :=
        exec_jump (spec := W) (w := w) (maxTime := maxTime) c18 (hIns 18 (by decide)) (by dsimp [c18]; omega)
      obtain ⟨c', ans_eff, hsC, hRest⟩ := runCheck c20 rfl
        (by simp [c20, c18, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hZ17])
        hMem17
        (by simp [c20, c18, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regTmp1), hOP17])
        (by simp [c20, c18, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1), hOL17])
        (by simp [c20, c18, RAMData.set, hBud15]) hQ17 (by dsimp [c20, c18]; omega) hTc17
        (fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simpa [c20, c18, RAMData.set, Function.update_of_ne hrg.2.2.1] using hRg17 rg (by simp [hrg]))
      exact ⟨c', ans_eff, hs17.trans (hs18.trans hsC), hRest⟩
    have hMasks := keyIndQuery_tagMasks (S := S) (by omega) gq hStgUnp
    -- Case split on whether tag = 2 (`.genSPK`)
    by_cases hM1 : (w0 &&& 63) = 13
    · have hBud15 : hndlKeyIndAnsBudget S b n gq = 2 ^ 15 := by
        cases gq <;> first | rfl | exact absurd hM1 hMasks.1
      let c17 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 17, c4.data, c4.time + 1, c4.queries, c4.touched⟩
      have hs4 : ramExec (spec := W) w p maxTime c4 = ramExec (spec := W) w p maxTime c17 :=
        exec_branch_eq_true (spec := W) c4 (hIns 4 (by decide)) (by rw [hT2_4, hT1_4]; exact hM1) (by dsimp [c4, c3, c2, c1]; omega)
      obtain ⟨c', ans_eff, hsTail, hRest⟩ := runCap215 c17 rfl
        ((hPres4 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ) rfl
        (hPres4 regOutPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
        (hPres4 regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
        rfl (by dsimp [c17, c4, c3, c2, c1]; omega) hTc4
        (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hPres4 rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1) hBud15
      exact ⟨c', ans_eff, hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans hsTail)))), hRest⟩
    · -- Branch 4 not taken → execute 5..7 (`w0 &&& 253` vs `53`)
      let c5 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 5, c4.data, c4.time + 1, c4.queries, c4.touched⟩
      have hs4 : ramExec (spec := W) w p maxTime c4 = ramExec (spec := W) w p maxTime c5 :=
        exec_branch_eq_false (spec := W) (w := w) (maxTime := maxTime) c4 (hIns 4 (by decide)) (by rw [hT2_4, hT1_4]; exact hM1) (by omega)
      let c6 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 6, c5.data.set regTmp1 253, c5.time + 1, c5.queries, c5.touched⟩
      have hs5 : ramExec (spec := W) w p maxTime c5 = ramExec (spec := W) w p maxTime c6 := by
        simpa [c6] using exec_const (spec := W) (w := w) (maxTime := maxTime) c5 (hIns 5 (by decide)) (hF1 253 (by decide)) (by dsimp [c5]; omega)
      let c7 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 7, c6.data.set regTmp2 (w0 &&& 253), c6.time + 1, c6.queries, c6.touched⟩
      have hs6 : ramExec (spec := W) w p maxTime c6 = ramExec (spec := W) w p maxTime c7 := by
        have hT3 : c6.data.regs regTmp3 = w0 := by
          simp [c6, c5, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1), hT3_4]
        have hT1 : c6.data.regs regTmp1 = 253 := by simp [c6, RAMData.set]
        have hFitA : Fits w (w0 &&& 253) := hF1 _ (lt_of_le_of_lt (and_le_right_nat w0 253) (by decide))
        simpa [c7] using exec_bin (spec := W) (w := w) (maxTime := maxTime) c6 (hIns 6 (by decide))
          (by simp [MainSecurity.RAMBinOp.eval, hT3, hT1]) hFitA (by dsimp [c6, c5]; omega)
      let c8 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 8, c7.data.set regTmp1 53, c7.time + 1, c7.queries, c7.touched⟩
      have hs7 : ramExec (spec := W) w p maxTime c7 = ramExec (spec := W) w p maxTime c8 := by
        simpa [c8] using exec_const (spec := W) (w := w) (maxTime := maxTime) c7 (hIns 7 (by decide)) (hF1 53 (by decide)) (by dsimp [c7, c6, c5]; omega)
      have ht8 : c8.time = c.time + 8 := by dsimp [c8, c7, c6, c5]
      have hPres8 : ∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c8.data.regs rg = c.data.regs rg := by
        intro rg h1 h2 h3
        have : c8.data.regs rg = c4.data.regs rg := by
          simp [c8, c7, c6, c5, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]
        exact this.trans (hPres4 rg h1 h2 h3)
      have hT3_8 : c8.data.regs regTmp3 = w0 := by
        simp [c8, c7, c6, c5, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp2), hT3_4]
      have hT2_8 : c8.data.regs regTmp2 = w0 &&& 253 := by
        simp [c8, c7, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regTmp1)]
      have hT1_8 : c8.data.regs regTmp1 = 53 := by simp [c8, RAMData.set]
      by_cases hM2 : (w0 &&& 253) = 53
      · have hBud15 : hndlKeyIndAnsBudget S b n gq = 2 ^ 15 := by
          cases gq <;> first | rfl | exact absurd hMasks hM1 | exact absurd hM2 hMasks.2.1
        let c17 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 17, c8.data, c8.time + 1, c8.queries, c8.touched⟩
        have hs8 : ramExec (spec := W) w p maxTime c8 = ramExec (spec := W) w p maxTime c17 :=
          exec_branch_eq_true (spec := W) (w := w) (maxTime := maxTime) c8 (hIns 8 (by decide)) (by rw [hT2_8, hT1_8]; exact hM2) (by omega)
        obtain ⟨c', ans_eff, hsTail, hRest⟩ := runCap215 c17 rfl
          ((hPres8 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ) rfl
          (hPres8 regOutPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
          (hPres8 regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
          rfl (by dsimp [c17]; omega) hTc4
          (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hPres8 rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1) hBud15
        exact ⟨c', ans_eff, hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans (hs7.trans (hs8.trans hsTail)))))))), hRest⟩
      · -- Branch 8 not taken → execute 9..11 (`w0 &&& 1023` vs `221`)
        let c9 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 9, c8.data, c8.time + 1, c8.queries, c8.touched⟩
        have hs8 : ramExec (spec := W) w p maxTime c8 = ramExec (spec := W) w p maxTime c9 :=
          exec_branch_eq_false (spec := W) (w := w) (maxTime := maxTime) c8 (hIns 8 (by decide)) (by rw [hT2_8, hT1_8]; exact hM2) (by omega)
        let c10 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 10, c9.data.set regTmp1 1023, c9.time + 1, c9.queries, c9.touched⟩
        have hs9 : ramExec (spec := W) w p maxTime c9 = ramExec (spec := W) w p maxTime c10 := by
          simpa [c10] using exec_const (spec := W) (w := w) (maxTime := maxTime) c9 (hIns 9 (by decide)) (hF1 1023 (by decide)) (by dsimp [c9]; omega)
        let c11 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 11, c10.data.set regTmp2 (w0 &&& 1023), c10.time + 1, c10.queries, c10.touched⟩
        have hs10 : ramExec (spec := W) w p maxTime c10 = ramExec (spec := W) w p maxTime c11 := by
          have hT3 : c10.data.regs regTmp3 = w0 := by
            simp [c10, c9, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp3 ≠ regTmp1), hT3_8]
          have hT1 : c10.data.regs regTmp1 = 1023 := by simp [c10, RAMData.set]
          have hFitA : Fits w (w0 &&& 1023) := hF1 _ (lt_of_le_of_lt (and_le_right_nat w0 1023) (by decide))
          simpa [c11] using exec_bin (spec := W) (w := w) (maxTime := maxTime) c10 (hIns 10 (by decide))
            (by simp [MainSecurity.RAMBinOp.eval, hT3, hT1]) hFitA (by dsimp [c10, c9]; omega)
        let c12 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 12, c11.data.set regTmp1 221, c11.time + 1, c11.queries, c11.touched⟩
        have hs11 : ramExec (spec := W) w p maxTime c11 = ramExec (spec := W) w p maxTime c12 := by
          simpa [c12] using exec_const (spec := W) (w := w) (maxTime := maxTime) c11 (hIns 11 (by decide)) (hF1 221 (by decide)) (by dsimp [c11, c10, c9]; omega)
        have ht12 : c12.time = c.time + 12 := by dsimp [c12, c11, c10, c9]
        have hPres12 : ∀ rg : Fin (linkRegs r_R (r_A + 1)),
            rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c12.data.regs rg = c.data.regs rg := by
          intro rg h1 h2 h3
          have : c12.data.regs rg = c8.data.regs rg := by
            simp [c12, c11, c10, c9, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]
          exact this.trans (hPres8 rg h1 h2 h3)
        have hT2_12 : c12.data.regs regTmp2 = w0 &&& 1023 := by
          simp [c12, c11, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regTmp1)]
        have hT1_12 : c12.data.regs regTmp1 = 221 := by simp [c12, RAMData.set]
        by_cases hM3 : (w0 &&& 1023) = 221
        · have hBudRev : hndlKeyIndAnsBudget S b n gq = hndlKeyIndAnsBound S b n := by
            cases gq <;> first | rfl | exact absurd hMasks hM1 | exact absurd hMasks.2 hM2 | exact absurd hM3 hMasks.2.2
          let c19 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 19, c12.data, c12.time + 1, c12.queries, c12.touched⟩
          have hs12 : ramExec (spec := W) w p maxTime c12 = ramExec (spec := W) w p maxTime c19 :=
            exec_branch_eq_true (spec := W) c12 (hIns 12 (by decide)) (by rw [hT2_12, hT1_12]; exact hM3) (by omega)
          let c20 : RAMCfg (linkRegs r_R (r_A + 1)) :=
            ⟨basePC + 20, c19.data.set regTmp1 (hndlKeyIndAnsBound S b n), c19.time + 1, c19.queries, c19.touched⟩
          have hs19 : ramExec (spec := W) w p maxTime c19 = ramExec (spec := W) w p maxTime c20 := by
            have hI19 : p[basePC + 19]? = some (.const regTmp1 (hndlKeyIndAnsBound S b n)) := by
              rw [← hMinEq]; exact hIns 19 (by decide)
            simpa [c20] using exec_const (spec := W) (w := w) (maxTime := maxTime) c19 hI19 hMaxFit (by dsimp [c19]; omega)
          obtain ⟨c', ans_eff, hsTail, hRest⟩ := runCheck c20 rfl
            (by simp [c20, c19, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1),
              (hPres12 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ])
            rfl
            (by simp [c20, c19, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regTmp1),
              hPres12 regOutPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))])
            (by simp [c20, c19, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1),
              hPres12 regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))])
            (by simp [c20, RAMData.set, hBudRev]) rfl
            (by dsimp [c20, c19]; omega) hTc4
            (fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              simpa [c20, c19, RAMData.set, Function.update_of_ne hrg.2.2.1] using
                hPres12 rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1)
          exact ⟨c', ans_eff,
            hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans (hs7.trans
              (hs8.trans (hs9.trans (hs10.trans (hs11.trans (hs12.trans (hs19.trans hsTail))))))))))))), hRest⟩
        · -- Branch 12 not taken → budget is `2 ^ 10 < regOutLen` → fall through to `13..16`!
          have hBud10 : hndlKeyIndAnsBudget S b n gq = 2 ^ 10 := by
            cases gq <;> first | rfl | exact absurd hMasks hM1 | exact absurd hMasks.2 hM2 | exact absurd hMasks.2.2 hM3
          let c13 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨basePC + 13, c12.data, c12.time + 1, c12.queries, c12.touched⟩
          have hs12 : ramExec (spec := W) w p maxTime c12 = ramExec (spec := W) w p maxTime c13 :=
            exec_branch_eq_false (spec := W) c12 (hIns 12 (by decide)) (by rw [hT2_12, hT1_12]; exact hM3) (by omega)
          obtain ⟨c', ans_eff, hsTail, hRest⟩ := runFallback c13 rfl
            ((hPres12 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ)
            rfl rfl (by dsimp [c13]; omega) hTc4
            (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hPres12 rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1)
            (by rw [hBud10, hOutLenEq]; exact hOver)
          exact ⟨c', ans_eff,
            hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans (hs7.trans
              (hs8.trans (hs9.trans (hs10.trans (hs11.trans (hs12.trans hsTail)))))))))))), hRest⟩

/-! ## §3. Per-Query `qPost_exec_at`, `prog_halts_at`, and `prog_obs_honest_at` -/

/-- Per-query step overhead at maximum answer length `maxAns`. -/
@[expose] def perQueryLinkStepsAt {r_R r_A : ℕ} (P : Link1Params r_R r_A) (maxAns : ℕ) : ℕ :=
  63 * P.n + 21 * maxAns + 2 * P.w + 91

private theorem capReg_ne_embA1 {r_R r_A : ℕ} (j : Fin 4) (u : Fin r_A) :
    capReg (r_R := r_R) (r_A := r_A + 1) j ≠ embA1 u := by
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;>
    [exact sysReg_ne_embA1 6 (by decide) u; exact sysReg_ne_embA1 7 (by decide) u;
     exact sysReg_ne_embA1 8 (by decide) u; exact sysReg_ne_embA1 9 (by decide) u; omega]

private theorem capReg_ne_sys_hi {r_R r_A b : ℕ} (hb : b < 22) (h10 : 10 ≤ b) (j : Fin 4) :
    capReg (r_R := r_R) (r_A := r_A) j ≠ sysReg b hb := by
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;> (simp [capReg, sysReg, Fin.ext_iff]; omega)

private theorem advQuerySitesAux_length_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advQuerySitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advQuerySitesAux]
  | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advQuerySitesAux] <;> omega

private theorem finSum_update_sub_one {K : ℕ} (rem stepMax : Fin K → ℕ) (k₀ : Fin K)
    (hpos : 0 < rem k₀) :
    stepMax k₀ + (∑ k : Fin K, Function.update rem k₀ (rem k₀ - 1) k * stepMax k) =
      ∑ k : Fin K, rem k * stepMax k := by
  have hmem : k₀ ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ k₀
  rw [← Finset.add_sum_erase _ _ hmem]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ Finset.univ.erase k₀, Function.update rem k₀ (rem k₀ - 1) x * stepMax x =
      ∑ x ∈ Finset.univ.erase k₀, rem x * stepMax x :=
    Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Function.update_self]
  have hmul : rem k₀ * stepMax k₀ = stepMax k₀ + (rem k₀ - 1) * stepMax k₀ := by
    obtain ⟨m, hm⟩ : ∃ m, rem k₀ = m + 1 := ⟨rem k₀ - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Nat.succ_mul]; omega
  omega

private theorem simulateQ_ramExec_query_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    (c : RAMCfg r) {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hPost : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ maxTime) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
      liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q)) >>= fun ans =>
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
        let ws := packBits w bits
        simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p maxTime
            { pc := c.pc + 1
              data := ⟨Function.update c.data.regs outLen bits.length,
                writeWords c.data.mem (c.data.regs outR) ws⟩
              time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
              queries := c.queries + 1
              touched := c.touched ∪
                Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }) := by
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
  change (Subtype.val <$> (liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q)) :
      OracleComp (unifSpec + specAnsAt spec ansBudget)
        { a : spec.Range q // ShortAnsAt spec ansBudget q a })) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
  obtain ⟨hF1, hF2, hT⟩ := hPost ans
  simp [hF1, hF2, hT]

private theorem isQueryBoundP_ramExec_of_oa_at {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A m : ℕ} {ansA : G.Domain → ℕ} {p_A : RAMProgram r_A} {dOut_A : Bool}
    {c_A₀ : RAMCfg r_A} {oa : OracleComp (unifSpec + G) Bool} {pred : ι → Bool}
    (hLoad : ramLoad w (RAMSnapshot.empty r_A) (BitCodec.encode ()) = some c_A₀)
    (hEq : eqOnAnsAt (spec := G) ansA (evalOracleRAM w RAMMacros.none p_A dOut_A T_A ()) oa)
    (hBnd : IsQueryBoundP oa (fun t => liftPred pred t = true) m) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G) ansA) (ramExec w p_A T_A c_A₀))
      (fun t => liftPred pred t = true) m := by
  have hMap : evalOracleRAM (spec := G) w RAMMacros.none p_A dOut_A T_A () =
      (fun o => match o with | some (out, _) => decodeOrDefault dOut_A out | none => dOut_A) <$>
        ramExec (spec := G) w p_A T_A c_A₀ := by
    unfold evalOracleRAM
    rw [ramRunPhase_eq_ramExec, hLoad, map_eq_bind_pure_comp]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
    cases o with
    | none => rfl
    | some oc => dsimp only [Function.comp, decodeOrDefault]; cases BitCodec.decode (α := Bool) oc.1 <;> rfl
  have hSim := isQueryBoundP_simulateQ_restrictAnsAt ansA hBnd
  rw [← hEq, hMap, simulateQ_map, isQueryBoundP_map_iff] at hSim
  exact hSim

private theorem advRand_qb_step_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A K : ℕ} {ansA : G.Domain → ℕ} {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K}
    {rem : Fin K → ℕ} {c_A : RAMCfg r_A} {s : Fin r_A}
    {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hExecARandEq : ramExec (spec := G) w p_A T_A c_A =
      liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => ramExec (spec := G) w p_A T_A (c_A_next u))
    (hQBA : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
      (ramExec w p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k))
    (v : Fin (c_A.data.regs s + 1)) (k : Fin K) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
      (ramExec w p_A T_A (c_A_next v))) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k) := by
  have hk0 := hQBA k
  rw [hExecARandEq, simulateQ_bind, simulateQ_spec_query] at hk0
  change IsQueryBoundP (liftM ((unifSpec + specAnsAt G ansA).query (.inl (c_A.data.regs s))) >>= _) _ _ at hk0
  rw [isQueryBoundP_query_bind_iff] at hk0
  have h2 := hk0.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at h2; exact h2

private theorem advQuery_qb_step_at {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A K : ℕ} {ansA : G.Domain → ℕ} {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K}
    {rem : Fin K → ℕ} {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {gq : G.Domain}
    {remBits : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A)
    (hFitPtrA : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDecQ : BitCodec.decode (α := G.Domain) (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, remBits))
    (hPostFits : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let b := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let wL := packBits w b
      Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length ≤ T_A)
    (hQBA : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
      (ramExec w p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) :
    0 < rem (kindOf gq) ∧
    ∀ (ans : G.Range gq), ShortAnsAt G ansA gq ans → ∀ k : Fin K,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
        (ramExec w p_A T_A
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length,
              writeWords c_A.data.mem (c_A.data.regs outR) (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')))⟩
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) +
              (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length
            queries := c_A.queries + 1
            touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR +
                (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length) }))
        (fun q => liftPred (fun t => decide (kindOf t = k)) q = true)
        (Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k) := by
  have hSimQ := simulateQ_ramExec_query_at w T_A c_A hpA hPreT hFitPtrA hDecQ (fun ans => hPostFits ans.1 ans.2)
  refine ⟨by
    have hk0 := hQBA (kindOf gq); rw [hSimQ] at hk0
    rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).1 with hNot | hGt
    · simp [liftPred] at hNot
    · exact hGt, fun ans hSh k => ?_⟩
  have hk := hQBA k; rw [hSimQ] at hk
  have hSubA := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk).2 ⟨ans, hSh⟩
  have hEqRem : (if liftPred (fun t => decide (kindOf t = k)) (.inr gq) = true then rem k - 1 else rem k) =
      Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k := by
    by_cases hkk : k = kindOf gq
    · subst hkk; simp [liftPred]
    · simp [liftPred, Function.update_of_ne hkk, Ne.symm hkk]
  rwa [hEqRem] at hSubA

local macro "tl1a_reloc_sys" : tactic =>
  `(tactic| exact isRelocPreservedReg_sys _ _ (by decide) (by repeat' (apply And.intro); all_goals decide))

local macro "tl1a_nmem" : tactic =>
  `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' (apply And.intro)
    all_goals first
      | exact (sysReg_ne_fR _ _ _).symm
      | exact (sysReg_ne_regAbortPtr _ _).symm
      | exact (sysReg_ne_embA1 _ _ _).symm
      | exact fR_ne_regAbortPtr _
      | exact embA1_ne_regAbortPtr _
      | exact capReg_ne_sys_hi (by decide) (by decide) _
      | (apply sysReg_ne; decide)))

private theorem presAbort {r_R r_A : ℕ} (P : Link1Params r_R r_A) {Out : Type} [BitCodec Out]
    {dOut : Out} (hLay : P.LayoutOK dOut)
    {c₁ c₂ : RAMCfg (linkRegs r_R (r_A + 1))} (h1 : P.AbortReady c₁)
    (hTc : c₂.touched ⊆ c₁.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hM : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c₂.data.mem addr = c₁.data.mem addr)
    (hP : ∀ rg, IsRelocPreservedReg P.mode rg → c₂.data.regs rg = c₁.data.regs rg) :
    P.AbortReady c₂ := by
  have := hLay.bank_le_stage; have := hLay.stage_le_dflt; have := hLay.dflt_le_abort
  refine ⟨(hP regAbortPtr (isRelocPreservedReg_regAbortPtr P.mode)).trans h1.abortPtr_ok,
    (hP regAbortLen (isRelocPreservedReg_regAbortLen P.mode)).trans h1.abortLen_ok,
    (hM P.abortOutBase (Or.inr (by omega))).trans h1.abortMem_ok, fun a ha => ?_⟩
  rcases Finset.mem_union.1 (hTc ha) with ha1 | ha2
  · exact h1.touched_lt a ha1
  · rw [Finset.mem_Ico] at ha2; dsimp [Link1Params.totalAddrBound]; omega

private theorem advLinkRel_of_init {r_R r_A : ℕ} (P : Link1Params r_R r_A) {Out : Type} [BitCodec Out]
    {dOut : Out} (hLay : P.LayoutOK dOut)
    {c_R : RAMCfg r_R} {c_A₀ : RAMCfg r_A} {c_init c_ex0 : RAMCfg (linkRegs r_R (r_A + 1))}
    (hpcA₀ : c_A₀.pc = 0) (hRel1 : PhaseRel P.w P.bankBase P.bankSize c_R c_ex0)
    (hAb₀ : P.AbortReady c_init) (hW₀ : c_init.data.regs regW = P.w)
    (hStg₀ : c_init.data.regs regStage = P.stageBase)
    (hRegsA₀ : ∀ j : Fin r_A, c_init.data.regs (embA1 j) = c_A₀.data.regs j)
    (hMemA₀ : ∀ a < P.addrBound, c_init.data.mem a = c_A₀.data.mem a)
    (hTcEx0 : c_ex0.touched ⊆ c_init.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hMEx0 : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c_ex0.data.mem addr = c_init.data.mem addr)
    (hPEx0 : ∀ rg, IsRelocPreservedReg P.mode rg → c_ex0.data.regs rg = c_init.data.regs rg) :
    P.AdvLinkRel ⟨c_R.data, c_R.touched⟩ c_A₀
      (RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched) := by
  have := hLay.addr_le_bank
  exact ⟨by simp [hpcA₀], hRel1.zero_ok, hRel1.one_ok, (hPEx0 regW (by tl1a_reloc_sys)).trans hW₀,
    hRel1.bank_ok, hRel1.banksz_ok, (hPEx0 regStage (by tl1a_reloc_sys)).trans hStg₀,
    presAbort P hLay hAb₀ hTcEx0 hMEx0 hPEx0, hRel1.caps_fit,
    fun j => (hPEx0 (embA1 j) (isRelocPreservedReg_embA1 P.mode j)).trans (hRegsA₀ j),
    fun a ha => (hMEx0 a (Or.inl (by omega))).trans (hMemA₀ a ha), hRel1.regs_eq, hRel1.mem_eq⟩

private theorem advLinkRel_of_advStep {r_R r_A : ℕ} (P : Link1Params r_R r_A) {Out : Type} [BitCodec Out]
    {dOut : Out} (hLay : P.LayoutOK dOut)
    {snap_R : RAMSnapshot r_R} {c_A c_A' : RAMCfg r_A} {c_L c_L' : RAMCfg (linkRegs r_R (r_A + 1))}
    (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (hpcL' : c_L'.pc = P.advBasePC + c_A'.pc)
    (hRegsA' : ∀ j : Fin r_A, c_L'.data.regs (embA1 j) = c_A'.data.regs j)
    (hRgOth : ∀ rg, (∀ j : Fin r_A, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA' : ∀ a < P.addrBound, c_L'.data.mem a = c_A'.data.mem a)
    (hMemGe : ∀ a, P.addrBound ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hTcL' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 P.addrBound) :
    P.AdvLinkRel snap_R c_A' c_L' := by
  have := hLay.addr_le_bank; have := hLay.bank_le_stage; have := hLay.stage_le_dflt; have := hLay.dflt_le_abort
  exact ⟨hpcL',
    (hRgOth regZero fun u => sysReg_ne_embA1 0 (by decide) u).trans hRelA.zero_ok,
    (hRgOth regOne fun u => sysReg_ne_embA1 1 (by decide) u).trans hRelA.one_ok,
    (hRgOth regW fun u => sysReg_ne_embA1 2 (by decide) u).trans hRelA.w_ok,
    (hRgOth regBank fun u => sysReg_ne_embA1 3 (by decide) u).trans hRelA.bank_ok,
    (hRgOth regBankSz fun u => sysReg_ne_embA1 4 (by decide) u).trans hRelA.banksz_ok,
    (hRgOth regStage fun u => sysReg_ne_embA1 5 (by decide) u).trans hRelA.stage_ok,
    ⟨(hRgOth regAbortPtr fun u => (embA1_ne_regAbortPtr u).symm).trans hRelA.abort_ready.abortPtr_ok,
     (hRgOth regAbortLen fun u => sysReg_ne_embA1 21 (by decide) u).trans hRelA.abort_ready.abortLen_ok,
     (hMemGe P.abortOutBase (by omega)).trans hRelA.abort_ready.abortMem_ok,
     fun a ha => by
       rcases Finset.mem_union.1 (hTcL' ha) with ha1 | ha2
       · exact hRelA.abort_ready.touched_lt a ha1
       · rw [Finset.mem_Ico] at ha2; dsimp [Link1Params.totalAddrBound]; omega⟩,
    fun j => by rw [hRgOth (capReg j) (capReg_ne_embA1 j)]; exact hRelA.caps_fit j,
    hRegsA', hMemA',
    fun i => (hRgOth (fR i) fun u => fR_ne_embA1 i u).trans (hRelA.regs_R i),
    fun u hu => (hMemGe (P.bankBase + u) (by omega)).trans (hRelA.mem_R u hu)⟩

private theorem qPre_exec_of_advRel {r_R r_A : ℕ} (P : Link1Params r_R r_A) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ}
    (hLay : P.LayoutOK dOut) (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    {snap_R : RAMSnapshot r_R} (hFitsS : RAMDataFits P.w snap_R.data)
    {c_A : RAMCfg r_A} {c_L c_st : RAMCfg (linkRegs r_R (r_A + 1))}
    (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (qBits : List Bool) (hpcSt : c_st.pc = P.qHandlerPC)
    (hMemSt : c_st.data.mem = c_L.data.mem) (hTcSt : c_st.touched = c_L.touched)
    (hRgSt : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) → c_st.data.regs rg = c_L.data.regs rg)
    (hUnp : unpackWords P.w c_st.data.mem (c_st.data.regs regAPtr) (c_st.data.regs regALen) = qBits)
    (hQLen : c_st.data.regs regALen ≤ P.n)
    (hFitAPtr : Fits P.w (c_st.data.regs regAPtr + wordsFor P.w (c_st.data.regs regALen)))
    (hQRange : ∀ x ∈ Finset.Ico (c_st.data.regs regAPtr)
        (c_st.data.regs regAPtr + wordsFor P.w (c_st.data.regs regALen)), x < P.addrBound)
    (hTime : c_st.time + (42 * P.n + 8) ≤ maxTime) :
    ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (c_R₀ : RAMCfg r_R),
      ramLoad P.w snap_R qBits = some c_R₀ ∧ RAMDataFits P.w c_R₀.data ∧
      ramExec (spec := W) P.w P.prog maxTime c_st = ramExec (spec := W) P.w P.prog maxTime c' ∧
      c'.pc = P.handleBasePC ∧ c_R₀.pc = 0 ∧ c_R₀.time = 0 ∧ c_R₀.queries = 0 ∧
      PhaseRel P.w P.bankBase P.bankSize c_R₀ c' ∧ P.AbortReady c' ∧
      c'.queries = c_st.queries ∧ activeCapSum P.mode c' = activeCapSum P.mode c_st ∧
      (∀ j : Fin 4, c'.data.regs (capReg j) = c_st.data.regs (capReg j)) ∧
      c'.time ≤ c_st.time + (42 * P.n + 8) ∧ c'.data.regs regW = P.w ∧
      c'.data.regs regStage = P.stageBase ∧ c'.data.regs regALen = qBits.length ∧
      c'.data.regs regAOut = c_st.data.regs regAOut ∧ c'.data.regs regRetIdx = c_st.data.regs regRetIdx ∧
      unpackWords P.w c'.data.mem P.stageBase (c'.data.regs regALen) = qBits ∧
      (∀ j : Fin r_A, c'.data.regs (embA1 j) = c_st.data.regs (embA1 j)) ∧
      (∀ a < P.addrBound, c'.data.mem a = c_st.data.mem a) :=
  P.qPre_exec (W := W) (maxTime := maxTime) hLay hFb snap_R hFitsS c_st qBits hpcSt
    ((hRgSt regZero (by tl1a_nmem)).trans hRelA.zero_ok)
    ((hRgSt regOne (by tl1a_nmem)).trans hRelA.one_ok)
    ((hRgSt regW (by tl1a_nmem)).trans hRelA.w_ok)
    ((hRgSt regBank (by tl1a_nmem)).trans hRelA.bank_ok)
    ((hRgSt regBankSz (by tl1a_nmem)).trans hRelA.banksz_ok)
    ((hRgSt regStage (by tl1a_nmem)).trans hRelA.stage_ok)
    (fun j => by rw [hRgSt (capReg j) (by tl1a_nmem)]; exact hRelA.caps_fit j)
    ⟨(hRgSt regAbortPtr (by tl1a_nmem)).trans hRelA.abort_ready.abortPtr_ok,
     (hRgSt regAbortLen (by tl1a_nmem)).trans hRelA.abort_ready.abortLen_ok,
     hMemSt ▸ hRelA.abort_ready.abortMem_ok, hTcSt ▸ hRelA.abort_ready.touched_lt⟩
    (fun i => (hRgSt (fR i) (by tl1a_nmem)).trans (hRelA.regs_R i))
    (fun u hu => hMemSt ▸ hRelA.mem_R u hu) hUnp hQLen hFitAPtr hQRange hTime

private theorem hHandler_exec_of_advRel {r_R r_A : ℕ} (P : Link1Params r_R r_A) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ}
    (hLay : P.LayoutOK dOut) (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    {snap_R : RAMSnapshot r_R} (hFitsS : RAMDataFits P.w snap_R.data)
    {c_A : RAMCfg r_A} {ptr len : Fin r_A} {outBits : List Bool} {b : Bool} {remB : List Bool}
    (hDecB : BitCodec.decode (α := Bool) outBits = some (b, remB))
    (hOutDef : outBits = unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hHRange : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
        (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < P.addrBound)
    {c_L c_h : RAMCfg (linkRegs r_R (r_A + 1))} (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (hpcH : c_h.pc = P.hHandlerPC) (hMemH : c_h.data.mem = c_L.data.mem) (hTcH : c_h.touched = c_L.touched)
    (hAPtrH : c_h.data.regs regAPtr = c_A.data.regs ptr) (hALenH : c_h.data.regs regALen = c_A.data.regs len)
    (hUnpL : unpackWords P.w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hRgH : ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c_h.data.regs rg = c_L.data.regs rg)
    (hTime : c_h.time + 5 ≤ maxTime) :
    ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (c_R₀ : RAMCfg r_R),
      ramLoad P.w snap_R (BitCodec.encode b) = some c_R₀ ∧ RAMDataFits P.w c_R₀.data ∧
      ramExec (spec := W) P.w P.prog maxTime c_h = ramExec (spec := W) P.w P.prog maxTime c' ∧
      c'.pc = P.finBasePC ∧ c_R₀.pc = 0 ∧ c_R₀.time = 0 ∧ c_R₀.queries = 0 ∧
      PhaseRel P.w P.bankBase P.bankSize c_R₀ c' ∧ P.AbortReady c' ∧
      c'.queries = c_h.queries ∧ activeCapSum P.mode c' = activeCapSum P.mode c_h ∧
      (∀ j : Fin 4, c'.data.regs (capReg j) = c_h.data.regs (capReg j)) ∧
      c'.time ≤ c_h.time + 5 :=
  let hOutCons : outBits = b :: remB := by
    rcases outBits with _ | ⟨b0, tl⟩
    · simp [BitCodec.decode] at hDecB
    · simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at hDecB; rcases hDecB with ⟨rfl, rfl⟩; rfl
  let hPtrLt : c_A.data.regs ptr < P.addrBound := by
    have hw := hLay.w_ge
    have hL := unpackWords_length (w := P.w) (by omega) c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [← hOutDef, hOutCons] at hL; simp at hL
    have hWFPos : 0 < wordsFor P.w (c_A.data.regs len) := by
      simp only [wordsFor, show P.w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
    exact hHRange _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  P.hHandler_exec (W := W) (maxTime := maxTime) hLay hFb snap_R hFitsS c_h b remB hpcH
    ((hRgH regZero (by tl1a_nmem)).trans hRelA.zero_ok)
    ((hRgH regOne (by tl1a_nmem)).trans hRelA.one_ok)
    ((hRgH regBank (by tl1a_nmem)).trans hRelA.bank_ok)
    ((hRgH regBankSz (by tl1a_nmem)).trans hRelA.banksz_ok)
    (fun j => by rw [hRgH (capReg j) (by tl1a_nmem)]; exact hRelA.caps_fit j)
    ⟨(hRgH regAbortPtr (by tl1a_nmem)).trans hRelA.abort_ready.abortPtr_ok,
     (hRgH regAbortLen (by tl1a_nmem)).trans hRelA.abort_ready.abortLen_ok,
     hMemH ▸ hRelA.abort_ready.abortMem_ok, hTcH ▸ hRelA.abort_ready.touched_lt⟩
    (fun i => (hRgH (fR i) (by tl1a_nmem)).trans (hRelA.regs_R i))
    (fun u hu => hMemH ▸ hRelA.mem_R u hu)
    (hAPtrH ▸ hPtrLt) (by rw [hMemH, hAPtrH, hALenH, hUnpL, hOutCons]) hTime

/-- Per-query `qPostSeg` + `binTreeAux` execution (`handleExitPC -> advBasePC + c_A.pc + 1`) in
`≤ 21 * (P.n + maxAns) + 2 * P.w + 74` steps, producing a `ShortAnsAt G ansA` answer `ans_eff`
equal to `decR gq out_R` whenever `out_R.length ≤ ansA gq`. -/
theorem qPost_exec_at {r_R r_A : ℕ} (P : Link1Params r_R r_A)
    {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime maxAns : ℕ}
    {ansA : G.Domain → ℕ}
    (hLay : P.LayoutOK dOut)
    (hMaxAnsFit : P.n + maxAns < 2 ^ P.w)
    (hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps ansA P.fallbackCode)
    (snap_R' : RAMSnapshot r_R)
    (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A) (k : ℕ)
    (hk : k < (advQuerySitesAux 0 P.p_A).length)
    (hSite : (advQuerySitesAux 0 P.p_A)[k] = (c_A.pc, ptr, len, outR, outLen))
    (gq : G.Domain) (out_R : List Bool) (decR : (t : G.Domain) → List Bool → G.Range t)
    (hEncPair : BitCodec.encode gq ++ out_R =
      BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q'))
    (c : RAMCfg (linkRegs r_R (r_A + 1)))
    (hpc : c.pc = P.handleExitPC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hBank : c.data.regs regBank = P.bankBase) (hBSz : c.data.regs regBankSz = P.bankSize)
    (hStg : c.data.regs regStage = P.stageBase)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hAb : P.AbortReady c)
    (hRegsR : ∀ i : Fin r_R, c.data.regs (fR i) = snap_R'.data.regs i)
    (hMemR : ∀ u < P.bankSize, c.data.mem (P.bankBase + u) = snap_R'.data.mem u)
    (hRegsA : ∀ j : Fin r_A, c.data.regs (embA1 j) = c_A.data.regs j)
    (hMemA : ∀ a < P.addrBound, c.data.mem a = c_A.data.mem a)
    (hALen : c.data.regs regALen = (BitCodec.encode gq).length)
    (hQLenLe : (BitCodec.encode gq).length ≤ P.n)
    (hStageUnp : unpackWords P.w c.data.mem P.stageBase (c.data.regs regALen) = BitCodec.encode gq)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R)
    (hOB1 : P.bankBase ≤ c.data.regs regOutPtr)
    (hOB2 : c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.bankBase + P.bankSize)
    (hAOut : c.data.regs regAOut = c_A.data.regs outR)
    (hRet : c.data.regs regRetIdx = k)
    (hPostA : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      Fits P.w bits.length ∧
      Fits P.w (c_A.data.regs outR + ws.length) ∧
      ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.addrBound)
    (hTime : c.time + (21 * (P.n + maxAns) + 2 * P.w + 74) ≤ maxTime) :
    ∃ (ans_eff : G.Range gq) (c_L' : RAMCfg (linkRegs r_R (r_A + 1))),
      ShortAnsAt G ansA gq ans_eff ∧
      (out_R.length ≤ ansA gq → ans_eff = decR gq out_R) ∧
      ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c_L' ∧
      (let bits := BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q')
       let ws := packBits P.w bits
       let c_A' : RAMCfg r_A :=
         { pc := c_A.pc + 1
           data := ⟨Function.update c_A.data.regs outLen bits.length,
             writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
           time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + ws.length
           queries := c_A.queries + 1
           touched := c_A.touched ∪
             Finset.Ico (c_A.data.regs ptr)
               (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪
             Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
       P.AdvLinkRel snap_R' c_A' c_L') ∧
      c_L'.queries = c.queries ∧
      activeCapSum P.mode c_L' = activeCapSum P.mode c ∧
      (∀ j : Fin 4, c_L'.data.regs (capReg j) = c.data.regs (capReg j)) ∧
      c_L'.time ≤ c.time + (21 * (P.n + maxAns) + 2 * P.w + 74) := by
  have hw := hLay.w_ge
  have hNFit := hLay.n_fit
  have hAnsFit := hLay.nAns_fit
  have hpAFit := hLay.p_A_fit
  have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage
  have hSD := hLay.stage_le_dflt
  have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow
  have hFb := hFbSpec.len_eq P.fallbackPC
  have hFbSteps := hFbSpec.steps_le
  have hDWPos := hFbSpec.dfltWords_pos
  have hAnsGe := hFbSpec.ans_ge_min gq
  have hAnsLe := hFbSpec.ans_le_max gq
  dsimp [Link1Params.totalAddrBound] at hTot
  have hMinEq : min P.nAns_A (2 ^ P.w - 1) = P.nAns_A := Nat.min_eq_left (by omega)
  have hOutLenEq : out_R.length = c.data.regs regOutLen := by
    rw [← hOutUnp, unpackWords_length (by omega)]
  obtain ⟨_, _, _, _, _, hQPost, _, _, _, hAdvP⟩ := P.prog_segments hFb
  dsimp only [Link1Params.qPostSeg] at hQPost
  obtain ⟨hQP012, hQPJmp⟩ := ProgAt.split_append hQPost
  obtain ⟨hQP01, hQPPack0⟩ := ProgAt.split_append hQP012
  obtain ⟨hQPHdr, hQPFb0⟩ := ProgAt.split_append hQP01
  simp only [List.length_append, List.length_cons, List.length_nil, hFb,
    concatPackToACode_length] at hQPFb0 hQPPack0 hQPJmp
  have hQPFb : ProgAt P.prog P.fallbackPC (P.fallbackCode P.fallbackPC) := by
    have hEqPC : P.handleExitPC + 3 = P.fallbackPC := rfl
    rwa [hEqPC] at hQPFb0
  have hQPPack : ProgAt P.prog P.packBasePC (concatPackToACode P.packBasePC) := by
    convert hQPPack0 using 2
    dsimp [Link1Params.packBasePC, Link1Params.fallbackPC]; omega
  have hpJmpDisp : P.prog[P.packDonePC]? = some (.jump (advDispBasePC P.advBasePC P.p_A)) := by
    have h0 := hQPJmp 0 (by simp)
    have hEqPC : P.handleExitPC + (3 + P.fallbackLen + 45) + 0 = P.packDonePC := by
      dsimp [Link1Params.packDonePC, Link1Params.packBasePC, Link1Params.fallbackPC]; omega
    rwa [hEqPC] at h0
  have hp0 : P.prog[c.pc]? = some (.const regTmp1 P.nAns_A) := by
    rw [hpc, ← hMinEq]; simpa using hQPHdr 0 (by simp)
  have hp1 : P.prog[P.handleExitPC + 1]? = some (.branch (.lt regTmp1 regOutLen) P.fallbackPC) := by
    simpa using hQPHdr 1 (by simp)
  have hp2 : P.prog[P.handleExitPC + 2]? = some (.jump P.packBasePC) := by
    simpa using hQPHdr 2 (by simp)
  let c₁ := RAMCfg.mk (P.handleExitPC + 1) (c.data.set regTmp1 P.nAns_A)
    (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := W) c hp0 (by unfold Fits; omega) (by omega)
  have hMerged : ∃ (ans_eff : G.Range gq) (c_pk : RAMCfg (linkRegs r_R (r_A + 1))),
      ShortAnsAt G ansA gq ans_eff ∧
      (out_R.length ≤ ansA gq → ans_eff = decR gq out_R) ∧
      ramExec (spec := W) P.w P.prog maxTime c₁ = ramExec (spec := W) P.w P.prog maxTime c_pk ∧
      c_pk.pc = P.packBasePC ∧
      c_pk.queries = c.queries ∧
      c_pk.time ≤ c.time + 66 ∧
      c_pk.data.regs regOutLen ≤ ansA gq ∧
      P.bankBase ≤ c_pk.data.regs regOutPtr ∧
      c_pk.data.regs regOutPtr + wordsFor P.w (c_pk.data.regs regOutLen) ≤
        P.dfltBase + P.dfltWords ∧
      BitCodec.encode gq ++
          unpackWords P.w c_pk.data.mem (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) =
        BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q') ∧
      unpackWords P.w c_pk.data.mem P.stageBase (c_pk.data.regs regALen) = BitCodec.encode gq ∧
      (∀ addr, (addr < P.dfltBase ∨ P.dfltBase + P.dfltWords ≤ addr) →
        c_pk.data.mem addr = c.data.mem addr) ∧
      (∀ x ∈ c_pk.touched, x < P.totalAddrBound) ∧
      (∀ rg : Fin (linkRegs r_R (r_A + 1)),
        rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
        c_pk.data.regs rg = c.data.regs rg) := by
    by_cases hOver : P.nAns_A < c.data.regs regOutLen
    · let c₂ := RAMCfg.mk P.fallbackPC c₁.data (c₁.time + 1) c₁.queries c₁.touched
      have hs1 : ramExec (spec := W) P.w P.prog maxTime c₁ =
          ramExec (spec := W) P.w P.prog maxTime c₂ :=
        exec_branch_lt_true c₁ hp1
          (by
            change Function.update c.data.regs regTmp1 P.nAns_A regTmp1 <
              Function.update c.data.regs regTmp1 P.nAns_A regOutLen
            rw [Function.update_self,
              Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1)]
            exact hOver)
          (by dsimp [c₁]; omega)
      have hZ2 : c₂.data.regs regZero = 0 := by
        simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hZ]
      have hO2 : c₂.data.regs regOne = 1 := by
        simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hO]
      have hW2 : c₂.data.regs regW = P.w := by
        simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regTmp1), hW]
      have hStg2 : c₂.data.regs regStage = P.stageBase := by
        simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regTmp1), hStg]
      have hALen2 : c₂.data.regs regALen = c.data.regs regALen := by
        simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1)]
      have hOP2 : c₂.data.regs regOutPtr = c.data.regs regOutPtr := by
        simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regTmp1)]
      have hOL2 : c₂.data.regs regOutLen = c.data.regs regOutLen := by
        simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1)]
      obtain ⟨c_pk, ans_eff, hsFb, hpcFb, hShortD, hEqD, hOLenD, hEncD, hPtrCase, hMemD,
          hqD, hTcD, htD, hRgD⟩ :=
        hFbSpec.exec (W := W) (maxTime := maxTime) P.fallbackPC hQPFb gq out_R decR hEncPair c₂ rfl
          hZ2 hO2 hW2 hStg2 (by rw [hOL2]; exact hOver)
          (by rw [hALen2]; exact hStageUnp) (by rw [hOP2, hOL2]; exact hOutUnp) (by omega)
          (by dsimp [c₂, c₁]; omega)
      have hALenPk : c_pk.data.regs regALen = c.data.regs regALen :=
        (hRgD regALen (by simp [sysReg, Fin.ext_iff])).trans hALen2
      have hStgUnpPk : unpackWords P.w c_pk.data.mem P.stageBase (c_pk.data.regs regALen) =
          BitCodec.encode gq := by
        rw [hALenPk, ← hStageUnp]
        refine unpackWords_congr P.w P.stageBase (c.data.regs regALen) fun j hj => ?_
        apply hMemD
        have : wordsFor P.w (c.data.regs regALen) ≤ max 1 (wordsFor P.w P.n) := by
          rw [hALen]; exact le_trans (wordsFor_mono P.w hQLenLe) (Nat.le_max_right _ _)
        left; omega
      have hOPBounds : P.bankBase ≤ c_pk.data.regs regOutPtr ∧
          c_pk.data.regs regOutPtr + wordsFor P.w (c_pk.data.regs regOutLen) ≤ P.dfltBase + P.dfltWords := by
        rcases hPtrCase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hOP2, hOL2]; exact ⟨hOB1, by omega⟩
        · exact ⟨by omega, h2⟩
      refine ⟨ans_eff, c_pk, hShortD, hEqD, hs1.trans hsFb, by dsimp [Link1Params.packBasePC]; exact hpcFb,
        hqD, by dsimp [c₂, c₁] at htD; omega, hOLenD, hOPBounds.1, hOPBounds.2, hEncD, hStgUnpPk, hMemD,
        fun x hx => ?_, fun rg hrg => ?_⟩
      · have hx' := hTcD hx; dsimp [c₂, c₁] at hx'
        simp only [Finset.mem_union, Finset.mem_Ico] at hx'
        dsimp [Link1Params.totalAddrBound]
        rcases hx' with (hx0 | hxS) | hxD
        · exact hAb.touched_lt x hx0
        · have : 1 ≤ max 1 (wordsFor P.w P.n) := Nat.le_max_left _ _; omega
        · omega
      · rw [hRgD rg hrg]; simp only [List.mem_cons, not_or] at hrg
        simp [c₂, c₁, RAMData.set, Function.update_of_ne hrg.2.2.1]
    · let c₂ := RAMCfg.mk (P.handleExitPC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
      let c_pk := RAMCfg.mk P.packBasePC c₂.data (c₂.time + 1) c₂.queries c₂.touched
      have hs1 : ramExec (spec := W) P.w P.prog maxTime c₁ =
          ramExec (spec := W) P.w P.prog maxTime c₂ :=
        exec_branch_lt_false c₁ hp1
          (by
            change ¬ Function.update c.data.regs regTmp1 P.nAns_A regTmp1 <
              Function.update c.data.regs regTmp1 P.nAns_A regOutLen
            rw [Function.update_self,
              Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1)]
            omega)
          (by dsimp [c₁]; omega)
      have hs2 : ramExec (spec := W) P.w P.prog maxTime c₂ =
          ramExec (spec := W) P.w P.prog maxTime c_pk :=
        exec_jump c₂ hp2 (by dsimp [c₂, c₁]; omega)
      have hShortAns : ShortAnsAt G ansA gq (decR gq out_R) := by
        change (BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q')).length ≤
          (BitCodec.encode gq).length + ansA gq
        rw [← hEncPair, List.length_append]; omega
      have hOPPk : c_pk.data.regs regOutPtr = c.data.regs regOutPtr := by
        simp [c_pk, c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regTmp1)]
      have hOLPk : c_pk.data.regs regOutLen = c.data.regs regOutLen := by
        simp [c_pk, c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1)]
      have hALPk : c_pk.data.regs regALen = c.data.regs regALen := by
        simp [c_pk, c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1)]
      refine ⟨decR gq out_R, c_pk, hShortAns, fun _ => rfl, hs1.trans hs2,
        rfl, rfl, by dsimp [c_pk, c₂, c₁]; omega,
        by rw [hOLPk]; omega, by rw [hOPPk]; exact hOB1,
        by rw [hOPPk, hOLPk]; omega,
        by rw [hOPPk, hOLPk]; dsimp [c_pk, c₂, c₁, RAMData.set]; rw [hOutUnp]; exact hEncPair,
        by rw [hALPk]; exact hStageUnp, fun _ _ => rfl, hAb.touched_lt,
        fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; exact Function.update_of_ne hrg.2.2.1 _ _⟩
  obtain ⟨ans_eff, c_pk, hShortEff, hAnsEq, hsMerge, hpcPk, hqPk, htPk, hOLPkLe, hOP1Pk, hOP2Pk,
    hEncPk, hStgUnpPk, hMemPk, hTcPk, hRgPk⟩ := hMerged
  let bits := BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q')
  let ws := packBits P.w bits
  obtain ⟨hFitBits, hFitOutA, hOutRangeA⟩ := hPostA ans_eff hShortEff
  have hZPk : c_pk.data.regs regZero = 0 := (hRgPk regZero (by simp [sysReg, Fin.ext_iff])).trans hZ
  have hOPk : c_pk.data.regs regOne = 1 := (hRgPk regOne (by simp [sysReg, Fin.ext_iff])).trans hO
  have hWPk : c_pk.data.regs regW = P.w := (hRgPk regW (by simp [sysReg, Fin.ext_iff])).trans hW
  have hStgPk : c_pk.data.regs regStage = P.stageBase := (hRgPk regStage (by simp [sysReg, Fin.ext_iff])).trans hStg
  have hALenPk : c_pk.data.regs regALen = (BitCodec.encode gq).length := (hRgPk regALen (by simp [sysReg, Fin.ext_iff])).trans hALen
  have hAOutPk : c_pk.data.regs regAOut = c_A.data.regs outR := (hRgPk regAOut (by simp [sysReg, Fin.ext_iff])).trans hAOut
  have hRetPk : c_pk.data.regs regRetIdx = k := (hRgPk regRetIdx (by simp [sysReg, Fin.ext_iff])).trans hRet
  have hTotLenEq : c_pk.data.regs regALen + c_pk.data.regs regOutLen = bits.length := by
    have hL := congrArg List.length hEncPk
    rw [List.length_append, unpackWords_length (by omega), ← hALenPk] at hL; exact hL
  have hWsLen : ws.length = wordsFor P.w (c_pk.data.regs regALen + c_pk.data.regs regOutLen) := by
    dsimp [ws]; rw [packBits_length (by omega), hTotLenEq]
  have hOutDisj : c_A.data.regs outR + ws.length ≤ P.addrBound ∨ ws.length = 0 := by
    rcases Nat.eq_zero_or_pos ws.length with hw0 | hwpos
    · exact Or.inr hw0
    · left
      have hLast := hOutRangeA (c_A.data.regs outR + ws.length - 1)
        (Finset.mem_Ico.2 ⟨by omega, by dsimp only [ws, bits] at hwpos ⊢; omega⟩)
      omega
  have hWFQLeTot : wordsFor P.w (c_pk.data.regs regALen) ≤ ws.length := by
    rw [hWsLen]; exact wordsFor_mono P.w (Nat.le_add_right _ _)
  have hWFQMax : wordsFor P.w (c_pk.data.regs regALen) ≤ max 1 (wordsFor P.w P.n) := by
    rw [hALenPk]; exact le_trans (wordsFor_mono P.w hQLenLe) (Nat.le_max_right _ _)
  have hDisjQ : c_pk.data.regs regStage + wordsFor P.w (c_pk.data.regs regALen) ≤ c_pk.data.regs regAOut ∨
      c_pk.data.regs regAOut + wordsFor P.w (c_pk.data.regs regALen) ≤ c_pk.data.regs regStage := by
    rw [hStgPk, hAOutPk]
    rcases hOutDisj with h | h
    · right; omega
    · have h0 : wordsFor P.w (c_pk.data.regs regALen) = 0 := by omega
      rw [h0]; by_cases hle : P.stageBase ≤ c_A.data.regs outR <;> [left; right] <;> omega
  have hDisjO : c_pk.data.regs regOutPtr + wordsFor P.w (c_pk.data.regs regOutLen) ≤ c_pk.data.regs regAOut ∨
      c_pk.data.regs regAOut + wordsFor P.w (c_pk.data.regs regALen + c_pk.data.regs regOutLen) ≤ c_pk.data.regs regOutPtr := by
    rw [hAOutPk, ← hWsLen]
    rcases hOutDisj with h | h
    · right; omega
    · have hM := wordsFor_mono P.w (Nat.le_add_left (c_pk.data.regs regOutLen) (c_pk.data.regs regALen))
      rw [← hWsLen, h] at hM
      have h0 : wordsFor P.w (c_pk.data.regs regOutLen) = 0 := Nat.eq_zero_of_le_zero hM
      rw [h, h0]; by_cases hle : c_pk.data.regs regOutPtr ≤ c_A.data.regs outR <;> [left; right] <;> omega
  obtain ⟨c_pd, hsPack, hpcPd, hSrcBPd, hMemPd, hqPd, hTcPd, htPd, hRgPd⟩ :=
    concatPackToACode_exec (spec := W) (w := P.w) (maxTime := maxTime) (basePC := P.packBasePC)
      (by omega) hQPPack c_pk hpcPk hZPk hOPk hWPk hDisjQ hDisjO
      (by rw [hALenPk]; unfold Fits; omega) (by rw [hStgPk]; unfold Fits; omega)
      (by unfold Fits; omega) (by unfold Fits; omega)
      (by rw [hTotLenEq]; exact hFitBits) (by rw [hAOutPk, ← hWsLen]; exact hFitOutA)
      (by rw [hALenPk]; omega)
  have hConcatEq : unpackWords P.w c_pk.data.mem (c_pk.data.regs regStage) (c_pk.data.regs regALen) ++
      unpackWords P.w c_pk.data.mem (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) = bits := by
    rw [hStgPk, hStgUnpPk, hEncPk]
  let c_disp := RAMCfg.mk (advDispBasePC P.advBasePC P.p_A) c_pd.data (c_pd.time + 1) c_pd.queries c_pd.touched
  have hsJmpDisp : ramExec (spec := W) P.w P.prog maxTime c_pd = ramExec (spec := W) P.w P.prog maxTime c_disp := by
    have hpcPd' : c_pd.pc = P.packDonePC := by dsimp [Link1Params.packDonePC]; exact hpcPd
    exact exec_jump c_pd (by rw [hpcPd']; exact hpJmpDisp) (by rw [hALenPk] at htPd; omega)
  dsimp only [Link1Params.advSeg, compileAdvUnit] at hAdvP
  obtain ⟨_, hAdvTree0⟩ := ProgAt.split_append hAdvP
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length] at hAdvTree0
  let leaves := advDispLeaves (embA1 (r_R := r_R)) P.advBasePC (advQuerySitesAux 0 P.p_A)
  let fuelT := advDispFuel (advQuerySitesAux 0 P.p_A).length
  have hAdvTree : ProgAt P.prog (advDispBasePC P.advBasePC P.p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB fuelT 0 (advDispBasePC P.advBasePC P.p_A) leaves) := by
    have hDispEq : P.advBasePC + (((P.p_A.length + 1) + 5 * (advQuerySitesAux 0 P.p_A).length) +
        3 * (advHaltSitesAux 0 P.p_A).length) = advDispBasePC P.advBasePC P.p_A := by
      dsimp [advDispBasePC]; omega
    rwa [hDispEq] at hAdvTree0
  have hQSitesLe := advQuerySitesAux_length_le 0 P.p_A
  have hLeavesLen : leaves.length = (advQuerySitesAux 0 P.p_A).length := by simp [leaves, advDispLeaves]
  have hkL : k < leaves.length := by rw [hLeavesLen]; exact hk
  have hFuelLeW : fuelT ≤ P.w := advDispFuel_le_of_lt_pow (by omega) (lt_of_le_of_lt hQSitesLe hpAFit)
  have hRetDisp : c_disp.data.regs regRetIdx = 0 + k := by
    dsimp [c_disp]; rw [Nat.zero_add, hRgPd regRetIdx (by simp [sysReg, Fin.ext_iff]), hRetPk]
  obtain ⟨c_L', hsTree, hpcL', hMemL', hqL', hTcL', htL', hLeafReg, hRgTree⟩ :=
    binTreeAux_exec (spec := W) (w := P.w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide))
      fuelT 0 (advDispBasePC P.advBasePC P.p_A) leaves k hkL
      (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
      (by rw [Nat.zero_add, hLeavesLen]; unfold Fits; omega)
      hAdvTree c_disp rfl hRetDisp (by dsimp [c_disp]; rw [hALenPk] at htPd; omega)
  have hLeafEq : leaves[k] = (embA1 outLen, P.advBasePC + c_A.pc + 1) := by
    simp only [leaves, advDispLeaves, List.getElem_map]; rw [hSite]
  have hSrcBDisp : c_disp.data.regs regSrcB = bits.length := by
    dsimp [c_disp]; rw [hSrcBPd, hConcatEq]
  have hPresFull : ∀ rg : Fin (linkRegs r_R (r_A + 1)),
      rg ≠ embA1 outLen →
      rg ∉ ([regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_L'.data.regs rg = c.data.regs rg := by
    intro rg hneOut hnot
    have hneT1 : rg ≠ regTmp1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot; exact hnot.2.2.2.2.1
    have hneLf : rg ≠ (leaves[k]).1 := by rw [hLeafEq]; exact hneOut
    rw [hRgTree rg hneT1 hneLf]; dsimp [c_disp]
    rw [hRgPd rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2⟩)]
    exact hRgPk rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hnot.1, hnot.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2, hnot.2.2.2.1⟩)
  have hCapEq : ∀ j : Fin 4, c_L'.data.regs (capReg j) = c.data.regs (capReg j) := by
    intro j; refine hPresFull (capReg j) (capReg_ne_embA1 j outLen) ?_
    rcases j with ⟨_ | _ | _ | _ | _, _⟩ <;> simp [capReg, sysReg, Fin.ext_iff]
  have hMemFinal : c_L'.data.mem = writeWords c_pk.data.mem (c_A.data.regs outR) ws := by
    rw [hMemL']; dsimp [c_disp]; rw [hMemPd, hAOutPk, hConcatEq]
  have hAbMem' : c_L'.data.mem P.abortOutBase = P.abortWordVal := by
    rw [hMemFinal]
    by_cases hNil : ws = []
    · rw [hNil, writeWords_nil, hMemPk P.abortOutBase (Or.inr (by omega))]; exact hAb.abortMem_ok
    · have hPos : 0 < ws.length := List.length_pos_of_ne_nil hNil
      have hLe : c_A.data.regs outR + ws.length ≤ P.addrBound := by rcases hOutDisj with h | h; exact h; omega
      rw [writeWords_out _ (c_A.data.regs outR) ws P.abortOutBase (Or.inr (by omega)),
        hMemPk P.abortOutBase (Or.inr (by omega))]
      exact hAb.abortMem_ok
  have hTcFinal : ∀ x ∈ c_L'.touched, x < P.totalAddrBound := by
    intro x hx; rw [hTcL'] at hx; dsimp [c_disp] at hx
    have hxPd := hTcPd hx; rw [hStgPk, hAOutPk, ← hWsLen] at hxPd
    simp only [Finset.mem_union, Finset.mem_Ico] at hxPd
    rcases hxPd with ((hxPk | hxS) | hxO) | hxA
    · exact hTcPk x hxPk
    · dsimp [Link1Params.totalAddrBound]; omega
    · dsimp [Link1Params.totalAddrBound]; omega
    · have := hOutRangeA x (Finset.mem_Ico.2 hxA); dsimp [Link1Params.totalAddrBound]; omega
  refine ⟨ans_eff, c_L', hShortEff, hAnsEq,
    hs0.trans (hsMerge.trans (hsPack.trans (hsJmpDisp.trans hsTree))),
    ?_, by rw [hqL']; dsimp [c_disp]; rw [hqPd, hqPk],
    activeCapSum_congr fun j _ => hCapEq j, hCapEq,
    by dsimp [c_disp] at htL'; rw [hALenPk] at htPd; omega⟩
  dsimp only
  refine ⟨by rw [hpcL', hLeafEq, Nat.add_assoc],
    (hPresFull regZero (sysReg_ne_embA1 0 (by decide) outLen) (by simp [sysReg, Fin.ext_iff])).trans hZ,
    (hPresFull regOne (sysReg_ne_embA1 1 (by decide) outLen) (by simp [sysReg, Fin.ext_iff])).trans hO,
    (hPresFull regW (sysReg_ne_embA1 2 (by decide) outLen) (by simp [sysReg, Fin.ext_iff])).trans hW,
    (hPresFull regBank (sysReg_ne_embA1 3 (by decide) outLen) (by simp [sysReg, Fin.ext_iff])).trans hBank,
    (hPresFull regBankSz (sysReg_ne_embA1 4 (by decide) outLen) (by simp [sysReg, Fin.ext_iff])).trans hBSz,
    (hPresFull regStage (sysReg_ne_embA1 5 (by decide) outLen) (by simp [sysReg, Fin.ext_iff])).trans hStg,
    ⟨(hPresFull regAbortPtr (embA1_ne_regAbortPtr outLen).symm
       (by simp [(sysReg_ne_regAbortPtr _ _).symm])).trans hAb.abortPtr_ok,
     (hPresFull regAbortLen (sysReg_ne_embA1 21 (by decide) outLen) (by simp [sysReg, Fin.ext_iff])).trans hAb.abortLen_ok,
     hAbMem', hTcFinal⟩,
    fun j => by rw [hCapEq j]; exact hCaps j,
    fun j => ?_, fun a ha => ?_,
    fun i => (hPresFull (fR i) (fR_ne_embA1 i outLen) (by simp [(sysReg_ne_fR _ _ i).symm])).trans (hRegsR i),
    fun u hu => ?_⟩
  · dsimp only
    by_cases hj : j = outLen
    · subst hj
      rw [show embA1 (r_R := r_R) j = (leaves[k]).1 by rw [hLeafEq], hLeafReg, hSrcBDisp]; simp [bits]
    · rw [hPresFull (embA1 j) (fun h => hj (embA1_injective h))
        (by simp [(sysReg_ne_embA1 _ _ j).symm]), hRegsA j, Function.update_of_ne hj]
  · dsimp only; rw [hMemFinal]; dsimp only [ws, bits]; unfold writeWords
    by_cases hIn : c_A.data.regs outR ≤ a ∧
        a < c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q'))).length
    · simp only [hIn, and_self, ↓reduceIte]
    · simp only [hIn, ↓reduceIte]; rw [hMemPk a (Or.inl (by omega)), hMemA a ha]
  · rw [hMemFinal]
    by_cases hNil : ws = []
    · rw [hNil, writeWords_nil, hMemPk (P.bankBase + u) (Or.inl (by omega)), hMemR u hu]
    · have hPos : 0 < ws.length := List.length_pos_of_ne_nil hNil
      have hLe : c_A.data.regs outR + ws.length ≤ P.addrBound := by rcases hOutDisj with h | h; exact h; omega
      rw [writeWords_out c_pk.data.mem _ ws (P.bankBase + u) (Or.inr (by omega)),
        hMemPk (P.bankBase + u) (Or.inl (by omega)), hMemR u hu]

private theorem qPost_exec_of_reloc_at {r_R r_A : ℕ} (P : Link1Params r_R r_A)
    {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime maxAns : ℕ} {ansA : G.Domain → ℕ}
    (hLay : P.LayoutOK dOut) (hMaxAnsFit : P.n + maxAns < 2 ^ P.w)
    (hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps ansA P.fallbackCode)
    {snap_R : RAMSnapshot r_R} {c_R_hEnd : RAMCfg r_R}
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {kSite : ℕ}
    (hkSite : kSite < (advQuerySitesAux 0 P.p_A).length)
    (hSiteEq : (advQuerySitesAux 0 P.p_A)[kSite] = (c_A.pc, ptr, len, outR, outLen))
    {gq : G.Domain} {out_R : List Bool} {decR : (t : G.Domain) → List Bool → G.Range t}
    (hEncPair : BitCodec.encode gq ++ out_R = BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q'))
    {c_L c_st c_h0 c_exH : RAMCfg (linkRegs r_R (r_A + 1))}
    (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (hMemSt : c_st.data.mem = c_L.data.mem)
    (hAOutSt : c_st.data.regs regAOut = c_A.data.regs outR)
    (hRetSt : c_st.data.regs regRetIdx = kSite)
    (hRgSt : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) → c_st.data.regs rg = c_L.data.regs rg)
    (hAbH0 : P.AbortReady c_h0) (hWH0 : c_h0.data.regs regW = P.w)
    (hStgH0 : c_h0.data.regs regStage = P.stageBase)
    (hALenH0 : c_h0.data.regs regALen = (BitCodec.encode gq).length)
    (hAOutH0 : c_h0.data.regs regAOut = c_st.data.regs regAOut)
    (hRetH0 : c_h0.data.regs regRetIdx = c_st.data.regs regRetIdx)
    (hUnpStgH0 : unpackWords P.w c_h0.data.mem P.stageBase (c_h0.data.regs regALen) = BitCodec.encode gq)
    (hRegsAH0 : ∀ j : Fin r_A, c_h0.data.regs (embA1 j) = c_st.data.regs (embA1 j))
    (hMemAH0 : ∀ a < P.addrBound, c_h0.data.mem a = c_st.data.mem a)
    (hGqLen : (BitCodec.encode gq).length ≤ P.n)
    (hpcExH : c_exH.pc = P.handleExitPC)
    (hRelH1 : PhaseRel P.w P.bankBase P.bankSize c_R_hEnd c_exH)
    (hOutEqH : unpackWords P.w c_exH.data.mem (c_exH.data.regs regOutPtr) (c_exH.data.regs regOutLen) = out_R)
    (hOB1H : P.bankBase ≤ c_exH.data.regs regOutPtr)
    (hOB2H : c_exH.data.regs regOutPtr + wordsFor P.w (c_exH.data.regs regOutLen) ≤ P.bankBase + P.bankSize)
    (hTcExH : c_exH.touched ⊆ c_h0.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hMExH : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c_exH.data.mem addr = c_h0.data.mem addr)
    (hPExH : ∀ rg, IsRelocPreservedReg P.mode rg → c_exH.data.regs rg = c_h0.data.regs rg)
    (hPostA : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧
      ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.addrBound)
    (hTime : c_exH.time + (21 * (P.n + maxAns) + 2 * P.w + 74) ≤ maxTime) :
    ∃ (ans_eff : G.Range gq) (c_L' : RAMCfg (linkRegs r_R (r_A + 1))),
      ShortAnsAt G ansA gq ans_eff ∧
      (out_R.length ≤ ansA gq → ans_eff = decR gq out_R) ∧
      ramExec (spec := W) P.w P.prog maxTime c_exH = ramExec (spec := W) P.w P.prog maxTime c_L' ∧
      (let bits := BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q')
       let ws := packBits P.w bits
       let c_A' : RAMCfg r_A :=
         { pc := c_A.pc + 1
           data := ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
           time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + ws.length
           queries := c_A.queries + 1
           touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪
             Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
       P.AdvLinkRel ⟨c_R_hEnd.data, c_R_hEnd.touched⟩ c_A' c_L') ∧
      c_L'.queries = c_exH.queries ∧ activeCapSum P.mode c_L' = activeCapSum P.mode c_exH ∧
      (∀ j : Fin 4, c_L'.data.regs (capReg j) = c_exH.data.regs (capReg j)) ∧
      c_L'.time ≤ c_exH.time + (21 * (P.n + maxAns) + 2 * P.w + 74) :=
  let hALenExH : c_exH.data.regs regALen = (BitCodec.encode gq).length :=
    (hPExH regALen (by tl1a_reloc_sys)).trans hALenH0
  let hStgUnpExH : unpackWords P.w c_exH.data.mem P.stageBase (c_exH.data.regs regALen) = BitCodec.encode gq := by
    have := hLay.bank_le_stage; rw [hALenExH, ← hALenH0, ← hUnpStgH0]
    exact unpackWords_congr P.w P.stageBase (c_h0.data.regs regALen) fun j hj => hMExH _ (Or.inr (by omega))
  qPost_exec_at P (W := W) (maxTime := maxTime) hLay hMaxAnsFit hFbSpec ⟨c_R_hEnd.data, c_R_hEnd.touched⟩
    c_A ptr len outR outLen kSite hkSite hSiteEq gq out_R decR hEncPair c_exH hpcExH
    hRelH1.zero_ok hRelH1.one_ok ((hPExH regW (by tl1a_reloc_sys)).trans hWH0)
    hRelH1.bank_ok hRelH1.banksz_ok ((hPExH regStage (by tl1a_reloc_sys)).trans hStgH0)
    hRelH1.caps_fit (presAbort P hLay hAbH0 hTcExH hMExH hPExH) hRelH1.regs_eq hRelH1.mem_eq
    (fun j => (hPExH (embA1 j) (isRelocPreservedReg_embA1 P.mode j)).trans
      ((hRegsAH0 j).trans ((hRgSt (embA1 j) (by tl1a_nmem)).trans (hRelA.regs_A j))))
    (fun a ha => (hMExH a (Or.inl (by have := hLay.addr_le_bank; omega))).trans ((hMemAH0 a ha).trans (hMemSt ▸ hRelA.mem_A a ha)))
    hALenExH hGqLen hStgUnpExH hOutEqH hOB1H hOB2H
    ((hPExH regAOut (by tl1a_reloc_sys)).trans (hAOutH0.trans hAOutSt))
    ((hPExH regRetIdx (by tl1a_reloc_sys)).trans (hRetH0.trans hRetSt)) hPostA hTime

/-- **Worst-case per-kind halting of `P.prog` under per-query answer budget `ansA` (`prog_halts_at`)**. -/
theorem prog_halts_at {r_A : ℕ} (R : OracleRAMTransducer) (P : Link1Params R.r r_A)
    {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool}
    {ansW_halt : W.Domain → ℕ}
    {ansA : G.Domain → ℕ} {maxAns : ℕ}
    {dOut : Out} {dOut_A : Bool}
    (ws : TransducerWireSpec G W T In Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool)
    (T_A Q_A Sp_A T_L Q_L : ℕ)
    {K : ℕ} (kindOf : G.Domain → Fin K) (counts stepMax : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin : ℕ)
    (Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hPR : P.p_init = R.initP ∧ P.p_handle = R.handleP ∧ P.p_fin = R.finishP)
    (hLay : P.LayoutOK dOut)
    (hMaxAnsFit : P.n + maxAns < 2 ^ P.w)
    (hLawOut : LawfulBitCodec Out)
    (hLawG : LawfulBitCodec G.Domain)
    (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hNotU : P.mode ≠ .uncapped)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps ansA P.fallbackCode)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hAdvH : RAMPhaseHaltsStepAt G P.w P.p_A T_A Q_A Sp_A ansA
      (fun s => ∀ a ∈ s, a < P.addrBound)
      (fun out _ => ∃ b rem, BitCodec.decode (α := Bool) out = some (b, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvCanon : RAMPhaseCanonQueriesAt G P.w P.n P.p_A T_A ansA
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvEq : eqOnAnsAt (spec := G) ansA (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) oa)
    (hKindBnd : ∀ k : Fin K,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
      stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq))
    (hInitH : ∀ x : In, (BitCodec.encode x).length ≤ P.n_in →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧ Inv_loop Q_A counts ⟨c.data, c.touched⟩)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (hQL : modeCapTotal P.mode P.caps ≤ Q_L ∨ qInit + (∑ k : Fin K, counts k * qKind k) + qFin ≤ Q_L)
    (hTL : (10 * P.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      Q_A * perQueryLinkStepsAt P maxAns + 2 * (∑ k : Fin K, counts k * stepMax k) +
      16 * (∑ k : Fin K, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L) :
    ∀ x : In, (BitCodec.encode x).length ≤ P.n_in →
      RAMPhaseHaltsStepAt W P.w P.prog T_L Q_L P.totalAddrBound ansW_halt
        (fun s => ∀ a ∈ s, a < P.totalAddrBound)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
        (RAMSnapshot.empty (linkRegs R.r (r_A + 1))) (BitCodec.encode x) := by
  rcases hPR with ⟨hpInitEq, hpHdlEq, hpFinEq⟩
  intro x hxLen
  have hw := hLay.w_ge; have hB2 := hLay.bank_ge_two; have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage; have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [Link1Params.totalAddrBound] at hTot
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by omega
  have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨_, hSegInit, hInitJmp, _, hSegHdl, _, _, hSegFin, _, hSegAdv⟩ := P.prog_segments hFb
  obtain ⟨c₀, c_init, c_R₀, c_A₀, hLoadL, hLoadR, hLoadA, hsBoot, hpcInit,
    hpcR₀, htR₀, hqR₀, hpcA₀, htA₀, hqA₀, _, hFitsR₀, hRel₀, hAb₀, hqL₀, htL₀,
    _, hCS₀, hW₀, hStg₀, hRegsA₀, hMemA₀⟩ :=
    P.boot_exec (W := W) (maxTime := T_L) hLay hFb hxLen (by omega)
  refine ramPhaseHaltsStepAt_of_ramExec hNE_W hLoadL fun o ho₀ => ?_
  rw [hsBoot] at ho₀
  obtain ⟨c_A₀', hLoadA', hHaltsA₀'⟩ := hAdvH
  rw [hLoadA] at hLoadA'; injection hLoadA' with hEqCA; subst hEqCA
  have hHaltsA₀ := tl2_ramRunHaltsAt_iff.1 hHaltsA₀'
  have hCanonA₀ := hAdvCanon c_A₀ hLoadA
  have hQB_A₀ : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
      (ramExec P.w P.p_A T_A c_A₀)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k) :=
    fun k => isQueryBoundP_ramExec_of_oa_at hLoadA hAdvEq (hKindBnd k)
  have finishAbort : ∀ c_ab : RAMCfg (linkRegs R.r (r_A + 1)),
      o ∈ supportAnsAt (spec := W) ansW_halt (ramExec (spec := W) P.w P.prog T_L c_ab) →
      c_ab.pc = P.abortPC → P.AbortReady c_ab → c_ab.time + 2 ≤ T_L → c_ab.queries ≤ Q_L →
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_L ∧ c_end.queries ≤ Q_L ∧
        (∀ a ∈ c_end.touched, a < P.totalAddrBound) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) := by
    intro c_ab hoAb hpcAb hAbReady htAb hqAb
    obtain ⟨c_end, hExAb, htEnd, hqEnd, hTcEnd, hDecEnd⟩ := P.abortPC_exec (W := W) hLawOut hLay hFb c_ab hpcAb hAbReady htAb
    rw [hExAb] at hoAb; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoAb
    exact ⟨BitCodec.encode dOut, c_end, hoAb, htEnd, hqEnd ▸ hqAb, hTcEnd, dOut, [], hDecEnd⟩
  have hNP_init : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt W P.w R.initP R.tInit qInit P.bankSize ansW_halt
      (fun s => ∀ a ∈ s, a < P.bankSize) (fun _ σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ Inv_loop Q_A counts σ) R.tInit c_R₀ :=
    np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR (fun _ _ hp => hp.1) fun o' ho' => by
      rw [← hWireIn] at ho'; obtain ⟨out, c, rfl, ht, hq, hlt, hInv⟩ := hInitH x hxLen o' ho'; exact ⟨out, c, rfl, ht, hq, hlt, hInv⟩
  rcases relocProg_halts_sim_capQ (maxTime_L := T_L)
      hw hNotU (by omega) hBankFit hMode (hpInitEq ▸ hSegInit) hNP_init hFitsR₀ hRel₀
      (by rw [hpcInit, hpcR₀]; simp [relocOff]) (by dsimp [perQueryLinkStepsAt] at hTL; omega) o ho₀ with
    ⟨_, c_R_initEnd, c_ex0, hoEx0, hpcEx0, _, _, htREnd0, hqREnd0, ⟨_, hInv0⟩, hFitsR1, hRel1,
      _, _, _, hTEx0, hQEx0, hCSEx0, hTcEx0, hMEx0, hPEx0⟩ |
    ⟨c_ab, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
  · let c_L0 := RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched
    rw [exec_jump c_ex0 (hpcEx0 ▸ hInitJmp) (by dsimp [perQueryLinkStepsAt] at hTL; omega)] at hoEx0
    have hAdvRel0 := advLinkRel_of_init P hLay hpcA₀ hRel1 hAb₀ hW₀ hStg₀ hRegsA₀ hMemA₀ hTcEx0 hMEx0 hPEx0
    have hAdvLoop : ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 1)))
        (snap_R : RAMSnapshot R.r) (rem : Fin K → ℕ),
        ramRunHaltsAt G P.w P.p_A T_A Q_A Sp_A ansA (fun s => ∀ a ∈ s, a < P.addrBound)
          (fun out _ => ∃ b tl, BitCodec.decode (α := Bool) out = some (b, tl)) fuel_A c_A →
        ramCanonQueriesAt G P.w P.n P.p_A T_A ansA fuel_A c_A →
        (∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
            (ramExec P.w P.p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
        RAMDataFits P.w snap_R.data → Inv_loop (Q_A - c_A.queries) rem snap_R →
        P.AdvLinkRel snap_R c_A c_L →
        c_L.queries + activeCapSum P.mode c_L ≤ modeCapTotal P.mode P.caps →
        c_L.queries + (∑ k : Fin K, rem k * qKind k) + qFin ≤ qInit + (∑ k : Fin K, counts k * qKind k) + qFin →
        c_L.time + (T_A - c_A.time) + (Q_A - c_A.queries) * perQueryLinkStepsAt P maxAns +
          2 * (∑ k : Fin K, rem k * stepMax k) + 16 * (∑ k : Fin K, rem k * qKind k) +
          9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L →
        o ∈ supportAnsAt (spec := W) ansW_halt (ramExec (spec := W) P.w P.prog T_L c_L) →
        ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_L ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < P.totalAddrBound) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) := by
      intro fuel_A; induction fuel_A with
      | zero => intros _ _ _ _ hF; exact False.elim hF
      | succ fuel_A' ih =>
          intro c_A c_L snap_R rem hHA hCA hQBA hFitsS hInvS hRelA hQCap hQSum hTimeA hoL
          rcases adv_step_classify_at G W (embA1 (r_R := R.r)) embA1_injective
              regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
              (by simp [List.nodup_cons, sysReg, Fin.ext_iff]) (fun j => by tl1a_nmem)
              (maxTime_L := T_L) hSegAdv hHA hRelA.pc_eq hRelA.regs_A hRelA.mem_A with
            ⟨c_A', hSW, hHA', htA', hqA', hStepL⟩ |
            ⟨d, s, c_A_next, hpA, htPreA, hSW, hHA_next, htq_next, hStepL⟩ |
            ⟨ptr, len, outR, outLen, kSite, gq, remBits, hpA, ⟨hkSite, hSiteEq⟩, hqALt,
              htPreQ, hFitPtrA, hQRangeA, hUnpEq, hDecQ, hPostQA, hStubL⟩ |
            ⟨ptr, len, outBits, c_A', hpA, hSW, hOutDef, hUnpL, htPreH, _, hHRange, hPostA, hStubH⟩
          · have ⟨htA'_le, _⟩ := tl2_ramRunHaltsAt_bounds hHA'
            obtain ⟨c_L', hExL, hpcL', hRegsA', hRgOth, hMemA', hMemGe, htL', hqL', hTcL'⟩ := hStepL (by omega)
            rw [hExL] at hoL
            have hExecAEq : ramExec (spec := G) P.w P.p_A T_A c_A = ramExec (spec := G) P.w P.p_A T_A c_A' := by
              rw [ramExec_step P.w P.p_A T_A c_A (by omega), hSW, pure_bind]
            have hCS' : activeCapSum P.mode c_L' = activeCapSum P.mode c_L :=
              activeCapSum_congr fun j _ => hRgOth (capReg j) (capReg_ne_embA1 j)
            exact ih c_A' c_L' snap_R rem hHA' (ramCanonQueriesAt_step_det hCA hSW)
              (fun k => hExecAEq ▸ hQBA k) hFitsS (hqA' ▸ hInvS)
              (advLinkRel_of_advStep P hLay hRelA hpcL' hRegsA' hRgOth hMemA' hMemGe hTcL')
              (by rw [hqL', hCS']; exact hQCap) (hqL' ▸ hQSum) (by rw [hqA', htL', htA']; omega) hoL
          · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
            rw [hExL] at hoL; simp only [supportAnsAt, simulateQ_bind, support_bind, Set.mem_iUnion] at hoL
            obtain ⟨v, _, hoV⟩ := hoL
            obtain ⟨hpcLv, hRegsAv, hRgOth, hMemLv, htLv, hqLv, hTcLv⟩ := hBrL v
            obtain ⟨htAv, hqAv⟩ := htq_next v
            have ⟨htAv_le, _⟩ := tl2_ramRunHaltsAt_bounds (hHA_next v)
            have hMemAv := randStep_mem_eq hpA hSW v
            have hCS' : activeCapSum P.mode (c_L_next v) = activeCapSum P.mode c_L :=
              activeCapSum_congr fun j _ => hRgOth (capReg j) (capReg_ne_embA1 j)
            have hExecARandEq : ramExec (spec := G) P.w P.p_A T_A c_A =
                liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => ramExec (spec := G) P.w P.p_A T_A (c_A_next u) := by
              rw [ramExec_step P.w P.p_A T_A c_A (by omega), hSW, bind_assoc]; exact bind_congr fun u => by simp only [pure_bind]
            exact ih (c_A_next v) (c_L_next v) snap_R rem (hHA_next v) (ramCanonQueriesAt_step_rand hCA hSW v)
              (advRand_qb_step_at hExecARandEq hQBA v) hFitsS (hqAv ▸ hInvS)
              (advLinkRel_of_advStep P hLay hRelA hpcLv hRegsAv hRgOth
                (fun a ha => by rw [hMemLv, hMemAv]; exact hRelA.mem_A a ha) (fun _ _ => by rw [hMemLv]) (by rw [hTcLv]; exact Finset.subset_union_left))
              (by rw [hqLv, hCS']; exact hQCap) (hqLv ▸ hQSum) (by rw [hqAv, htLv, htAv]; omega) hoV
          · obtain ⟨hLenQLe, hUnpGq, rfl, hCanonNext⟩ := ramCanonQueriesAt_at_query_local hLawG hCA hpA htPreQ hFitPtrA hDecQ
            have hFitKSite : Fits P.w kSite := lt_trans (lt_of_lt_of_le hkSite (advQuerySitesAux_length_le 0 P.p_A)) hLay.p_A_fit
            let k₀ := kindOf gq; let rem' := Function.update rem k₀ (rem k₀ - 1)
            obtain ⟨hPosRem, hQBNext⟩ := advQuery_qb_step_at hpA (by omega) hFitPtrA hDecQ
              (fun ans hSh => by obtain ⟨h1, h2, h3, _, _⟩ := hPostQA ans hSh; exact ⟨h1, h2, h3⟩) hQBA
            have hQSubEq : Q_A - c_A.queries = (Q_A - (c_A.queries + 1)) + 1 := by omega
            have hGqLen : (BitCodec.encode gq).length ≤ P.n := by rw [← hUnpGq, unpackWords_length (by omega)]; exact hLenQLe
            let tStepGq := stepFuel P.w R.tStep R.tStepK ws.game gq
            have hFuelLeMax : tStepGq ≤ stepMax k₀ := hStepFuel gq hGqLen
            have hHdlPhase := hStepH (Q_A - (c_A.queries + 1)) rem snap_R gq (hQSubEq ▸ hInvS) hPosRem hGqLen
            have hMulSplit : (Q_A - c_A.queries) * perQueryLinkStepsAt P maxAns =
                (63 * P.n + 21 * maxAns + 2 * P.w + 91) + (Q_A - (c_A.queries + 1)) * perQueryLinkStepsAt P maxAns := by
              rw [hQSubEq, Nat.succ_mul, Nat.add_comm]; rfl
            have hFS : ∑ k, rem k * stepMax k = stepMax k₀ + ∑ k, rem' k * stepMax k := (finSum_update_sub_one rem stepMax k₀ hPosRem).symm
            have hQSumSplit : ∑ k, rem k * qKind k = qKind k₀ + ∑ k, rem' k * qKind k := (finSum_update_sub_one rem qKind k₀ hPosRem).symm
            obtain ⟨c_st, hsStub, hpcSt, hMemSt, hqSt, hTcSt, htSt, hAPtrSt, hALenSt, hAOutSt, hRetSt, hRgSt⟩ := hStubL hFitKSite (by omega)
            rw [hsStub] at hoL
            have hCSSt : activeCapSum P.mode c_st = activeCapSum P.mode c_L :=
              activeCapSum_congr fun j _ => hRgSt (capReg j) (by tl1a_nmem)
            obtain ⟨c_h0, c_R_h0, hLoadRH, hFitsRH0, hsQPre, hpcH0, hpcRH0, htRH0, hqRH0,
              hRelH0, hAbH0, hqH0, hCSH0, _, htH0, hWH0, hStgH0, hALenH0, hAOutH0, hRetH0,
              hUnpStgH0, hRegsAH0, hMemAH0⟩ :=
              qPre_exec_of_advRel P (W := W) (maxTime := T_L) hLay hFb hFitsS hRelA (BitCodec.encode gq)
                hpcSt hMemSt hTcSt hRgSt (by rw [hMemSt, hAPtrSt, hALenSt, hUnpEq, hUnpGq])
                (hALenSt ▸ hLenQLe) (by rw [hAPtrSt, hALenSt]; exact hFitPtrA) (by rw [hAPtrSt, hALenSt]; exact hQRangeA) (by omega)
            rw [hsQPre] at hoL
            have hNP_hdl : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt W P.w R.handleP tStepGq (qKind k₀)
                P.bankSize ansW_halt (fun s => ∀ a ∈ s, a < P.bankSize)
                (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧
                  BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
                  Inv_loop (Q_A - (c_A.queries + 1)) rem' σ) tStepGq c_R_h0 :=
              np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadRH (fun _ _ hp => hp.1) fun o' ho' => by
                rw [← hGameEnc] at ho'; obtain ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩ := hHdlPhase o' ho'
                exact ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩
            rcases relocProg_halts_sim_capQ (maxTime_L := T_L)
                hw hNotU (by omega) hBankFit hMode (hpHdlEq ▸ hSegHdl) hNP_hdl hFitsRH0 hRelH0
                (by rw [hpcH0, hpcRH0]; simp [relocOff]) (by omega) o hoL with
              ⟨out_R, c_R_hEnd, c_exH, hoExH, hpcExH, _, _, htREndH, hqREndH,
                ⟨_, hEncPair, hInvNext⟩, hFitsRH1, hRelH1, hOutEqH, hOB1H, hOB2H,
                hTExH, hQExH, hCSExH, hTcExH, hMExH, hPExH⟩ |
              ⟨c_ab, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
            · obtain ⟨ans_eff, c_L', hShortEff, _, hsQPost, hAdvRel', hqL', hCSL', _, htL'⟩ :=
                qPost_exec_of_reloc_at P (W := W) (maxTime := T_L) hLay hMaxAnsFit hFbSpec hkSite hSiteEq hEncPair
                  hRelA hMemSt hAOutSt hRetSt hRgSt hAbH0 hWH0 hStgH0 hALenH0 hAOutH0 hRetH0 hUnpStgH0 hRegsAH0 hMemAH0
                  hGqLen hpcExH hRelH1 hOutEqH hOB1H hOB2H hTcExH hMExH hPExH
                  (fun ans hSh => by obtain ⟨h1, h2, _, h4, _⟩ := hPostQA ans hSh; exact ⟨h1, h2, h4⟩) (by omega)
              rw [hsQPost] at hoExH
              obtain ⟨hF1, hF2, hT_A', _, hHA_eff⟩ := hPostQA ans_eff hShortEff
              have hCA_eff := hCanonNext ans_eff hShortEff hF1 hF2 hT_A'
              exact ih _ c_L' ⟨c_R_hEnd.data, c_R_hEnd.touched⟩ rem' hHA_eff hCA_eff
                (hQBNext ans_eff hShortEff) hFitsRH1 hInvNext hAdvRel'
                (by omega) (by omega) (by dsimp only; omega) hoExH
            · exact finishAbort c_ab hoAb hpcAb (presAbort P hLay hAbH0 hTcAb hMAb hPAb) htAb
                (by rcases hQL with hQL1 | hQL2 <;> omega)
          · obtain ⟨b, remB, hDecB⟩ := hPostA
            obtain ⟨c_h, hsHStub, hpcH, hMemH, hqH, hTcH, htH, hAPtrH, hALenH, hRgH⟩ := hStubH (by omega)
            rw [hsHStub] at hoL
            have hCSH : activeCapSum P.mode c_h = activeCapSum P.mode c_L :=
              activeCapSum_congr fun j _ => hRgH (capReg j) (by tl1a_nmem)
            obtain ⟨c_fin0, c_R_fin0, hLoadRF, hFitsRF0, hsBool, hpcFin0, hpcRF0, htRF0, hqRF0,
              hRelF0, hAbF0, hqF0, hCSF0, _, htF0⟩ :=
              hHandler_exec_of_advRel P (W := W) (maxTime := T_L) hLay hFb hFitsS hDecB hOutDef hHRange
                hRelA hpcH hMemH hTcH hAPtrH hALenH hUnpL hRgH (by omega)
            rw [hsBool] at hoL
            have hNP_fin : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt W P.w R.finishP R.tFin qFin P.bankSize
                ansW_halt (fun s => ∀ a ∈ s, a < P.bankSize)
                (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
                R.tFin c_R_fin0 :=
              np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadRF (fun _ _ hp => hp.1) fun o' ho' => by
                obtain ⟨out, c, rfl, ht, hq, hlt, hDecY⟩ := hFinH (Q_A - c_A.queries) rem snap_R b hInvS o' ho'
                exact ⟨out, c, rfl, ht, hq, hlt, hDecY⟩
            rcases relocProg_halts_sim_capQ (maxTime_L := T_L)
                hw hNotU (by omega) hBankFit hMode (hpFinEq ▸ hSegFin) hNP_fin hFitsRF0 hRelF0
                (by rw [hpcFin0, hpcRF0]; simp [relocOff]) (by omega) o hoL with
              ⟨out_fin, _, c_exF, hoExF, hpcExF, _, _, _, hqREndF, ⟨_, hDecFin⟩, _, _, hOutEqF,
                hOB1F, hOB2F, hTExF, hQExF, hCSExF, hTcExF, hMExF, hPExF⟩ |
              ⟨c_ab, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
            · obtain ⟨c_end, hExFin, htEnd, hqEnd, hTcEnd⟩ :=
                P.finExit_exec (W := W) (maxTime := T_L) hLay hFb c_exF out_fin
                  hpcExF hOutEqF hOB1F hOB2F (presAbort P hLay hAbF0 hTcExF hMExF hPExF).touched_lt (by omega)
              rw [hExFin] at hoExF
              change o ∈ supportAnsAt (spec := W) ansW_halt (pure (some (out_fin, c_end))) at hoExF
              simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoExF
              exact ⟨out_fin, c_end, hoExF, htEnd, by rcases hQL with hQL1 | hQL2 <;> omega, hTcEnd, hDecFin⟩
            · exact finishAbort c_ab hoAb hpcAb (presAbort P hLay hAbF0 hTcAb hMAb hPAb) htAb
                (by rcases hQL with hQL1 | hQL2 <;> omega)
    exact hAdvLoop T_A c_A₀ c_L0 ⟨c_R_initEnd.data, c_R_initEnd.touched⟩ counts
      hHaltsA₀ hCanonA₀ hQB_A₀ hFitsR1 (by rw [hqA₀, Nat.sub_zero]; exact hInv0) hAdvRel0
      (by change c_ex0.queries + activeCapSum P.mode c_ex0 ≤ _; rw [hCSEx0, hqL₀, Nat.zero_add]; exact hCS₀)
      (by have hqL0_eq : c_L0.queries = c_ex0.queries := rfl; rw [hqL0_eq]; omega)
      (by have htL0_eq : c_L0.time = c_ex0.time + 1 := rfl; simp only [hqA₀, htA₀, Nat.sub_zero]; rw [htL0_eq]; omega) hoEx0
  · exact finishAbort c_ab hoAb hpcAb (presAbort P hLay hAb₀ hTcAb hMAb hPAb) htAb
      (by rcases hQL with hQL1 | hQL2 <;> omega)

private theorem isQueryBoundP_min_local {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) {P : ι → Prop} [DecidablePred P] {a b : ℕ}
    (ha : IsQueryBoundP oa P a) (hb : IsQueryBoundP oa P b) :
    IsQueryBoundP oa P (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]; exact ha
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hb

private theorem isQueryBoundP_bind_add_local {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P]
    {m₁ : OracleComp spec α} {m₂ : α → OracleComp spec β} {k₁ k₂ : ℕ}
    (h₁ : IsQueryBoundP m₁ P k₁) (h₂ : ∀ a, IsQueryBoundP (m₂ a) P k₂) :
    IsQueryBoundP (m₁ >>= m₂) P (k₁ + k₂) := by
  induction m₁ using OracleComp.inductionOn generalizing k₁ with
  | pure a => rw [pure_bind]; exact IsQueryBoundP.mono (h₂ a) (Nat.le_add_left k₂ k₁)
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h₁
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      by_cases hq : P q
      · simp only [hq, not_true_eq_false, false_or, ↓reduceIte] at h₁ ⊢
        have hpos : 0 < k₁ + k₂ := by have := h₁.1; omega
        have hsub : k₁ - 1 + k₂ = k₁ + k₂ - 1 := by have := h₁.1; omega
        exact ⟨hpos, fun u => hsub ▸ ih u (h₁.2 u)⟩
      · simp only [hq, not_false_eq_true, true_or, ↓reduceIte, true_and] at h₁ ⊢
        exact fun u => ih u (h₁ u)

private theorem isQueryBoundP_ramStepWithin_one {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (c : RAMCfg r) (pred : ι → Bool) :
    IsQueryBoundP (ramStepWithin (spec := W) w RAMMacros.none maxTime p c)
      (fun t => liftPred pred t = true) 1 := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | ins
  · simp
  · dsimp only
    split_ifs with hPre
    · have hAdd : 1 + 0 = 1 := rfl
      rw [← hAdd]
      refine isQueryBoundP_bind_add_local ?_ (fun st => by cases st <;> (dsimp only; try split_ifs) <;> simp)
      unfold ramStep; simp only [hp]
      cases ins with
      | rand d s =>
          change IsQueryBoundP (liftM ((unifSpec + W).query (.inl (c.data.regs s))) >>= _) _ 1
          rw [isQueryBoundP_query_bind_iff]; simp [liftPred]
      | query ptr len outR outLen =>
          dsimp only
          split_ifs with hF1
          · rcases hD : BitCodec.decode (α := W.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | qr
            · simp
            · change IsQueryBoundP (liftM ((unifSpec + W).query (.inr qr.1)) >>= _) _ 1
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inr (by decide), fun ans => by split_ifs <;> simp⟩
          · simp
      | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
      | halt _ _ => dsimp only; split_ifs <;> simp
      | _ => simp
    · simp

private theorem isQueryBoundP_ramRunWithin_fuel {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (pred : ι → Bool) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      IsQueryBoundP (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c)
        (fun t => liftPred pred t = true) fuel
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
      simp only [ramRunWithin]
      rw [← Nat.add_comm 1 fuel]
      refine isQueryBoundP_bind_add_local (isQueryBoundP_ramStepWithin_one w maxTime p c pred) ?_
      intro st; cases st with
      | next c' => exact isQueryBoundP_ramRunWithin_fuel w maxTime p pred fuel c'
      | halt _ _ => simp
      | fault => simp

private theorem isQueryBoundP_evalRAMPhase_fuel {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w fuel : ℕ) (p : RAMProgram r) (snap : RAMSnapshot r) (bs : List Bool)
    (pred : ι → Bool) :
    IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs)
      (fun t => liftPred pred t = true) fuel := by
  unfold evalRAMPhase ramRunPhase
  rw [← Nat.add_zero fuel]
  refine isQueryBoundP_bind_add_local ?_ (fun o => by cases o <;> simp)
  cases ramLoad w snap bs with
  | none => simp
  | some c₀ => exact isQueryBoundP_ramRunWithin_fuel w fuel p pred fuel c₀

private theorem isQueryBoundP_runRAMHandleLoop_sum {ιG ιW : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {aOut : Type}
    [BitCodec G.Domain] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w n : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {K : ℕ} (kindOf : G.Domain → Fin K) (stepMax : Fin K → ℕ)
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ n → tStep gq ≤ stepMax (kindOf gq))
    (pred : ιW → Bool) :
    ∀ {oa : OracleComp (unifSpec + G) aOut} (fuel : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot r),
      AllQueriesFit n oa →
      (∀ k : Fin K, IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      IsQueryBoundP
        (runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut oa fuel snap)
        (fun t => liftPred pred t = true) (∑ k : Fin K, rem k * stepMax k) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b => intro _ _ _ _ _; change IsQueryBoundP (pure (b, _)) _ _; simp
  | query_bind q mx ih =>
      intro fuel rem snap hFit hKB
      rcases q with u | gq
      · change IsQueryBoundP (liftM ((unifSpec + W).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and]
        intro v; refine ih v fuel rem snap (hFit v) fun k => ?_
        have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 v
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
      · cases fuel with
        | zero => change IsQueryBoundP (pure (cAOut.defaultVal, snap)) _ _; simp
        | succ fuel' =>
            let k₀ := kindOf gq
            have hPos : 0 < rem k₀ := by
              rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k₀)).1 with hNot | hGt
              · simp [liftPred, k₀] at hNot
              · exact hGt
            let rem' := Function.update rem k₀ (rem k₀ - 1)
            rw [← finSum_update_sub_one rem stepMax k₀ hPos]
            change IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq) >>= _) _ _
            refine isQueryBoundP_bind_add_local
              (IsQueryBoundP.mono (isQueryBoundP_evalRAMPhase_fuel w (tStep gq) handleP snap (game.encQ gq) pred)
                (hStepFuel gq hFit.1)) fun p => ?_
            refine ih (game.decR gq p.1) fuel' rem' p.2 (hFit.2 _) fun k => ?_
            have hSub := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 (game.decR gq p.1)
            have hEqR : (if liftPred (fun t' => decide (kindOf t' = k)) (.inr gq) = true then rem k - 1 else rem k) = rem' k := by
              by_cases hkk : k = k₀
              · subst hkk; simp [liftPred, rem', k₀]
              · have hne : k₀ ≠ k := Ne.symm hkk; dsimp [k₀] at hne
                simp [liftPred, rem', Function.update_of_ne hkk, hne]
            rwa [hEqR] at hSub

private theorem evalRAMPhase_eq_ramExec_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w fuel : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs =
      ramExec (spec := W) w p fuel c₀ >>= fun o =>
        match o with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r) := by
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; rfl

private theorem evalOracleRAM_eq_map_ramExec {ι : Type} {W : OracleSpec ι}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {dOut : Out} {x : In} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := W) w RAMMacros.none p dOut T x =
      (fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
        ramExec (spec := W) w p T c₀ := by
  unfold evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad, map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
  cases o with
  | none => rfl
  | some oc => dsimp only [Function.comp, decodeOrDefault]; cases BitCodec.decode (α := Out) oc.1 <;> rfl

/-- **Full observational equivalence of `Link1Params.prog` along honest challenger runs under
per-query game answer budget `ansA` (`prog_obs_honest_at`)**. -/
theorem prog_obs_honest_at {r_A : ℕ} (R : OracleRAMTransducer) (P : Link1Params R.r r_A)
    {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool}
    {ansW_halt : W.Domain → ℕ}
    {ansA : G.Domain → ℕ} {maxAns : ℕ}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {dOut : Out} {dOut_A : Bool}
    (ws : TransducerWireSpec G W T In Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool)
    (T_A Q_A Sp_A T_L : ℕ)
    {K : ℕ} (kindOf : G.Domain → Fin K) (counts stepMax : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin : ℕ)
    (Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (Inv_honest : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hPR : P.p_init = R.initP ∧ P.p_handle = R.handleP ∧ P.p_fin = R.finishP)
    (hLay : P.LayoutOK dOut)
    (hMaxAnsFit : P.n + maxAns < 2 ^ P.w)
    (hLawG : LawfulBitCodec G.Domain)
    (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hTLFit : T_L ≤ 2 ^ P.w)
    (hFbSpec : FallbackSpecAt G P.w P.nAns_A maxAns P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps ansA P.fallbackCode)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hQLenR : ∀ (p_R : RAMProgram R.r) {c_R' : RAMCfg R.r} {ptr len o ol : Fin R.r},
      (p_R = R.initP ∨ p_R = R.handleP ∨ p_R = R.finishP) →
      RAMDataFits P.w c_R'.data → p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor P.w (c_R'.data.regs len)), x < P.bankSize) →
      (∃ q rem, BitCodec.decode (α := W.Domain)
        (unpackWords P.w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min P.n_q (2 ^ P.w - 1))
    (hAdvH : RAMPhaseHaltsStepAt G P.w P.p_A T_A Q_A Sp_A ansA
      (fun s => ∀ a ∈ s, a < P.addrBound)
      (fun out _ => ∃ b rem, BitCodec.decode (α := Bool) out = some (b, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvCanon : RAMPhaseCanonQueriesAt G P.w P.n P.p_A T_A ansA
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvEq : eqOnAnsAt (spec := G) ansA (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) oa)
    (hAdvFit : AllQueriesFit P.n oa)
    (hKindBnd : ∀ k : Fin K,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
      stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq))
    (x : In) (hxLen : (BitCodec.encode x).length ≤ P.n_in)
    (hInitH : ∀ o ∈ supportAnsAt (spec := W) ansW_halt
        (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
        (∀ a ∈ c.touched, a < P.bankSize) ∧ Inv_loop Q_A counts ⟨c.data, c.touched⟩)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (hInitHonest : ∀ p₀ ∈ supportHonest honestW
        (evalRAMPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x)), Inv_honest Q_A counts p₀.2)
    (hStepHonest : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_honest (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
      ∀ p ∈ supportHonest honestW
          (evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        BitCodec.encode gq ++ p.1 = BitCodec.encode (⟨gq, ws.game.decR gq p.1⟩ : Σ q', G.Range q') ∧
        p.1.length ≤ ansA gq ∧
        Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2)
    (hQCaps : ∀ j : Fin 4, j.val < modeNumClasses P.mode →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W) ansW_halt)
          (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A))
        (fun t => liftPred (clsPred j) t = true) (P.caps j))
    (hTL : (10 * P.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      Q_A * perQueryLinkStepsAt P maxAns + 2 * (∑ k : Fin K, counts k * stepMax k) +
      16 * (∑ k : Fin K, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L) :
    let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW_halt q a
    simulateQ (restrictHonest honestW')
      (evalOracleRAM (spec := W) P.w RAMMacros.none P.prog dOut T_L x) =
    simulateQ (restrictHonest honestW')
      (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A) := by
  rcases hPR with ⟨hpInitEq, hpHdlEq, hpFinEq⟩
  dsimp only
  let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW_halt q a
  let oa_RAM := evalOracleRAM (spec := G) P.w RAMMacros.none P.p_A dOut_A T_A ()
  have hKernelSwap : simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A) =
      simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A) := by
    unfold OracleRAMTransducer.evalKernel; rw [simulateQ_bind, simulateQ_bind]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
    have hIH₀ := hInitHonest p₀ (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ hp₀)
    have hLoopEq : ∀ {oa₁ oa₂ : OracleComp (unifSpec + G) Bool} (fuel : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r),
        eqOnAnsAt (spec := G) ansA oa₁ oa₂ → AllQueriesFitShortAt G P.n ansA oa₂ →
        (∀ k : Fin K, IsQueryBoundP oa₂ (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
        Inv_honest fuel rem snap →
        simulateQ (restrictHonest honestW') (runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa₁ fuel snap) =
        simulateQ (restrictHonest honestW') (runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa₂ fuel snap) := by
      intro oa₁; induction oa₁ with
      | pure b => intro oa₂ _ _ _ hEq _ _ _; have rfl_oa := eqOnAnsAt_pure_left hEq; subst rfl_oa; rfl
      | queryBind q k₁ ih =>
          intro oa₂ fuel rem snap hEq hFit hKB hIH
          rcases q with u | t
          · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
            change simulateQ (restrictHonest honestW') (liftM ((unifSpec + W).query (.inl u)) >>= _) =
              simulateQ (restrictHonest honestW') (liftM ((unifSpec + W).query (.inl u)) >>= _)
            rw [simulateQ_bind, simulateQ_bind]
            exact bind_congr fun v => ih v fuel rem snap (hk v) (hFit v) (fun k => by
              have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 v
              simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at h2; exact h2) hIH
          · obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
            cases fuel with
            | zero => rfl
            | succ fuel' =>
                have hPosK : 0 < rem (kindOf t) := by
                  rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB (kindOf t))).1 with hNot | hGt
                  · simp [liftPred] at hNot
                  · exact hGt
                change simulateQ (restrictHonest honestW') (evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP
                    (stepFuel P.w R.tStep R.tStepK ws.game t) snap (ws.game.encQ t) >>= _) =
                  simulateQ (restrictHonest honestW') (evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP
                    (stepFuel P.w R.tStep R.tStepK ws.game t) snap (ws.game.encQ t) >>= _)
                rw [simulateQ_bind, simulateQ_bind]
                refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
                obtain ⟨hEncP, hLenP, hIHNext⟩ := hStepHonest fuel' rem snap t hIH hPosK hFit.1 p
                  (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ hp)
                have hShortAns : ShortAnsAt G ansA t (ws.game.decR t p.1) := by
                  change (BitCodec.encode (⟨t, ws.game.decR t p.1⟩ : Σ q', G.Range q')).length ≤ (BitCodec.encode t).length + ansA t
                  rw [← hEncP, List.length_append]; omega
                refine ih (ws.game.decR t p.1) fuel' (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2
                  (hk _ hShortAns) (hFit.2 _ hShortAns) (fun k => ?_) hIHNext
                have hSubK := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 (ws.game.decR t p.1)
                have hEqR : (if liftPred (fun t' => decide (kindOf t' = k)) (.inr t) = true then rem k - 1 else rem k) =
                    Function.update rem (kindOf t) (rem (kindOf t) - 1) k := by
                  by_cases hkk : k = kindOf t
                  · subst hkk; simp [liftPred]
                  · simp [liftPred, Function.update_of_ne hkk, Ne.symm hkk]
                rwa [hEqR] at hSubK
    rw [simulateQ_bind, simulateQ_bind,
        hLoopEq Q_A counts p₀.2 hAdvEq (allQueriesFitShortAt_of_allQueriesFit ansA hAdvFit) hKindBnd hIH₀]
  rw [← hKernelSwap]
  have hw := hLay.w_ge; have hB2 := hLay.bank_ge_two; have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage; have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [Link1Params.totalAddrBound] at hTot
  have hQCaps_RAM : ∀ j : Fin 4, j.val < modeNumClasses P.mode →
      IsQueryBoundP (simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A))
        (fun t => liftPred (clsPred j) t = true) (min (P.caps j) (2 ^ P.w - 1)) := fun j hj => by
    rw [hKernelSwap]
    refine isQueryBoundP_min_local _ (isQueryBoundP_narrowHonest ansW_halt honestW (hQCaps j hj)) ?_
    have hRawFuel : IsQueryBoundP (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A)
        (fun t => liftPred (clsPred j) t = true) (R.tInit + ((∑ k : Fin K, counts k * stepMax k) + R.tFin)) := by
      unfold OracleRAMTransducer.evalKernel
      refine isQueryBoundP_bind_add_local (isQueryBoundP_evalRAMPhase_fuel P.w R.tInit R.initP _ _ (clsPred j)) fun p₀ =>
        isQueryBoundP_bind_add_local (isQueryBoundP_runRAMHandleLoop_sum P.w P.n R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut kindOf stepMax hStepFuel (clsPred j) Q_A counts p₀.2 hAdvFit hKindBnd) fun bs => by
        rw [← Nat.add_zero R.tFin]
        exact isQueryBoundP_bind_add_local (isQueryBoundP_evalRAMPhase_fuel P.w R.tFin R.finishP bs.2 _ (clsPred j)) (fun _ => by simp)
    exact IsQueryBoundP.mono (isQueryBoundP_narrowHonest ansW_halt honestW (isQueryBoundP_simulateQ_restrictAnsAt ansW_halt hRawFuel))
      (by dsimp [perQueryLinkStepsAt] at hTL; omega)
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by omega
  have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨_, hSegInit, hInitJmp, _, hSegHdl, _, _, hSegFin, _, hSegAdv⟩ := P.prog_segments hFb
  obtain ⟨c₀, c_init, c_R₀, c_A₀, hLoadL, hLoadR, hLoadA, hsBoot, hpcInit,
    hpcR₀, htR₀, hqR₀, hpcA₀, htA₀, hqA₀, _, hFitsR₀, hRel₀, hAb₀, _, htL₀,
    hCapInit, _, hW₀, hStg₀, hRegsA₀, hMemA₀⟩ :=
    P.boot_exec (W := W) (maxTime := T_L) hLay hFb hxLen (by omega)
  let K_L : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 1))) → Out :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut
  let K_A : Option (List Bool × RAMCfg r_A) → Bool :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut_A out | none => dOut_A
  rw [show simulateQ (restrictHonest honestW') (evalOracleRAM (spec := W) P.w RAMMacros.none P.prog dOut T_L x) =
      K_L <$> simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w P.prog T_L c_init) by
    rw [evalOracleRAM_eq_map_ramExec hLoadL, simulateQ_map, hsBoot]; congr 1; ext o; cases o <;> rfl]
  obtain ⟨c_A₀', hLoadA', hHaltsA₀'⟩ := hAdvH
  rw [hLoadA] at hLoadA'; injection hLoadA' with hEqCA; subst hEqCA
  have hHaltsA₀ := tl2_ramRunHaltsAt_iff.1 hHaltsA₀'
  have hCanonA₀ := hAdvCanon c_A₀ hLoadA
  have hQB_A₀ : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
      (ramExec P.w P.p_A T_A c_A₀)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k) :=
    fun k => isQueryBoundP_ramExec_of_oa_at hLoadA hAdvEq (hKindBnd k)
  have hoa_RAM_eq : oa_RAM = K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A₀ := evalOracleRAM_eq_map_ramExec hLoadA
  let F_init_raw : (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out := fun p₀ =>
    runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa_RAM Q_A p₀.2 >>=
      fun bs => evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
  let F_init_H : Option (List Bool × RAMCfg R.r) → OracleComp (unifSpec + specHonest W honestW') Out := fun o =>
    match o with
    | some (out, c) => simulateQ (restrictHonest honestW') (F_init_raw (out, ⟨c.data, c.touched⟩))
    | none => simulateQ (restrictHonest honestW') (F_init_raw ([], RAMSnapshot.empty R.r))
  have hRHS_init : simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A) =
      simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.initP R.tInit c_R₀) >>= F_init_H := by
    unfold OracleRAMTransducer.evalKernel; rw [hWireIn, evalRAMPhase_eq_ramExec_bind hLoadR, bind_assoc, simulateQ_bind]
    exact bind_congr fun o => by cases o <;> simp [F_init_H, F_init_raw]
  rw [hRHS_init]
  have hNP_init : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt W P.w R.initP R.tInit qInit P.bankSize ansW_halt
      (fun s => ∀ a ∈ s, a < P.bankSize) (fun _ σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ Inv_loop Q_A counts σ) R.tInit c_R₀ :=
    np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR (fun _ _ hp => hp.1) fun o' ho' => by
      rw [← hWireIn] at ho'; obtain ⟨out, c, rfl, ht, hq, hlt, hInv⟩ := hInitH o' ho'; exact ⟨out, c, rfl, ht, hq, hlt, hInv⟩
  refine relocProg_exec_obs_honest K_L F_init_H
    (support (simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.initP R.tInit c_R₀)))
    hw (by omega) hBankFit hMode (hpInitEq ▸ hSegInit)
    (fun hF hpR hRg hD => hQLenR R.initP (Or.inl rfl) hF hpR hRg hD)
    hNP_init hFitsR₀ hRel₀ (by rw [hpcInit, hpcR₀]; simp [relocOff])
    (by dsimp [perQueryLinkStepsAt] at hTL; omega) Set.Subset.rfl
    (fun j hj => by have hC := hQCaps_RAM j hj; rw [hRHS_init] at hC; rwa [hCapInit j])
    fun out₀ c_R_initEnd c_ex0 hMemInit hpcEx0 _ _ htREnd0 hqREnd0 ⟨_, hInv0⟩ hFitsR1 hRel1
      _ _ _ hTEx0 hTcEx0 hMEx0 hPEx0 hCapEx0 => ?_
  let snap₀ : RAMSnapshot R.r := ⟨c_R_initEnd.data, c_R_initEnd.touched⟩
  have hIH0 : Inv_honest Q_A counts snap₀ := hInitHonest (out₀, snap₀)
    (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ (by
      rw [supportHonest, hWireIn, evalRAMPhase_eq_ramExec_bind hLoadR, simulateQ_bind, mem_support_bind_iff]
      exact ⟨some (out₀, c_R_initEnd), hMemInit, by simp [snap₀]⟩))
  let c_L0 := RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched
  rw [exec_jump c_ex0 (hpcEx0 ▸ hInitJmp) (by dsimp [perQueryLinkStepsAt] at hTL; omega)]
  have hAdvRel0 := advLinkRel_of_init P hLay hpcA₀ hRel1 hAb₀ hW₀ hStg₀ hRegsA₀ hMemA₀ hTcEx0 hMEx0 hPEx0
  let tailComp : RAMCfg r_A → RAMSnapshot R.r → OracleComp (unifSpec + W) Out := fun c_A snap =>
    runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut
      (K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A) (Q_A - c_A.queries) snap >>= fun bs =>
      evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
  have hAdvObs : ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 1)))
      (snap_R : RAMSnapshot R.r) (rem : Fin K → ℕ),
      ramRunHaltsAt G P.w P.p_A T_A Q_A Sp_A ansA (fun s => ∀ a ∈ s, a < P.addrBound)
        (fun out _ => ∃ b tl, BitCodec.decode (α := Bool) out = some (b, tl)) fuel_A c_A →
      ramCanonQueriesAt G P.w P.n P.p_A T_A ansA fuel_A c_A →
      (∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansA)
          (ramExec P.w P.p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      RAMDataFits P.w snap_R.data → Inv_loop (Q_A - c_A.queries) rem snap_R → Inv_honest (Q_A - c_A.queries) rem snap_R →
      P.AdvLinkRel snap_R c_A c_L →
      (∀ j : Fin 4, j.val < modeNumClasses P.mode →
        IsQueryBoundP (simulateQ (restrictHonest honestW') (tailComp c_A snap_R))
          (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j))) →
      c_L.time + (T_A - c_A.time) + (Q_A - c_A.queries) * perQueryLinkStepsAt P maxAns +
        2 * (∑ k : Fin K, rem k * stepMax k) + 16 * (∑ k : Fin K, rem k * qKind k) +
        9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L →
      K_L <$> simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w P.prog T_L c_L) =
        simulateQ (restrictHonest honestW') (tailComp c_A snap_R) := by
    intro fuel_A; induction fuel_A with
    | zero => intros _ _ _ _ hF; exact False.elim hF
    | succ fuel_A' ih =>
        intro c_A c_L snap_R rem hHA hCA hQBA hFitsS hInvS hIHS hRelA hCapRem hTimeA
        rcases adv_step_classify_at G W (embA1 (r_R := R.r)) embA1_injective
            regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
            (by simp [List.nodup_cons, sysReg, Fin.ext_iff]) (fun j => by simp [(sysReg_ne_embA1 _ _ j).symm])
            (maxTime_L := T_L) hSegAdv hHA hRelA.pc_eq hRelA.regs_A hRelA.mem_A with
          ⟨c_A', hSW, hHA', htA', hqA', hStepL⟩ |
          ⟨d, s, c_A_next, hpA, htPreA, hSW, hHA_next, htq_next, hStepL⟩ |
          ⟨ptr, len, outR, outLen, kSite, gq, remBits, hpA, ⟨hkSite, hSiteEq⟩, hqALt,
            htPreQ, hFitPtrA, hQRangeA, hUnpEq, hDecQ, hPostQA, hStubL⟩ |
          ⟨ptr, len, outBits, c_A', hpA, hSW, hOutDef, hUnpL, htPreH, _, hHRange, hPostA, hStubH⟩
        · have ⟨htA'_le, _⟩ := tl2_ramRunHaltsAt_bounds hHA'
          obtain ⟨c_L', hExL, hpcL', hRegsA', hRgOth, hMemA', hMemGe, htL', hqL', hTcL'⟩ := hStepL (by omega)
          have hExecAEq : ramExec (spec := G) P.w P.p_A T_A c_A = ramExec (spec := G) P.w P.p_A T_A c_A' := by
            rw [ramExec_step P.w P.p_A T_A c_A (by omega), hSW, pure_bind]
          have hTailEq : tailComp c_A snap_R = tailComp c_A' snap_R := by dsimp [tailComp]; rw [hExecAEq, hqA']
          rw [hExL, hTailEq]
          exact ih c_A' c_L' snap_R rem hHA' (ramCanonQueriesAt_step_det hCA hSW)
            (fun k => hExecAEq ▸ hQBA k) hFitsS (hqA' ▸ hInvS) (hqA' ▸ hIHS)
            (advLinkRel_of_advStep P hLay hRelA hpcL' hRegsA' hRgOth hMemA' hMemGe hTcL')
            (fun j hj => by rw [hRgOth (capReg j) (capReg_ne_embA1 j), ← hTailEq]; exact hCapRem j hj)
            (by rw [hqA', htL', htA']; omega)
        · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
          have hExecARandEq : ramExec (spec := G) P.w P.p_A T_A c_A =
              liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => ramExec (spec := G) P.w P.p_A T_A (c_A_next u) := by
            rw [ramExec_step P.w P.p_A T_A c_A (by omega), hSW, bind_assoc]; exact bind_congr fun u => by simp only [pure_bind]
          have hTailRand : simulateQ (restrictHonest honestW') (tailComp c_A snap_R) =
              liftM ((unifSpec + specHonest W honestW').query (.inl (c_A.data.regs s))) >>= fun v =>
                simulateQ (restrictHonest honestW') (tailComp (c_A_next v) snap_R) := by
            have hMapRand : K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A =
                liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => K_A <$> ramExec (spec := G) P.w P.p_A T_A (c_A_next u) := by
              rw [hExecARandEq, map_bind]
            dsimp only [tailComp]; rw [hMapRand]
            change simulateQ (restrictHonest honestW')
              ((liftM ((unifSpec + W).query (.inl (c_A.data.regs s))) >>= fun v =>
                runRAMHandleLoop _ _ _ _ _ _ (K_A <$> ramExec P.w P.p_A T_A (c_A_next v)) (Q_A - c_A.queries) snap_R) >>= _) = _
            rw [bind_assoc, simulateQ_bind]; simp only [restrictHonest, simulateQ_query]
            exact bind_congr fun v => by rw [(htq_next v).2]
          rw [hExL, simulateQ_bind, map_bind, hTailRand]; simp only [restrictHonest, simulateQ_query]
          refine bind_congr fun v => ?_
          obtain ⟨hpcLv, hRegsAv, hRgOth, hMemLv, htLv, hqLv, hTcLv⟩ := hBrL v
          obtain ⟨htAv, hqAv⟩ := htq_next v
          have ⟨htAv_le, _⟩ := tl2_ramRunHaltsAt_bounds (hHA_next v)
          have hMemAv := randStep_mem_eq hpA hSW v
          exact ih (c_A_next v) (c_L_next v) snap_R rem (hHA_next v) (ramCanonQueriesAt_step_rand hCA hSW v)
            (advRand_qb_step_at hExecARandEq hQBA v) hFitsS (hqAv ▸ hInvS) (hqAv ▸ hIHS)
            (advLinkRel_of_advStep P hLay hRelA hpcLv hRegsAv hRgOth
              (fun a ha => by rw [hMemLv, hMemAv]; exact hRelA.mem_A a ha) (fun _ _ => by rw [hMemLv]) (by rw [hTcLv]; exact Finset.subset_union_left))
            (fun j hj => by
              have hCj := hCapRem j hj; rw [hTailRand] at hCj
              have hSubV := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 v
              simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hSubV
              rwa [hRgOth (capReg j) (capReg_ne_embA1 j)])
            (by rw [hqAv, htLv, htAv]; omega)
        · obtain ⟨hLenQLe, hUnpGq, rfl, hCanonNext⟩ := ramCanonQueriesAt_at_query_local hLawG hCA hpA htPreQ hFitPtrA hDecQ
          have hFitKSite : Fits P.w kSite := lt_trans (lt_of_lt_of_le hkSite (advQuerySitesAux_length_le 0 P.p_A)) hLay.p_A_fit
          let k₀ := kindOf gq; let rem' := Function.update rem k₀ (rem k₀ - 1)
          let nextCA : G.Range gq → RAMCfg r_A := fun ans =>
            let b := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let wL := packBits P.w b
            { pc := c_A.pc + 1
              data := ⟨Function.update c_A.data.regs outLen b.length, writeWords c_A.data.mem (c_A.data.regs outR) wL⟩
              time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + wL.length
              queries := c_A.queries + 1
              touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪
                Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wL.length) }
          have hRawQ_A : ∃ k_raw : G.Range gq → OracleComp (unifSpec + G) Bool,
              K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A = (liftM ((unifSpec + G).query (.inr gq)) >>= k_raw) ∧
              ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans → k_raw ans = K_A <$> ramExec (spec := G) P.w P.p_A T_A (nextCA ans) := by
            have hPreT' : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A := by omega
            refine ⟨fun ans => K_A <$> (do
              let b := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let wL := packBits P.w b
              let st ← if Fits P.w b.length ∧ Fits P.w (c_A.data.regs outR + wL.length) then
                if (nextCA ans).time ≤ T_A then pure (RAMStep.next (nextCA ans)) else pure RAMStep.fault
              else pure RAMStep.fault
              match st with | .next c' => ramExec P.w P.p_A T_A c' | .halt out c' => pure (some (out, c')) | .fault => pure none), ?_, ?_⟩
            · rw [ramExec_step P.w P.p_A T_A c_A (by omega)]; unfold ramStepWithin ramStep
              simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitPtrA, hDecQ, bind_assoc, map_bind]
              refine bind_congr fun ans => ?_; dsimp only [nextCA]
              by_cases h1 : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
                  Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length)
              · by_cases h2 : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) +
                    (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length ≤ T_A <;> simp [h1, h2]
              · simp [h1]
            · intro ans hSh; obtain ⟨hF1, hF2, hTA, _, _⟩ := hPostQA ans hSh
              have hBoth : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
                  Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length) := ⟨hF1, hF2⟩
              have hTA' : (nextCA ans).time ≤ T_A := hTA; simp only [hBoth, and_self, ↓reduceIte, hTA', pure_bind]
          obtain ⟨k_raw, hExecAQ, hkRawEq⟩ := hRawQ_A
          obtain ⟨hPosRem, hQBNext⟩ := advQuery_qb_step_at hpA (by omega) hFitPtrA hDecQ
            (fun ans hSh => by obtain ⟨h1, h2, h3, _, _⟩ := hPostQA ans hSh; exact ⟨h1, h2, h3⟩) hQBA
          have hQSubEq : Q_A - c_A.queries = (Q_A - (c_A.queries + 1)) + 1 := by omega
          have hGqLen : (BitCodec.encode gq).length ≤ P.n := by rw [← hUnpGq, unpackWords_length (by omega)]; exact hLenQLe
          let tStepGq := stepFuel P.w R.tStep R.tStepK ws.game gq
          have hFuelLeMax : tStepGq ≤ stepMax k₀ := hStepFuel gq hGqLen
          have hHdlPhase := hStepH (Q_A - (c_A.queries + 1)) rem snap_R gq (hQSubEq ▸ hInvS) hPosRem hGqLen
          have hMulSplit : (Q_A - c_A.queries) * perQueryLinkStepsAt P maxAns =
              (63 * P.n + 21 * maxAns + 2 * P.w + 91) + (Q_A - (c_A.queries + 1)) * perQueryLinkStepsAt P maxAns := by
            rw [hQSubEq, Nat.succ_mul, Nat.add_comm]; rfl
          have hFS : ∑ k, rem k * stepMax k = stepMax k₀ + ∑ k, rem' k * stepMax k := (finSum_update_sub_one rem stepMax k₀ hPosRem).symm
          have hQSumSplit : ∑ k, rem k * qKind k = qKind k₀ + ∑ k, rem' k * qKind k := (finSum_update_sub_one rem qKind k₀ hPosRem).symm
          obtain ⟨c_st, hsStub, hpcSt, hMemSt, _, hTcSt, htSt, hAPtrSt, hALenSt, hAOutSt, hRetSt, hRgSt⟩ := hStubL hFitKSite (by omega)
          have hCapSt : ∀ j : Fin 4, c_st.data.regs (capReg j) = c_L.data.regs (capReg j) := fun j =>
            hRgSt (capReg j) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨capReg_ne_sys_hi (by decide) (by decide) j, capReg_ne_sys_hi (by decide) (by decide) j, capReg_ne_sys_hi (by decide) (by decide) j, capReg_ne_sys_hi (by decide) (by decide) j⟩)
          obtain ⟨c_h0, c_R_h0, hLoadRH, hFitsRH0, hsQPre, hpcH0, hpcRH0, htRH0, hqRH0,
            hRelH0, hAbH0, _, _, hCapH0, htH0, hWH0, hStgH0, hALenH0, hAOutH0, hRetH0,
            hUnpStgH0, hRegsAH0, hMemAH0⟩ :=
            qPre_exec_of_advRel P (W := W) (maxTime := T_L) hLay hFb hFitsS hRelA (BitCodec.encode gq)
              hpcSt hMemSt hTcSt hRgSt (by rw [hMemSt, hAPtrSt, hALenSt, hUnpEq, hUnpGq])
              (hALenSt ▸ hLenQLe) (by rw [hAPtrSt, hALenSt]; exact hFitPtrA) (by rw [hAPtrSt, hALenSt]; exact hQRangeA) (by omega)
          rw [hsStub, hsQPre]
          let F_hdl_raw : (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out := fun pH =>
            runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut
              (k_raw (ws.game.decR gq pH.1)) (Q_A - (c_A.queries + 1)) pH.2 >>= fun bs =>
              evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
          let F_hdl_H : Option (List Bool × RAMCfg R.r) → OracleComp (unifSpec + specHonest W honestW') Out := fun o =>
            match o with
            | some (out, c) => simulateQ (restrictHonest honestW') (F_hdl_raw (out, ⟨c.data, c.touched⟩))
            | none => simulateQ (restrictHonest honestW') (F_hdl_raw ([], RAMSnapshot.empty R.r))
          have hTailQ : simulateQ (restrictHonest honestW') (tailComp c_A snap_R) =
              simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.handleP tStepGq c_R_h0) >>= F_hdl_H := by
            dsimp only [tailComp]; rw [hExecAQ, hQSubEq]
            change simulateQ (restrictHonest honestW')
              ((evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP tStepGq snap_R
                  (ws.game.encQ gq) >>= fun pH =>
                runRAMHandleLoop _ _ _ _ _ _ (k_raw (ws.game.decR gq pH.1)) (Q_A - (c_A.queries + 1)) pH.2) >>= _) = _
            rw [bind_assoc, hGameEnc, evalRAMPhase_eq_ramExec_bind hLoadRH, bind_assoc, simulateQ_bind]
            exact bind_congr fun o => by cases o <;> simp [F_hdl_H, F_hdl_raw]
          rw [hTailQ]
          have hNP_hdl : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt W P.w R.handleP tStepGq (qKind k₀) P.bankSize ansW_halt
              (fun s => ∀ a ∈ s, a < P.bankSize)
              (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧
                BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
                Inv_loop (Q_A - (c_A.queries + 1)) rem' σ) tStepGq c_R_h0 :=
            np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadRH (fun _ _ hp => hp.1) fun o' ho' => by
              rw [← hGameEnc] at ho'; obtain ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩ := hHdlPhase o' ho'
              exact ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩
          refine relocProg_exec_obs_honest K_L F_hdl_H
            (support (simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.handleP tStepGq c_R_h0)))
            hw (by omega) hBankFit hMode (hpHdlEq ▸ hSegHdl)
            (fun hF hpR hRg hD => hQLenR R.handleP (Or.inr (Or.inl rfl)) hF hpR hRg hD)
            hNP_hdl hFitsRH0 hRelH0 (by rw [hpcH0, hpcRH0]; simp [relocOff]) (by omega) Set.Subset.rfl
            (fun j hj => by have hCj := hCapRem j hj; rw [hTailQ] at hCj; rwa [hCapH0 j, hCapSt j])
            fun out_R c_R_hEnd c_exH hMemHdl hpcExH _ _ htREndH hqREndH ⟨_, hEncPair, hInvNext⟩
              hFitsRH1 hRelH1 hOutEqH hOB1H hOB2H hTExH hTcExH hMExH hPExH hCapExH => ?_
          let snap_R' : RAMSnapshot R.r := ⟨c_R_hEnd.data, c_R_hEnd.touched⟩
          obtain ⟨_, hOutRLenLe, hIHNext⟩ := hStepHonest (Q_A - (c_A.queries + 1)) rem snap_R gq (hQSubEq ▸ hIHS) hPosRem hGqLen
            (out_R, snap_R') (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ (by
              rw [supportHonest, hGameEnc, evalRAMPhase_eq_ramExec_bind hLoadRH, simulateQ_bind, mem_support_bind_iff]
              exact ⟨some (out_R, c_R_hEnd), hMemHdl, by simp [snap_R']⟩))
          obtain ⟨ans_eff, c_L', hShortEff, hAnsEq, hsQPost, hAdvRel', _, _, hCapPost, htL'⟩ :=
            qPost_exec_of_reloc_at P (W := W) (maxTime := T_L) hLay hMaxAnsFit hFbSpec hkSite hSiteEq hEncPair
              hRelA hMemSt hAOutSt hRetSt hRgSt hAbH0 hWH0 hStgH0 hALenH0 hAOutH0 hRetH0 hUnpStgH0 hRegsAH0 hMemAH0
              hGqLen hpcExH hRelH1 hOutEqH hOB1H hOB2H hTcExH hMExH hPExH
              (fun ans hSh => by obtain ⟨h1, h2, _, h4, _⟩ := hPostQA ans hSh; exact ⟨h1, h2, h4⟩) (by omega)
          have rfl_ans : ans_eff = ws.game.decR gq out_R := hAnsEq hOutRLenLe; subst rfl_ans; rw [hsQPost]
          have hFHdlEq : F_hdl_H (some (out_R, c_R_hEnd)) =
              simulateQ (restrictHonest honestW') (tailComp (nextCA (ws.game.decR gq out_R)) snap_R') := by
            dsimp only [F_hdl_H, F_hdl_raw, tailComp, snap_R']; rw [hkRawEq _ hShortEff]
          rw [hFHdlEq]
          obtain ⟨hF1, hF2, hTA', _, hHA_eff⟩ := hPostQA _ hShortEff
          exact ih (nextCA (ws.game.decR gq out_R)) c_L' snap_R' rem' hHA_eff (hCanonNext _ hShortEff hF1 hF2 hTA')
            (hQBNext _ hShortEff) hFitsRH1 hInvNext hIHNext hAdvRel'
            (fun j hj => by have hCj := hCapExH j hj; rw [hFHdlEq] at hCj; rwa [hCapPost j]) (by dsimp [nextCA]; omega)
        · obtain ⟨b, remB, hDecB⟩ := hPostA
          have hExecAHalt : K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A = pure b := by
            rw [ramExec_step P.w P.p_A T_A c_A (by omega), hSW, pure_bind, map_pure]; dsimp [K_A, decodeOrDefault]; rw [hDecB]
          obtain ⟨c_h, hsHStub, hpcH, hMemH, _, hTcH, htH, hAPtrH, hALenH, hRgH⟩ := hStubH (by omega)
          have hCapH : ∀ j : Fin 4, c_h.data.regs (capReg j) = c_L.data.regs (capReg j) := fun j =>
            hRgH (capReg j) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨capReg_ne_sys_hi (by decide) (by decide) j, capReg_ne_sys_hi (by decide) (by decide) j⟩)
          obtain ⟨c_fin0, c_R_fin0, hLoadRF, hFitsRF0, hsBool, hpcFin0, hpcRF0, htRF0, hqRF0,
            hRelF0, hAbF0, _, _, hCapF0, htF0⟩ :=
            hHandler_exec_of_advRel P (W := W) (maxTime := T_L) hLay hFb hFitsS hDecB hOutDef hHRange
              hRelA hpcH hMemH hTcH hAPtrH hALenH hUnpL hRgH (by omega)
          rw [hsHStub, hsBool]
          let F_fin_H : Option (List Bool × RAMCfg R.r) → OracleComp (unifSpec + specHonest W honestW') Out := fun o =>
            match o with | some (out, _) => pure (decodeOrDefault dOut out) | none => pure (decodeOrDefault dOut [])
          have hTailFin : simulateQ (restrictHonest honestW') (tailComp c_A snap_R) =
              simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.finishP R.tFin c_R_fin0) >>= F_fin_H := by
            dsimp only [tailComp]; rw [hExecAHalt]
            change simulateQ (restrictHonest honestW') (evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap_R
              (ws.cAOut.encode b) >>= fun outP => pure (ws.cOut.decodeOut outP.1)) = _
            rw [hWireAOut, hWireOut, evalRAMPhase_eq_ramExec_bind hLoadRF, bind_assoc, simulateQ_bind]
            exact bind_congr fun o => by cases o <;> simp [F_fin_H]
          rw [hTailFin]
          have hNP_fin : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt W P.w R.finishP R.tFin qFin P.bankSize
              ansW_halt (fun s => ∀ a ∈ s, a < P.bankSize)
              (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
              R.tFin c_R_fin0 :=
            np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadRF (fun _ _ hp => hp.1) fun o' ho' => by
              obtain ⟨out, c, rfl, ht, hq, hlt, hDecY⟩ := hFinH (Q_A - c_A.queries) rem snap_R b hInvS o' ho'
              exact ⟨out, c, rfl, ht, hq, hlt, hDecY⟩
          refine relocProg_exec_obs_honest K_L F_fin_H
            (support (simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.finishP R.tFin c_R_fin0)))
            hw (by omega) hBankFit hMode (hpFinEq ▸ hSegFin)
            (fun hF hpR hRg hD => hQLenR R.finishP (Or.inr (Or.inr rfl)) hF hpR hRg hD)
            hNP_fin hFitsRF0 hRelF0 (by rw [hpcFin0, hpcRF0]; simp [relocOff]) (by omega) Set.Subset.rfl
            (fun j hj => by have hCj := hCapRem j hj; rw [hTailFin] at hCj; rwa [hCapF0 j, hCapH j])
            fun out_fin _ c_exF _ hpcExF _ _ _ hqREndF _ _ _ hOutEqF hOB1F hOB2F hTExF hTcExF hMExF hPExF _ => ?_
          obtain ⟨c_end, hExFin, _, _, _⟩ := P.finExit_exec (W := W) (maxTime := T_L) hLay hFb c_exF out_fin
            hpcExF hOutEqF hOB1F hOB2F (presAbort P hLay hAbF0 hTcExF hMExF hPExF).touched_lt (by omega)
          rw [hExFin, simulateQ_pure, map_pure]
  have hFInitEq : F_init_H (some (out₀, c_R_initEnd)) = simulateQ (restrictHonest honestW') (tailComp c_A₀ snap₀) := by
    dsimp [F_init_H, F_init_raw, tailComp, snap₀]; rw [hqA₀, Nat.sub_zero, hoa_RAM_eq]
  rw [hFInitEq]
  exact hAdvObs T_A c_A₀ c_L0 snap₀ counts hHaltsA₀ hCanonA₀ hQB_A₀ hFitsR1
    (by rw [hqA₀, Nat.sub_zero]; exact hInv0) (by rw [hqA₀, Nat.sub_zero]; exact hIH0) hAdvRel0
    (fun j hj => by have hCj := hCapEx0 j hj; rwa [hFInitEq] at hCj)
    (by have htL0_eq : c_L0.time = c_ex0.time + 1 := rfl; simp only [hqA₀, htA₀, Nat.sub_zero]; rw [htL0_eq]; omega)

end Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At
