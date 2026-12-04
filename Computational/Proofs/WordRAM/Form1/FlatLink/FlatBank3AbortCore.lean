/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocPhaseBitsTight, rChain appear in public signatures
public import Computational.Specifications.Composition.AbstractInSec -- proof-setup: allow-public-import BhGA, MPrimGA, ModelPrimBundle, simMPrimAdv, KeyIndQuery, QueryBudget, QueryBounded, KeyIndAdversary, Setup, keyIndSpec, bhQueryKind appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat 2-Stage Bank-`0..3` Catch-C Abort & 6-Cap Coroutine Core (`FlatBank3AbortCore`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Constructs the Catch-C abort-aware, per-kind-guarded, 6-cap-enforced Bank-`0..3` flat 2-stage
program `FB3AParams.prog` linking `p_A` (Bank `0`), `R₁` (Bank `1`, `relocCallUnit2`), and `R₂`
(Bank `2`, hybrid MPrim fast-path + shared `KeyIndQuery` 5-cap Hub `relocR2Unit`), with scratch
slots in Bank `3` (`< 4 * 2 ^ (w - 4)`).

1. **§1. `KeyIndQuery` / `BhG` Bit-Mask Classification & `DecodeEncodeLenLe (KeyIndQuery S)`.**
2. **§2. Hybrid `relocR2Unit` (`+13` steps on `MPrimGA`, shared 5-cap Hub on `KeyIndQuery`),
   `FB3AParams.prog`, `ProgAt` extraction, & tight `< immCapC` description-bit bound
   (`≤ 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000`).**
3. **§3. Unconditional Syntactic 6-Cap `QueryBounded (KeyIndAdversary S) b_ki`,
   `AllGameQueriesFit n_ki`, and `MPrimGA`/`KeyInd` `IsQueryBoundP` (`queryBounded_and_fit_prog`).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMStep bitsToNat evalOracleRAM
  instBitCodecAddOracleSigma instBitCodecBool instBitCodecFin instBitCodecList instBitCodecNat
  instBitCodecOption instBitCodecProd instBitCodecSingleOracleSigma instBitCodecSum
  instBitCodecUnit natFieldBits packBits ramInstrBits ramLoad ramProgramBits ramStepWithin
  unpackWords wordsFor)
open _root_.SignalPqxdh (Bytes HandshakeHdr KeyIndAdversary KeyIndQuery PreKeyBundleInput
  QueryBounded QueryBudget SessionId Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery keyIndSpec primImpl)
open _root_.SignalPqxdh.NativeCodecs (dec enc instBitCodecHandshakeHdr instBitCodecKeyIndQuery
  instBitCodecPreKeyBundleInput instBitCodecSessionId instBitCodecUInt32)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle simMPrimAdv)
open SessionPrim (sessPrimImpl)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allGameQueriesFit_of_allQ allQ_bind
  allQ_liftM_probComp allQ_pure allQ_query allQ_simulateQ)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt binTreeAux
  binTreeAux_exec binTreeAux_length_le isQueryBoundP_evalOracleRAM_of_cfgBudget
  isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow natFieldBits_mono ramExec
  ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (DecodeEncodeLenLe RAMDataFits capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys concatPackToACode concatPackToACode_length
  decodeEncodeLenLe_bitVec decodeEncodeLenLe_fin decodeEncodeLenLe_list decodeEncodeLenLe_nat
  decodeEncodeLenLe_of_via decodeEncodeLenLe_option decodeEncodeLenLe_prod decodeEncodeLenLe_uint8
  fA fA_injective fR fR_injective fR_ne_fA linkRegs natFieldBits_pos_two packBits_nil queryAddrPre
  queryAddrPre_length ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin
  ramInstrBits_ge_six ramLoadAtBankCode ramLoadAtBankCode_length regALen regAOut regAPtr regBank
  regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero relocHaltCode relocHaltCode_length streamAppendCode streamAppendCode_length
  sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_getElem unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  advDispFuel advHaltSitesAux advQuerySitesAux binTreeAux_progAllowed compileAdvUnit
  compileAdvUnit_length_le compileAdvUnit_progAllowed mapCond
  progAllowed_append progAllowed_cons progAllowed_nil ramLoadAtBankCode_progAllowed
  streamAppendCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallQStub compileCallQStubsAux concatPackToACode_progAllowed extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed idxTableCode idxTableCode_length
  idxTableCode_progAllowed loadBoolAtBankCode loadBoolAtBankCode_length
  loadBoolAtBankCode_progAllowed qRouter2Code regHubCaller wordShiftLeft1Code
  wordShiftLeft1Code_length wordShiftLeft1Code_progAllowed wordShiftRight1PackCode
  wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_fR regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (InstrSmallC ProgSmallC bankSz
  concatPackToACode_progSmallC embStage embStage_injective extractBoolBitCode_progSmallC hrChain
  idxTableCode_progSmallC immCapC loadBoolAtBankCode_progSmallC progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC ramLoadAtBankCode_progSmallC regAdvSaveOut regAdvSaveQLen
  regAdvSaveRet regSmall_fR_chain sBit sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet
  streamAppendCode_progSmallC wordShiftLeft1Code_progSmallC wordShiftRight1PackCode_progSmallC)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (binTreeAux_length_of_eq_len callDispLeaves2
  compileCallBodyAux2 compileCallInstr2 relocCallDispPC2 relocCallUnit2 relocCallUnit2_length_le)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank stagePhaseRouterCode
  stagePhaseRouterCode_length stagePhaseRouterCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocCallUnit2_instrSum_le_sites_immCapC
  relocPhaseBitsTight relocTransducer1BitsTight)

/-! ## §1. `DecodeEncodeLenLe (KeyIndQuery S)` & `w ≥ 12` Bit-Mask Classification -/

section KeyIndQueryMasks

private theorem decodeEncodeLenLe_uint32 : DecodeEncodeLenLe UInt32 :=
  decodeEncodeLenLe_of_via UInt32.toBitVec UInt32.ofBitVec (fun _ => rfl)
    (decodeEncodeLenLe_bitVec 32)

private theorem decodeEncodeLenLe_bytes : DecodeEncodeLenLe Bytes :=
  decodeEncodeLenLe_list decodeEncodeLenLe_uint8

private theorem decodeEncodeLenLe_preKeyBundleInput : DecodeEncodeLenLe PreKeyBundleInput := by
  intro bs rem x h
  change (instBitCodecPreKeyBundleInput).decode bs = some (x, rem) at h
  unfold instBitCodecPreKeyBundleInput at h
  simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, ⟨_, _⟩, h4, ⟨_, _⟩, h5, ⟨_, _⟩, h6, ⟨_, _⟩, h7, ⟨_, _⟩, h8, rfl, rfl⟩
  have := decodeEncodeLenLe_bytes h1; have := decodeEncodeLenLe_uint32 h2; have := decodeEncodeLenLe_bytes h3
  have := decodeEncodeLenLe_bytes h4
  have := (decodeEncodeLenLe_option (decodeEncodeLenLe_prod decodeEncodeLenLe_uint32 decodeEncodeLenLe_bytes)) h5
  have := decodeEncodeLenLe_uint32 h6; have := decodeEncodeLenLe_bytes h7; have := decodeEncodeLenLe_bytes h8
  simp only [BitCodec.encode, enc, List.length_append] at *; omega

private theorem decodeEncodeLenLe_handshakeHdr : DecodeEncodeLenLe HandshakeHdr := by
  intro bs rem x h
  change (instBitCodecHandshakeHdr).decode bs = some (x, rem) at h
  unfold instBitCodecHandshakeHdr at h
  simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, ⟨_, _⟩, h4, ⟨_, _⟩, h5, ⟨_, _⟩, h6, rfl, rfl⟩
  have := decodeEncodeLenLe_bytes h1; have := decodeEncodeLenLe_bytes h2; have := decodeEncodeLenLe_uint32 h3
  have := (decodeEncodeLenLe_option decodeEncodeLenLe_uint32) h4
  have := decodeEncodeLenLe_uint32 h5; have := decodeEncodeLenLe_bytes h6
  simp only [BitCodec.encode, enc, List.length_append] at *; omega

private theorem decodeEncodeLenLe_sessionId (S : Setup) : DecodeEncodeLenLe (SessionId S) := by
  intro bs rem x h
  change (instBitCodecSessionId S).decode bs = some (x, rem) at h
  unfold instBitCodecSessionId at h; simp only [Bind.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨t, r0⟩, ht, h⟩; have lt := decodeEncodeLenLe_nat ht
  rcases t with _ | _ | _ | _ | t <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_send_opk h2; simp only [BitCodec.encode, enc, List.length_append] at *; omega
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_send_no_opk h2; simp only [BitCodec.encode, enc, List.length_append, Nat.reduceAdd] at *; omega
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_recv h2; have := decodeEncodeLenLe_fin S.N_opk h3; simp only [BitCodec.encode, enc, List.length_append, Nat.reduceAdd] at *; omega
  · rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩
    have := decodeEncodeLenLe_fin S.N_id h1; have := decodeEncodeLenLe_fin S.N_recv h2; have := decodeEncodeLenLe_fin S.N_no_opk h3; simp only [BitCodec.encode, enc, List.length_append, Nat.reduceAdd] at *; omega
  · simp at h

theorem decodeEncodeLenLe_keyIndQuery (S : Setup) : DecodeEncodeLenLe (KeyIndQuery S) := by
  intro bs rem x h
  change (instBitCodecKeyIndQuery S).decode bs = some (x, rem) at h
  unfold instBitCodecKeyIndQuery at h; simp only [Bind.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨t, r0⟩, ht, h⟩; have lt := decodeEncodeLenLe_nat ht
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first
    | (simp at h; done)
    | (rcases h with ⟨rfl, rfl⟩; exact lt)
    | (rcases h with ⟨⟨_, _⟩, h1, rfl, rfl⟩
       first | (have := decodeEncodeLenLe_fin _ h1) | (have := decodeEncodeLenLe_sessionId S h1) | (have := decodeEncodeLenLe_bytes h1)
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)
    | (rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩
       have := decodeEncodeLenLe_fin _ h1; have := decodeEncodeLenLe_fin _ h2
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)
    | (rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩
       have := decodeEncodeLenLe_fin _ h1; have := decodeEncodeLenLe_fin _ h2
       first | (have := decodeEncodeLenLe_fin _ h3) | (have := decodeEncodeLenLe_preKeyBundleInput h3)
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)
    | (rcases h with ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, ⟨_, _⟩, h4, rfl, rfl⟩
       have := decodeEncodeLenLe_fin _ h1; have := decodeEncodeLenLe_fin _ h2
       have := decodeEncodeLenLe_fin _ h3; have := decodeEncodeLenLe_handshakeHdr h4
       simp only [BitCodec.encode, enc, List.length_append] at *; (try simp only [Nat.reduceAdd] at *); omega)

/-- 4-way partition of `KeyIndQuery S`: Send (`0`), Recv (`1`), RO (`2`), OtherOnline (`3`). -/
@[expose] def kiSubCls {S : Setup} : KeyIndQuery S → Fin 4
  | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => 0
  | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ => 1
  | .roQuery _ => 2
  | _ => 3

private theorem and_eq_iff_testBit_lt {w0 M V K : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K) :
    w0 &&& M = V ↔ ∀ i : Fin K, (w0.testBit i.val && M.testBit i.val) = V.testBit i.val := by
  constructor
  · rintro rfl i; exact (Nat.testBit_and w0 M i.val).symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < K
    · rw [Nat.testBit_and]; exact h ⟨j, hj⟩
    · have hpow : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hV hpow), Bool.and_false]

private theorem testBit_mem_of_unpackWords_eq {w : ℕ} {mem : ℕ → ℕ} {addr len i : ℕ}
    {bs : List Bool} (hbs : unpackWords w mem addr len = bs) (hiw : i < w)
    (hil : i < bs.length) :
    (mem addr).testBit i = bs[i] := by
  have hw0 : 0 < w := by omega
  have hlen : (unpackWords w mem addr len).length = len := unpackWords_length hw0 mem addr len
  have hil' : i < len := by rw [← hlen, hbs]; exact hil
  have hget : (unpackWords w mem addr len)[i]'(by rw [hlen]; exact hil') = bs[i] := by simp [hbs]
  rw [unpackWords_getElem hw0 mem addr len i hil', Nat.div_eq_of_lt hiw, Nat.add_zero,
    Nat.mod_eq_of_lt hiw] at hget
  exact hget

private theorem mask_ne_of_bit_false {w0 M V K idx : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K)
    (hidx : idx < K) (hb : w0.testBit idx = false) (hMV : V.testBit idx = true) :
    w0 &&& M ≠ V := by
  intro h; have ht := (and_eq_iff_testBit_lt hM hV).1 h ⟨idx, hidx⟩
  rw [hb, Bool.false_and, hMV] at ht; exact Bool.false_ne_true ht

private theorem mask_ne_of_bit_true {w0 M V K idx : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K)
    (hidx : idx < K) (hb : w0.testBit idx = true) (hMb : M.testBit idx = true)
    (hVb : V.testBit idx = false) :
    w0 &&& M ≠ V := by
  intro h; have ht := (and_eq_iff_testBit_lt hM hV).1 h ⟨idx, hidx⟩
  rw [hb, hMb, Bool.and_self, hVb] at ht; exact Bool.noConfusion ht

private theorem mask_ne_of_pfx_mismatch {w addr len K M V : ℕ} {mem : ℕ → ℕ} {pfx rest : List Bool}
    (hLw : pfx.length ≤ w) (hM : M < 2 ^ K) (hV : V < 2 ^ K)
    (hbs : unpackWords w mem addr len = pfx ++ rest)
    (hBad : ((List.range pfx.length).any fun i =>
      decide (i < K) && ((pfx[i]?.getD false && M.testBit i) != V.testBit i)) = true) :
    mem addr &&& M ≠ V := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hBad
  obtain ⟨i, hi, hiK, hne⟩ := hBad
  intro hEq
  have ht := (and_eq_iff_testBit_lt hM hV).1 hEq ⟨i, hiK⟩
  have htb := testBit_mem_of_unpackWords_eq hbs (i := i) (by omega) (by simp; omega)
  rw [List.getElem_append_left hi] at htb
  rw [List.getElem?_eq_getElem hi] at hne
  exact hne (by simpa [htb] using ht)

/-- Every canonical `true :: BitCodec.encode kq` (`11 ≤ w`) avoids both non-canonical frame masks. -/
theorem canon_ki_masks_ok {S : Setup} {w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 11 ≤ w) (kq : KeyIndQuery S)
    (hbs : unpackWords w mem addr len = true :: BitCodec.encode kq) :
    mem addr &&& 682 ≠ 682 ∧ mem addr &&& 426 ≠ 170 := by
  have hOne : ∀ (pfx rest : List Bool), pfx.length ≤ 11 →
      unpackWords w mem addr len = pfx ++ rest →
      ((List.range pfx.length).any fun i =>
        decide (i < 10) && ((pfx[i]?.getD false && (682 : ℕ).testBit i) != (682 : ℕ).testBit i)) = true →
      ((List.range pfx.length).any fun i =>
        decide (i < 9) && ((pfx[i]?.getD false && (426 : ℕ).testBit i) != (170 : ℕ).testBit i)) = true →
      mem addr &&& 682 ≠ 682 ∧ mem addr &&& 426 ≠ 170 := fun pfx rest hL hU h1 h2 =>
    ⟨mask_ne_of_pfx_mismatch (K := 10) (by omega) (by decide) (by decide) hU h1,
     mask_ne_of_pfx_mismatch (K := 9) (by omega) (by decide) (by decide) hU h2⟩
  cases kq with
  | initPrin _ => exact hOne [true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits] using hbs) rfl rfl
  | corruptIK _ => exact hOne [true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits] using hbs) rfl rfl
  | genSPK _ _ => exact hOne [true, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | genOPK _ _ _ => exact hOne [true, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | initiateOPK _ _ _ => exact hOne [true, true, false, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | initiateNoOPK _ _ _ => exact hOne [true, true, true, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | acceptOPK _ _ _ _ => exact hOne [true, true, false, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | acceptNoOPK _ _ _ _ => exact hOne [true, true, true, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | testSession _ => exact hOne [true, true, false, true, false, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | roQuery _ => exact hOne [true, true, true, true, false, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | revealDhSecrets => exact hOne [true, true, false, true, true, true, false, true, true, false, false] [] (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | revealSessionKey _ => exact hOne [true, true, true, true, true, true, false, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | registerKey _ => exact hOne [true, true, false, true, false, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl
  | revealSpkSk _ _ => exact hOne [true, true, true, true, false, true, true, true, true, false, false] _ (by decide) (by simpa [BitCodec.encode, enc, MainSecurity.natToBits, List.append_assoc] using hbs) rfl rfl

private theorem decodeFramedBits_shape :
    ∀ {rest tail bits : List Bool},
      instBitCodecNat.decodeFramedBits rest = some (bits, tail) →
      rest = (bits.flatMap fun b => [true, b]) ++ [false, false] ++ tail
  | [], _, _, h => by simp [instBitCodecNat.decodeFramedBits] at h
  | [b], _, _, h => by cases b <;> simp [instBitCodecNat.decodeFramedBits] at h
  | false :: false :: r, tail, bits, h => by
      simp only [instBitCodecNat.decodeFramedBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | false :: true :: r, _, _, h => by simp [instBitCodecNat.decodeFramedBits] at h
  | true :: b :: r, tail, bits, h => by
      simp only [instBitCodecNat.decodeFramedBits, Option.map_eq_some_iff] at h
      obtain ⟨⟨acc, tl⟩, hsub, heq⟩ := h
      cases heq
      rw [decodeFramedBits_shape hsub]
      simp [List.append_assoc]

private theorem ki_decode_tag_eq {S : Setup} {rest rem : List Bool} {kq : KeyIndQuery S}
    (hDec : BitCodec.decode (α := KeyIndQuery S) rest = some (kq, rem)) :
    ∃ (bits tail : List Bool),
      instBitCodecNat.decodeFramedBits rest = some (bits, tail) ∧
      ((bitsToNat bits = 4 ∨ bitsToNat bits = 5) ↔ kiSubCls kq = 0) ∧
      ((bitsToNat bits = 6 ∨ bitsToNat bits = 7) ↔ kiSubCls kq = 1) ∧
      (bitsToNat bits = 9 ↔ kiSubCls kq = 2) := by
  change (instBitCodecKeyIndQuery S).decode rest = some (kq, rem) at hDec
  unfold instBitCodecKeyIndQuery at hDec; dsimp only [dec] at hDec
  rcases hNat : BitCodec.decode (α := Nat) rest with _ | ⟨t, r0⟩
  · rw [hNat] at hDec; simp at hDec
  · rw [hNat] at hDec
    simp only [BitCodec.decode, Option.map_eq_some_iff] at hNat
    obtain ⟨⟨bits, tail⟩, hfr, hteq⟩ := hNat
    injection hteq with hbt hr0
    refine ⟨bits, tail, hfr, ?_⟩
    rw [hbt]
    simp only [Bind.bind, Option.bind_eq_some_iff] at hDec
    rcases hDec with ⟨⟨t', r0'⟩, ht', hDec⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at ht'
    rcases ht' with ⟨rfl, rfl⟩
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hDec
    all_goals first
      | (exfalso; exact hDec)
      | (rcases hDec with ⟨rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])
      | (rcases hDec with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, rfl, _⟩; simp [kiSubCls])

/-- Exact `w ≥ 11` bit-mask classification for any decoded `.inr kq` buffer passing
`w0 &&& 682 ≠ 682` and `w0 &&& 426 ≠ 170`. -/
theorem ki_mask_classify {α : Type} [BitCodec α] {S : Setup} {w : ℕ} {mem : ℕ → ℕ}
    {addr len : ℕ} {kq : KeyIndQuery S} {rem : List Bool}
    (hw : 11 ≤ w)
    (hDec : BitCodec.decode (α := α ⊕ KeyIndQuery S) (unpackWords w mem addr len) =
      some (.inr kq, rem))
    (h682 : mem addr &&& 682 ≠ 682)
    (h426 : mem addr &&& 426 ≠ 170) :
    (mem addr &&& 2047 = 431 ↔ kiSubCls kq = 2) ∧
    (mem addr &&& 507 = 107 ↔ kiSubCls kq = 0) ∧
    (mem addr &&& 507 = 123 ↔ kiSubCls kq = 1) := by
  rcases hbs : unpackWords w mem addr len with _ | ⟨b0, rest⟩
  · rw [hbs] at hDec; simp [BitCodec.decode] at hDec
  cases b0
  · rw [hbs] at hDec; simp [BitCodec.decode] at hDec
  rw [hbs] at hDec
  change ((BitCodec.decode (α := KeyIndQuery S) rest).map fun (b, tail) => (Sum.inr b, tail)) =
    some (.inr kq, rem) at hDec
  rw [Option.map_eq_some_iff] at hDec
  obtain ⟨⟨kq', rem'⟩, hSub, heq⟩ := hDec
  cases heq
  obtain ⟨bits, tail, hfr, hSend, hRecv, hRo⟩ := ki_decode_tag_eq hSub
  have hshape := decodeFramedBits_shape hfr
  subst hshape
  rw [← hRo, ← hSend, ← hRecv]
  have bitAt := fun (i : ℕ) (hiw : i < w)
      (hil : i < (true :: (((bits.flatMap fun b => [true, b]) ++ [false, false]) ++ tail)).length) =>
    testBit_mem_of_unpackWords_eq hbs hiw hil
  rcases bits with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, restB⟩⟩⟩⟩⟩
  · have h1 : (mem addr).testBit 1 = false := by simpa using bitAt 1 (by omega) (by simp)
    exact ⟨⟨fun h => absurd h (mask_ne_of_bit_false (K := 11) (by decide) (by decide) (by decide) h1 (by decide)), fun h => by simp [bitsToNat] at h⟩,
           ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) (by decide) h1 (by decide)), fun h => by simp [bitsToNat] at h⟩,
           ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) (by decide) h1 (by decide)), fun h => by simp [bitsToNat] at h⟩⟩
  · have h3 : (mem addr).testBit 3 = false := by simpa using bitAt 3 (by omega) (by simp)
    exact ⟨⟨fun h => absurd h (mask_ne_of_bit_false (K := 11) (by decide) (by decide) (by decide) h3 (by decide)), fun h => by cases c0 <;> simp [bitsToNat] at h⟩,
           ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) (by decide) h3 (by decide)), fun h => by cases c0 <;> simp [bitsToNat] at h⟩,
           ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) (by decide) h3 (by decide)), fun h => by cases c0 <;> simp [bitsToNat] at h⟩⟩
  · have h5 : (mem addr).testBit 5 = false := by simpa using bitAt 5 (by omega) (by simp)
    exact ⟨⟨fun h => absurd h (mask_ne_of_bit_false (K := 11) (by decide) (by decide) (by decide) h5 (by decide)),
            fun h => by cases c0 <;> cases c1 <;> simp [bitsToNat] at h⟩,
           ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) (by decide) h5 (by decide)),
            fun h => by cases c0 <;> cases c1 <;> simp [bitsToNat] at h⟩,
           ⟨fun h => absurd h (mask_ne_of_bit_false (K := 9) (by decide) (by decide) (by decide) h5 (by decide)),
            fun h => by cases c0 <;> cases c1 <;> simp [bitsToNat] at h⟩⟩
  · have b0 : (mem addr).testBit 0 = true := by simpa using bitAt 0 (by omega) (by simp)
    have b1 : (mem addr).testBit 1 = true := by simpa using bitAt 1 (by omega) (by simp)
    have b2 : (mem addr).testBit 2 = c0 := by simpa using bitAt 2 (by omega) (by simp)
    have b3 : (mem addr).testBit 3 = true := by simpa using bitAt 3 (by omega) (by simp)
    have b4 : (mem addr).testBit 4 = c1 := by simpa using bitAt 4 (by omega) (by simp)
    have b5 : (mem addr).testBit 5 = true := by simpa using bitAt 5 (by omega) (by simp)
    have b6 : (mem addr).testBit 6 = c2 := by simpa using bitAt 6 (by omega) (by simp)
    have b7 : (mem addr).testBit 7 = false := by simpa using bitAt 7 (by omega) (by simp)
    have b8 : (mem addr).testBit 8 = false := by simpa using bitAt 8 (by omega) (by simp)
    exact ⟨⟨fun h => absurd h (mask_ne_of_bit_false (K := 11) (by decide) (by decide) (by decide) b7 (by decide)),
            fun h => by cases c0 <;> cases c1 <;> cases c2 <;> simp [bitsToNat] at h⟩,
      by rw [and_eq_iff_testBit_lt (K := 9) (by decide) (by decide)]
         cases c0 <;> cases c1 <;> cases c2 <;> simp only [bitsToNat] <;>
         constructor <;> intro h
         all_goals first
           | decide
           | (exfalso; simp at h; done)
           | (exfalso; have := h ⟨4, by decide⟩; simp [b4] at this; revert this; decide)
           | (exfalso; have := h ⟨6, by decide⟩; simp [b6] at this; revert this; decide)
           | (intro i; fin_cases i <;> simp [b0, b1, b2, b3, b4, b5, b6, b7, b8] <;> decide),
      by rw [and_eq_iff_testBit_lt (K := 9) (by decide) (by decide)]
         cases c0 <;> cases c1 <;> cases c2 <;> simp only [bitsToNat] <;>
         constructor <;> intro h
         all_goals first
           | decide
           | (exfalso; simp at h; done)
           | (exfalso; have := h ⟨4, by decide⟩; simp [b4] at this; revert this; decide)
           | (exfalso; have := h ⟨6, by decide⟩; simp [b6] at this; revert this; decide)
           | (intro i; fin_cases i <;> simp [b0, b1, b2, b3, b4, b5, b6, b7, b8] <;> decide)⟩
  · have b0 : (mem addr).testBit 0 = true := by simpa using bitAt 0 (by omega) (by simp)
    have b1 : (mem addr).testBit 1 = true := by simpa using bitAt 1 (by omega) (by simp)
    have b2 : (mem addr).testBit 2 = c0 := by simpa using bitAt 2 (by omega) (by simp)
    have b3 : (mem addr).testBit 3 = true := by simpa using bitAt 3 (by omega) (by simp)
    have b4 : (mem addr).testBit 4 = c1 := by simpa using bitAt 4 (by omega) (by simp)
    have b5 : (mem addr).testBit 5 = true := by simpa using bitAt 5 (by omega) (by simp)
    have b6 : (mem addr).testBit 6 = c2 := by simpa using bitAt 6 (by omega) (by simp)
    have b7 : (mem addr).testBit 7 = true := by simpa using bitAt 7 (by omega) (by simp)
    have b8 : (mem addr).testBit 8 = c3 := by simpa using bitAt 8 (by omega) (by simp)
    have b9 : (mem addr).testBit 9 = false := by simpa using bitAt 9 (by omega) (by simp)
    have b10 : (mem addr).testBit 10 = false := by simpa using bitAt 10 (by omega) (by simp)
    have hc3 : c3 = true := by
      cases c3
      · exfalso; apply h426; rw [and_eq_iff_testBit_lt (K := 9) (by decide) (by decide)]
        intro i; fin_cases i <;> (try cases c0) <;> (try cases c1) <;> (try cases c2) <;>
          simp [b0, b1, b2, b3, b4, b5, b6, b7, b8] <;> decide
      · rfl
    subst hc3
    exact ⟨by rw [and_eq_iff_testBit_lt (K := 11) (by decide) (by decide)]
              cases c0 <;> cases c1 <;> cases c2 <;> simp only [bitsToNat] <;>
              constructor <;> intro h
              all_goals first
                | decide
                | (exfalso; simp at h; done)
                | (exfalso; have := h ⟨2, by decide⟩; simp [b2] at this; revert this; decide)
                | (exfalso; have := h ⟨4, by decide⟩; simp [b4] at this; revert this; decide)
                | (exfalso; have := h ⟨6, by decide⟩; simp [b6] at this; revert this; decide)
                | (intro i; fin_cases i <;> simp [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] <;> decide),
      ⟨fun h => absurd h (mask_ne_of_bit_true (K := 9) (by decide) (by decide) (by decide) b7 (by decide) (by decide)),
       fun h => by cases c0 <;> cases c1 <;> cases c2 <;> simp [bitsToNat] at h⟩,
      ⟨fun h => absurd h (mask_ne_of_bit_true (K := 9) (by decide) (by decide) (by decide) b7 (by decide) (by decide)),
       fun h => by cases c0 <;> cases c1 <;> cases c2 <;> simp [bitsToNat] at h⟩⟩
  · exfalso; apply h682
    have b1 : (mem addr).testBit 1 = true := by simpa using bitAt 1 (by omega) (by simp)
    have b3 : (mem addr).testBit 3 = true := by simpa using bitAt 3 (by omega) (by simp)
    have b5 : (mem addr).testBit 5 = true := by simpa using bitAt 5 (by omega) (by simp)
    have b7 : (mem addr).testBit 7 = true := by simpa using bitAt 7 (by omega) (by simp)
    have b9 : (mem addr).testBit 9 = true := by simpa using bitAt 9 (by omega) (by simp)
    rw [and_eq_iff_testBit_lt (K := 10) (by decide) (by decide)]
    intro i; fin_cases i <;> simp [b1, b3, b5, b7, b9] <;> first | decide | (intro h; exact absurd h (by decide))

/-- Exact `w ≥ 12` bit-mask classification of `bhQueryKind gq = 1` on canonical `BhGA S ℓ` queries. -/
theorem bhQueryKind_mask_iff {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) (gq : (BhGA S ℓ).Domain)
    (hbs : unpackWords w mem addr len = BitCodec.encode gq) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 :=
  Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker.bhQueryKind_mask_iff hw gq hbs

end KeyIndQueryMasks

/-! ## §2. Bank-`0..3` Guard Registers, `relocR2Unit`, `FB3AParams`, & Tight Description Bits -/

section ProgramLayout

/-- Bank-`0..3` scratch geometry (`w ∈ [64, 192]`, `8 * slotWords ≤ bankSz w`). -/
structure FB3AGeom (w slotWords : ℕ) : Prop where
  hw_lo : 64 ≤ w
  hw_hi : w ≤ 192
  hSlot_lo : 4 ≤ slotWords
  hSlot_fit : 8 * slotWords ≤ bankSz w

theorem FB3AGeom.pow_eq {w slotWords : ℕ} (G : FB3AGeom w slotWords) :
    16 * bankSz w = 2 ^ w := by
  unfold bankSz
  have := G.hw_lo
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]

theorem FB3AGeom.bank_ge_32 {w slotWords : ℕ} (G : FB3AGeom w slotWords) :
    32 ≤ bankSz w := by
  have := G.hSlot_lo; have := G.hSlot_fit; omega

/-- Bank-`3` scratch slot addresses (all `< 4 * bankSz w = 4 * 2 ^ (w - 4)`). -/
@[expose] def fb3aSlot (w slotWords s : ℕ) : ℕ := 3 * bankSz w + s * slotWords
@[expose] def fb3aAdvQSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 0
@[expose] def fb3aR1QSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 1
@[expose] def fb3aR1AnsSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 2
@[expose] def fb3aAbortSlot (w slotWords : ℕ) : ℕ := fb3aSlot w slotWords 4

abbrev fb3aJ0 : Fin 8 := 0
abbrev fb3aJ1 : Fin 8 := 1

/-- Dedicated Bank-`0..3` 6-cap and per-kind guard registers (`fR ⟨40..50⟩`, unused stage-2 control
slot, disjoint from `sysReg`, `capReg`, `fA`, `fR 0..39`, and `embStage` `128..2175`). -/
@[expose] def fbMaxKiLen {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨40, by decide⟩
@[expose] def fbCapR1Mp  {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨41, by decide⟩
@[expose] def fbCapR2Mp  {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨42, by decide⟩
@[expose] def fbCapRo    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨43, by decide⟩
@[expose] def fbCapSend  {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨44, by decide⟩
@[expose] def fbCapRecv  {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨45, by decide⟩
@[expose] def fbCapOn    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨46, by decide⟩
@[expose] def fbCapTot   {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨47, by decide⟩
@[expose] def fbBhTot    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨48, by decide⟩
@[expose] def fbKindCnt0 {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨49, by decide⟩
@[expose] def fbKindCnt1 {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨50, by decide⟩

/-- Registers protected against writes outside boot and the designated cap-decrement sites. -/
@[expose] def isGuardConstReg {r_A : ℕ} (rg : Fin (linkRegs rChain r_A)) : Bool :=
  decide (rg = regZero ∨ rg = regOne ∨ rg = regW ∨ rg = fbMaxKiLen)

@[expose] def isCapGuardReg {r_A : ℕ} (rg : Fin (linkRegs rChain r_A)) : Bool :=
  decide (rg = fbCapR1Mp ∨ rg = fbCapR2Mp ∨ rg = fbCapRo ∨ rg = fbCapSend ∨
    rg = fbCapRecv ∨ rg = fbCapOn ∨ rg = fbCapTot)

@[expose] def isAnyProtectedReg {r_A : ℕ} (rg : Fin (linkRegs rChain r_A)) : Bool :=
  isGuardConstReg rg || isCapGuardReg rg

theorem isAnyProtectedReg_fA {r_A : ℕ} (i : Fin r_A) :
    isAnyProtectedReg (fA (r_R := rChain) i) = false := by
  simp only [isAnyProtectedReg, isGuardConstReg, isCapGuardReg, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_or]
  exact ⟨⟨(sysReg_ne_fA _ _ i).symm, (sysReg_ne_fA _ _ i).symm, (sysReg_ne_fA _ _ i).symm, (fR_ne_fA _ i).symm⟩,
    (fR_ne_fA _ i).symm, (fR_ne_fA _ i).symm, (fR_ne_fA _ i).symm, (fR_ne_fA _ i).symm,
    (fR_ne_fA _ i).symm, (fR_ne_fA _ i).symm, (fR_ne_fA _ i).symm⟩

theorem isAnyProtectedReg_fR_of_range {r_A : ℕ} (j : Fin rChain)
    (hj : j.val < 40 ∨ 48 ≤ j.val) :
    isAnyProtectedReg (fR (r_A := r_A) j) = false := by
  simp only [isAnyProtectedReg, isGuardConstReg, isCapGuardReg, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_or]
  have hne : ∀ (k : ℕ) (hk : k < rChain), 40 ≤ k → k ≤ 47 → fR (r_A := r_A) j ≠ fR ⟨k, hk⟩ := fun k hk hlo hhi h => by
    have := congrArg Fin.val (fR_injective h); dsimp at this; omega
  exact ⟨⟨(sysReg_ne_fR _ _ j).symm, (sysReg_ne_fR _ _ j).symm, (sysReg_ne_fR _ _ j).symm,
    hne 40 (by decide) (by omega) (by omega)⟩, hne 41 (by decide) (by omega) (by omega),
    hne 42 (by decide) (by omega) (by omega), hne 43 (by decide) (by omega) (by omega),
    hne 44 (by decide) (by omega) (by omega), hne 45 (by decide) (by omega) (by omega),
    hne 46 (by decide) (by omega) (by omega), hne 47 (by decide) (by omega) (by omega)⟩

theorem isAnyProtectedReg_sys_of_ge3 {r_A : ℕ} (k : ℕ) (hk : k < 22) (h3 : 3 ≤ k) :
    isAnyProtectedReg (sysReg (r_R := rChain) (r_A := r_A) k hk) = false := by
  simp only [isAnyProtectedReg, isGuardConstReg, isCapGuardReg, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_or]
  exact ⟨⟨sysReg_ne (by omega), sysReg_ne (by omega), sysReg_ne (by omega), sysReg_ne_fR k hk _⟩,
    sysReg_ne_fR k hk _, sysReg_ne_fR k hk _, sysReg_ne_fR k hk _, sysReg_ne_fR k hk _,
    sysReg_ne_fR k hk _, sysReg_ne_fR k hk _, sysReg_ne_fR k hk _⟩

/-- Contiguous 7-instruction MPrimGA-only query guard + `.query` block (shared verbatim by
`r1MPrimHubSeg` with `capR = fbCapR1Mp` and `relocR2QueryCode` with `capR = fbCapR2Mp`). -/
@[expose] def mprimGuardQueryCode {r_A : ℕ}
    (rPtr rLen rOut rOutLen capR : Fin (linkRegs rChain r_A))
    (abortPC elsePC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .branch (.eq rLen regZero) abortPC,          -- +0: empty → abort
    .load regCur rPtr,                           -- +1: w0 := mem[rPtr]
    .bin .and regTmp3 regCur regOne,             -- +2: bit0 := w0 &&& 1
    .branch (.eq regTmp3 regOne) elsePC,         -- +3: bit0 = 1 → elsePC (abort or KeyInd Hub)
    .branch (.eq capR regZero) abortPC,          -- +4: check MPrim cap > 0
    .bin .sub capR capR regOne,                  -- +5: decrement MPrim cap
    .query rPtr rLen rOut rOutLen ]              -- +6: MPrimGA-only `.query`!

@[simp] theorem mprimGuardQueryCode_length {r_A : ℕ}
    (rPtr rLen rOut rOutLen capR : Fin (linkRegs rChain r_A)) (abortPC elsePC : ℕ) :
    (mprimGuardQueryCode rPtr rLen rOut rOutLen capR abortPC elsePC).length = 7 := rfl

/-- Hybrid 21-instruction relocated `.query` block for `R₂` (Bank `2`):
* `MPrimGA` (`bit0 = 0`): inline fast path (`+13` steps over `2 * 1`, zero `binTreeAux` dispatch!).
* `KeyIndQuery S` (`bit0 = 1`): jumps to ONE shared 44-instruction `kiCapHubSeg` at `kiCapHubPC`. -/
@[expose] def relocR2QueryCode {r_A : ℕ}
    (rPtr rLen rOutR rOutLen : Fin (linkRegs rChain r_A))
    (qIdx phIdx kiCapHubPC abortPC curPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let dPC := curPC + 7
  queryAddrPre rPtr rLen rOutR curPC ++
  mprimGuardQueryCode regTmp1 rLen regTmp2 rOutLen fbCapR2Mp abortPC (dPC + 8) ++
  [ .jump (dPC + 14),                            -- dPC + 7: MPrim done → next original instr
    .copy regAPtr regTmp1,                       -- dPC + 8: KeyInd path
    .copy regALen rLen,                          -- dPC + 9
    .copy regAOut regTmp2,                       -- dPC + 10
    .const regRetIdx qIdx,                       -- dPC + 11
    .const (regHubCaller hrChain) phIdx,         -- dPC + 12
    .jump kiCapHubPC ]                           -- dPC + 13

@[simp] theorem relocR2QueryCode_length {r_A : ℕ}
    (rPtr rLen rOutR rOutLen : Fin (linkRegs rChain r_A))
    (qIdx phIdx kiCapHubPC abortPC curPC : ℕ) :
    (relocR2QueryCode rPtr rLen rOutR rOutLen qIdx phIdx kiCapHubPC abortPC curPC).length = 21 := rfl

/-- Instruction length of a single relocated `R₂` instruction (`≤ 21`). -/
@[expose] def relocR2InstrLen {r₂ : ℕ} : RAMInstr r₂ → ℕ
  | .load _ _ => 2
  | .store _ _ => 2
  | .query _ _ _ _ => 21
  | .halt _ _ => 5
  | _ => 1

theorem relocR2InstrLen_pos {r₂ : ℕ} (instr : RAMInstr r₂) : 1 ≤ relocR2InstrLen instr := by
  cases instr <;> simp [relocR2InstrLen]

theorem relocR2InstrLen_le {r₂ : ℕ} (instr : RAMInstr r₂) : relocR2InstrLen instr ≤ 21 := by
  cases instr <;> simp [relocR2InstrLen]

@[expose] def relocR2Off {r₂ : ℕ} (p₂ : RAMProgram r₂) (pc : ℕ) : ℕ :=
  ((p₂.take pc).map relocR2InstrLen).sum

@[expose] def relocR2BodyLen {r₂ : ℕ} (p₂ : RAMProgram r₂) : ℕ :=
  (p₂.map relocR2InstrLen).sum

@[simp] theorem relocR2Off_zero {r₂ : ℕ} (p₂ : RAMProgram r₂) : relocR2Off p₂ 0 = 0 := rfl

theorem relocR2Off_succ_of_lt {r₂ : ℕ} (p₂ : RAMProgram r₂) {pc : ℕ} (hpc : pc < p₂.length) :
    relocR2Off p₂ (pc + 1) = relocR2Off p₂ pc + relocR2InstrLen (p₂[pc]'hpc) := by
  unfold relocR2Off
  rw [List.take_succ_eq_append_getElem hpc, List.map_append, List.sum_append]
  simp

theorem relocR2Off_le_bodyLen {r₂ : ℕ} (p₂ : RAMProgram r₂) (pc : ℕ) :
    relocR2Off p₂ pc ≤ relocR2BodyLen p₂ := by
  unfold relocR2Off relocR2BodyLen
  have hsplit : p₂ = p₂.take pc ++ p₂.drop pc := (List.take_append_drop pc p₂).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append]
  omega

@[expose] def relocR2Target {r₂ : ℕ} (p₂ : RAMProgram r₂) (basePC abortPC t : ℕ) : ℕ :=
  if t < p₂.length then basePC + relocR2Off p₂ t else abortPC

@[expose] def relocR2Instr {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx : ℕ) :
    RAMInstr r₂ → RAMProgram (linkRegs rChain r_A)
  | .const d v => [.const (fR (embStage fb3aJ1 hr₂ d)) v]
  | .copy d s => [.copy (fR (embStage fb3aJ1 hr₂ d)) (fR (embStage fb3aJ1 hr₂ s))]
  | .bin op d i j =>
      [.bin op (fR (embStage fb3aJ1 hr₂ d)) (fR (embStage fb3aJ1 hr₂ i)) (fR (embStage fb3aJ1 hr₂ j))]
  | .load d a =>
      [.bin .add regTmp1 (fR (embStage fb3aJ1 hr₂ a)) regBank,
       .load (fR (embStage fb3aJ1 hr₂ d)) regTmp1]
  | .store a s =>
      [.bin .add regTmp1 (fR (embStage fb3aJ1 hr₂ a)) regBank,
       .store regTmp1 (fR (embStage fb3aJ1 hr₂ s))]
  | .jump t => [.jump (relocR2Target p₂ basePC abortPC t)]
  | .branch cnd t => [.branch (mapCond (fun i => fR (embStage fb3aJ1 hr₂ i)) cnd)
      (relocR2Target p₂ basePC abortPC t)]
  | .rand d s => [.rand (fR (embStage fb3aJ1 hr₂ d)) (fR (embStage fb3aJ1 hr₂ s))]
  | .query ptr len outR outLen =>
      relocR2QueryCode (fR (embStage fb3aJ1 hr₂ ptr)) (fR (embStage fb3aJ1 hr₂ len))
        (fR (embStage fb3aJ1 hr₂ outR)) (fR (embStage fb3aJ1 hr₂ outLen))
        qIdx phIdx kiCapHubPC abortPC curPC
  | .macro id ptr len outR outLen =>
      [.macro id (fR (embStage fb3aJ1 hr₂ ptr)) (fR (embStage fb3aJ1 hr₂ len))
        (fR (embStage fb3aJ1 hr₂ outR)) (fR (embStage fb3aJ1 hr₂ outLen))]
  | .halt ptr len =>
      relocHaltCode (embStage fb3aJ1 hr₂ ptr) (embStage fb3aJ1 hr₂ len) exitPC curPC

@[simp] theorem relocR2Instr_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx : ℕ) (instr : RAMInstr r₂) :
    (relocR2Instr (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx instr).length =
      relocR2InstrLen instr := by
  cases instr <;> rfl

@[expose] def relocR2BodyAux {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) :
    ℕ → ℕ → RAMProgram r₂ → RAMProgram (linkRegs rChain r_A)
  | _, _, [] => []
  | curPC, qIdx, instr :: rest =>
      let seg := relocR2Instr (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx instr
      let qIdx' := match instr with | .query _ _ _ _ => qIdx + 1 | _ => qIdx
      seg ++ relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC (curPC + seg.length) qIdx' rest

theorem relocR2BodyAux_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) :
    ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂),
      (relocR2BodyAux (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx rem).length =
        (rem.map relocR2InstrLen).sum
  | _, _, [] => rfl
  | curPC, qIdx, instr :: rest => by
      simp only [relocR2BodyAux, List.length_append, relocR2Instr_length,
        relocR2BodyAux_length, List.map_cons, List.sum_cons]

@[expose] def relocR2Body {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    RAMProgram (linkRegs rChain r_A) :=
  relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC basePC 0 p₂

@[simp] theorem relocR2Body_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    (relocR2Body (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length =
      relocR2BodyLen p₂ :=
  relocR2BodyAux_length hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC basePC 0 p₂

/-- KeyInd return-dispatcher leaves for `R₂`: `(emb outLen, relocR2Target (pc + 1))`. -/
@[expose] def relocR2DispLeaves {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (basePC abortPC : ℕ) : List (Fin (linkRegs rChain r_A) × ℕ) :=
  (advQuerySitesAux 0 p₂).map fun site =>
    (fR (embStage fb3aJ1 hr₂ site.2.2.2.2), relocR2Target p₂ basePC abortPC (site.1 + 1))

@[simp] theorem relocR2DispLeaves_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (basePC abortPC : ℕ) :
    (relocR2DispLeaves (r_A := r_A) hr₂ p₂ basePC abortPC).length =
      (advQuerySitesAux 0 p₂).length := by
  simp [relocR2DispLeaves]

@[expose] def relocR2DispPC {r₂ : ℕ} (basePC : ℕ) (p₂ : RAMProgram r₂) : ℕ :=
  basePC + relocR2BodyLen p₂

@[expose] def relocR2Disp {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (basePC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    RAMProgram (linkRegs rChain r_A) :=
  binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p₂).length) 0
    (relocR2DispPC basePC p₂) (relocR2DispLeaves hr₂ p₂ basePC abortPC)

/-- Complete hybrid relocated `R₂` phase unit (`relocR2Body ++ relocR2Disp`). -/
@[expose] def relocR2Unit {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    RAMProgram (linkRegs rChain r_A) :=
  relocR2Body hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂ ++
  relocR2Disp hr₂ basePC abortPC p₂

@[expose] def relocR2UnitLen {r₂ : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂) : ℕ :=
  (relocR2Unit (r_A := 0) hr₂ 0 0 0 0 0 p₂).length

private theorem binTreeAux_length_cross {r₁ r₂ : ℕ}
    (ret₁ tmp₁ val₁ : Fin r₁) (ret₂ tmp₂ val₂ : Fin r₂) :
    ∀ (fuel i₁ i₂ b₁ b₂ : ℕ) (l₁ : List (Fin r₁ × ℕ)) (l₂ : List (Fin r₂ × ℕ)),
      l₁.length = l₂.length →
      (binTreeAux ret₁ tmp₁ val₁ fuel i₁ b₁ l₁).length =
        (binTreeAux ret₂ tmp₂ val₂ fuel i₂ b₂ l₂).length
  | 0, _, _, _, _, [], [], _ => rfl
  | _ + 1, _, _, _, _, [], [], _ => rfl
  | 0, _, _, _, _, [_], [_], _ => rfl
  | _ + 1, _, _, _, _, [_], [_], _ => rfl
  | 0, _, _, _, _, _ :: _ :: _, _ :: _ :: _, _ => rfl
  | fuel + 1, i₁, i₂, b₁, b₂, a₁ :: b₁' :: t₁, a₂ :: b₂' :: t₂, hlen => by
      have hEq : (binTreeAux ret₁ tmp₁ val₁ (fuel + 1) i₁ b₁ (a₁ :: b₁' :: t₁)).length =
          2 + (binTreeAux ret₁ tmp₁ val₁ fuel (i₁ + (a₁ :: b₁' :: t₁).length / 2) (b₁ + 2)
                ((a₁ :: b₁' :: t₁).drop ((a₁ :: b₁' :: t₁).length / 2))).length +
              (binTreeAux ret₁ tmp₁ val₁ fuel i₁
                (b₁ + 2 + (binTreeAux ret₁ tmp₁ val₁ fuel (i₁ + (a₁ :: b₁' :: t₁).length / 2) (b₁ + 2)
                  ((a₁ :: b₁' :: t₁).drop ((a₁ :: b₁' :: t₁).length / 2))).length)
                ((a₁ :: b₁' :: t₁).take ((a₁ :: b₁' :: t₁).length / 2))).length := by
        simp only [binTreeAux, List.length_append, List.length_cons, List.length_nil]
      have hEq2 : (binTreeAux ret₂ tmp₂ val₂ (fuel + 1) i₂ b₂ (a₂ :: b₂' :: t₂)).length =
          2 + (binTreeAux ret₂ tmp₂ val₂ fuel (i₂ + (a₂ :: b₂' :: t₂).length / 2) (b₂ + 2)
                ((a₂ :: b₂' :: t₂).drop ((a₂ :: b₂' :: t₂).length / 2))).length +
              (binTreeAux ret₂ tmp₂ val₂ fuel i₂
                (b₂ + 2 + (binTreeAux ret₂ tmp₂ val₂ fuel (i₂ + (a₂ :: b₂' :: t₂).length / 2) (b₂ + 2)
                  ((a₂ :: b₂' :: t₂).drop ((a₂ :: b₂' :: t₂).length / 2))).length)
                ((a₂ :: b₂' :: t₂).take ((a₂ :: b₂' :: t₂).length / 2))).length := by
        simp only [binTreeAux, List.length_append, List.length_cons, List.length_nil]
      rw [hEq, hEq2]
      have hR := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel
        (i₁ + (a₁ :: b₁' :: t₁).length / 2) (i₂ + (a₂ :: b₂' :: t₂).length / 2)
        (b₁ + 2) (b₂ + 2)
        ((a₁ :: b₁' :: t₁).drop ((a₁ :: b₁' :: t₁).length / 2))
        ((a₂ :: b₂' :: t₂).drop ((a₂ :: b₂' :: t₂).length / 2))
        (by simp [hlen])
      have hL := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel i₁ i₂
        (b₁ + 2 + (binTreeAux ret₁ tmp₁ val₁ fuel (i₁ + (a₁ :: b₁' :: t₁).length / 2) (b₁ + 2)
          ((a₁ :: b₁' :: t₁).drop ((a₁ :: b₁' :: t₁).length / 2))).length)
        (b₂ + 2 + (binTreeAux ret₂ tmp₂ val₂ fuel (i₂ + (a₂ :: b₂' :: t₂).length / 2) (b₂ + 2)
          ((a₂ :: b₂' :: t₂).drop ((a₂ :: b₂' :: t₂).length / 2))).length)
        ((a₁ :: b₁' :: t₁).take ((a₁ :: b₁' :: t₁).length / 2))
        ((a₂ :: b₂' :: t₂).take ((a₂ :: b₂' :: t₂).length / 2))
        (by simp [hlen])
      rw [hL, hR]
  | _, _, _, _, _, [], _ :: _, h => by simp at h
  | _, _, _, _, _, _ :: _, [], h => by simp at h
  | _, _, _, _, _, [_], _ :: _ :: _, h => by simp at h
  | _, _, _, _, _, _ :: _ :: _, [_], h => by simp at h

theorem relocR2Unit_length {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length =
      relocR2UnitLen hr₂ p₂ := by
  unfold relocR2UnitLen
  unfold relocR2Unit relocR2Disp
  simp only [List.length_append, relocR2Body_length]
  congr 1
  exact binTreeAux_length_cross
    (regRetIdx (r_R := rChain) (r_A := r_A))
    (regTmp1 (r_R := rChain) (r_A := r_A))
    (regOutLen (r_R := rChain) (r_A := r_A))
    (regRetIdx (r_R := rChain) (r_A := 0))
    (regTmp1 (r_R := rChain) (r_A := 0))
    (regOutLen (r_R := rChain) (r_A := 0))
    (advDispFuel (advQuerySitesAux 0 p₂).length) 0 0
    (relocR2DispPC basePC p₂) (relocR2DispPC 0 p₂)
    (relocR2DispLeaves (r_A := r_A) hr₂ p₂ basePC abortPC)
    (relocR2DispLeaves (r_A := 0) hr₂ p₂ 0 0)
    (by rw [relocR2DispLeaves_length, relocR2DispLeaves_length])

theorem relocR2Unit_length_le {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂) :
    (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length ≤
      27 * p₂.length + 1 := by
  unfold relocR2Unit
  rw [List.length_append, relocR2Body_length]
  have hBody : relocR2BodyLen p₂ ≤ 21 * p₂.length := by
    unfold relocR2BodyLen
    induction p₂ with
    | nil => simp
    | cons x xs ih =>
        have hx := relocR2InstrLen_le x
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
  have hDisp : (relocR2Disp (r_A := r_A) hr₂ basePC abortPC p₂).length ≤
      6 * (advQuerySitesAux 0 p₂).length + 1 := by
    unfold relocR2Disp
    have hB := binTreeAux_length_le (regRetIdx (r_R := rChain) (r_A := r_A)) regTmp1 regOutLen
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 (relocR2DispPC basePC p₂)
      (relocR2DispLeaves hr₂ p₂ basePC abortPC)
    rw [relocR2DispLeaves_length] at hB
    exact hB
  have hQLe : ∀ (pc : ℕ) (xs : RAMProgram r₂), (advQuerySitesAux pc xs).length ≤ xs.length := by
    intro pc xs; induction xs generalizing pc with
    | nil => simp [advQuerySitesAux]
    | cons x xs ih => cases x <;> simp [advQuerySitesAux] <;> have := ih (pc + 1) <;> omega
  have := hQLe 0 p₂
  omega

/-- Extract `ProgAt` for every relocated instruction `pc < p₂.length` in `relocR2Body`. -/
theorem relocR2Body_progAt_instr {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hBody : ProgAt p basePC (relocR2Body hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂))
    (pc : ℕ) (hpc : pc < p₂.length) :
    ProgAt p (basePC + relocR2Off p₂ pc)
      (relocR2Instr hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
        (basePC + relocR2Off p₂ pc) (advQuerySitesAux 0 (p₂.take pc)).length (p₂[pc]'hpc)) := by
  have go : ∀ (rem : RAMProgram r₂) (prefLen curPC qIdx k : ℕ) (hk : k < rem.length),
      p₂.take (prefLen + k) = p₂.take prefLen ++ rem.take k →
      curPC = basePC + relocR2Off p₂ prefLen →
      qIdx = (advQuerySitesAux 0 (p₂.take prefLen)).length →
      p₂[prefLen + k]? = some (rem[k]'hk) →
      ProgAt p curPC (relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx rem) →
      ProgAt p (basePC + relocR2Off p₂ (prefLen + k))
        (relocR2Instr hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
          (basePC + relocR2Off p₂ (prefLen + k))
          (advQuerySitesAux 0 (p₂.take (prefLen + k))).length (rem[k]'hk)) := by
    intro rem
    induction rem with
    | nil => intro _ _ _ _ hk; simp at hk
    | cons x xs ih =>
        intro prefLen curPC qIdx k hk hTake hCur hQIdx hGet hAt
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.take_zero, List.append_nil, List.getElem_cons_zero] at hTake ⊢
            dsimp only [relocR2BodyAux] at hAt
            obtain ⟨hHead, _⟩ := ProgAt.split_append hAt
            simpa only [hCur, hQIdx] using hHead
        | succ k' =>
            dsimp only [relocR2BodyAux] at hAt
            obtain ⟨_, hTail⟩ := ProgAt.split_append hAt
            rw [relocR2Instr_length] at hTail
            have hGet0 : p₂[prefLen]? = some x := by
              have hlenT : (p₂.take (prefLen + (k' + 1))).length = prefLen + (k' + 1) := by
                have hpk : prefLen + (k' + 1) ≤ p₂.length := by
                  by_contra hgt
                  have hnone : p₂[prefLen + (k' + 1)]? = none := List.getElem?_eq_none (by omega)
                  rw [hnone] at hGet; simp at hGet
                exact List.length_take_of_le hpk
              have hltP : prefLen < p₂.length := by
                by_contra hge
                have := List.length_take_le (prefLen + (k' + 1)) p₂
                have h2 : p₂.length ≤ prefLen := by omega
                rw [List.take_of_length_le (by omega)] at hlenT
                omega
              have hTakeElem := congrArg (fun l => l[prefLen]?) hTake
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hltP,
                List.getElem?_append_right (by rw [List.length_take_of_le (Nat.le_of_lt hltP)]),
                List.length_take_of_le (Nat.le_of_lt hltP), Nat.sub_self] at hTakeElem
              rw [List.getElem?_eq_getElem hltP]
              simpa using hTakeElem
            have hltP : prefLen < p₂.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hGet0; simp at hGet0
            have hxEq : p₂[prefLen]'hltP = x := by
              rw [List.getElem?_eq_getElem hltP] at hGet0; exact Option.some.inj hGet0
            have hCur' : curPC + relocR2InstrLen x = basePC + relocR2Off p₂ (prefLen + 1) := by
              rw [relocR2Off_succ_of_lt p₂ hltP, hxEq, hCur]; omega
            have hQShift : ∀ (pc₁ pc₂ : ℕ) (ys : RAMProgram r₂),
                (advQuerySitesAux pc₁ ys).length = (advQuerySitesAux pc₂ ys).length := by
              intro pc₁ pc₂ ys; induction ys generalizing pc₁ pc₂ with
              | nil => rfl
              | cons y ys' ihy => cases y <;> simp [advQuerySitesAux, ihy (pc₁ + 1) (pc₂ + 1)]
            have hQApp : ∀ (pc₀ : ℕ) (ys zs : RAMProgram r₂),
                (advQuerySitesAux pc₀ (ys ++ zs)).length =
                  (advQuerySitesAux pc₀ ys).length + (advQuerySitesAux (pc₀ + ys.length) zs).length := by
              intro pc₀ ys zs; induction ys generalizing pc₀ with
              | nil => simp [advQuerySitesAux]
              | cons y ys' ihy =>
                  have hE : pc₀ + 1 + ys'.length = pc₀ + (ys'.length + 1) := by omega
                  have hI := ihy (pc₀ + 1)
                  cases y <;> simp only [List.cons_append, advQuerySitesAux, List.length_cons, hI, hE]
                  omega
            have hQIdx' : (let qN := match x with | .query _ _ _ _ => qIdx + 1 | _ => qIdx; qN) =
                (advQuerySitesAux 0 (p₂.take (prefLen + 1))).length := by
              have hRhs : (advQuerySitesAux 0 (p₂.take (prefLen + 1))).length =
                  qIdx + (advQuerySitesAux 0 [x]).length := by
                rw [List.take_succ_eq_append_getElem hltP, hxEq, hQApp, hQIdx,
                  hQShift (0 + (p₂.take prefLen).length) 0 [x]]
              rw [hRhs]
              cases x <;> simp [advQuerySitesAux]
            have hTake' : p₂.take (prefLen + 1 + k') = p₂.take (prefLen + 1) ++ xs.take k' := by
              rw [List.take_succ_eq_append_getElem hltP, hxEq, List.append_assoc]
              have hEqK : prefLen + 1 + k' = prefLen + (k' + 1) := by omega
              rw [hEqK, hTake]; rfl
            have hGet' : p₂[prefLen + 1 + k']? = some (xs[k']'(by simp at hk; omega)) := by
              have hEqK : prefLen + 1 + k' = prefLen + (k' + 1) := by omega
              rw [hEqK]; exact hGet
            have hRes := ih (prefLen + 1) (curPC + relocR2InstrLen x)
              (match x with | .query _ _ _ _ => qIdx + 1 | _ => qIdx) k' (by simp at hk; omega)
              hTake' hCur' (by cases x <;> simpa using hQIdx') hGet' hTail
            have hEqK : prefLen + 1 + k' = prefLen + (k' + 1) := by omega
            have hRemEq : xs[k']'(by simp at hk; omega) = (x :: xs)[k' + 1]'hk := rfl
            simpa only [hEqK, hRemEq] using hRes
  have h0 := go p₂ 0 basePC 0 pc hpc (by simp) (by simp) (by simp [advQuerySitesAux])
    (by rw [Nat.zero_add, List.getElem?_eq_getElem hpc]) hBody
  simpa only [Nat.zero_add] using h0

/-- Site-index bijection: for every `.query` instruction at `pc < p₂.length`,
`k := (advQuerySitesAux 0 (p₂.take pc)).length` is `< (advQuerySitesAux 0 p₂).length` and its
entry in `advQuerySitesAux 0 p₂` is `(pc, ptr, len, outR, outLen)`. -/
theorem advQuerySitesAux_getElem_of_query {r₂ : ℕ} (p₂ : RAMProgram r₂) {pc : ℕ}
    (hpc : pc < p₂.length) {ptr len outR outLen : Fin r₂}
    (hQ : p₂[pc]'hpc = .query ptr len outR outLen) :
    ∃ (hk : (advQuerySitesAux 0 (p₂.take pc)).length < (advQuerySitesAux 0 p₂).length),
      (advQuerySitesAux 0 p₂)[(advQuerySitesAux 0 (p₂.take pc)).length]'hk =
        (pc, ptr, len, outR, outLen) := by
  have hApp : ∀ (pc₀ : ℕ) (ys zs : RAMProgram r₂),
      advQuerySitesAux pc₀ (ys ++ zs) =
        advQuerySitesAux pc₀ ys ++ advQuerySitesAux (pc₀ + ys.length) zs := by
    intro pc₀ ys zs; induction ys generalizing pc₀ with
    | nil => simp [advQuerySitesAux]
    | cons y ys' ih =>
        have hEq : pc₀ + 1 + ys'.length = pc₀ + (ys'.length + 1) := by omega
        cases y <;> simp [advQuerySitesAux, ih (pc₀ + 1), hEq]
  have hSplit : p₂ = p₂.take pc ++ (p₂[pc]'hpc :: p₂.drop (pc + 1)) := by
    have h1 := (List.take_append_drop pc p₂).symm
    have h2 : p₂.drop pc = p₂[pc]'hpc :: p₂.drop (pc + 1) := List.drop_eq_getElem_cons hpc
    rw [← h2]; exact h1
  have hLenTake : (p₂.take pc).length = pc := List.length_take_of_le (Nat.le_of_lt hpc)
  have hSitesEq : advQuerySitesAux 0 p₂ =
      advQuerySitesAux 0 (p₂.take pc) ++
        ((pc, ptr, len, outR, outLen) :: advQuerySitesAux (pc + 1) (p₂.drop (pc + 1))) := by
    conv_lhs => rw [hSplit, hApp, hLenTake, Nat.zero_add, hQ]
    rfl
  refine ⟨by rw [hSitesEq, List.length_append, List.length_cons]; omega, ?_⟩
  simp [hSitesEq]

/-! ### 2A. Tight `< immCapC` Description-Bit Bound for `relocR2Unit` (`≤ relocPhaseBitsTight`) -/

private theorem natFieldBits_of_regSmall_core {r : ℕ} {rg : Fin r} (h : RegSmall rg = true) :
    natFieldBits rg.val ≤ 26 := by
  simp only [RegSmall, decide_eq_true_eq] at h
  exact le_trans (natFieldBits_le_of_lt_pow h) (by decide)

private theorem natFieldBits_lt_immCapC {v : ℕ} (hv : v < immCapC) : natFieldBits v ≤ 392 := by
  unfold immCapC at hv
  exact le_trans (natFieldBits_le_of_lt_pow hv) (by decide)

private def r2ExtraBits {r₂ : ℕ} : RAMInstr r₂ → ℕ
  | .query _ _ _ _ => 3580
  | .halt _ _ => 1100
  | _ => 0

private theorem relocR2Instr_bits_le {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx : ℕ) (instr : RAMInstr r₂)
    (hPh : phIdx < 4) (hKi : kiCapHubPC < 64) (hAb : abortPC < 64)
    (hEx : exitPC < immCapC) (hCur : curPC + relocR2InstrLen instr ≤ basePC + relocR2BodyLen p₂)
    (hQIdx : qIdx < immCapC)
    (hEnd : basePC + relocR2BodyLen p₂ < immCapC) :
    ((relocR2Instr (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx instr).map
        ramInstrBits).sum ≤
      ramInstrBits instr + 443 + r2ExtraBits instr := by
  have hRegEmb : ∀ i : Fin r₂, natFieldBits (fR (r_A := r_A) (embStage fb3aJ1 hr₂ i)).val ≤ 26 :=
    fun i => natFieldBits_of_regSmall_core (regSmall_fR_chain _)
  have hSys : ∀ k (hk : k < 22), natFieldBits (sysReg (r_R := rChain) (r_A := r_A) k hk).val ≤ 26 :=
    fun k hk => natFieldBits_of_regSmall_core (regSmall_sys hk)
  have hZ : natFieldBits (regZero (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 0 (by decide)
  have h1 : natFieldBits (regOne (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 1 (by decide)
  have hBk : natFieldBits (regBank (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 3 (by decide)
  have hBS : natFieldBits (regBankSz (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 4 (by decide)
  have hAP : natFieldBits (regAPtr (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 10 (by decide)
  have hAL : natFieldBits (regALen (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 11 (by decide)
  have hAO : natFieldBits (regAOut (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 12 (by decide)
  have hRT : natFieldBits (regRetIdx (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 13 (by decide)
  have hOP : natFieldBits (regOutPtr (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 14 (by decide)
  have hOL : natFieldBits (regOutLen (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 15 (by decide)
  have hT1 : natFieldBits (regTmp1 (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 16 (by decide)
  have hT2 : natFieldBits (regTmp2 (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 17 (by decide)
  have hT3 : natFieldBits (regTmp3 (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 18 (by decide)
  have hCr : natFieldBits (regCur (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSys 19 (by decide)
  have hCap2 : natFieldBits (fbCapR2Mp (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall_core (regSmall_fR_chain _)
  have hHubC : natFieldBits (regHubCaller (r_A := r_A) hrChain).val ≤ 26 := natFieldBits_of_regSmall_core (regSmall_fR_chain _)
  have hAbB : natFieldBits abortPC ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by omega)) (by decide)
  have hKiB : natFieldBits kiCapHubPC ≤ 14 := le_trans (natFieldBits_le_of_lt_pow (k := 6) (by omega)) (by decide)
  have hPhB : natFieldBits phIdx ≤ 6 := le_trans (natFieldBits_le_of_lt_pow (k := 2) (by omega)) (by decide)
  have hExB : natFieldBits exitPC ≤ 392 := natFieldBits_lt_immCapC hEx
  have hQIdxB : natFieldBits qIdx ≤ 392 := natFieldBits_lt_immCapC hQIdx
  have hTgtB : ∀ t, natFieldBits (relocR2Target p₂ basePC abortPC t) ≤ 392 := fun t => by
    unfold relocR2Target; split_ifs with h
    · exact natFieldBits_lt_immCapC (lt_of_le_of_lt (Nat.add_le_add_left (relocR2Off_le_bodyLen p₂ t) basePC) hEnd)
    · exact le_trans hAbB (by decide)
  cases instr with
  | const d _ =>
      have := hRegEmb d; have := natFieldBits_pos_two d.val
      simp only [relocR2Instr, r2ExtraBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | copy d s | load d s | store d s | rand d s =>
      have := hRegEmb d; have := hRegEmb s
      simp only [relocR2Instr, r2ExtraBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | bin _ d i j =>
      have := hRegEmb d; have := hRegEmb i; have := hRegEmb j
      simp only [relocR2Instr, r2ExtraBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | jump t =>
      have := hTgtB t; have := natFieldBits_pos_two t
      simp only [relocR2Instr, r2ExtraBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | «macro» _ a b c d =>
      have := hRegEmb a; have := hRegEmb b; have := hRegEmb c; have := hRegEmb d
      simp only [relocR2Instr, r2ExtraBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | branch cnd t =>
      have ht := hTgtB t; have ht0 := natFieldBits_pos_two t
      cases cnd with
      | eq i j | lt i j =>
          have hi := hRegEmb i; have hj := hRegEmb j
          simp only [relocR2Instr, r2ExtraBits, mapCond, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | halt ptr len =>
      have hP := hRegEmb ptr; have hL := hRegEmb len
      have hC3 := natFieldBits_lt_immCapC (show curPC + 3 < immCapC by simp only [relocR2InstrLen] at hCur; omega)
      simp only [relocR2Instr, r2ExtraBits, relocHaltCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | query ptr len outR outLen =>
      have hP := hRegEmb ptr; have hL := hRegEmb len; have hO := hRegEmb outR; have hOL' := hRegEmb outLen
      have hCur21 : curPC + 21 < immCapC := by simp only [relocR2InstrLen] at hCur; omega
      have hC3 := natFieldBits_lt_immCapC (show curPC + 3 < immCapC by omega)
      have hC6 := natFieldBits_lt_immCapC (show curPC + 6 < immCapC by omega)
      have hC7 := natFieldBits_lt_immCapC (show curPC + 7 < immCapC by omega)
      have hC15 := natFieldBits_lt_immCapC (show curPC + 7 + 8 < immCapC by omega)
      have hC21 := natFieldBits_lt_immCapC (show curPC + 7 + 14 < immCapC by omega)
      have hPre : ((queryAddrPre (fR (r_A := r_A) (embStage fb3aJ1 hr₂ ptr))
          (fR (embStage fb3aJ1 hr₂ len)) (fR (embStage fb3aJ1 hr₂ outR)) curPC).map ramInstrBits).sum ≤ 1600 := by
        simp only [queryAddrPre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      have hMp : ((mprimGuardQueryCode (r_A := r_A) regTmp1 (fR (embStage fb3aJ1 hr₂ len))
          regTmp2 (fR (embStage fb3aJ1 hr₂ outLen)) fbCapR2Mp abortPC (curPC + 7 + 8)).map ramInstrBits).sum ≤ 1000 := by
        simp only [mprimGuardQueryCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      have hTailQ : (([RAMInstr.jump (curPC + 7 + 14),
          .copy regAPtr regTmp1, .copy regALen (fR (embStage fb3aJ1 hr₂ len)),
          .copy regAOut regTmp2, .const regRetIdx qIdx,
          .const (regHubCaller (r_A := r_A) hrChain) phIdx,
          .jump kiCapHubPC] : RAMProgram (linkRegs rChain r_A)).map ramInstrBits).sum ≤ 1100 := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      dsimp only [relocR2Instr, r2ExtraBits, relocR2QueryCode]
      simp only [List.map_append, List.sum_append]; omega

private theorem binTreeAux_instrSum_nonempty_le_r2 {r_A : ℕ} :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin (linkRegs rChain r_A) × ℕ)),
      leaves ≠ [] →
      idxBase + leaves.length < immCapC →
      basePC + (binTreeAux regRetIdx regTmp1 regOutLen fuel idxBase basePC leaves).length < immCapC →
      (∀ p ∈ leaves, RegSmall p.1 = true ∧ p.2 < immCapC) →
      ((binTreeAux regRetIdx regTmp1 regOutLen fuel idxBase basePC leaves).map ramInstrBits).sum + 890 ≤
        1349 * leaves.length := by
  intro fuel
  have hRT : natFieldBits (regRetIdx (r_R := rChain) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall_core (regSmall_sys (by decide))
  have hT1 : natFieldBits (regTmp1 (r_R := rChain) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall_core (regSmall_sys (by decide))
  have hOL : natFieldBits (regOutLen (r_R := rChain) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall_core (regSmall_sys (by decide))
  have hMacro0 : natFieldBits 0 ≤ 2 := le_trans (natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos) (by decide)
  induction fuel with
  | zero =>
      intro idxBase basePC leaves hne _ _ hLeaves
      rcases leaves with _ | ⟨⟨o, t⟩, _ | ⟨l₂, rest⟩⟩
      · exact absurd rfl hne
      · obtain ⟨hO, hT⟩ := hLeaves (o, t) (by simp)
        dsimp only at hO hT
        have hOB := natFieldBits_of_regSmall_core hO
        have hTB := natFieldBits_lt_immCapC hT
        simp only [binTreeAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_singleton, ramInstrBits]; omega
      · simp only [binTreeAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_cons, ramInstrBits]; omega
  | succ fuel ih =>
      intro idxBase basePC leaves hne hIdx hEnd hLeaves
      rcases leaves with _ | ⟨⟨o, t⟩, _ | ⟨l₂, rest⟩⟩
      · exact absurd rfl hne
      · obtain ⟨hO, hT⟩ := hLeaves (o, t) (by simp)
        dsimp only at hO hT
        have hOB := natFieldBits_of_regSmall_core hO
        have hTB := natFieldBits_lt_immCapC hT
        simp only [binTreeAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_singleton, ramInstrBits]; omega
      · let ls := (o, t) :: l₂ :: rest
        let m := ls.length / 2
        let codeR := binTreeAux (regRetIdx (r_R := rChain) (r_A := r_A)) regTmp1 regOutLen
          fuel (idxBase + m) (basePC + 2) (ls.drop m)
        let leftPC := basePC + 2 + codeR.length
        let codeL := binTreeAux (regRetIdx (r_R := rChain) (r_A := r_A)) regTmp1 regOutLen
          fuel idxBase leftPC (ls.take m)
        have hEq : binTreeAux (regRetIdx (r_R := rChain) (r_A := r_A)) regTmp1 regOutLen
            (fuel + 1) idxBase basePC ls =
            [.const regTmp1 (idxBase + m), .branch (.lt regRetIdx regTmp1) leftPC] ++
              codeR ++ codeL := rfl
        change ((binTreeAux _ _ _ (fuel + 1) idxBase basePC ls).map ramInstrBits).sum + 890 ≤
          1349 * ls.length
        change basePC + (binTreeAux _ _ _ (fuel + 1) idxBase basePC ls).length < immCapC at hEnd
        rw [hEq] at hEnd ⊢
        simp only [List.length_append, List.length_cons, List.length_nil] at hEnd
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, ramInstrBits]
        have hmPos : 1 ≤ m := by simp [m, ls]; omega
        have hmLt : m < ls.length := by simp [m, ls]; omega
        have hneR : ls.drop m ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
        have hneL : ls.take m ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take_of_le (Nat.le_of_lt hmLt)] at this; simp at this; omega
        have hMidB : natFieldBits (idxBase + m) ≤ 392 :=
          natFieldBits_lt_immCapC (by dsimp only [ls, m] at hmLt ⊢; omega)
        have hLeftPCB : natFieldBits leftPC ≤ 392 :=
          natFieldBits_lt_immCapC (by dsimp only [leftPC]; omega)
        have hR : (codeR.map ramInstrBits).sum + 890 ≤ 1349 * (ls.length - m) := by
          have := ih (idxBase + m) (basePC + 2) (ls.drop m) hneR
            (by rw [List.length_drop]; dsimp only [ls, m] at hmLt ⊢; omega)
            (by change basePC + 2 + codeR.length < immCapC; omega)
            (fun p hp => hLeaves p (List.mem_of_mem_drop hp))
          rwa [List.length_drop] at this
        have hL : (codeL.map ramInstrBits).sum + 890 ≤ 1349 * m := by
          have := ih idxBase leftPC (ls.take m) hneL
            (by rw [List.length_take_of_le (Nat.le_of_lt hmLt)]; dsimp only [ls, m] at hmLt ⊢; omega)
            (by change basePC + 2 + codeR.length + codeL.length < immCapC; omega)
            (fun p hp => hLeaves p (List.mem_of_mem_take hp))
          rwa [List.length_take_of_le (Nat.le_of_lt hmLt)] at this
        have hMulSplit : 1349 * (ls.length - m) + 1349 * m = 1349 * ls.length := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hmLt)]
        omega

private theorem binTreeAux_instrSum_le_r2 {r_A : ℕ}
    (fuel idxBase basePC : ℕ) (leaves : List (Fin (linkRegs rChain r_A) × ℕ))
    (hIdx : idxBase + leaves.length < immCapC)
    (hEnd : basePC + (binTreeAux regRetIdx regTmp1 regOutLen fuel idxBase basePC leaves).length < immCapC)
    (hLeaves : ∀ p ∈ leaves, RegSmall p.1 = true ∧ p.2 < immCapC) :
    ((binTreeAux regRetIdx regTmp1 regOutLen fuel idxBase basePC leaves).map ramInstrBits).sum ≤
      1349 * leaves.length + 120 := by
  cases leaves with
  | nil =>
      have hT1 : natFieldBits (regTmp1 (r_R := rChain) (r_A := r_A)).val ≤ 26 :=
        natFieldBits_of_regSmall_core (regSmall_sys (by decide))
      have hMacro0 : natFieldBits 0 ≤ 2 := le_trans (natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos) (by decide)
      simp only [binTreeAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
      omega
  | cons hd tl =>
      have h := binTreeAux_instrSum_nonempty_le_r2 fuel idxBase basePC (hd :: tl)
        (List.cons_ne_nil _ _) hIdx hEnd hLeaves
      omega

/-- **Tight `< immCapC` description-bit bound for `relocR2Unit`:** strictly dominated by
`RelocTight.relocPhaseBitsTight p₂` for ALL `p₂`! -/
theorem relocR2Unit_instrSum_le_tight {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂)
    (hPh : phIdx < 4) (hKi : kiCapHubPC < 64) (hAb : abortPC < 64)
    (hEx : exitPC < immCapC)
    (hEnd : basePC + (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length <
      immCapC) :
    ((relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).map
        ramInstrBits).sum ≤
      relocPhaseBitsTight p₂ := by
  unfold relocR2Unit at hEnd ⊢
  rw [List.length_append, relocR2Body_length] at hEnd
  rw [List.map_append, List.sum_append]
  have hBodyEnd : basePC + relocR2BodyLen p₂ < immCapC := by omega
  have hBodySum : ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂),
      curPC + (rem.map relocR2InstrLen).sum ≤ basePC + relocR2BodyLen p₂ →
      qIdx + (advQuerySitesAux 0 rem).length < immCapC →
      ((relocR2BodyAux (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
          curPC qIdx rem).map ramInstrBits).sum ≤
        (rem.map ramInstrBits).sum + 443 * rem.length +
          3580 * (advQuerySitesAux 0 rem).length + 1100 * (advHaltSitesAux 0 rem).length := by
    intro curPC qIdx rem
    induction rem generalizing curPC qIdx with
    | nil => intro _ _; simp [relocR2BodyAux, advQuerySitesAux, advHaltSitesAux]
    | cons x xs ih =>
        intro hCurLe hQLt
        have hQShift : ∀ (pc₁ pc₂ : ℕ) (ys : RAMProgram r₂),
            (advQuerySitesAux pc₁ ys).length = (advQuerySitesAux pc₂ ys).length := by
          intro pc₁ pc₂ ys; induction ys generalizing pc₁ pc₂ with
          | nil => rfl
          | cons y ys' ihy => cases y <;> simp [advQuerySitesAux, ihy (pc₁ + 1) (pc₂ + 1)]
        have hHShift : ∀ (pc₁ pc₂ : ℕ) (ys : RAMProgram r₂),
            (advHaltSitesAux pc₁ ys).length = (advHaltSitesAux pc₂ ys).length := by
          intro pc₁ pc₂ ys; induction ys generalizing pc₁ pc₂ with
          | nil => rfl
          | cons y ys' ihy => cases y <;> simp [advHaltSitesAux, ihy (pc₁ + 1) (pc₂ + 1)]
        simp only [List.map_cons, List.sum_cons] at hCurLe
        have hSegLen := relocR2Instr_length (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC
          abortPC curPC qIdx x
        have hHead : ((relocR2Instr (r_A := r_A) hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC
              curPC qIdx x).map ramInstrBits).sum ≤
            ramInstrBits x + 443 + r2ExtraBits x :=
          relocR2Instr_bits_le hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx x
            hPh hKi hAb hEx (by omega) (by omega) hBodyEnd
        have hTail := ih (curPC + relocR2InstrLen x)
          (match x with | .query _ _ _ _ => qIdx + 1 | _ => qIdx) (by omega)
          (by
            rw [hQShift 0 1 xs]
            cases x <;> simp [advQuerySitesAux] at hQLt ⊢ <;> omega)
        simp only [relocR2BodyAux, List.map_append, List.sum_append, hSegLen,
          List.map_cons, List.sum_cons, List.length_cons]
        rw [hQShift 0 1 xs, hHShift 0 1 xs] at hTail
        cases x <;>
          (simp only [r2ExtraBits, advQuerySitesAux, advHaltSitesAux, List.length_cons,
            Nat.zero_add] at hHead ⊢;
           dsimp only at hTail;
           omega)
  have hQLeBody : (advQuerySitesAux 0 p₂).length ≤ relocR2BodyLen p₂ := by
    unfold relocR2BodyLen
    have go : ∀ (pc : ℕ) (xs : RAMProgram r₂),
        (advQuerySitesAux pc xs).length ≤ (xs.map relocR2InstrLen).sum := by
      intro pc xs; induction xs generalizing pc with
      | nil => simp [advQuerySitesAux]
      | cons x xs ih =>
          have := ih (pc + 1)
          cases x <;> simp [advQuerySitesAux, relocR2InstrLen] <;> omega
    exact go 0 p₂
  have hB := hBodySum basePC 0 p₂ le_rfl (by omega)
  have hD : ((relocR2Disp (r_A := r_A) hr₂ basePC abortPC p₂).map ramInstrBits).sum ≤
      1349 * (advQuerySitesAux 0 p₂).length + 120 := by
    unfold relocR2Disp
    have hRes := binTreeAux_instrSum_le_r2 (r_A := r_A)
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 (relocR2DispPC basePC p₂)
      (relocR2DispLeaves hr₂ p₂ basePC abortPC)
      (by simp; omega)
      (by unfold relocR2DispPC; rw [Nat.add_assoc]; exact hEnd)
      (fun p hp => by
        simp only [relocR2DispLeaves, List.mem_map] at hp
        obtain ⟨site, _, rfl⟩ := hp
        refine ⟨regSmall_fR_chain _, ?_⟩
        unfold relocR2Target; split_ifs with h
        · exact lt_of_le_of_lt (Nat.add_le_add_left (relocR2Off_le_bodyLen p₂ (site.1 + 1)) basePC) hBodyEnd
        · unfold immCapC; omega)
    simpa only [relocR2DispLeaves_length] using hRes
  have hSumLe : (p₂.map ramInstrBits).sum ≤ ramProgramBits p₂ := by unfold ramProgramBits; omega
  unfold relocPhaseBitsTight relocR2Body
  omega

/-! ### 2B. Glue Gadgets, `FB3AParams`, `FB3AParams.prog`, & `ProgAt` Segments -/

/-- Self-contained 37-instruction `KeyIndQuery` 5-cap + `n_ki` + frame-mask Hub core at `hPC`. -/
@[expose] def kiCapHubCore {r_A : ℕ} (abortPC hPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .branch (.eq regALen regZero) abortPC,          -- +0: non-empty
    .load regCur regAPtr,                           -- +1: w0 := mem[regAPtr]
    .bin .and regTmp3 regCur regOne,                -- +2: bit0 := w0 &&& 1
    .branch (.eq regTmp3 regZero) abortPC,          -- +3: must be 1 (KeyIndQuery true :: _)
    .branch (.lt fbMaxKiLen regALen) abortPC,       -- +4: len ≤ min (n_ki + 1) (2^w - 1)
    .const regTmp3 682,                             -- +5
    .bin .and regSrcB regCur regTmp3,               -- +6
    .branch (.eq regSrcB regTmp3) abortPC,          -- +7: frame guard 682
    .const regTmp3 426,                             -- +8
    .bin .and regSrcB regCur regTmp3,               -- +9
    .const regTmp3 170,                             -- +10
    .branch (.eq regSrcB regTmp3) abortPC,          -- +11: frame guard 426/170
    .branch (.eq fbCapTot regZero) abortPC,         -- +12: total KeyInd cap
    .bin .sub fbCapTot fbCapTot regOne,             -- +13
    .const regTmp3 2047,                            -- +14: RO mask 2047 == 431
    .bin .and regSrcB regCur regTmp3,               -- +15
    .const regTmp3 431,                             -- +16
    .branch (.eq regSrcB regTmp3) (hPC + 33),       -- +17
    .branch (.eq fbCapOn regZero) abortPC,          -- +18: Online cap
    .bin .sub fbCapOn fbCapOn regOne,               -- +19
    .const regTmp3 507,                             -- +20: Send (107) / Recv (123)
    .bin .and regSrcB regCur regTmp3,               -- +21
    .const regTmp3 107,                             -- +22
    .branch (.eq regSrcB regTmp3) (hPC + 27),       -- +23
    .const regTmp3 123,                             -- +24
    .branch (.eq regSrcB regTmp3) (hPC + 30),       -- +25
    .jump (hPC + 36),                               -- +26: OtherOnline → .query
    .branch (.eq fbCapSend regZero) abortPC,        -- +27: Send leaf
    .bin .sub fbCapSend fbCapSend regOne,           -- +28
    .jump (hPC + 36),                               -- +29
    .branch (.eq fbCapRecv regZero) abortPC,        -- +30: Recv leaf
    .bin .sub fbCapRecv fbCapRecv regOne,           -- +31
    .jump (hPC + 36),                               -- +32
    .branch (.eq fbCapRo regZero) abortPC,          -- +33: RO leaf
    .bin .sub fbCapRo fbCapRo regOne,               -- +34
    .jump (hPC + 36),                               -- +35
    .query regAPtr regALen regAOut regOutLen ]      -- +36: THE ONE KeyIndQuery `.query`!

@[simp] theorem kiCapHubCore_length {r_A : ℕ} (abortPC hPC : ℕ) :
    (kiCapHubCore (r_A := r_A) abortPC hPC).length = 37 := rfl

/-- 12-instruction `BhG` total + per-kind (`bhQueryKind`, `4095/860`) guard at `kgPC`. -/
@[expose] def fbKindGuardCode {r_A : ℕ} (abortPC kgPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .branch (.eq fbBhTot regZero) abortPC,
    .bin .sub fbBhTot fbBhTot regOne,
    .load regCur regStage,
    .const regTmp3 4095,
    .bin .and regTmp1 regCur regTmp3,
    .const regTmp3 860,
    .branch (.eq regTmp1 regTmp3) (kgPC + 10),
    .branch (.eq fbKindCnt0 regZero) abortPC,
    .bin .sub fbKindCnt0 fbKindCnt0 regOne,
    .jump (kgPC + 12),
    .branch (.eq fbKindCnt1 regZero) abortPC,
    .bin .sub fbKindCnt1 fbKindCnt1 regOne ]

@[simp] theorem fbKindGuardCode_length {r_A : ℕ} (abortPC kgPC : ℕ) :
    (fbKindGuardCode (r_A := r_A) abortPC kgPC).length = 12 := rfl

/-- Full parameter bundle for the Catch-C abort-aware Bank-`0..3` flat 2-stage linked machine. -/
structure FB3AParams where
  w : ℕ
  slotWords : ℕ
  n_ki : ℕ
  n0 : ℕ
  nAns0 : ℕ
  nIO : ℕ
  nAns1 : ℕ
  qFuel1 : ℕ
  c_R1_cap : ℕ
  c_R2_cap : ℕ
  q_ro_cap : ℕ
  q_send_cap : ℕ
  q_recv_cap : ℕ
  q_on_cap : ℕ
  q_tot_cap : ℕ
  qTot_bh_cap : ℕ
  cnt0_cap : ℕ
  cnt1_cap : ℕ
  r_A : ℕ
  p_A : RAMProgram r_A
  R₁ : OracleRAMTransducer
  hr₁ : R₁.r ≤ 256
  R₂ : OracleRAMTransducer
  hr₂ : R₂.r ≤ 256

namespace FB3AParams

abbrev regs (P : FB3AParams) : ℕ := linkRegs rChain P.r_A

-- Fixed PC table (all `R₂`, `R₁`, and glue segments sit BEFORE `advBasePC`!).
abbrev abortPC (_ : FB3AParams) : ℕ := 19
abbrev r1MPrimHubPC (_ : FB3AParams) : ℕ := 22
abbrev kiCapHubPC (_ : FB3AParams) : ℕ := 36
abbrev r2InitPC (_ : FB3AParams) : ℕ := 80
@[expose] def u2Init (P : FB3AParams) : ℕ := relocR2UnitLen P.hr₂ P.R₂.initP
@[expose] def u2Handle (P : FB3AParams) : ℕ := relocR2UnitLen P.hr₂ P.R₂.handleP
@[expose] def u2Fin (P : FB3AParams) : ℕ := relocR2UnitLen P.hr₂ P.R₂.finishP
@[expose] def u1Init (P : FB3AParams) : ℕ :=
  (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) 0 0 0 0 0 0 P.R₁.initP).length
@[expose] def u1Handle (P : FB3AParams) : ℕ :=
  (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) 0 0 0 0 0 0 P.R₁.handleP).length
@[expose] def u1Fin (P : FB3AParams) : ℕ :=
  (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) 0 0 0 0 0 0 P.R₁.finishP).length

abbrev r2HandlePC (P : FB3AParams) : ℕ := P.r2InitPC + P.u2Init
abbrev r2FinPC (P : FB3AParams) : ℕ := P.r2HandlePC + P.u2Handle
abbrev r1InitPC (P : FB3AParams) : ℕ := P.r2FinPC + P.u2Fin
abbrev r1HandlePC (P : FB3AParams) : ℕ := P.r1InitPC + P.u1Init
abbrev r1FinPC (P : FB3AParams) : ℕ := P.r1HandlePC + P.u1Handle
abbrev advQPC (P : FB3AParams) : ℕ := P.r1FinPC + P.u1Fin
abbrev advQRetPC (P : FB3AParams) : ℕ := P.advQPC + 56
abbrev advHaltPC (P : FB3AParams) : ℕ := P.advQRetPC + 54
abbrev r1HaltPC (P : FB3AParams) : ℕ := P.advHaltPC + 10
abbrev r1QPC (P : FB3AParams) : ℕ := P.r1HaltPC + 10
abbrev r1InitQPC (P : FB3AParams) : ℕ := P.r1QPC
abbrev r1HandleQPC (P : FB3AParams) : ℕ := P.r1QPC + 6
abbrev r1FinQPC (P : FB3AParams) : ℕ := P.r1QPC + 12
abbrev r1GameQPC (P : FB3AParams) : ℕ := P.r1QPC + 18
abbrev r1GameRetPC (P : FB3AParams) : ℕ := P.r1GameQPC + 71
abbrev finalHaltPC (P : FB3AParams) : ℕ := P.r1GameRetPC + 90
abbrev advBasePC (P : FB3AParams) : ℕ := P.finalHaltPC + 2

abbrev r2InitDisp (P : FB3AParams) : ℕ := relocR2DispPC P.r2InitPC P.R₂.initP
abbrev r2HandleDisp (P : FB3AParams) : ℕ := relocR2DispPC P.r2HandlePC P.R₂.handleP
abbrev r2FinDisp (P : FB3AParams) : ℕ := relocR2DispPC P.r2FinPC P.R₂.finishP
abbrev r1InitDisp (P : FB3AParams) : ℕ := relocCallDispPC2 P.r1InitPC P.R₁.initP
abbrev r1HandleDisp (P : FB3AParams) : ℕ := relocCallDispPC2 P.r1HandlePC P.R₁.handleP
abbrev r1FinDisp (P : FB3AParams) : ℕ := relocCallDispPC2 P.r1FinPC P.R₁.finishP
abbrev advDispPC (P : FB3AParams) : ℕ := advDispBasePC P.advBasePC P.p_A

/-- 19-instruction boot segment (`PC 0..18`). -/
@[expose] def bootSeg (P : FB3AParams) : RAMProgram P.regs :=
  let m := 2 ^ P.w - 1
  [ .const regZero 0,
    .const regOne 1,
    .const regW P.w,
    .const regBank (2 * bankSz P.w),
    .const regBankSz (bankSz P.w),
    .const (sBank fb3aJ0) (bankSz P.w),
    .const (sFuel1 fb3aJ0) (min P.qFuel1 m),
    .const fbMaxKiLen (min (P.n_ki + 1) m),
    .const fbCapR1Mp (min P.c_R1_cap m),
    .const fbCapR2Mp (min P.c_R2_cap m),
    .const fbCapRo (min P.q_ro_cap m),
    .const fbCapSend (min P.q_send_cap m),
    .const fbCapRecv (min P.q_recv_cap m),
    .const fbCapOn (min P.q_on_cap m),
    .const fbCapTot (min P.q_tot_cap m),
    .const fbBhTot (min P.qTot_bh_cap m),
    .const fbKindCnt0 (min P.cnt0_cap m),
    .const fbKindCnt1 (min P.cnt1_cap m),
    .jump P.r2InitPC ]

/-- 3-instruction abort segment (`PC 19..21`), outputting `[false]`. -/
@[expose] def abortSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .const regAPtr (fb3aAbortSlot P.w P.slotWords),
    .store regAPtr regZero,
    .halt regAPtr regOne ]

/-- 14-instruction `R₁` MPrimGA-only Hub (`PC 22..35`, `.query` at `PC 28`). -/
@[expose] def r1MPrimHubSeg (P : FB3AParams) : RAMProgram P.regs :=
  mprimGuardQueryCode regAPtr regALen regAOut regOutLen fbCapR1Mp P.abortPC P.abortPC ++
  idxTableCode (regHubCaller hrChain) regTmp1 0
    [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC

/-- 44-instruction `R₂` `KeyIndQuery` 5-cap Hub (`PC 36..79`, `.query` at `PC 72`). -/
@[expose] def kiCapHubSeg (P : FB3AParams) : RAMProgram P.regs :=
  kiCapHubCore P.abortPC P.kiCapHubPC ++
  idxTableCode (regHubCaller hrChain) regTmp1 0
    [P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp] P.abortPC

@[expose] def r2InitSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocR2Unit P.hr₂ 0 P.r2InitPC P.r1InitPC P.kiCapHubPC P.abortPC P.R₂.initP

@[expose] def r2HandleSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocR2Unit P.hr₂ 1 P.r2HandlePC P.r1GameRetPC P.kiCapHubPC P.abortPC P.R₂.handleP

@[expose] def r2FinSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocR2Unit P.hr₂ 2 P.r2FinPC P.finalHaltPC P.kiCapHubPC P.abortPC P.R₂.finishP

@[expose] def r1InitSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocCallUnit2 (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) (bankSz P.w) (bankSz P.w)
    P.r1InitPC P.r1InitQPC P.advBasePC P.abortPC P.R₁.initP

@[expose] def r1HandleSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocCallUnit2 (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) (bankSz P.w) (bankSz P.w)
    P.r1HandlePC P.r1HandleQPC P.advQRetPC P.abortPC P.R₁.handleP

@[expose] def r1FinSeg (P : FB3AParams) : RAMProgram P.regs :=
  relocCallUnit2 (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0) (bankSz P.w) (bankSz P.w)
    P.r1FinPC P.r1FinQPC P.r1HaltPC P.abortPC P.R₁.finishP

/-- 56-instruction `A → R₁.handleP` query bridge at `advQPC`. -/
@[expose] def advQSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .branch (.eq (sFuel1 fb3aJ0) regZero) P.abortPC,
    .bin .sub (sFuel1 fb3aJ0) (sFuel1 fb3aJ0) regOne,
    .copy regAdvSaveOut regAOut,
    .copy regAdvSaveRet regRetIdx,
    .copy regAdvSaveQLen regALen,
    .const regOutPtr (fb3aAdvQSlot P.w P.slotWords),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (P.advQPC + 7) ++
  [ .const regBank (bankSz P.w) ] ++
  ramLoadAtBankCode regOutPtr regAdvSaveQLen (P.advQPC + 30) ++
  [ .jump P.r1HandlePC ]

/-- 54-instruction `R₁.handleP → A` answer bridge with `nAns0` length guard at `advQRetPC`. -/
@[expose] def advQRetSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .const regTmp1 (min P.nAns0 (2 ^ P.w - 1)),
    .branch (.lt regTmp1 regALen) P.abortPC,
    .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (fb3aAdvQSlot P.w P.slotWords),
    .copy regALen regAdvSaveQLen,
    .copy regAOut regAdvSaveOut ] ++
  concatPackToACode (P.advQRetPC + 7) ++
  [ .copy regRetIdx regAdvSaveRet,
    .jump P.advDispPC ]

/-- 10-instruction `A → R₁.finishP` halt bridge at `advHaltPC`. -/
@[expose] def advHaltSeg (P : FB3AParams) : RAMProgram P.regs :=
  extractBoolBitCode (sBit fb3aJ0) P.advHaltPC ++
  [ .const regBank (bankSz P.w) ] ++
  loadBoolAtBankCode (sBit fb3aJ0) ++
  [ .jump P.r1FinPC ]

/-- 10-instruction `R₁.finishP → R₂.finishP` halt bridge at `r1HaltPC`. -/
@[expose] def r1HaltSeg (P : FB3AParams) : RAMProgram P.regs :=
  extractBoolBitCode (sBit fb3aJ1) P.r1HaltPC ++
  [ .const regBank (2 * bankSz P.w) ] ++
  loadBoolAtBankCode (sBit fb3aJ1) ++
  [ .jump P.r2FinPC ]

/-- 18-instruction `R₁` 3-phase query router (`false :: _` → `r1MPrimHubPC`, `true :: _` → `r1GameQPC`). -/
@[expose] def r1QSeg (P : FB3AParams) : RAMProgram P.regs :=
  stagePhaseRouterCode fb3aJ0 0 0 P.r1MPrimHubPC P.r1GameQPC ++
  stagePhaseRouterCode fb3aJ0 1 1 P.r1MPrimHubPC P.r1GameQPC ++
  stagePhaseRouterCode fb3aJ0 2 2 P.r1MPrimHubPC P.r1GameQPC

/-- 71-instruction `R₁ → R₂.handleP` `BhGA` query bridge with `nIO` + `fbKindGuardCode` at `r1GameQPC`. -/
@[expose] def r1GameQSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .copy (sSaveOut fb3aJ0) regAOut,
    .copy (sSaveRet fb3aJ0) regRetIdx,
    .copy regOutPtr regAPtr,
    .copy regOutLen regALen,
    .const regStage (fb3aR1QSlot P.w P.slotWords) ] ++
  wordShiftRight1PackCode (P.r1GameQPC + 5) ++
  [ .copy (sSaveQLen fb3aJ0) regSrcB,
    .const regTmp1 (min P.nIO (2 ^ P.w - 1)),
    .branch (.lt regTmp1 regSrcB) P.abortPC ] ++
  fbKindGuardCode P.abortPC (P.r1GameQPC + 32) ++
  [ .const regBank (2 * bankSz P.w) ] ++
  ramLoadAtBankCode regStage (sSaveQLen fb3aJ0) (P.r1GameQPC + 45) ++
  [ .jump P.r2HandlePC ]

/-- 90-instruction `R₂.handleP → R₁` answer bridge with Catch-C `outBits = []` early-abort and
`nAns1` length guard at `r1GameRetPC`. -/
@[expose] def r1GameRetSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .branch (.eq regOutLen regZero) P.abortPC,
    .const regTmp1 (min P.nAns1 (2 ^ P.w - 1)),
    .branch (.lt regTmp1 regOutLen) P.abortPC,
    .const regStage (fb3aR1QSlot P.w P.slotWords),
    .copy regALen (sSaveQLen fb3aJ0),
    .const regAOut (fb3aR1AnsSlot P.w P.slotWords) ] ++
  concatPackToACode (P.r1GameRetPC + 6) ++
  [ .const regOutPtr (fb3aR1AnsSlot P.w P.slotWords),
    .copy regOutLen regSrcB,
    .copy regStage (sSaveOut fb3aJ0),
    .const regPaused 1 ] ++
  wordShiftLeft1Code (P.r1GameRetPC + 55) ++
  [ .copy regOutLen regSrcB,
    .copy regRetIdx (sSaveRet fb3aJ0) ] ++
  idxTableCode (sSavePh fb3aJ0) regTmp1 0
    [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC

/-- 2-instruction `R₂.finishP` canonical `Bool` exit at `finalHaltPC`. -/
@[expose] def finalHaltSeg (P : FB3AParams) : RAMProgram P.regs :=
  [ .branch (.eq regOutLen regZero) P.abortPC,
    .halt regOutPtr regOne ]

/-- Compiled Bank-`0` adversary `p_A` placed LAST at `advBasePC`. -/
@[expose] def advSeg (P : FB3AParams) : RAMProgram P.regs :=
  compileAdvUnit (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    P.advBasePC P.advQPC P.advHaltPC P.abortPC P.p_A

/-- Complete Bank-`0..3` Catch-C abort-aware 6-cap flat 2-stage linked program `P.prog`.
Right-associated so WHNF inspection of `P.prog` is `O(1)` instead of `O(2^18)`. -/
@[expose] def prog (P : FB3AParams) : RAMProgram P.regs :=
  P.bootSeg ++ (P.abortSeg ++ (P.r1MPrimHubSeg ++ (P.kiCapHubSeg ++
  (P.r2InitSeg ++ (P.r2HandleSeg ++ (P.r2FinSeg ++
  (P.r1InitSeg ++ (P.r1HandleSeg ++ (P.r1FinSeg ++
  (P.advQSeg ++ (P.advQRetSeg ++ (P.advHaltSeg ++ (P.r1HaltSeg ++
  (P.r1QSeg ++ (P.r1GameQSeg ++ (P.r1GameRetSeg ++ (P.finalHaltSeg ++
  P.advSeg)))))))))))))))))

@[simp] theorem bootSeg_length (P : FB3AParams) : P.bootSeg.length = 19 := rfl
@[simp] theorem abortSeg_length (P : FB3AParams) : P.abortSeg.length = 3 := rfl
@[simp] theorem r1MPrimHubSeg_length (P : FB3AParams) : P.r1MPrimHubSeg.length = 14 := by
  simp [r1MPrimHubSeg]
@[simp] theorem kiCapHubSeg_length (P : FB3AParams) : P.kiCapHubSeg.length = 44 := by
  simp [kiCapHubSeg]
@[simp] theorem r2InitSeg_length (P : FB3AParams) : P.r2InitSeg.length = P.u2Init :=
  relocR2Unit_length P.hr₂ _ _ _ _ _ _
@[simp] theorem r2HandleSeg_length (P : FB3AParams) : P.r2HandleSeg.length = P.u2Handle :=
  relocR2Unit_length P.hr₂ _ _ _ _ _ _
@[simp] theorem r2FinSeg_length (P : FB3AParams) : P.r2FinSeg.length = P.u2Fin :=
  relocR2Unit_length P.hr₂ _ _ _ _ _ _
@[simp] theorem r1InitSeg_length (P : FB3AParams) : P.r1InitSeg.length = P.u1Init :=
  Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_eq_zero _ _ _ _ _ _ _ _ _
@[simp] theorem r1HandleSeg_length (P : FB3AParams) : P.r1HandleSeg.length = P.u1Handle :=
  Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_eq_zero _ _ _ _ _ _ _ _ _
@[simp] theorem r1FinSeg_length (P : FB3AParams) : P.r1FinSeg.length = P.u1Fin :=
  Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_eq_zero _ _ _ _ _ _ _ _ _
@[simp] theorem advQSeg_length (P : FB3AParams) : P.advQSeg.length = 56 := by simp [advQSeg]
@[simp] theorem advQRetSeg_length (P : FB3AParams) : P.advQRetSeg.length = 54 := by simp [advQRetSeg]
@[simp] theorem advHaltSeg_length (P : FB3AParams) : P.advHaltSeg.length = 10 := by simp [advHaltSeg]
@[simp] theorem r1HaltSeg_length (P : FB3AParams) : P.r1HaltSeg.length = 10 := by simp [r1HaltSeg]
@[simp] theorem r1QSeg_length (P : FB3AParams) : P.r1QSeg.length = 18 := by simp [r1QSeg]
@[simp] theorem r1GameQSeg_length (P : FB3AParams) : P.r1GameQSeg.length = 71 := by simp [r1GameQSeg]
@[simp] theorem r1GameRetSeg_length (P : FB3AParams) : P.r1GameRetSeg.length = 90 := by simp [r1GameRetSeg]
@[simp] theorem finalHaltSeg_length (P : FB3AParams) : P.finalHaltSeg.length = 2 := rfl

theorem pcEqs (P : FB3AParams) :
    P.abortPC = 19 ∧ P.r1MPrimHubPC = 22 ∧ P.kiCapHubPC = 36 ∧ P.r2InitPC = 80 ∧
    P.r2HandlePC = P.r2InitPC + P.u2Init ∧ P.r2FinPC = P.r2HandlePC + P.u2Handle ∧
    P.r1InitPC = P.r2FinPC + P.u2Fin ∧ P.r1HandlePC = P.r1InitPC + P.u1Init ∧
    P.r1FinPC = P.r1HandlePC + P.u1Handle ∧ P.advQPC = P.r1FinPC + P.u1Fin ∧
    P.advQRetPC = P.advQPC + 56 ∧ P.advHaltPC = P.advQRetPC + 54 ∧
    P.r1HaltPC = P.advHaltPC + 10 ∧ P.r1QPC = P.r1HaltPC + 10 ∧
    P.r1InitQPC = P.r1QPC ∧ P.r1HandleQPC = P.r1QPC + 6 ∧ P.r1FinQPC = P.r1QPC + 12 ∧
    P.r1GameQPC = P.r1QPC + 18 ∧ P.r1GameRetPC = P.r1GameQPC + 71 ∧
    P.finalHaltPC = P.r1GameRetPC + 90 ∧ P.advBasePC = P.finalHaltPC + 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prog_segments (P : FB3AParams) :
    ProgAt P.prog 0 P.bootSeg ∧
    ProgAt P.prog P.abortPC P.abortSeg ∧
    ProgAt P.prog P.r1MPrimHubPC P.r1MPrimHubSeg ∧
    ProgAt P.prog P.kiCapHubPC P.kiCapHubSeg ∧
    ProgAt P.prog P.r2InitPC P.r2InitSeg ∧
    ProgAt P.prog P.r2HandlePC P.r2HandleSeg ∧
    ProgAt P.prog P.r2FinPC P.r2FinSeg ∧
    ProgAt P.prog P.r1InitPC P.r1InitSeg ∧
    ProgAt P.prog P.r1HandlePC P.r1HandleSeg ∧
    ProgAt P.prog P.r1FinPC P.r1FinSeg ∧
    ProgAt P.prog P.advQPC P.advQSeg ∧
    ProgAt P.prog P.advQRetPC P.advQRetSeg ∧
    ProgAt P.prog P.advHaltPC P.advHaltSeg ∧
    ProgAt P.prog P.r1HaltPC P.r1HaltSeg ∧
    ProgAt P.prog P.r1QPC P.r1QSeg ∧
    ProgAt P.prog P.r1GameQPC P.r1GameQSeg ∧
    ProgAt P.prog P.r1GameRetPC P.r1GameRetSeg ∧
    ProgAt P.prog P.finalHaltPC P.finalHaltSeg ∧
    ProgAt P.prog P.advBasePC P.advSeg := by
  have hPC := P.pcEqs
  have hAll : ProgAt P.prog 0 P.prog := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  dsimp only [prog] at hAll
  obtain ⟨p0, t1⟩ := ProgAt.split_append hAll
  obtain ⟨p1, t2⟩ := ProgAt.split_append t1
  obtain ⟨p2, t3⟩ := ProgAt.split_append t2
  obtain ⟨p3, t4⟩ := ProgAt.split_append t3
  obtain ⟨p4, t5⟩ := ProgAt.split_append t4
  obtain ⟨p5, t6⟩ := ProgAt.split_append t5
  obtain ⟨p6, t7⟩ := ProgAt.split_append t6
  obtain ⟨p7, t8⟩ := ProgAt.split_append t7
  obtain ⟨p8, t9⟩ := ProgAt.split_append t8
  obtain ⟨p9, t10⟩ := ProgAt.split_append t9
  obtain ⟨p10, t11⟩ := ProgAt.split_append t10
  obtain ⟨p11, t12⟩ := ProgAt.split_append t11
  obtain ⟨p12, t13⟩ := ProgAt.split_append t12
  obtain ⟨p13, t14⟩ := ProgAt.split_append t13
  obtain ⟨p14, t15⟩ := ProgAt.split_append t14
  obtain ⟨p15, t16⟩ := ProgAt.split_append t15
  obtain ⟨p16, t17⟩ := ProgAt.split_append t16
  obtain ⟨p17, p18⟩ := ProgAt.split_append t17
  have hCast : ∀ {a b : ℕ} {xs : RAMProgram P.regs}, ProgAt P.prog a xs → a = b → ProgAt P.prog b xs :=
    fun h heq => heq ▸ h
  refine ⟨p0,
    hCast p1 (by simp),
    hCast p2 (by simp),
    hCast p3 (by simp),
    hCast p4 (by simp),
    hCast p5 (by simp),
    hCast p6 (by simp),
    hCast p7 (by simp),
    hCast p8 (by simp),
    hCast p9 (by simp),
    hCast p10 (by simp),
    hCast p11 (by simp),
    hCast p12 (by simp),
    hCast p13 (by simp),
    hCast p14 (by simp),
    hCast p15 (by simp),
    hCast p16 (by simp),
    hCast p17 (by simp),
    hCast p18 (by simp)⟩

theorem prog_length_eq (P : FB3AParams) : P.prog.length = P.advBasePC + P.advSeg.length := by
  have hPC := P.pcEqs
  simp only [prog, List.length_append, bootSeg_length, abortSeg_length, r1MPrimHubSeg_length,
    kiCapHubSeg_length, r2InitSeg_length, r2HandleSeg_length, r2FinSeg_length,
    r1InitSeg_length, r1HandleSeg_length, r1FinSeg_length, advQSeg_length, advQRetSeg_length,
    advHaltSeg_length, r1HaltSeg_length, r1QSeg_length, r1GameQSeg_length, r1GameRetSeg_length,
    finalHaltSeg_length]
  omega

private theorem fb3a_arith_sum (a b c d e f g : ℕ) :
    500 * 19 + (500 * 3 + (500 * 14 + (500 * 44 +
    (a + (b + (c +
    (d + (e + (f +
    (500 * 56 + (500 * 54 + (500 * 10 + (500 * 10 +
    (500 * 18 + (500 * 71 + (500 * 90 + (500 * 2 +
    (512 * g + 456)))))))))))))))))) ≤
      512 * g + (d + e + f) + (a + b + c) + 195956 := by
  omega

/-- **Tight flat 2-stage description-bit bound:**
`ramProgramBits P.prog + 1 ≤ 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000`. -/
theorem ramProgramBits_prog_le (P : FB3AParams) {D_A : ℕ}
    (G : FB3AGeom P.w P.slotWords)
    (hpA : ramProgramBits P.p_A ≤ D_A)
    (hPCImm : 28 * (P.R₁.initP.length + P.R₁.handleP.length + P.R₁.finishP.length +
        P.R₂.initP.length + P.R₂.handleP.length + P.R₂.finishP.length) + 12 * D_A + 2000 < immCapC) :
    ramProgramBits P.prog + (BitCodec.encode false).length ≤
      512 * D_A + relocTransducer1BitsTight P.R₁ + relocTransducer1BitsTight P.R₂ + 200000 := by
  have hPC := P.pcEqs
  have hPow192 : 2 ^ P.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G.hw_hi
  have h2wImm : 2 ^ P.w < immCapC := by unfold immCapC; omega
  have hBkLt : bankSz P.w < immCapC := by have := G.pow_eq; omega
  have h2BkLt : 2 * bankSz P.w < immCapC := by have := G.pow_eq; omega
  have hSlotLt : ∀ s ≤ 5, fb3aSlot P.w P.slotWords s < immCapC := fun s hs => by
    unfold fb3aSlot
    have hMul : s * P.slotWords ≤ 5 * P.slotWords := Nat.mul_le_mul_right P.slotWords hs
    have := G.hSlot_fit; have := G.pow_eq; omega
  have h6Len : ∀ {r : ℕ} (xs : RAMProgram r), 6 * xs.length ≤ (xs.map ramInstrBits).sum := by
    intro r xs; induction xs with
    | nil => simp
    | cons x xs ih => have := ramInstrBits_ge_six x; simp; omega
  have hpALen : P.p_A.length ≤ D_A := by
    have := h6Len P.p_A; unfold ramProgramBits at hpA; omega
  have hu2I : P.u2Init ≤ 27 * P.R₂.initP.length + 1 := by
    rw [← P.r2InitSeg_length]; exact relocR2Unit_length_le P.hr₂ _ _ _ _ _ _
  have hu2H : P.u2Handle ≤ 27 * P.R₂.handleP.length + 1 := by
    rw [← P.r2HandleSeg_length]; exact relocR2Unit_length_le P.hr₂ _ _ _ _ _ _
  have hu2F : P.u2Fin ≤ 27 * P.R₂.finishP.length + 1 := by
    rw [← P.r2FinSeg_length]; exact relocR2Unit_length_le P.hr₂ _ _ _ _ _ _
  have hQHLe : ∀ {r : ℕ} (pc : ℕ) (xs : RAMProgram r),
      (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length := by
    intro r pc xs; induction xs generalizing pc with
    | nil => simp [advQuerySitesAux, advHaltSitesAux]
    | cons x xs ih =>
        have := ih (pc + 1)
        cases x <;> simp [advQuerySitesAux, advHaltSitesAux] <;> omega
  have hu1I : P.u1Init ≤ 24 * P.R₁.initP.length + 2 := by
    rw [← P.r1InitSeg_length]
    have h1 := relocCallUnit2_length_le (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) P.r1InitPC P.r1InitQPC P.advBasePC P.abortPC P.R₁.initP
    have h2 := hQHLe 0 P.R₁.initP
    change (relocCallUnit2 _ _ _ _ _ _ _ _ _).length ≤ _
    omega
  have hu1H : P.u1Handle ≤ 24 * P.R₁.handleP.length + 2 := by
    rw [← P.r1HandleSeg_length]
    have h1 := relocCallUnit2_length_le (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) P.r1HandlePC P.r1HandleQPC P.advQRetPC P.abortPC P.R₁.handleP
    have h2 := hQHLe 0 P.R₁.handleP
    change (relocCallUnit2 _ _ _ _ _ _ _ _ _).length ≤ _
    omega
  have hu1F : P.u1Fin ≤ 24 * P.R₁.finishP.length + 2 := by
    rw [← P.r1FinSeg_length]
    have h1 := relocCallUnit2_length_le (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) P.r1FinPC P.r1FinQPC P.r1HaltPC P.abortPC P.R₁.finishP
    have h2 := hQHLe 0 P.R₁.finishP
    change (relocCallUnit2 _ _ _ _ _ _ _ _ _).length ≤ _
    omega
  have hAdvLen : P.advSeg.length ≤ 12 * P.p_A.length + 2 := by
    have h1 := compileAdvUnit_length_le (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB P.advBasePC P.advQPC P.advHaltPC P.abortPC P.p_A
    have h2 := hQHLe 0 P.p_A
    change (compileAdvUnit _ _ _ _ _ _ _ _ _ _ _ P.p_A).length ≤ _
    omega
  have hTotLt : P.prog.length < immCapC := by
    rw [P.prog_length_eq]; omega
  have hAdvBaseLt : P.advBasePC < immCapC := by omega
  have hAdvDispLt : P.advDispPC < immCapC := by
    unfold advDispPC advDispBasePC
    have h2 := hQHLe 0 P.p_A
    omega
  -- Bound each of the 6 transducer phases by `relocPhaseBitsTight`
  have hR2I : (P.r2InitSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₂.initP :=
    relocR2Unit_instrSum_le_tight P.hr₂ 0 P.r2InitPC P.r1InitPC P.kiCapHubPC P.abortPC P.R₂.initP
      (by decide) (by omega) (by omega) (by omega) (by change P.r2InitPC + P.r2InitSeg.length < immCapC; rw [P.r2InitSeg_length]; omega)
  have hR2H : (P.r2HandleSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₂.handleP :=
    relocR2Unit_instrSum_le_tight P.hr₂ 1 P.r2HandlePC P.r1GameRetPC P.kiCapHubPC P.abortPC P.R₂.handleP
      (by decide) (by omega) (by omega) (by omega) (by change P.r2HandlePC + P.r2HandleSeg.length < immCapC; rw [P.r2HandleSeg_length]; omega)
  have hR2F : (P.r2FinSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₂.finishP :=
    relocR2Unit_instrSum_le_tight P.hr₂ 2 P.r2FinPC P.finalHaltPC P.kiCapHubPC P.abortPC P.R₂.finishP
      (by decide) (by omega) (by omega) (by omega) (by change P.r2FinPC + P.r2FinSeg.length < immCapC; rw [P.r2FinSeg_length]; omega)
  have hR1I : (P.r1InitSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₁.initP :=
    relocCallUnit2_instrSum_le_sites_immCapC (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) P.r1InitPC P.r1InitQPC P.advBasePC P.abortPC P.R₁.initP
      (fun _ => regSmall_fR_chain _) (regSmall_fR_chain _) hBkLt hBkLt
      (by change P.r1InitPC + P.r1InitSeg.length < immCapC; rw [P.r1InitSeg_length]; omega)
      (by omega) (by omega) (by unfold immCapC; omega)
  have hR1H : (P.r1HandleSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₁.handleP :=
    relocCallUnit2_instrSum_le_sites_immCapC (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) P.r1HandlePC P.r1HandleQPC P.advQRetPC P.abortPC P.R₁.handleP
      (fun _ => regSmall_fR_chain _) (regSmall_fR_chain _) hBkLt hBkLt
      (by change P.r1HandlePC + P.r1HandleSeg.length < immCapC; rw [P.r1HandleSeg_length]; omega)
      (by omega) (by omega) (by unfold immCapC; omega)
  have hR1F : (P.r1FinSeg.map ramInstrBits).sum ≤ relocPhaseBitsTight P.R₁.finishP :=
    relocCallUnit2_instrSum_le_sites_immCapC (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) P.r1FinPC P.r1FinQPC P.r1HaltPC P.abortPC P.R₁.finishP
      (fun _ => regSmall_fR_chain _) (regSmall_fR_chain _) hBkLt hBkLt
      (by change P.r1FinPC + P.r1FinSeg.length < immCapC; rw [P.r1FinSeg_length]; omega)
      (by omega) (by omega) (by unfold immCapC; omega)
  -- Bound `advSeg` by `512 * (P.p_A.map ramInstrBits).sum + 456` (`r_A`-unbounded!)
  have hAdvBits : (P.advSeg.map ramInstrBits).sum ≤ 512 * (P.p_A.map ramInstrBits).sum + 456 :=
    Computational.Proofs.WordRAM.Link.BankedChainStep.compileAdvUnit_instrSum_le_chain
      P.advBasePC P.advQPC P.advHaltPC P.abortPC P.p_A
      (by change P.advBasePC + P.advSeg.length ≤ 2 ^ 198; rw [← P.prog_length_eq]; unfold immCapC at hTotLt; omega)
      (by unfold immCapC at hAdvBaseLt; omega)
      (by unfold immCapC at hAdvBaseLt; omega)
      (by omega)
  -- Bound all 12 constant-length glue segments via `ProgSmallC` (`≤ 500 * len`)!
  have hPS : ∀ (xs : RAMProgram P.regs), ProgSmallC xs →
      (xs.map ramInstrBits).sum ≤ 500 * xs.length :=
    fun xs h => ramInstrBits_sum_le_of_progSmallC h
  have hMinLt : ∀ v, min v (2 ^ P.w - 1) < immCapC := fun v =>
    lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hRS : ∀ k (hk : k < 22), RegSmall (sysReg (r_R := rChain) (r_A := P.r_A) k hk) = true :=
    fun k hk => regSmall_sys hk
  have hRF : ∀ j : Fin rChain, RegSmall (fR (r_A := P.r_A) j) = true := regSmall_fR_chain
  have hC0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hC1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hCAb : P.abortPC < immCapC := by unfold immCapC; omega
  have hWLt : P.w < immCapC := by have := G.hw_hi; unfold immCapC; omega
  have hPS_boot : ProgSmallC P.bootSeg := by
    simp only [bootSeg, ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, InstrSmallC, sBank, sFuel1, fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend,
      fbCapRecv, fbCapOn, fbCapTot, fbBhTot, fbKindCnt0, fbKindCnt1,
      hRS, hRF, hC0, hC1, hWLt, h2BkLt, hBkLt, hMinLt, and_self, true_and]
    omega
  have hPS_abort : ProgSmallC P.abortSeg := by
    simp only [abortSeg, ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, InstrSmallC, fb3aAbortSlot, hRS, hSlotLt 4 (by decide), and_self]
  have hR1DispsLt : ∀ t ∈ [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp], t < immCapC := by
    have hDispLe : ∀ (basePC qPC exPC : ℕ) (p : RAMProgram P.R₁.r),
        relocCallDispPC2 basePC p ≤
          basePC + (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
            (bankSz P.w) (bankSz P.w) basePC qPC exPC P.abortPC p).length := fun basePC qPC exPC p => by
      dsimp only [relocCallUnit2, relocCallDispPC2]
      simp only [List.length_append,
        Computational.Proofs.WordRAM.Link.RelocCallUnit2.compileCallBodyAux2_length,
        Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallQStubsAux_length,
        Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallHStubsAux_length]
      omega
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have := hDispLe P.r1InitPC P.r1InitQPC P.advBasePC P.R₁.initP
      change relocCallDispPC2 P.r1InitPC P.R₁.initP ≤ P.r1InitPC + P.r1InitSeg.length at this
      rw [P.r1InitSeg_length] at this; dsimp only [r1InitDisp]; omega
    · have := hDispLe P.r1HandlePC P.r1HandleQPC P.advQRetPC P.R₁.handleP
      change relocCallDispPC2 P.r1HandlePC P.R₁.handleP ≤ P.r1HandlePC + P.r1HandleSeg.length at this
      rw [P.r1HandleSeg_length] at this; dsimp only [r1HandleDisp]; omega
    · have := hDispLe P.r1FinPC P.r1FinQPC P.r1HaltPC P.R₁.finishP
      change relocCallDispPC2 P.r1FinPC P.R₁.finishP ≤ P.r1FinPC + P.r1FinSeg.length at this
      rw [P.r1FinSeg_length] at this; dsimp only [r1FinDisp]; omega
  have hPS_r1Hub : ProgSmallC P.r1MPrimHubSeg := by
    unfold r1MPrimHubSeg mprimGuardQueryCode
    refine progSmallC_append ?_ (idxTableCode_progSmallC (regHubCaller hrChain) regTmp1
      (hRF _) (hRS _ _) 0 [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hCAb hR1DispsLt)
    simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      InstrSmallC, fbCapR1Mp, hRS, hRF, hCAb, and_self]
  have hPS_kiHub : ProgSmallC P.kiCapHubSeg := by
    unfold kiCapHubSeg kiCapHubCore
    refine progSmallC_append ?_ (idxTableCode_progSmallC (regHubCaller hrChain) regTmp1
      (hRF _) (hRS _ _) 0 [P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp] P.abortPC
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hCAb fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        have hBL : ∀ {r : ℕ} (hr : r ≤ 256) (p : RAMProgram r),
            relocR2BodyLen p ≤ relocR2UnitLen hr p := fun hr p => by
          unfold relocR2UnitLen relocR2Unit; rw [List.length_append, relocR2Body_length]; omega
        have := hBL P.hr₂ P.R₂.initP; have := hBL P.hr₂ P.R₂.handleP; have := hBL P.hr₂ P.R₂.finishP
        rcases ht with rfl | rfl | rfl <;>
          (dsimp only [r2InitDisp, r2HandleDisp, r2FinDisp, relocR2DispPC, u2Init, u2Handle, u2Fin] at *; omega))
    simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      InstrSmallC, fbMaxKiLen, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      hRS, hRF, hCAb, and_self, and_true, true_and]
    repeat' apply And.intro
    all_goals (unfold immCapC; omega)
  have hPS_advQ : ProgSmallC P.advQSeg := by
    unfold advQSeg
    refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_) ?_
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, fb3aAdvQSlot, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, hRS, hRF, hCAb, hC0, hSlotLt 0 (by decide), and_self]
    · exact streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ _
        (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _) (hRS _ _)
        (hRS _ _) (hRS _ _) (hRS _ _) (by omega)
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC, hRS, hBkLt, and_self]
    · exact ramLoadAtBankCode_progSmallC _ _ _ (hRS _ _) (hRF _) (by omega)
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC]; omega
  have hPS_advQRet : ProgSmallC P.advQRetSeg := by
    unfold advQRetSeg
    refine progSmallC_append (progSmallC_append ?_ (concatPackToACode_progSmallC (by omega))) ?_
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, fb3aAdvQSlot, regAdvSaveQLen, regAdvSaveOut, hRS, hRF, hMinLt, hCAb, hSlotLt 0 (by decide), and_self]
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, regAdvSaveRet, hRS, hRF, hAdvDispLt, and_self]
  have hPS_advHalt : ProgSmallC P.advHaltSeg := by
    unfold advHaltSeg
    refine progSmallC_append (progSmallC_append (progSmallC_append
      (extractBoolBitCode_progSmallC _ _ (hRF _) (by omega))
      (by simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC, hRS, hBkLt, and_self]))
      (loadBoolAtBankCode_progSmallC _ (hRF _)))
      (by simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC]; omega)
  have hPS_r1Halt : ProgSmallC P.r1HaltSeg := by
    unfold r1HaltSeg
    refine progSmallC_append (progSmallC_append (progSmallC_append
      (extractBoolBitCode_progSmallC _ _ (hRF _) (by omega))
      (by simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC, hRS, h2BkLt, and_self]))
      (loadBoolAtBankCode_progSmallC _ (hRF _)))
      (by simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC]; omega)
  have hPS_r1Q : ProgSmallC P.r1QSeg := by
    unfold r1QSeg
    exact progSmallC_append (progSmallC_append
      (stagePhaseRouterCode_progSmallC fb3aJ0 0 0 P.r1MPrimHubPC P.r1GameQPC hC0 hC0 (by unfold immCapC; omega) (by omega))
      (stagePhaseRouterCode_progSmallC fb3aJ0 1 1 P.r1MPrimHubPC P.r1GameQPC hC1 hC1 (by unfold immCapC; omega) (by omega)))
      (stagePhaseRouterCode_progSmallC fb3aJ0 2 2 P.r1MPrimHubPC P.r1GameQPC
        (by unfold immCapC; decide) (by unfold immCapC; decide) (by unfold immCapC; omega) (by omega))
  have hPS_r1GameQ : ProgSmallC P.r1GameQSeg := by
    unfold r1GameQSeg fbKindGuardCode
    refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
      (progSmallC_append (progSmallC_append ?_ (wordShiftRight1PackCode_progSmallC (by omega))) ?_) ?_) ?_) ?_) ?_
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, fb3aR1QSlot, sSaveOut, sSaveRet, hRS, hRF, hSlotLt 1 (by decide), and_self]
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, sSaveQLen, hRS, hRF, hMinLt, hCAb, and_self]
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, fbBhTot, fbKindCnt0, fbKindCnt1, hRS, hRF, hCAb, and_self, and_true, true_and]
      repeat' apply And.intro
      all_goals first | omega | (unfold immCapC; decide)
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC, hRS, h2BkLt, and_self]
    · exact ramLoadAtBankCode_progSmallC _ _ _ (hRS _ _) (hRF _) (by omega)
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq, InstrSmallC]; omega
  have hPS_r1GameRet : ProgSmallC P.r1GameRetSeg := by
    unfold r1GameRetSeg
    refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
      (progSmallC_append ?_ (concatPackToACode_progSmallC (by omega))) ?_)
      (wordShiftLeft1Code_progSmallC (by omega))) ?_)
      (idxTableCode_progSmallC (sSavePh fb3aJ0) regTmp1 (hRF _) (hRS _ _) 0
        [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC
        (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hCAb hR1DispsLt)
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, fb3aR1QSlot, fb3aR1AnsSlot, sSaveQLen, hRS, hRF, hMinLt, hCAb, hSlotLt 1 (by decide), hSlotLt 2 (by decide), and_self]
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, fb3aR1AnsSlot, sSaveOut, hRS, hRF, hC1, hSlotLt 2 (by decide), and_self]
    · simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        InstrSmallC, sSaveRet, hRS, hRF, and_self]
  have hPS_finHalt : ProgSmallC P.finalHaltSeg := by
    simp only [finalHaltSeg, ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, InstrSmallC, hRS, hCAb, and_self]
  have hLenBits : natFieldBits P.prog.length ≤ 392 := natFieldBits_lt_immCapC hTotLt
  have hRegBits : natFieldBits P.regs ≤ 28 + natFieldBits P.r_A :=
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.natFieldBits_linkRegs_rChain_le P.r_A
  have hEncFalse : (BitCodec.encode false).length = 1 := rfl
  have hSumProg : (P.prog.map ramInstrBits).sum ≤
      512 * (P.p_A.map ramInstrBits).sum + relocTransducer1BitsTight P.R₁ +
        relocTransducer1BitsTight P.R₂ + 195956 := by
    have b0 := hPS _ hPS_boot; rw [P.bootSeg_length] at b0
    have b1 := hPS _ hPS_abort; rw [P.abortSeg_length] at b1
    have b2 := hPS _ hPS_r1Hub; rw [P.r1MPrimHubSeg_length] at b2
    have b3 := hPS _ hPS_kiHub; rw [P.kiCapHubSeg_length] at b3
    have b4 := hPS _ hPS_advQ; rw [P.advQSeg_length] at b4
    have b5 := hPS _ hPS_advQRet; rw [P.advQRetSeg_length] at b5
    have b6 := hPS _ hPS_advHalt; rw [P.advHaltSeg_length] at b6
    have b7 := hPS _ hPS_r1Halt; rw [P.r1HaltSeg_length] at b7
    have b8 := hPS _ hPS_r1Q; rw [P.r1QSeg_length] at b8
    have b9 := hPS _ hPS_r1GameQ; rw [P.r1GameQSeg_length] at b9
    have b10 := hPS _ hPS_r1GameRet; rw [P.r1GameRetSeg_length] at b10
    have b11 := hPS _ hPS_finHalt; rw [P.finalHaltSeg_length] at b11
    have hChainSum : (P.prog.map ramInstrBits).sum ≤
        500 * 19 + (500 * 3 + (500 * 14 + (500 * 44 +
        (relocPhaseBitsTight P.R₂.initP + (relocPhaseBitsTight P.R₂.handleP + (relocPhaseBitsTight P.R₂.finishP +
        (relocPhaseBitsTight P.R₁.initP + (relocPhaseBitsTight P.R₁.handleP + (relocPhaseBitsTight P.R₁.finishP +
        (500 * 56 + (500 * 54 + (500 * 10 + (500 * 10 +
        (500 * 18 + (500 * 71 + (500 * 90 + (500 * 2 +
        (512 * (P.p_A.map ramInstrBits).sum + 456)))))))))))))))))) := by
      simp only [prog, List.map_append, List.sum_append]
      exact Nat.add_le_add b0 (Nat.add_le_add b1 (Nat.add_le_add b2 (Nat.add_le_add b3
        (Nat.add_le_add hR2I (Nat.add_le_add hR2H (Nat.add_le_add hR2F
        (Nat.add_le_add hR1I (Nat.add_le_add hR1H (Nat.add_le_add hR1F
        (Nat.add_le_add b4 (Nat.add_le_add b5 (Nat.add_le_add b6 (Nat.add_le_add b7
        (Nat.add_le_add b8 (Nat.add_le_add b9 (Nat.add_le_add b10 (Nat.add_le_add b11 hAdvBits)))))))))))))))))
    refine Nat.le_trans hChainSum ?_
    unfold relocTransducer1BitsTight
    exact fb3a_arith_sum _ _ _ _ _ _ _
  clear * - hpA hLenBits hRegBits hEncFalse hSumProg
  unfold ramProgramBits at hpA ⊢
  rw [hEncFalse]
  omega

end FB3AParams

end ProgramLayout

/-! ## §3. Unconditional Syntactic 6-Cap `QueryBounded` & `AllQueriesFit n_ki` -/

section SyntacticSixCaps

/-- The 6 syntactic query classes enforced by `FB3AParams.prog`. -/
inductive FB3ACapCls where
  | mp | tot | ro | send | recv | on
  deriving DecidableEq

/-- Oracle-query predicate on `(MPrimGA ℓ Pt + keyIndSpec S).Domain` for each cap class. -/
@[expose] def fb3aCapPred (S : Setup) (ℓ : ℕ) (Pt : Type) (cls : FB3ACapCls) :
    (MPrimGA ℓ Pt + keyIndSpec S).Domain → Bool
  | .inl _ => cls == .mp
  | .inr kq =>
      match cls with
      | .mp => false
      | .tot => true
      | .ro => decide (kiSubCls kq = 2)
      | .send => decide (kiSubCls kq = 0)
      | .recv => decide (kiSubCls kq = 1)
      | .on => decide (kiSubCls kq ≠ 2)

/-- List of all `R₂` inline MPrimGA 7-instruction block start PCs `(dPC, rLen, rOutLen)` inside
a single `relocR2Body`. -/
@[expose] def r2MPrimBlocksAux {r₂ : ℕ} : ℕ → RAMProgram r₂ → List (ℕ × Fin r₂ × Fin r₂)
  | _, [] => []
  | curPC, instr :: rest =>
      let tail := r2MPrimBlocksAux (curPC + relocR2InstrLen instr) rest
      match instr with
      | .query _ len _ outLen => (curPC + 7, len, outLen) :: tail
      | _ => tail

theorem r2MPrimBlocksAux_mem_bounds {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b : ℕ × Fin r₂ × Fin r₂),
      b ∈ r2MPrimBlocksAux curPC rem →
      curPC + 7 ≤ b.1 ∧ b.1 + 14 ≤ curPC + (rem.map relocR2InstrLen).sum := by
  intro curPC rem b hb
  induction rem generalizing curPC with
  | nil => simp [r2MPrimBlocksAux] at hb
  | cons x xs ih =>
      have hpos := relocR2InstrLen_pos x
      cases x with
      | query ptr len outR outLen =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at hb
          rcases hb with rfl | htl
          · simp [relocR2InstrLen]; omega
          · have := ih (curPC + 21) htl; simp [relocR2InstrLen]; omega
      | _ =>
          have := ih (curPC + relocR2InstrLen _) hb
          simp only [List.map_cons, List.sum_cons]; omega

private theorem r2MPrimBlocksAux_disjoint {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b₁ b₂ : ℕ × Fin r₂ × Fin r₂),
      b₁ ∈ r2MPrimBlocksAux curPC rem → b₂ ∈ r2MPrimBlocksAux curPC rem →
      b₁.1 ≤ b₂.1 + 6 → b₂.1 ≤ b₁.1 + 6 → b₁ = b₂ := by
  intro curPC rem b₁ b₂ h1 h2 hle1 hle2
  induction rem generalizing curPC with
  | nil => simp [r2MPrimBlocksAux] at h1
  | cons x xs ih =>
      cases x with
      | query ptr len outR outLen =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at h1 h2
          rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
          · rfl
          · have := r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₂ h2'; omega
          · have := r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₁ h1'; omega
          · exact ih (curPC + 21) h1' h2'
      | _ => exact ih (curPC + relocR2InstrLen _) h1 h2

private theorem r2MPrimBlocksAux_ne_off {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b : ℕ × Fin r₂ × Fin r₂) (k : ℕ),
      b ∈ r2MPrimBlocksAux curPC rem →
      k < rem.length →
      ¬ (b.1 + 1 ≤ curPC + ((rem.take k).map relocR2InstrLen).sum ∧
         curPC + ((rem.take k).map relocR2InstrLen).sum ≤ b.1 + 6) := by
  intro curPC rem b k hb hk
  induction rem generalizing curPC k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero =>
          have := r2MPrimBlocksAux_mem_bounds curPC (x :: xs) b hb
          simp; omega
      | succ k' =>
          cases x with
          | query ptr len outR outLen =>
              simp only [r2MPrimBlocksAux, List.mem_cons] at hb
              rcases hb with rfl | htl
              · simp [relocR2InstrLen]; omega
              · have := ih (curPC + 21) k' htl (by simp at hk; omega)
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons, relocR2InstrLen]
                omega
          | _ =>
              have := ih (curPC + relocR2InstrLen _) k' hb (by simp at hk; omega)
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
              omega

/-- Unified descriptor for EVERY MPrimGA 7-instruction block in `P.prog`:
`r1MPrimHubSeg` (at `PC 22`, `capR = fbCapR1Mp`) plus all `R₂` inline MPrim blocks
(at `dPC`, `capR = fbCapR2Mp`). -/
structure MPrimBlock (r_A : ℕ) where
  startPC : ℕ
  rPtr : Fin (linkRegs rChain r_A)
  rLen : Fin (linkRegs rChain r_A)
  rOut : Fin (linkRegs rChain r_A)
  rOutLen : Fin (linkRegs rChain r_A)
  capR : Fin (linkRegs rChain r_A)
  elsePC : ℕ

namespace FB3AParams

@[expose] def allMPrimBlocks (P : FB3AParams) : List (MPrimBlock P.r_A) :=
  let mkR2 (b : ℕ × Fin P.R₂.r × Fin P.R₂.r) : MPrimBlock P.r_A :=
    ⟨b.1, regTmp1, fR (embStage fb3aJ1 P.hr₂ b.2.1), regTmp2, fR (embStage fb3aJ1 P.hr₂ b.2.2),
     fbCapR2Mp, b.1 + 8⟩
  ⟨P.r1MPrimHubPC, regAPtr, regALen, regAOut, regOutLen, fbCapR1Mp, P.abortPC⟩ ::
    ((r2MPrimBlocksAux P.r2InitPC P.R₂.initP).map mkR2 ++
     (r2MPrimBlocksAux P.r2HandlePC P.R₂.handleP).map mkR2 ++
     (r2MPrimBlocksAux P.r2FinPC P.R₂.finishP).map mkR2)

/-- Locate the unique MPrimGA 7-instruction block containing `pc` (`b.startPC ≤ pc ≤ b.startPC + 6`). -/
@[expose] def findMPrimBlock (P : FB3AParams) (pc : ℕ) : Option (MPrimBlock P.r_A) :=
  P.allMPrimBlocks.find? fun b => decide (b.startPC ≤ pc ∧ pc ≤ b.startPC + 6)

private theorem relocR2Body_mprimBlock_progAt {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (p₂ : RAMProgram r₂)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ)
    {prog : RAMProgram (linkRegs rChain r_A)} :
    ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂),
      ProgAt prog curPC (relocR2BodyAux hr₂ p₂ phIdx basePC exitPC kiCapHubPC abortPC curPC qIdx rem) →
      ∀ b ∈ r2MPrimBlocksAux curPC rem,
        ProgAt prog b.1
          (mprimGuardQueryCode regTmp1 (fR (embStage fb3aJ1 hr₂ b.2.1)) regTmp2
            (fR (embStage fb3aJ1 hr₂ b.2.2)) fbCapR2Mp abortPC (b.1 + 8)) := by
  intro curPC qIdx rem hAt b hb
  induction rem generalizing curPC qIdx with
  | nil => simp [r2MPrimBlocksAux] at hb
  | cons x xs ih =>
      dsimp only [relocR2BodyAux] at hAt
      obtain ⟨hHead, hTail⟩ := ProgAt.split_append hAt
      rw [relocR2Instr_length] at hTail
      cases x with
      | query ptr len outR outLen =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at hb
          rcases hb with rfl | htl
          · dsimp only [relocR2Instr, relocR2QueryCode] at hHead
            obtain ⟨h12, _⟩ := ProgAt.split_append hHead
            obtain ⟨_, hM⟩ := ProgAt.split_append h12
            simpa only [queryAddrPre_length] using hM
          · exact ih (curPC + 21) (qIdx + 1) hTail htl
      | _ =>
          exact ih (curPC + relocR2InstrLen _) qIdx hTail hb

/-- Every `b ∈ P.allMPrimBlocks` sits verbatim in `P.prog` with its `mprimGuardQueryCode`. -/
theorem allMPrimBlocks_progAt (P : FB3AParams) {b : MPrimBlock P.r_A}
    (hb : b ∈ P.allMPrimBlocks) :
    ProgAt P.prog b.startPC
      (mprimGuardQueryCode b.rPtr b.rLen b.rOut b.rOutLen b.capR P.abortPC b.elsePC) ∧
    (b.capR = fbCapR1Mp ∨ b.capR = fbCapR2Mp) ∧
    b.rPtr ≠ regZero ∧ b.rPtr ≠ regOne ∧ b.rPtr ≠ regCur ∧ b.rPtr ≠ regTmp3 ∧
    b.rPtr ≠ fbCapR1Mp ∧ b.rPtr ≠ fbCapR2Mp ∧
    b.rLen ≠ regZero ∧ b.rLen ≠ regOne ∧ b.rLen ≠ regCur ∧ b.rLen ≠ regTmp3 ∧
    b.rLen ≠ fbCapR1Mp ∧ b.rLen ≠ fbCapR2Mp ∧
    b.rOutLen ≠ regZero ∧ b.rOutLen ≠ regOne ∧ b.rOutLen ≠ regW ∧ b.rOutLen ≠ fbMaxKiLen ∧
    isAnyProtectedReg b.rOutLen = false ∧
    (b.elsePC = P.abortPC ∨ (P.r2InitPC ≤ b.elsePC ∧ b.elsePC = b.startPC + 8)) := by
  have hPC := P.pcEqs
  obtain ⟨_, _, hR1H, _, hR2I, hR2H, hR2F, _⟩ := P.prog_segments
  unfold r1MPrimHubSeg at hR1H
  obtain ⟨hR1M, _⟩ := ProgAt.split_append hR1H
  unfold r2InitSeg relocR2Unit at hR2I; obtain ⟨hR2IB, _⟩ := ProgAt.split_append hR2I
  unfold r2HandleSeg relocR2Unit at hR2H; obtain ⟨hR2HB, _⟩ := ProgAt.split_append hR2H
  unfold r2FinSeg relocR2Unit at hR2F; obtain ⟨hR2FB, _⟩ := ProgAt.split_append hR2F
  have hR2Arm : ∀ {phIdx basePC exitPC : ℕ} {p₂ : RAMProgram P.R₂.r} {x : ℕ × Fin P.R₂.r × Fin P.R₂.r},
      P.r2InitPC ≤ basePC →
      ProgAt P.prog basePC (relocR2Body P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p₂) →
      x ∈ r2MPrimBlocksAux basePC p₂ →
      let b : MPrimBlock P.r_A := ⟨x.1, regTmp1, fR (embStage fb3aJ1 P.hr₂ x.2.1), regTmp2,
        fR (embStage fb3aJ1 P.hr₂ x.2.2), fbCapR2Mp, x.1 + 8⟩
      ProgAt P.prog b.startPC (mprimGuardQueryCode b.rPtr b.rLen b.rOut b.rOutLen b.capR P.abortPC b.elsePC) ∧
      (b.capR = fbCapR1Mp ∨ b.capR = fbCapR2Mp) ∧
      b.rPtr ≠ regZero ∧ b.rPtr ≠ regOne ∧ b.rPtr ≠ regCur ∧ b.rPtr ≠ regTmp3 ∧
      b.rPtr ≠ fbCapR1Mp ∧ b.rPtr ≠ fbCapR2Mp ∧
      b.rLen ≠ regZero ∧ b.rLen ≠ regOne ∧ b.rLen ≠ regCur ∧ b.rLen ≠ regTmp3 ∧
      b.rLen ≠ fbCapR1Mp ∧ b.rLen ≠ fbCapR2Mp ∧
      b.rOutLen ≠ regZero ∧ b.rOutLen ≠ regOne ∧ b.rOutLen ≠ regW ∧ b.rOutLen ≠ fbMaxKiLen ∧
      isAnyProtectedReg b.rOutLen = false ∧
      (b.elsePC = P.abortPC ∨ (P.r2InitPC ≤ b.elsePC ∧ b.elsePC = b.startPC + 8)) := by
    intro phIdx basePC exitPC p₂ x hBase hBody hx
    have hB := r2MPrimBlocksAux_mem_bounds basePC p₂ x hx
    have hNe : ∀ (j : Fin P.R₂.r) (k : ℕ) (hk : k < rChain), k < 128 →
        fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ j) ≠ fR ⟨k, hk⟩ := fun j k hk hlt h => by
      have := congrArg Fin.val (fR_injective h); simp [embStage, fb3aJ1] at this; omega
    exact ⟨relocR2Body_mprimBlock_progAt P.hr₂ p₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC basePC 0 p₂ hBody x hx,
      Or.inr rfl, by simp [regTmp1, regZero, sysReg, Fin.ext_iff], by simp [regTmp1, regOne, sysReg, Fin.ext_iff],
      by simp [regTmp1, regCur, sysReg, Fin.ext_iff], by simp [regTmp1, regTmp3, sysReg, Fin.ext_iff],
      sysReg_ne_fR 16 (by decide) _, sysReg_ne_fR 16 (by decide) _,
      (sysReg_ne_fR 0 (by decide) _).symm, (sysReg_ne_fR 1 (by decide) _).symm,
      (sysReg_ne_fR 19 (by decide) _).symm, (sysReg_ne_fR 18 (by decide) _).symm,
      hNe x.2.1 41 (by decide) (by decide), hNe x.2.1 42 (by decide) (by decide),
      (sysReg_ne_fR 0 (by decide) _).symm, (sysReg_ne_fR 1 (by decide) _).symm,
      (sysReg_ne_fR 2 (by decide) _).symm, hNe x.2.2 40 (by decide) (by decide),
      isAnyProtectedReg_fR_of_range _ (Or.inr (by simp [embStage, fb3aJ1]; omega)),
      Or.inr ⟨by dsimp only; omega, rfl⟩⟩
  simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hb
  rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · refine ⟨hR1M, Or.inl rfl,
      by simp [regAPtr, regZero, sysReg, Fin.ext_iff], by simp [regAPtr, regOne, sysReg, Fin.ext_iff],
      by simp [regAPtr, regCur, sysReg, Fin.ext_iff], by simp [regAPtr, regTmp3, sysReg, Fin.ext_iff],
      sysReg_ne_fR 10 (by decide) _, sysReg_ne_fR 10 (by decide) _,
      by simp [regALen, regZero, sysReg, Fin.ext_iff], by simp [regALen, regOne, sysReg, Fin.ext_iff],
      by simp [regALen, regCur, sysReg, Fin.ext_iff], by simp [regALen, regTmp3, sysReg, Fin.ext_iff],
      sysReg_ne_fR 11 (by decide) _, sysReg_ne_fR 11 (by decide) _,
      by simp [regOutLen, regZero, sysReg, Fin.ext_iff], by simp [regOutLen, regOne, sysReg, Fin.ext_iff],
      by simp [regOutLen, regW, sysReg, Fin.ext_iff], sysReg_ne_fR 15 (by decide) _,
      isAnyProtectedReg_sys_of_ge3 15 (by decide) (by decide), Or.inl rfl⟩
  · exact hR2Arm (by omega) hR2IB hx
  · exact hR2Arm (by omega) hR2HB hx
  · exact hR2Arm (by omega) hR2FB hx

/-- Disjointness of all MPrimGA 7-instruction blocks in `P.prog`. -/
theorem allMPrimBlocks_disjoint (P : FB3AParams) {b₁ b₂ : MPrimBlock P.r_A}
    (h1 : b₁ ∈ P.allMPrimBlocks) (h2 : b₂ ∈ P.allMPrimBlocks)
    (hle1 : b₁.startPC ≤ b₂.startPC + 6) (hle2 : b₂.startPC ≤ b₁.startPC + 6) :
    b₁ = b₂ := by
  have hPC := P.pcEqs
  have hBL : ∀ {r : ℕ} (hr : r ≤ 256) (p : RAMProgram r),
      relocR2BodyLen p ≤ relocR2UnitLen hr p := fun hr p => by
    unfold relocR2UnitLen relocR2Unit; rw [List.length_append, relocR2Body_length]; omega
  have hL0 := hBL P.hr₂ P.R₂.initP
  have hL1 := hBL P.hr₂ P.R₂.handleP
  have hL2 := hBL P.hr₂ P.R₂.finishP
  simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at h1 h2
  rcases h1 with rfl | (⟨x1, hx1, rfl⟩ | ⟨x1, hx1, rfl⟩) | ⟨x1, hx1, rfl⟩ <;>
    rcases h2 with rfl | (⟨x2, hx2, rfl⟩ | ⟨x2, hx2, rfl⟩) | ⟨x2, hx2, rfl⟩
  · rfl
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x2 hx2; dsimp only at hle1 hle2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x2 hx2; dsimp only at hle1 hle2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x2 hx2; dsimp only at hle1 hle2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x1 hx1; dsimp only at hle1 hle2; omega
  · have hEq := r2MPrimBlocksAux_disjoint P.r2InitPC P.R₂.initP x1 x2 hx1 hx2 hle1 hle2; rw [hEq]
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x2 hx2
    dsimp only [u2Init, relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x2 hx2
    dsimp only [u2Init, relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x1 hx1; dsimp only at hle1 hle2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x2 hx2
    dsimp only [u2Init, relocR2BodyLen] at *; omega
  · have hEq := r2MPrimBlocksAux_disjoint P.r2HandlePC P.R₂.handleP x1 x2 hx1 hx2 hle1 hle2; rw [hEq]
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x2 hx2
    dsimp only [u2Handle, relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x1 hx1; dsimp only at hle1 hle2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x2 hx2
    dsimp only [u2Init, relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x2 hx2
    dsimp only [u2Handle, relocR2BodyLen] at *; omega
  · have hEq := r2MPrimBlocksAux_disjoint P.r2FinPC P.R₂.finishP x1 x2 hx1 hx2 hle1 hle2; rw [hEq]

theorem findMPrimBlock_eq_some_of_mem (P : FB3AParams) {b : MPrimBlock P.r_A}
    (hb : b ∈ P.allMPrimBlocks) {pc : ℕ} (hlo : b.startPC ≤ pc) (hhi : pc ≤ b.startPC + 6) :
    P.findMPrimBlock pc = some b := by
  unfold findMPrimBlock
  cases hf : P.allMPrimBlocks.find? (fun b' => decide (b'.startPC ≤ pc ∧ pc ≤ b'.startPC + 6)) with
  | none =>
      exfalso
      have := List.find?_eq_none.1 hf b hb
      simp [hlo, hhi] at this
  | some b' =>
      have hb'Mem := List.mem_of_find?_eq_some hf
      have hb'P := List.find?_some hf
      simp only [decide_eq_true_eq] at hb'P
      have hEq := P.allMPrimBlocks_disjoint hb'Mem hb (by omega) (by omega)
      rw [hEq]

theorem findMPrimBlock_some_mem (P : FB3AParams) {pc : ℕ} {b : MPrimBlock P.r_A}
    (h : P.findMPrimBlock pc = some b) :
    b ∈ P.allMPrimBlocks ∧ b.startPC ≤ pc ∧ pc ≤ b.startPC + 6 := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [decide_eq_true_eq] at h2
  exact ⟨h1, h2⟩

theorem findMPrimBlock_none_of_kiHub (P : FB3AParams) {pc : ℕ} (hlo : 36 ≤ pc) (hhi : pc ≤ 72) :
    P.findMPrimBlock pc = none := by
  have hPC := P.pcEqs
  by_contra hne
  rcases Option.ne_none_iff_exists'.1 hne with ⟨b, hb⟩
  obtain ⟨hmem, h1, h2⟩ := P.findMPrimBlock_some_mem hb
  simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hmem
  rcases hmem with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · dsimp only at h1 h2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x hx; dsimp only at h1 h2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x hx; dsimp only at h1 h2; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x hx; dsimp only at h1 h2; omega

/-- Safe jump target predicate for `P.prog`: never enters `bootSeg` (`< 19`), the interior of
`kiCapHubCore` (`37..72`), or the interior (`startPC + 1 .. startPC + 6`) of any MPrim block. -/
@[expose] def SafeJumpTarget (P : FB3AParams) (t : ℕ) : Prop :=
  19 ≤ t ∧
  ¬ (37 ≤ t ∧ t ≤ 72) ∧
  ∀ b ∈ P.allMPrimBlocks, ¬ (b.startPC + 1 ≤ t ∧ t ≤ b.startPC + 6)

theorem safeJumpTarget_of_ge_r1InitPC (P : FB3AParams) {t : ℕ} (ht : P.r1InitPC ≤ t) :
    P.SafeJumpTarget t := by
  have hPC := P.pcEqs
  have hBL : ∀ {r : ℕ} (hr : r ≤ 256) (p : RAMProgram r),
      relocR2BodyLen p ≤ relocR2UnitLen hr p := fun hr p => by
    unfold relocR2UnitLen relocR2Unit; rw [List.length_append, relocR2Body_length]; omega
  have hL0 := hBL P.hr₂ P.R₂.initP; have hL1 := hBL P.hr₂ P.R₂.handleP; have hL2 := hBL P.hr₂ P.R₂.finishP
  refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
  simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hb
  rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · dsimp only at hIn; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x hx; dsimp only [u2Init, relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x hx; dsimp only [u2Handle, relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x hx; dsimp only [u2Fin, relocR2BodyLen] at *; omega

private theorem safeJumpTarget_of_le_36 (P : FB3AParams) {t : ℕ} (h19 : 19 ≤ t) (h36 : t ≤ 36)
    (hNotHub : ¬ (23 ≤ t ∧ t ≤ 28)) : P.SafeJumpTarget t := by
  have hPC := P.pcEqs
  refine ⟨h19, by omega, fun b hb hIn => ?_⟩
  simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hb
  rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · dsimp only at hIn; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x hx; dsimp only at hIn; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x hx; dsimp only at hIn; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x hx; dsimp only at hIn; omega

theorem safeJumpTarget_abort (P : FB3AParams) : P.SafeJumpTarget P.abortPC :=
  P.safeJumpTarget_of_le_36 (by dsimp [abortPC]; decide) (by dsimp [abortPC]; decide) (by dsimp [abortPC]; decide)

theorem safeJumpTarget_r1MPrimHub (P : FB3AParams) : P.SafeJumpTarget P.r1MPrimHubPC :=
  P.safeJumpTarget_of_le_36 (by dsimp [r1MPrimHubPC]; decide) (by dsimp [r1MPrimHubPC]; decide) (by dsimp [r1MPrimHubPC]; decide)

theorem safeJumpTarget_kiCapHub (P : FB3AParams) : P.SafeJumpTarget P.kiCapHubPC :=
  P.safeJumpTarget_of_le_36 (by dsimp [kiCapHubPC]; decide) (by dsimp [kiCapHubPC]; decide) (by dsimp [kiCapHubPC]; decide)

theorem safeJumpTarget_r2Target_aux {r₂ : ℕ} (P : FB3AParams) (basePC : ℕ)
    (p₂ : RAMProgram r₂) (h80 : 80 ≤ basePC)
    (hOther : ∀ b ∈ P.allMPrimBlocks,
      (b.startPC < basePC ∧ b.startPC + 6 < basePC) ∨
      basePC + relocR2BodyLen p₂ ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux basePC p₂, b.startPC = x.1)
    (t : ℕ) :
    P.SafeJumpTarget (relocR2Target p₂ basePC P.abortPC t) := by
  unfold relocR2Target
  split_ifs with ht
  · refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
    rcases hOther b hb with ⟨_, hlt⟩ | hge | ⟨x, hx, hxEq⟩
    · omega
    · have := relocR2Off_le_bodyLen p₂ t; omega
    · rw [hxEq] at hIn
      exact r2MPrimBlocksAux_ne_off basePC p₂ x t hx ht hIn
  · exact P.safeJumpTarget_abort

theorem r2MPrimBlocks_split (P : FB3AParams) :
    (∀ b ∈ P.allMPrimBlocks,
      (b.startPC < P.r2InitPC ∧ b.startPC + 6 < P.r2InitPC) ∨
      P.r2InitPC + relocR2BodyLen P.R₂.initP ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux P.r2InitPC P.R₂.initP, b.startPC = x.1) ∧
    (∀ b ∈ P.allMPrimBlocks,
      (b.startPC < P.r2HandlePC ∧ b.startPC + 6 < P.r2HandlePC) ∨
      P.r2HandlePC + relocR2BodyLen P.R₂.handleP ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux P.r2HandlePC P.R₂.handleP, b.startPC = x.1) ∧
    (∀ b ∈ P.allMPrimBlocks,
      (b.startPC < P.r2FinPC ∧ b.startPC + 6 < P.r2FinPC) ∨
      P.r2FinPC + relocR2BodyLen P.R₂.finishP ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux P.r2FinPC P.R₂.finishP, b.startPC = x.1) := by
  have hPC := P.pcEqs
  have hBL : ∀ {r : ℕ} (hr : r ≤ 256) (p : RAMProgram r),
      relocR2BodyLen p ≤ relocR2UnitLen hr p := fun hr p => by
    unfold relocR2UnitLen relocR2Unit; rw [List.length_append, relocR2Body_length]; omega
  have hL0 := hBL P.hr₂ P.R₂.initP
  have hL1 := hBL P.hr₂ P.R₂.handleP
  have hL2 := hBL P.hr₂ P.R₂.finishP
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hb
    rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · left; dsimp only; omega
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x hx
      right; left; dsimp only [u2Init, relocR2BodyLen] at *; omega
    · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x hx
      right; left; dsimp only [u2Init, u2Handle, relocR2BodyLen] at *; omega
  · simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hb
    rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · left; dsimp only; omega
    · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x hx
      left; dsimp only [u2Init, relocR2BodyLen] at *; omega
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x hx
      right; left; dsimp only [u2Init, u2Handle, relocR2BodyLen] at *; omega
  · simp only [allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hb
    rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · left; dsimp only; omega
    · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x hx
      left; dsimp only [u2Init, relocR2BodyLen] at *; omega
    · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x hx
      left; dsimp only [u2Handle, relocR2BodyLen] at *; omega
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

end FB3AParams

end SyntacticSixCaps

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
